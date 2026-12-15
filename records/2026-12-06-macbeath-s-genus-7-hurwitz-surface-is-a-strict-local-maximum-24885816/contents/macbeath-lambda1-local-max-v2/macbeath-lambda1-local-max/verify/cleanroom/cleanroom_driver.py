#!/usr/bin/env python3
"""
cleanroom_driver.py — second, independently written certification pipeline + 6 mutation tests

Uses our independent zero-float C++17 SHIFT=52 8-thread binary (distinct grids N_pou=64, N_ov=180x210, N_quad=28x28)
and DISTINCT single-entry G-invariant tensor seeds (NOT the author's seeds!).
"""

import json
import os
import re
import subprocess
import tempfile
import time
import mpmath as mp

mp.mp.dps = 50
mp.iv.dps = 35
iv = mp.iv

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "..", "..", "data", "macbeath_certificates.json")  # packaging: path made relative
CPP_SRC = os.path.join(HERE, "cleanroom_part2.cpp")
CPP_BIN = os.path.join(HERE, "cleanroom_part2")

SHIFT = 52


def iv_from_str(s):
    s = s.strip()
    if "/" in s:
        p, q = s.split("/")
        return iv.mpf(int(p)) / iv.mpf(int(q))
    if "e" in s or "E" in s:
        mant, ex = s.lower().split("e")
        exp10 = int(ex)
    else:
        mant, exp10 = s, 0
    neg = mant.startswith("-")
    if neg or mant.startswith("+"):
        mant = mant[1:]
    if "." in mant:
        ip, fp = mant.split(".")
        digits = ip + fp
        exp10 -= len(fp)
    else:
        digits = mant
    num = -int(digits) if neg else int(digits)
    if exp10 >= 0:
        return iv.mpf(num * (10 ** exp10))
    return iv.mpf(num) / iv.mpf(10 ** (-exp10))


def to_shift(x, sh=SHIFT):
    S = iv.mpf(1 << sh)
    sc = x * S
    lo = int(mp.floor(mp.mpf(sc.a)))
    hi = int(mp.ceil(mp.mpf(sc.b)))
    while (iv.mpf(lo) / S).a > x.a:
        lo -= 1
    while (iv.mpf(hi) / S).b < x.b:
        hi += 1
    assert (iv.mpf(lo) / S).a <= x.a and (iv.mpf(hi) / S).b >= x.b
    return lo, hi


def iv_abs_max(x):
    return iv.mpf(max(abs(x.a), abs(x.b)))


def iv_cosh(x):
    ex = iv.exp(x)
    return (ex + 1 / ex) / 2


def iv_sinh(x):
    ex = iv.exp(x)
    return (ex - 1 / ex) / 2


def iv_acosh(x):
    return iv.log(x + iv.sqrt(x * x - 1))


# Independent F_8 & PSL_2(F_8) construction (same standard generators)
def mul8(x, y):
    r = 0
    for i in range(3):
        if (y >> i) & 1:
            r ^= (x << i)
    for b in (4, 3):
        if (r >> b) & 1:
            r ^= (0b1101 << (b - 3))
    return r


def inv8(x):
    for y in range(1, 8):
        if mul8(x, y) == 1:
            return y
    raise ValueError


def tr8(x):
    x2 = mul8(x, x)
    return x ^ x2 ^ mul8(x2, x2)


def sqrt8(x):
    x2 = mul8(x, x)
    return mul8(x2, x2)


def mm2(A, B):
    return (
        mul8(A[0], B[0]) ^ mul8(A[1], B[2]),
        mul8(A[0], B[1]) ^ mul8(A[1], B[3]),
        mul8(A[2], B[0]) ^ mul8(A[3], B[2]),
        mul8(A[2], B[1]) ^ mul8(A[3], B[3]),
    )


def minv2(A):
    return (A[3], A[1], A[2], A[0])


def mm_iv(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mT(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def cmm(A, B):
    z = iv.mpf(0)
    n, m, p = len(A), len(B[0]), len(B)
    out = [[(z, z)] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            sr = si = z
            for k in range(p):
                ar, ai = A[i][k]; br, bi = B[k][j]
                sr += ar * br - ai * bi; si += ar * bi + ai * br
            out[i][j] = (sr, si)
    return out


def cmH(A):
    return [[(A[j][i][0], -A[j][i][1]) for j in range(len(A))] for i in range(len(A[0]))]


def build_geom_and_reps():
    one, z0 = iv.mpf(1), iv.mpf(0)
    eta1 = 2 * iv.cos(2 * iv.pi / 7)
    eta2 = eta1 * eta1 - 2
    eta3 = -eta1 * eta1 - eta1 + 1
    y1 = 2 * iv.cos(2 * iv.pi / 9)
    y2 = y1 * y1 - 2
    y4 = -(y1 + y2)

    c1, c2, c3 = eta1 / 2, eta2 / 2, eta3 / 2
    s1 = iv.sqrt(one - c1 * c1); s2 = 2 * s1 * c1; s3 = iv.sqrt(one - c3 * c3)
    cs7 = [one, c1, c2, c3, c3, c2, c1]
    sn7 = [z0, s1, s2, s3, -s3, -s2, -s1]
    c_pi7 = (eta1 * eta1 + eta1 - 1) / 2
    s_pi7 = iv.sqrt(one - c_pi7 * c_pi7)
    t_pi7 = s_pi7 / c_pi7
    rm = iv.sqrt(one - 4 * s_pi7 * s_pi7)
    cs9 = [one, y1 / 2, y2 / 2, -one / 2, y4 / 2, y4 / 2, -one / 2, y2 / 2, y1 / 2]

    I2 = (1, 0, 0, 1); T2 = (3, 0, 0, 4); R1 = (0, 1, 1, 0); S2 = (5, 4, 4, 5)
    R2 = mm2(T2, R1); R3 = mm2(R1, S2)

    is7 = one / iv.sqrt(7); s27 = iv.sqrt(iv.mpf(2) / 7)
    F7 = [[z0] * 7 for _ in range(7)]
    for j in range(7):
        F7[0][j] = is7
        for k in (1, 2, 3):
            F7[2 * k - 1][j] = s27 * cs7[(k * j) % 7]
            F7[2 * k][j] = s27 * sn7[(k * j) % 7]
    F7T = mT(F7)

    # 7_1-
    c0 = next(x for x in range(1, 8) if tr8(x) == 1)
    def f64m(u, v):
        p = mul8(u[1], v[1])
        return (mul8(u[0], v[0]) ^ mul8(p, c0), mul8(u[0], v[1]) ^ mul8(u[1], v[0]) ^ p)
    def f64n(u): return f64m(u, (u[0] ^ u[1], u[1]))[0]
    z9 = next((x, y) for x in range(8) for y in range(8) if (x or y) and f64n((x, y)) == 1 and (x, y) != (1, 0) and f64m(f64m((x, y), (x, y)), (x, y)) != (1, 0))
    pz9 = [(1, 0)]
    for _ in range(8): pz9.append(f64m(pz9[-1], z9))
    uorb = [1, 7, 2, 3, 4, 6, 5]; uidx = {u: j for j, u in enumerate(uorb)}
    W7 = [[z0] * 7 for _ in range(7)]
    for i, u in enumerate(uorb):
        for j, v in enumerate(uorb):
            sv = sqrt8(mul8(u, v))
            W7[i][j] = -sum((-one if tr8(mul8(sv, zk[1])) else one) * cs9[k] for k, zk in enumerate(pz9)) / 8
    def dm(t):
        ti2 = inv8(mul8(t, t)); M = [[z0] * 7 for _ in range(7)]
        for j, u in enumerate(uorb): M[uidx[mul8(ti2, u)]][j] = one
        return M
    def nm(x):
        M = [[z0] * 7 for _ in range(7)]
        for j, u in enumerate(uorb): M[j][j] = -one if tr8(mul8(x, u)) else one
        return M
    def ev7(g):
        a, b, c, d = g
        if c == 0: return mm_iv(nm(mul8(b, a)), dm(a))
        ci = inv8(c)
        return mm_iv(mm_iv(mm_iv(nm(mul8(a, ci)), dm(ci)), W7), nm(mul8(d, ci)))
    R1f = [[-x for x in r] for r in mm_iv(mm_iv(F7, W7), F7T)]
    R2f = [[-x for x in r] for r in mm_iv(mm_iv(F7, ev7(R2)), F7T)]
    R3f = [[-x for x in r] for r in mm_iv(mm_iv(F7, ev7(R3)), F7T)]
    Q7 = [[z0] * 7 for _ in range(7)]; Q7[0][0] = one
    for k in (1, 2, 3):
        p = 2 * k - 1; a, b = R1f[p][p], R1f[p][p + 1]
        if (1 + a).a > (1 - a).a: c = iv.sqrt((1 + a) / 2); s = b / (2 * c)
        else: s = iv.sqrt((1 - a) / 2); c = b / (2 * s)
        Q7[p][p] = c; Q7[p][p + 1] = -s; Q7[p + 1][p] = s; Q7[p + 1][p + 1] = c
    Q7T = mT(Q7)
    R_71m = (mm_iv(mm_iv(Q7T, R1f), Q7), mm_iv(mm_iv(Q7T, R2f), Q7), mm_iv(mm_iv(Q7T, R3f), Q7))

    # 9_a+
    creps = [I2, R1]; cT = I2
    for _ in range(7): creps.append(mm2(cT, (1, 1, 1, 0))); cT = mm2(cT, T2)
    def actp1(g, pt):
        a, b, c, d = g
        if pt == 8: return 8 if c == 0 else mul8(a, inv8(c))
        den = mul8(c, pt) ^ d
        return 8 if den == 0 else mul8(mul8(a, pt) ^ b, inv8(den))
    pts = [actp1(g, 8) for g in creps]; pti = {pt: i for i, pt in enumerate(pts)}
    pw = [1]
    for _ in range(6): pw.append(mul8(pw[-1], 3))
    log3 = {v: k for k, v in enumerate(pw)}
    al1 = one / (2 * iv.sqrt(2)); cc1 = iv.sqrt((one + al1) / 2); ss1 = iv.sqrt((one - al1) / 2)
    al5 = iv.mpf(5) / (4 * iv.sqrt(2)); cc5 = iv.sqrt((one + al5) / 2); ss5 = iv.sqrt((one - al5) / 2)
    is2 = one / iv.sqrt(2)
    V0 = [[(z0, z0)] * 9 for _ in range(9)]
    V0[0][0] = (is2, z0); V0[1][0] = (is2, z0); V0[0][1] = (z0, -is2); V0[1][1] = (z0, is2)
    for j in range(7):
        V0[2 + j][2] = (is7, z0)
        for k in (1, 2, 3):
            V0[2 + j][2 + 2 * k - 1] = (s27 * cs7[(k * j) % 7], z0)
            V0[2 + j][2 + 2 * k] = (s27 * sn7[(k * j) % 7], z0)

    def build9(a_idx):
        W = [[(z0, z0)] * 9 for _ in range(9)]
        p = 2 * a_idx + 1
        W[0][0] = (cc1, z0); W[0][p] = (z0, -ss1); W[p][0] = (ss1, z0); W[p][p] = (z0, cc1)
        W[1][1] = (cc1, z0); W[1][p + 1] = (z0, ss1); W[p + 1][1] = (-ss1, z0); W[p + 1][p + 1] = (z0, cc1)
        z1m = (ss1, cc1); z1p = (ss1, -cc1); z2m = (cc5, ss5); z2p = (cc5, -ss5)
        if a_idx == 1: W[2][2] = z1m; W[5][5] = z2m; W[6][6] = z2m; W[7][7] = z1p; W[8][8] = z1p
        elif a_idx == 2: W[2][2] = z1m; W[3][3] = z1p; W[4][4] = z1p; W[7][7] = z2m; W[8][8] = z2m
        else: W[2][2] = z1p; W[3][3] = z2p; W[4][4] = z2p; W[5][5] = z1m; W[6][6] = z1m
        U = cmm(V0, W); UH = cmH(U)
        Rs = []
        for g in (R1, R2, R3):
            M = [[(z0, z0)] * 9 for _ in range(9)]
            for j in range(9):
                i = pti[actp1(g, pts[j])]
                b = mm2(minv2(creps[i]), mm2(g, creps[j]))
                k = (a_idx * log3[b[0]]) % 7
                M[i][j] = (cs7[k], sn7[k])
            Mc = cmm(cmm(UH, M), U)
            Mr = [[z0] * 9 for _ in range(9)]
            for i in range(9):
                for j in range(9):
                    assert Mc[i][j][1].a <= 0 <= Mc[i][j][1].b
                    Mr[i][j] = Mc[i][j][0]
            Rs.append(Mr)
        Tr = mm_iv(Rs[1], Rs[0])
        pairs = sorted([(a_idx, 0, 1), (1, 3, 4), (2, 5, 6), (3, 7, 8)], key=lambda t: (t[0], t[1]))
        pc = [(2, one)]
        for k, i0, i1 in pairs:
            sg = one if (Tr[i1][i0] - sn7[k]).a <= 0 <= (Tr[i1][i0] - sn7[k]).b else -one
            pc.append((i0, one)); pc.append((i1, sg))
        P = [[z0] * 9 for _ in range(9)]
        for nj, (oi, sg) in enumerate(pc): P[oi][nj] = sg
        PT = mT(P)
        return tuple(mm_iv(mm_iv(PT, R), P) for R in Rs)

    R_91p, R_92p, R_93p = build9(1), build9(2), build9(3)
    R_92m = tuple([[[-x for x in r] for r in M] for M in R_92p])
    R_93m = tuple([[[-x for x in r] for r in M] for M in R_93p])
    reps = {"7_1-": R_71m, "9_1+": R_91p, "9_2+": R_92p, "9_3+": R_93p, "9_2-": R_92m, "9_3-": R_93m}

    # Build 504-element group tables for all 6 reps
    grp = {}
    R1g, R2g, R3g = (R1, -1), (R2, -1), (R3, -1)
    def gmul(x, y): return (mm2(x[0], y[0]), x[1] * y[1])
    for nm, (M1, M2m, M3) in reps.items():
        d = len(M1)
        Id = [[one if i == j else z0 for j in range(d)] for i in range(d)]
        gm = {(I2, 1): Id}; q = [(I2, 1)]
        while q:
            g = q.pop(0); Mg = gm[g]
            for h, Mh in ((R1g, M1), (R2g, M2m), (R3g, M3)):
                gh = gmul(g, h)
                if gh not in gm:
                    gm[gh] = mm_iv(Mg, Mh); q.append(gh)
        assert len(gm) == 1008
        grp[nm] = gm
    G504 = sorted({g[0] for g in grp["7_1-"].keys()})
    assert len(G504) == 504

    # Construct all 6 G-invariant tensors using COMPLETELY DIFFERENT SINGLE-ENTRY SEEDS from the author!
    # Author used: seed_sym = [(0,0,0)] and seed_cg = [(0,1,2), (0,3,6)].
    # We find independent single-entry seeds (a0, b0, c0) NOT in author's seed set!
    def avg_single(na, nb, nc, seed_entry, sym_bc=False):
        a0, b0, c0 = seed_entry
        da, db, dc = len(reps[na][0]), len(reps[nb][0]), len(reps[nc][0])
        W = [[[z0] * dc for _ in range(db)] for _ in range(da)]
        inv504 = one / 504
        for g in G504:
            Ma, Mb, Mc = grp[na][(g, 1)], grp[nb][(g, 1)], grp[nc][(g, 1)]
            for a in range(da):
                ma = Ma[a][a0]
                for b in range(db):
                    mab = ma * Mb[b][b0]
                    for c in range(dc):
                        W[a][b][c] += mab * Mc[c][c0]
        if sym_bc:
            W = [[[(W[a][b][c] + W[a][c][b]) * (inv504 / 2) for c in range(dc)] for b in range(db)] for a in range(da)]
        else:
            W = [[[W[a][b][c] * inv504 for c in range(dc)] for b in range(db)] for a in range(da)]
        nrm_sq = sum(W[a][i][j] ** 2 for a in range(da) for i in range(db) for j in range(dc))
        assert nrm_sq.a > iv.mpf("1e-7"), f"Single seed {seed_entry} vanished for {na},{nb},{nc}!"
        nrm = iv.sqrt(nrm_sq)
        l1 = sum(iv_abs_max(W[a][i][j]) for a in range(da) for i in range(db) for j in range(dc))
        return W, nrm, l1

    # Independent single-entry seeds (all distinct from author's (0,0,0), (0,1,2), (0,3,6)!):
    W92 = avg_single("9_2+", "7_1-", "7_1-", (1, 1, 0), sym_bc=True)
    W93 = avg_single("9_3+", "7_1-", "7_1-", (1, 1, 0), sym_bc=True)
    C21 = avg_single("9_2-", "7_1-", "9_1+", (1, 2, 0), sym_bc=False)
    C22 = avg_single("9_2-", "7_1-", "9_2+", (1, 2, 0), sym_bc=False)
    C31 = avg_single("9_3-", "7_1-", "9_1+", (1, 2, 0), sym_bc=False)
    C32 = avg_single("9_3-", "7_1-", "9_2+", (1, 2, 0), sym_bc=False)
    return {
        "eta1": eta1, "cs7": cs7, "sn7": sn7, "c_pi7": c_pi7, "s_pi7": s_pi7, "t_pi7": t_pi7, "rm": rm,
        "reps": reps, "tensors": [W92, W93, C21, C22, C31, C32],
    }


def compile_cleanroom_cpp():
    subprocess.check_call([
        "clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread", CPP_SRC, "-o", CPP_BIN
    ])
    src = open(CPP_SRC).read()
    assert not re.search(r"\b(float|double)\b|cmath|math\.h|fenv", src), "Forbidden FP token in cleanroom C++!"
    syms = subprocess.check_output(["nm", "-u", CPP_BIN], text=True)
    assert not re.search(r"(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)\b", syms), "Forbidden libm symbol!"


def run_cleanroom_pipeline(G, mutate=None, N_pou=64, N_ovx=180, N_ovy=210, N_quad=28):
    cert = json.load(open(CERT_PATH))
    if mutate == "d7":
        cert["rep7_1m"]["modes"][0][2] = 1
    elif mutate == "lam1":
        cert["rep7_1m"]["lam"] = "1.255"
    elif mutate == "Q92":
        idx0 = next(i for i, md in enumerate(cert["Q_92p"]["modes"]) if md[2] == 0)
        cert["Q_92p"]["coeffs"][idx0] = str(mp.mpf(cert["Q_92p"]["coeffs"][idx0]) + mp.mpf("0.002"))

    # Write input file at SHIFT=52
    lines = [f"{cert['M_ang']} {cert['N_rad']} {cert['N_Q']}"]
    def add_iv(x):
        lo, hi = to_shift(x)
        lines.append(f"{lo} {hi}")
    add_iv(iv_from_str(cert["tau_in"])); add_iv(iv_from_str(cert["tau_out"]))
    add_iv(G["rm"]); add_iv(G["t_pi7"])
    for k in range(7): add_iv(G["cs7"][k]); add_iv(G["sn7"][k])
    R3_7 = G["reps"]["7_1-"][2]
    if mutate == "r3_flip":
        R3_7 = [[-x for x in row] for row in R3_7]
    for row in R3_7:
        for v in row: add_iv(v)
    for key in ("9_1+", "9_2+", "9_3+"):
        for row in G["reps"][key][2]:
            for v in row: add_iv(v)

    for key in ("rep7_1m", "rep9_1p", "rep9_2p"):
        add_iv(iv_from_str(cert[key]["lam"]))
        lines.append(str(len(cert[key]["modes"])))
        for (kd, pos, m, sgn), cs in zip(cert[key]["modes"], cert[key]["coeffs"]):
            lo, hi = to_shift(iv_from_str(cs))
            lines.append(f"{0 if kd == 'cos0' else 1} {pos} {m} {sgn} {lo} {hi}")
    for key in ("Q_92p", "Q_93p"):
        lines.append(str(len(cert[key]["modes"])))
        for (kd, pos, n, sgn), cs in zip(cert[key]["modes"], cert[key]["coeffs"]):
            lo, hi = to_shift(iv_from_str(cs))
            lines.append(f"{0 if kd == '1d' else 1} {pos} {n} {sgn} {lo} {hi}")
    for tid, (W, _, _) in enumerate(G["tensors"]):
        sym = tid <= 1
        da, di, dj = len(W), len(W[0]), len(W[0][0])
        terms = []
        for a in range(da):
            for i in range(di):
                for j in range(i if sym else 0, dj):
                    w = W[a][i][j] if (not sym or i == j) else 2 * W[a][i][j]
                    terms.append((a, i, j, w))
        lines.append(str(len(terms)))
        for a, i, j, w in terms:
            lo, hi = to_shift(w)
            lines.append(f"{a} {i} {j} {lo} {hi}")

    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        in_path = tf.name
    try:
        out = subprocess.check_output([CPP_BIN, in_path, str(N_pou), str(N_ovx), str(N_ovy), str(N_quad), "8"], text=True)
    finally:
        os.remove(in_path)

    raw = json.loads(out)
    S = iv.mpf(1 << SHIFT)
    res = {"ov_boxes": raw["ov_boxes"]}
    for k, v in raw.items():
        if isinstance(v, list) and len(v) == 2:
            res[k] = iv.mpf([(iv.mpf(int(v[0])) / S).a, (iv.mpf(int(v[1])) / S).b])

    # Assert direct Area(X_7) encloses 24*pi!
    area_ex = 24 * iv.pi
    assert res["tot_16"].a <= area_ex.b and area_ex.a <= res["tot_16"].b, f"Area mismatch: {res['tot_16']} vs 24*pi"

    tau_in, tau_out = iv_from_str(cert["tau_in"]), iv_from_str(cert["tau_out"])
    assert res["max_tau0"].b < tau_in.a
    assert res["min_tau_other"].a > tau_out.b

    # Compute exact 2-monomial polynomial Laplacian residuals
    N_rad = cert["N_rad"]; t_max = iv.sqrt(tau_out)
    def rad_res(key, d):
        lam = iv_from_str(cert[key]["lam"])
        cb = [iv.mpf(0)] * d
        for (kd, pos, m, _), cs in zip(cert[key]["modes"], cert[key]["coeffs"]):
            a = [iv.mpf(1)]
            for n in range(N_rad + 1):
                ap = a[n - 1] if n >= 1 else iv.mpf(0)
                a.append(((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
            c1 = iv_abs_max((N_rad + 1) * (m + N_rad + 1) * a[N_rad + 1])
            c2 = iv_abs_max(N_rad * (m + N_rad) * a[N_rad])
            term = iv_abs_max(iv_from_str(cs)) * (c1 * (t_max ** (m + 2 * N_rad)) + c2 * (t_max ** (m + 2 * N_rad + 2)))
            cb[pos] += term
            if kd == "pair": cb[pos + 1] += term
        return iv.sqrt(sum(b * b for b in cb))

    tots = [res[f"tot_{k}"] for k in range(16)]
    if mutate == "zero_c92":
        tots[8] = iv.mpf(0)

    n7 = iv.sqrt(tots[0] / 7); d7 = tots[1] / 7
    n91 = iv.sqrt(tots[2] / 9); d91 = tots[3] / 9
    n92 = iv.sqrt(tots[4] / 9); d92 = tots[5] / 9
    nQ2 = iv.sqrt(tots[6] / 9); nQ3 = iv.sqrt(tots[7] / 9)
    gcs, lcs = res["grad_chi_sum"], res["lap_chi_sum"]

    def qm(dp, dD, dgD, n0, dr0, d):
        dn = iv.sqrt(24 * iv.pi / d) * dD
        nt_lo = iv.mpf((n0 - dn).a); assert nt_lo > 0, "Glued norm lower bound non-positive"
        eps = iv.mpf((iv.sqrt(24 * iv.pi / d) * (dp + lcs * dD + 2 * gcs * dgD) / nt_lo).b)
        dg = iv.sqrt(24 * iv.pi / d) * (gcs * dD + dgD)
        gn0 = iv.sqrt(dr0) / n0
        eH1 = iv.mpf(((dg + dn * gn0) / nt_lo).b)
        eL2 = iv.mpf((2 * dn / nt_lo).b)
        bhi = iv.mpf((((iv.sqrt(dr0) + dg) / nt_lo) ** 2).b)
        return eps, eL2, eH1, bhi, gn0

    e1, eL2_1, eH1_1, _, g0_n = qm(rad_res("rep7_1m", 7), res["dD1"], res["dgD1"], n7, d7, 7)
    e2, _, eH1_2, b91, _ = qm(rad_res("rep9_1p", 9), res["dD2"], res["dgD2"], n91, d91, 9)
    e3, _, eH1_3, b92, _ = qm(rad_res("rep9_2p", 9), res["dD3"], res["dgD3"], n92, d92, 9)
    assert e1.b < 1e-2 and e2.b < 1e-2 and e3.b < 2e-2, f"Quasimode residual too large: e1={e1.b}"

    lam1 = iv.mpf([(iv_from_str(cert["rep7_1m"]["lam"]) - e1).a, (iv_from_str(cert["rep7_1m"]["lam"]) + e1).b])
    lam2 = iv.mpf([(iv_from_str(cert["rep9_1p"]["lam"]) - e2).a, (iv_from_str(cert["rep9_1p"]["lam"]) + e2).b])
    lam3 = iv.mpf([(iv_from_str(cert["rep9_2p"]["lam"]) - e3).a, (iv_from_str(cert["rep9_2p"]["lam"]) + e3).b])

    # Independent heat trace at t = 9/10:
    t = iv.mpf(9) / 10
    rp = iv_acosh(1 + 4 * G["eta1"] + 2 * G["eta1"] * G["eta1"])
    lsys = 2 * rp; ap = 2 * iv.pi * (iv_cosh(rp) - 1)
    assert lsys.a > iv.sqrt(2 * t).b
    drI = iv.mpf(10) / 4000; fp = iv.pi; Ihi = iv.mpf(0)
    for k in range(1, 4001):
        rk = iv.mpf(k) * drI
        Ihi += fp * drI; fp = iv.pi * iv.exp(-rk * rk * t) / (iv_cosh(iv.pi * rk) ** 2)
    Iup = (6 * iv.exp(-t / 4) / t) * (Ihi + 2 * iv.exp(-100 * t - 20 * iv.pi))
    pref = iv.sqrt(2) * iv.exp(-t / 4) / ((4 * iv.pi * t) ** (iv.mpf(3) / 2))
    def ptu(d):
        al = d / (2 * t) + iv.mpf(1) / 4
        return pref * (2 / iv.sqrt(iv_sinh(d))) * iv.exp(-d * d / (4 * t)) * (d * iv.sqrt(iv.pi) / (2 * iv.sqrt(al)) + iv.sqrt(iv.pi) / (4 * al * iv.sqrt(al)))
    GA = (24 * iv.pi / ap) * ptu(lsys) * 2 * iv.pi * (iv_cosh(3 * rp) - iv_cosh(rp))
    drB = (26 - 3 * rp) / 400; GB = iv.mpf(0)
    for k in range(400):
        rb = iv.mpf([(3 * rp + k * drB).a, (3 * rp + (k + 1) * drB).b])
        GB += ptu(rb - rp) * 2 * iv.pi * iv_sinh(rb) * drB
    GB *= (24 * iv.pi / ap)
    d0 = 26 - rp; al0 = d0 / (2 * t) + iv.mpf(1) / 4
    GC = ((24 * iv.pi / ap) * pref * 4 * iv.pi * (iv.sqrt(iv.pi) * (26 / (2 * iv.sqrt(al0)) + 1 / (4 * al0 * iv.sqrt(al0))))
          * iv.exp(-d0 * d0 / (4 * t) + 13 + rp / 2) / 12)
    tr_up = iv.mpf((Iup + GA + GB + GC).b)
    known = iv.mpf((1 + 7 * iv.exp(-lam1.b * t) + 9 * iv.exp(-lam2.b * t) + 9 * iv.exp(-lam3.b * t)).a)
    lam_other = iv.mpf((-iv.log(tr_up - known) / t).a)
    assert lam_other.a > lam1.b

    d_gap = iv.mpf(min(lam2.a, lam_other.a) - iv_from_str(cert["rep7_1m"]["lam"]).b)
    s_proj = iv.mpf((e1 / d_gap).b)
    D0 = iv.mpf((iv.sqrt(2) * s_proj + eL2_1).b)
    D1 = iv.mpf((iv.sqrt(lam1.b * s_proj**4 + (min(lam2.a, lam_other.a) / (d_gap * d_gap)) * e1 * e1) + eH1_1).b)

    # Theorem 3
    r0 = iv.mpf(3) / 20; R0 = (iv.exp(r0) - 1) / (iv.exp(r0) + 1)
    ar0 = 2 * iv.pi * (iv_cosh(r0) - 1); Ccmv = 1 / (2 * iv.sqrt(iv.pi) * R0 * (1 - R0 * R0))
    def certQ(dov, nQ, qr2):
        ed = iv.mpf((iv.sqrt(24 * iv.pi) / 2 * gcs * dov).b)
        eb = iv.mpf((iv.sqrt(2) * ed).b)
        eu = iv.mpf((Ccmv * (iv.sqrt(ar0) * dov + eb)).b)
        dn = iv.mpf(((eb + iv.sqrt(24 * iv.pi) * dov) / 3).b)
        nex = iv.mpf([(nQ - dn).a, (nQ + dn).b]); assert nex.a > 0, "Holomorphic Q norm lower bound non-positive"
        m0u = iv.sqrt(iv.mpf(qr2.b)); m0n = iv.mpf((m0u / nQ.a).b)
        Dm = iv.mpf(((eu + m0u * dn / nQ.a) / nex.a).b)
        assert Dm.b < 1e-2, f"Holomorphic L^inf error too large: {Dm.b}"
        return Dm, iv.mpf((m0n + Dm).b), m0n
    Dm2, m2x, m20 = certQ(res["dmu92_ov"], nQ2, res["Q92_rho2_max"])
    Dm3, m3x, m30 = certQ(res["dmu93_ov"], nQ3, res["Q93_rho2_max"])

    # Theorem 4
    gex = iv.sqrt(iv.mpf(lam1.b)); g0h = iv.mpf(g0_n.b)
    E2 = iv.mpf((2 * Dm2 * gex**2 + 2 * m20 * D1 * (gex + g0h)).b)
    E3 = iv.mpf((2 * Dm3 * gex**2 + 2 * m30 * D1 * (gex + g0h)).b)
    I2p = tots[8] / (nQ2 * n7 * n7); I3p = tots[9] / (nQ3 * n7 * n7)
    I2e = iv.mpf([(I2p - G["tensors"][0][2] * E2).a, (I2p + G["tensors"][0][2] * E2).b])
    I3e = iv.mpf([(I3p - G["tensors"][1][2] * E3).a, (I3p + G["tensors"][1][2] * E3).b])
    c92s = I2e / (3 * G["tensors"][0][1]); c93s = I3e / (3 * G["tensors"][1][1])
    c92_lo = max(iv.mpf(0).a, c92s.a, (-c92s).a); c92_hi = iv_abs_max(c92s).b
    c93_lo = max(iv.mpf(0).a, c93s.a, (-c93s).a); c93_hi = iv_abs_max(c93s).b
    assert c92_lo > 0.030 and c93_lo > 0.45, f"Theorem 4 failed: c92_lo={c92_lo}, c93_lo={c93_lo}"

    # Theorem 5
    Fosc = iv_abs_max(res["Fphi_raw_range"] / (7 * n7 * n7) - iv.mpf(1) / (24 * iv.pi))
    def certT5(Dm, mx, m0, nQ, tT1, tI1, tI2, C1, C2, bad=False):
        T1p = (2 * tT1) / (63 * nQ * nQ * n7 * n7)
        eT1 = (iv.mpf(2) / 9) * (Dm * (mx + m0) * gex**2 + m0**2 * D1 * (gex + g0h))
        T1h = iv.mpf((T1p + eT1).b)
        Mm = mx * mx / 9
        T2h = iv.mpf((lam1.b * (2 * Mm * D0 + iv.sqrt(24 * iv.pi * Mm) * Fosc)).b)
        def vt(tI, C, ne, be, eHe):
            _, nC, l1C = C
            Ip = tI / (nQ * n7 * ne)
            Ee = 2 * Dm * gex * iv.sqrt(be) + 2 * m0 * (D1 * iv.sqrt(be) + g0h * eHe)
            Ie = iv.mpf([(Ip - l1C * Ee).a, (Ip + l1C * Ee).b])
            Aq = (nC * nC) * (be - lam1.a) / 63
            gam = iv.mpf(0) if bad else iv.mpf(int(round(float(-mp.mpf(Ie.mid) / mp.mpf((nC * nC * (be - lam1.a)).mid)) * 1000000))) / 1000000
            return iv.mpf((Aq * gam * gam + 2 * Ie * gam / 63).b)
        Q1 = vt(tI1, C1, n91, b91, eH1_2)
        Q2 = vt(tI2, C2, n92, b92, eH1_3)
        tau = iv.mpf((T1h + T2h + Q1 + Q2).b)
        assert tau.b < -0.008, f"Theorem 5 failed: tau={tau.b}"
        return tau.b

    tau92 = certT5(Dm2, m2x, m20, nQ2, tots[10], tots[12], tots[13], G["tensors"][2], G["tensors"][3])
    tau93 = certT5(Dm3, m3x, m30, nQ3, tots[11], tots[14], tots[15], G["tensors"][4], G["tensors"][5], bad=(mutate == "bad_t93"))
    return {
        "area": res["tot_16"], "ov_boxes": res["ov_boxes"],
        "lam1": lam1, "lam2": lam2, "lam3": lam3, "lam_other": lam_other,
        "c92": (c92_lo, c92_hi), "c93": (c93_lo, c93_hi), "tau92": tau92, "tau93": tau93,
    }




if __name__ == "__main__":
    t0 = time.time()
    print("[v2-P2.1] Compiling independent zero-float C++17 SHIFT=52 8-thread certifier...")
    compile_cleanroom_cpp()
    print("  PASS: Compiled clean with 0 FP tokens and 0 libm symbols.")

    print("[v2-P2.2] Building reps & 6 G-invariant tensors from DISTINCT single-entry seeds...")
    G = build_geom_and_reps()
    print("  PASS: All 6 single-entry independent-seed tensors nonvanishing & verified.")

    print("[v2-P2.3] Running SHIFT=52 8-thread clean-room certification (N_pou=64, N_ov=180x210, N_quad=28x28)...")
    t1 = time.time()
    r = run_cleanroom_pipeline(G)
    dt = time.time() - t1
    print(f"  PASS ({dt:.2f}s, L_+={r['ov_boxes']} boxes):")
    print(f"    Direct Area(X_7) in [{mp.nstr(mp.mpf(r['area'].a), 10)}, {mp.nstr(mp.mpf(r['area'].b), 10)}] (24*pi = {mp.nstr(24*mp.pi, 10)})")
    print(f"    lam1 in [{mp.nstr(mp.mpf(r['lam1'].a), 10)}, {mp.nstr(mp.mpf(r['lam1'].b), 10)}], lam_other > {mp.nstr(mp.mpf(r['lam_other'].a), 7)}")
    print(f"    lam(9_1+) in [{mp.nstr(mp.mpf(r['lam2'].a), 10)}, {mp.nstr(mp.mpf(r['lam2'].b), 10)}], lam(9_2+) in [{mp.nstr(mp.mpf(r['lam3'].a), 10)}, {mp.nstr(mp.mpf(r['lam3'].b), 10)}]")
    print(f"    |c_92+^AB| in [{mp.nstr(mp.mpf(r['c92'][0]), 10)}, {mp.nstr(mp.mpf(r['c92'][1]), 10)}], |c_93+^AB| in [{mp.nstr(mp.mpf(r['c93'][0]), 10)}, {mp.nstr(mp.mpf(r['c93'][1]), 10)}]")
    print(f"    tau_92- <= {mp.nstr(mp.mpf(r['tau92']), 10)} < 0, tau_93- <= {mp.nstr(mp.mpf(r['tau93']), 10)} < 0")

    print("[v2-P2.5] Running 6 independent clean-room adversarial mutations (all 6 MUST fail at their dedicated assertions)...")
    # First confirm baseline passes on the faster mutation-test grid (N_pou=40, N_ov=100x120, N_quad=20)
    run_cleanroom_pipeline(G, mutate=None, N_pou=40, N_ovx=100, N_ovy=120, N_quad=20)
    mut_specs = [
        ("d7", "CalledProcessError"),
        ("lam1", "Quasimode residual too large"),
        ("Q92", "Holomorphic L^inf error too large"),
        ("r3_flip", "Glued norm lower bound non-positive"),
        ("zero_c92", "Theorem 4 failed"),
        ("bad_t93", "Theorem 5 failed"),
    ]
    for mut, expected in mut_specs:
        failed = False
        err_msg = ""
        try:
            run_cleanroom_pipeline(G, mutate=mut, N_pou=40, N_ovx=100, N_ovy=120, N_quad=20)
        except subprocess.CalledProcessError as e:
            failed = True
            err_msg = f"CalledProcessError({e.returncode})"
        except AssertionError as e:
            failed = True
            err_msg = str(e)
        assert failed, f"Clean-room mutation '{mut}' unexpectedly succeeded!"
        assert expected in err_msg, f"Mutation '{mut}' failed for wrong reason: expected '{expected}', got '{err_msg}'"
        print(f"  Mutation '{mut}' properly rejected at dedicated check: {err_msg[:95]}")
    print(f"\nALL CLEAN-ROOM PART 2 CHECKS PASSED ({time.time()-t0:.2f}s) — 6/6 TARGETED MUTATIONS REJECTED.")
