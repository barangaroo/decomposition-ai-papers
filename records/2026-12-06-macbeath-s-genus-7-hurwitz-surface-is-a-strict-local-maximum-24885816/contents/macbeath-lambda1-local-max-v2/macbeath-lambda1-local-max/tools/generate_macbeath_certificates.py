#!/usr/bin/env python3
"""
High-precision (40-digit mpmath) certificate generator for Macbeath's genus-7
Hurwitz surface X_7 (PSL_2(F_8) x C_2, (2,3,7) tiling).
NOT part of the proof: outputs untrusted witness macbeath_certificates.json
which verify_macbeath_local_max.py + certify_macbeath_core.c rigorously verify.
"""
import json
import os
import time
import mpmath as mp

mp.mp.dps = 42

# --- F_8 = F_2[a]/(a^3 + a^2 + 1) ---
def f8_add(x, y): return x ^ y
def f8_mul(x, y):
    r = 0
    for i in range(3):
        if (y >> i) & 1: r ^= (x << i)
    for bit in (4, 3):
        if (r >> bit) & 1: r ^= (0b1101 << (bit - 3))
    return r
def f8_inv(x):
    for y in range(1, 8):
        if f8_mul(x, y) == 1: return y
    raise ValueError
def f8_tr(x):
    x2 = f8_mul(x, x); x4 = f8_mul(x2, x2)
    return x ^ x2 ^ x4
def f8_sqrt(x):
    x2 = f8_mul(x, x); return f8_mul(x2, x2)
def m2_mul(A, B):
    return (
        f8_add(f8_mul(A[0], B[0]), f8_mul(A[1], B[2])),
        f8_add(f8_mul(A[0], B[1]), f8_mul(A[1], B[3])),
        f8_add(f8_mul(A[2], B[0]), f8_mul(A[3], B[2])),
        f8_add(f8_mul(A[2], B[1]), f8_mul(A[3], B[3])),
    )
def m2_inv(A): return (A[3], A[1], A[2], A[0])

I_g = (1, 0, 0, 1)
w0 = 3
T_std = (3, 0, 0, 4)
R1_std = (0, 1, 1, 0)
S_std = (5, 4, 4, 5)
R2_std = m2_mul(T_std, R1_std)
R3_std = m2_mul(R1_std, S_std)

def mm_r(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]
def mT_r(A): return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]

# Exact algebraic constants in mpmath (42 digits):
cs7 = [mp.cos(2 * mp.pi * k / 7) for k in range(7)]
sn7 = [mp.sin(2 * mp.pi * k / 7) for k in range(7)]
cs9 = [mp.cos(2 * mp.pi * k / 9) for k in range(9)]
rm = mp.sqrt(1 - 4 * mp.sin(mp.pi / 7)**2)
t_pi7 = mp.tan(mp.pi / 7)

is7 = 1 / mp.sqrt(7); s27 = mp.sqrt(mp.mpf(2) / 7)
F7 = [[mp.mpf(0)]*7 for _ in range(7)]
for j in range(7):
    F7[0][j] = is7
    for k in (1, 2, 3):
        F7[2*k - 1][j] = s27 * cs7[(k * j) % 7]
        F7[2*k][j]     = s27 * sn7[(k * j) % 7]
F7T = mT_r(F7)

# Closed-form 7_1- (matching verify_macbeath_closed_form.py identically!):
c0 = next(x for x in range(1, 8) if f8_tr(x) == 1)
def f64_mul(u, v):
    a0, a1 = u; b0, b1 = v; p11 = f8_mul(a1, b1)
    return (f8_add(f8_mul(a0, b0), f8_mul(p11, c0)), f8_add(f8_add(f8_mul(a0, b1), f8_mul(a1, b0)), p11))
def f64_norm(u): return f64_mul(u, (f8_add(u[0], u[1]), u[1]))[0]
norm1 = [(x, y) for x in range(8) for y in range(8) if (x or y) and f64_norm((x, y)) == 1]
zeta9 = next(u for u in norm1 if u != (1,0) and f64_mul(f64_mul(u, u), u) != (1,0))
pows_z9 = [(1, 0)]
for _ in range(8): pows_z9.append(f64_mul(pows_z9[-1], zeta9))
u_orb = [1, 7, 2, 3, 4, 6, 5]
u_idx = {u: j for j, u in enumerate(u_orb)}

def build_7_mp(b_idx=1, j_sign=-1):
    def d_m(t):
        ti2 = f8_inv(f8_mul(t, t))
        M = [[mp.mpf(0)]*7 for _ in range(7)]
        for j, u in enumerate(u_orb): M[u_idx[f8_mul(ti2, u)]][j] = mp.mpf(1)
        return M
    def n_m(x):
        M = [[mp.mpf(0)]*7 for _ in range(7)]
        for j, u in enumerate(u_orb): M[j][j] = mp.mpf(-1 if f8_tr(f8_mul(x, u)) else 1)
        return M
    W = [[mp.mpf(0)]*7 for _ in range(7)]
    for i, u in enumerate(u_orb):
        for j, v in enumerate(u_orb):
            sv = f8_sqrt(f8_mul(u, v)); acc = mp.mpf(0)
            for k, z in enumerate(pows_z9):
                acc += (-1 if f8_tr(f8_mul(sv, z[1])) else 1) * cs9[(b_idx * k) % 9]
            W[i][j] = -acc / 8
    def ev(g):
        a, b, c, d = g
        if c == 0: return mm_r(n_m(f8_mul(b, a)), d_m(a))
        ci = f8_inv(c)
        return mm_r(mm_r(mm_r(n_m(f8_mul(a, ci)), d_m(ci)), W), n_m(f8_mul(d, ci)))
    R1_f = mm_r(mm_r(F7, W), F7T)
    R2_f = mm_r(mm_r(F7, ev(R2_std)), F7T)
    R3_f = mm_r(mm_r(F7, ev(R3_std)), F7T)
    if j_sign == -1:
        R1_f = [[-x for x in r] for r in R1_f]
        R2_f = [[-x for x in r] for r in R2_f]
        R3_f = [[-x for x in r] for r in R3_f]
    Q = [[mp.mpf(0)]*7 for _ in range(7)]; Q[0][0] = mp.mpf(1)
    for k in (1, 2, 3):
        p = 2*k - 1; a, b = R1_f[p][p], R1_f[p][p+1]
        if 1 + a > 1 - a: c = mp.sqrt((1 + a)/2); s = b / (2*c)
        else: s = mp.sqrt((1 - a)/2); c = b / (2*s)
        Q[p][p] = c; Q[p][p+1] = -s; Q[p+1][p] = s; Q[p+1][p+1] = c
    QT = mT_r(Q)
    return mm_r(mm_r(QT, R1_f), Q), mm_r(mm_r(QT, R2_f), Q), mm_r(mm_r(QT, R3_f), Q)

# Closed-form 9_a+ (a=1,2,3):
g1_rep = (1, 1, 1, 0)
creps9 = [I_g, R1_std]
cT = I_g
for j in range(7):
    creps9.append(m2_mul(cT, g1_rep))
    cT = m2_mul(cT, T_std)
def act_p1(g, pt):
    a, b, c, d = g
    if pt == 8: return 8 if c == 0 else f8_mul(a, f8_inv(c))
    den = f8_add(f8_mul(c, pt), d)
    return 8 if den == 0 else f8_mul(f8_add(f8_mul(a, pt), b), f8_inv(den))
pts9 = [act_p1(gr, 8) for gr in creps9]
pt_to_i9 = {pt: i for i, pt in enumerate(pts9)}
pows_w0 = [1]
for _ in range(6): pows_w0.append(f8_mul(pows_w0[-1], w0))
log_w0 = {v: k for k, v in enumerate(pows_w0)}

al_t = 1 / (2 * mp.sqrt(2))
cc_t = mp.sqrt((1 + al_t) / 2); ss_t = mp.sqrt((1 - al_t) / 2)
al_5 = mp.mpf(5) / (4 * mp.sqrt(2))
c5_t = mp.sqrt((1 + al_5) / 2); s5_t = mp.sqrt((1 - al_5) / 2)
is2 = 1 / mp.sqrt(2)

V0 = mp.zeros(9, 9)
V0[0, 0] = is2; V0[1, 0] = is2; V0[0, 1] = -1j * is2; V0[1, 1] = 1j * is2
for j in range(7):
    V0[2 + j, 2] = is7
    for k in (1, 2, 3):
        V0[2 + j, 2 + 2*k - 1] = s27 * cs7[(k * j) % 7]
        V0[2 + j, 2 + 2*k]     = s27 * sn7[(k * j) % 7]

def build_9_mp(a_idx):
    W = mp.zeros(9, 9)
    p = 2 * a_idx + 1
    W[0, 0] = cc_t; W[0, p] = -1j * ss_t
    W[p, 0] = ss_t; W[p, p] =  1j * cc_t
    W[1, 1] = cc_t; W[1, p+1] = 1j * ss_t
    W[p+1, 1] = -ss_t; W[p+1, p+1] = 1j * cc_t
    z1m = mp.mpc(ss_t, cc_t); z1p = mp.mpc(ss_t, -cc_t)
    z2m = mp.mpc(c5_t, s5_t); z2p = mp.mpc(c5_t, -s5_t)
    if a_idx == 1:
        W[2,2] = z1m; W[5,5] = z2m; W[6,6] = z2m; W[7,7] = z1p; W[8,8] = z1p
    elif a_idx == 2:
        W[2,2] = z1m; W[3,3] = z1p; W[4,4] = z1p; W[7,7] = z2m; W[8,8] = z2m
    else:
        W[2,2] = z1p; W[3,3] = z2p; W[4,4] = z2p; W[5,5] = z1m; W[6,6] = z1m
    U = V0 * W
    UH = U.transpose_conj()

    def rep9_c(g):
        M = mp.zeros(9, 9)
        for j in range(9):
            i = pt_to_i9[act_p1(g, pts9[j])]
            b = m2_mul(m2_inv(creps9[i]), m2_mul(g, creps9[j]))
            k = (a_idx * log_w0[b[0]]) % 7
            M[i, j] = mp.mpc(cs7[k], sn7[k])
        return M

    Rs = []
    for g in (R1_std, R2_std, R3_std):
        Mc = UH * rep9_c(g) * U
        Mr = mp.matrix([[mp.re(Mc[i, j]) for j in range(9)] for i in range(9)])
        Rs.append(Mr)
    R1r, R2r, R3r = Rs
    Tr = R2r * R1r
    pairs_info = sorted([(a_idx, 0, 1), (1, 3, 4), (2, 5, 6), (3, 7, 8)], key=lambda t: (t[0], t[1]))
    perm_cols = [(2, mp.mpf(1))]
    blocks = [("1d", 1)]
    for k, i0, i1 in pairs_info:
        sg = mp.mpf(1) if abs(Tr[i1, i0] - sn7[k]) < 1e-20 else mp.mpf(-1)
        perm_cols.append((i0, mp.mpf(1)))
        perm_cols.append((i1, sg))
        blocks.append(("2d", k))
    P = mp.zeros(9, 9)
    for nj, (oi, sg) in enumerate(perm_cols): P[oi, nj] = sg
    PT = P.T
    out = [PT * M * P for M in (R1r, R2r, R3r)]
    return ([[out[k][i, j] for j in range(9)] for i in range(9)] for k in range(3)), blocks

_, _, R3_71m = build_7_mp(1, -1)
(_, _, R3_91p), blks_91 = build_9_mp(1)
(_, _, R3_92p), blks_92 = build_9_mp(2)
(_, _, R3_93p), blks_93 = build_9_mp(3)
blks_71 = [("1d", 1), ("2d", 1), ("2d", 2), ("2d", 3)]

# Collocation points in the overlap half-lens L_+ (tau <= 0.14):
th_max = mp.atan(t_pi7)
z_pts = []
for fr in (mp.mpf("0.91"), mp.mpf("0.96"), mp.mpf("1.00"), mp.mpf("1.04"), mp.mpf("1.09")):
    for j in range(1, 14):
        th = th_max * mp.mpf(j) / 14
        r0 = (mp.cos(th) - mp.sqrt(mp.cos(th)**2 - rm**2)) / rm
        z_pts.append(fr * r0 * mp.exp(1j * th))
r3_pts = [(rm - mp.conj(z)) / (1 - rm * mp.conj(z)) for z in z_pts]
jac_pts = [(1 - rm**2)**2 / (1 - rm * z)**4 for z in z_pts]
t2_z = [abs(z)**2 for z in z_pts]
t2_r = [abs(z)**2 for z in r3_pts]
n_p = len(z_pts)

M_ang = 28
N_rad = 22
N_Q = 30

def build_eig_modes(blks):
    modes = []; pos = 0
    for kd, par in blks:
        if kd == "1d":
            for m in range(0, M_ang + 1, 7):
                modes.append(["cos0", pos, m, 1])
            pos += 1
        else:
            k = par
            for m in range(1, M_ang + 1):
                if m % 7 == k: modes.append(["pair", pos, m, 1])
                elif m % 7 == 7 - k: modes.append(["pair", pos, m, -1])
            pos += 2
    return modes

def build_Q_modes(blks):
    modes = []; pos = 0
    for kd, par in blks:
        if kd == "1d":
            for n in range(0, N_Q + 1):
                if (n + 2) % 7 == 0: modes.append(["1d", pos, n, 1])
            pos += 1
        else:
            k = par
            for n in range(0, N_Q + 1):
                r = (n + 2) % 7
                if r == k: modes.append(["2d", pos, n, -1])
                elif r == 7 - k: modes.append(["2d", pos, n, 1])
            pos += 2
    return modes

def eval_rad_poly(lam, m, t2_list):
    a = [mp.mpf(1)]
    for n in range(N_rad):
        ap = a[n - 1] if n >= 1 else mp.mpf(0)
        a.append(((2*n*(m+n) - lam)*a[n] - (n-1)*(m+n-1)*ap) / ((n+1)*(m+n+1)))
    out = []
    for t2 in t2_list:
        v = a[N_rad]
        for n in range(N_rad - 1, -1, -1): v = v * t2 + a[n]
        out.append(v)
    return out

def solve_pinned_normal(A, piv=0):
    """Solve min ||A c||_2 subject to c[piv] = 1 via normal equations (fast at 42 digits!)."""
    nr, nc = A.rows, A.cols
    cols_free = [j for j in range(nc) if j != piv]
    nf = len(cols_free)
    G = mp.zeros(nf, nf)
    rhs = mp.zeros(nf, 1)
    # Pre-extract columns as lists for speed:
    cols = [[A[i, j] for i in range(nr)] for j in range(nc)]
    cp = cols[piv]
    for a in range(nf):
        ca = cols[cols_free[a]]
        rhs[a, 0] = -sum(ca[i] * cp[i] for i in range(nr))
        for b in range(a, nf):
            cb = cols[cols_free[b]]
            val = sum(ca[i] * cb[i] for i in range(nr))
            G[a, b] = val; G[b, a] = val
    sol = mp.lu_solve(G, rhs)
    c = [mp.mpf(0)] * nc
    c[piv] = mp.mpf(1)
    for a in range(nf): c[cols_free[a]] = sol[a, 0]
    # Compute residual ||A c||_2:
    res2 = mp.mpf(0)
    for i in range(nr):
        s = sum(cols[j][i] * c[j] for j in range(nc))
        res2 += s * s
    return c, mp.sqrt(res2)

def solve_eig_40(lam_init, R3, blks, name):
    t0 = time.time()
    modes = build_eig_modes(blks)
    d = len(R3); n_m = len(modes)
    # Precompute z^m and r3^m:
    z_pows = [[z**m for z in z_pts] for m in range(M_ang + 1)]
    r_pows = [[z**m for z in r3_pts] for m in range(M_ang + 1)]

    def build_A(lam):
        A = mp.zeros(n_p * d, n_m)
        for j, (kd, pos, m, sgn) in enumerate(modes):
            Rz = eval_rad_poly(lam, m, t2_z)
            Rr = eval_rad_poly(lam, m, t2_r)
            zm = z_pows[m]; rmp = r_pows[m]
            for ip in range(n_p):
                vz0 = Rz[ip] * mp.re(zm[ip])
                vr0 = Rr[ip] * mp.re(rmp[ip])
                if kd == "cos0":
                    for r in range(d):
                        val = R3[r][pos] * vr0 - (vz0 if r == pos else 0)
                        A[ip * d + r, j] = val
                else:
                    vz1 = sgn * Rz[ip] * mp.im(zm[ip])
                    vr1 = sgn * Rr[ip] * mp.im(rmp[ip])
                    for r in range(d):
                        val = R3[r][pos] * vr0 + R3[r][pos + 1] * vr1
                        if r == pos: val -= vz0
                        elif r == pos + 1: val -= vz1
                        A[ip * d + r, j] = val
        return A

    # Pick pivot: mode with smallest m (m=0 cos0 or m=1 pair):
    piv = 0
    # Secant / quadratic polish of lam to ~1e-18 (minimizing ||A(lam) c||_2):
    lam = mp.mpf(lam_init)
    h = mp.mpf("1e-5")
    def eval_res(lv):
        _, r = solve_pinned_normal(build_A(lv), piv=piv)
        return r
    # Coarse-to-fine golden section / parabolic refinement:
    lo = lam - mp.mpf("1e-4"); hi = lam + mp.mpf("1e-4")
    phi_g = (mp.sqrt(5) - 1) / 2
    x1 = hi - phi_g * (hi - lo); x2 = lo + phi_g * (hi - lo)
    f1 = eval_res(x1); f2 = eval_res(x2)
    for _ in range(55):
        if f1 < f2:
            hi = x2; x2 = x1; f2 = f1
            x1 = hi - phi_g * (hi - lo); f1 = eval_res(x1)
        else:
            lo = x1; x1 = x2; f1 = f2
            x2 = lo + phi_g * (hi - lo); f2 = eval_res(x2)
    lam_best = (lo + hi) / 2
    c_best, res_best = solve_pinned_normal(build_A(lam_best), piv=piv)
    print(f"  {name:7s}: lam = {mp.nstr(lam_best, 28)}, n_modes = {n_m}, res = {float(res_best):.3e} ({time.time()-t0:.1f}s)")
    return {"lam": mp.nstr(lam_best, 35), "modes": modes, "coeffs": [mp.nstr(x, 35) for x in c_best]}

def solve_Q_40(R3, blks, name):
    t0 = time.time()
    modes = build_Q_modes(blks)
    d = len(R3); n_m = len(modes)
    A = mp.zeros(2 * n_p * d, n_m)
    for j, (kd, pos, n, sgn) in enumerate(modes):
        for ip in range(n_p):
            zn = z_pts[ip] ** n
            rn_j = mp.conj(r3_pts[ip] ** n) * jac_pts[ip]
            if kd == "1d":
                for r in range(d):
                    df = (rn_j if r == pos else 0) - R3[r][pos] * zn
                    A[2 * (ip * d + r), j]     = mp.re(df)
                    A[2 * (ip * d + r) + 1, j] = mp.im(df)
            else:
                # q_pos = zn, q_{pos+1} = i * sgn * zn => conj(q_{pos+1}(r3)) * jac = -i * sgn * rn_j!
                rn_j1 = -1j * sgn * rn_j
                zn1 = 1j * sgn * zn
                for r in range(d):
                    df = (rn_j if r == pos else (rn_j1 if r == pos + 1 else 0)) - (R3[r][pos] * zn + R3[r][pos + 1] * zn1)
                    A[2 * (ip * d + r), j]     = mp.re(df)
                    A[2 * (ip * d + r) + 1, j] = mp.im(df)
    # Pivot on lowest-degree mode:
    piv = min(range(n_m), key=lambda j: modes[j][2])
    c_best, res_best = solve_pinned_normal(A, piv=piv)
    print(f"  {name:7s}: n_modes = {n_m}, piv = {piv} (n={modes[piv][2]}), res = {float(res_best):.3e} ({time.time()-t0:.1f}s)")
    return {"modes": modes, "coeffs": [mp.nstr(x, 35) for x in c_best]}

print("=== GENERATING 40-DIGIT CERTIFICATES FOR MACBEATH'S SURFACE X_7 ===")
t_all = time.time()
cert = {
    "M_ang": M_ang,
    "N_rad": N_rad,
    "N_Q": N_Q,
    "tau_in": "10/100",
    "tau_out": "14/100",
    "rep7_1m": solve_eig_40("1.240109530048", R3_71m, blks_71, "rep7_1m"),
    "rep9_1p": solve_eig_40("2.047135313",    R3_91p, blks_91, "rep9_1p"),
    "rep9_2p": solve_eig_40("5.177593640",    R3_92p, blks_92, "rep9_2p"),
    "Q_92p":   solve_Q_40(R3_92p, blks_92, "Q_92p"),
    "Q_93p":   solve_Q_40(R3_93p, blks_93, "Q_93p"),
}
out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "macbeath_certificates.json")
with open(out_path, "w") as f:
    json.dump(cert, f, indent=2)
print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes) in {time.time()-t_all:.1f}s!")
