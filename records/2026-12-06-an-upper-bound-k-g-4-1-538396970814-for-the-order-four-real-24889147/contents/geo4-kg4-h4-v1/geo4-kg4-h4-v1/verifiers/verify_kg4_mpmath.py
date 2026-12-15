"""
CLEAN-ROOM VERIFIER #3 FOR K_G(4): Independent 55-digit mpmath + Exact Fraction Verifier!
ZERO flint, ZERO scipy, ZERO solver imports.
Reads the standalone plain-ASCII certificate (`*_cert.txt`) and verifies everything from scratch:
  1. Exact H_4 generators & fundamental orthoscheme C in pure Python Z[phi].
  2. Exact H_4-orbit reconstruction from raw seeds + exact set equality with the m antipodal pairs.
  3. Exact integer Z[phi] BSP cone-split cover of C + 55-digit mpmath simplex inradius eta.
  4. Exact H_4 x Z_2^swap orbit collapse + exact Z[phi] zero check on all inconsistent orbits.
  5. Exact Fraction / arbitrary-precision integer strategy accumulation + 55-digit mpmath residual ||X - v0*P||_2.
  6. Certified upper bound K_G(4) <= 1 / (eta^2 * nu2 * v0) < pi/2!

Supports adversarial tamper modes via `--mutate` (every mutation MUST exit nonzero!).
"""
import argparse
import math
import time
from collections import deque
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 55


def zp_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zp_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def zp_neg(x):    return (-x[0], -x[1])
def zp_mul(x, y): return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

def zp_dot4(u, v):
    s = (0, 0)
    for k in range(4):
        s = zp_add(s, zp_mul(u[k], v[k]))
    return s

def zp_sign(x):
    A = 2 * x[0] + x[1]
    B = x[1]
    if A == 0 and B == 0: return 0
    if A >= 0 and B >= 0: return 1
    if A <= 0 and B <= 0: return -1
    if A > 0: return 1 if A * A > 5 * B * B else -1
    return 1 if 5 * B * B > A * A else -1

def zp_gcd_vec(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, abs(a))
        g = math.gcd(g, abs(b))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v

def zp_det3(a, b, c):
    t0 = zp_mul(a[0], zp_sub(zp_mul(b[1], c[2]), zp_mul(b[2], c[1])))
    t1 = zp_mul(a[1], zp_sub(zp_mul(b[2], c[0]), zp_mul(b[0], c[2])))
    t2 = zp_mul(a[2], zp_sub(zp_mul(b[0], c[1]), zp_mul(b[1], c[0])))
    return zp_add(zp_add(t0, t1), t2)

def zp_cross4(u, v, w):
    def sub3(vec, skip): return tuple(vec[i] for i in range(4) if i != skip)
    out = []
    for k in range(4):
        d = zp_det3(sub3(u, k), sub3(v, k), sub3(w, k))
        if k % 2 == 0: d = zp_neg(d)
        out.append(d)
    return zp_gcd_vec(tuple(out))

def zp_vec_half(M2, v):
    out = []
    for i in range(4):
        s = (0, 0)
        for j in range(4):
            s = zp_add(s, zp_mul(M2[i][j], v[j]))
        assert s[0] % 2 == 0 and s[1] % 2 == 0
        out.append((s[0] // 2, s[1] // 2))
    return tuple(out)


def zp_mat_mul_half(A2, B2):
    out = []
    for i in range(4):
        row = []
        for j in range(4):
            s = (0, 0)
            for k in range(4):
                s = zp_add(s, zp_mul(A2[i][k], B2[k][j]))
            assert s[0] % 2 == 0 and s[1] % 2 == 0
            row.append((s[0] // 2, s[1] // 2))
        out.append(tuple(row))
    return tuple(out)


def build_h4():
    Z0, Z1, Z2, Zm2, Zmphi, Zphim1 = (0,0), (1,0), (2,0), (-2,0), (0,-1), (-1,1)
    roots2 = [
        (Z0, Z0, Z0, Z2),
        (Z0, Zphim1, Z1, Zmphi),
        (Z0, Z0, Zm2, Z0),
        (Zphim1, Zmphi, Z1, Z0),
    ]
    expected_cartan = [
        [(4, 0),  (0, -2), (0, 0),  (0, 0)],
        [(0, -2), (4, 0),  (-2, 0), (0, 0)],
        [(0, 0),  (-2, 0), (4, 0),  (-2, 0)],
        [(0, 0),  (0, 0),  (-2, 0), (4, 0)],
    ]
    for i in range(4):
        for j in range(4):
            assert zp_dot4(roots2[i], roots2[j]) == expected_cartan[i][j], "H4 Cartan Gram mismatch!"

    I2 = tuple(tuple((2, 0) if i == j else (0, 0) for j in range(4)) for i in range(4))
    gens2 = []
    for r in roots2:
        M2 = tuple(
            tuple(zp_add((2, 0) if i == j else (0, 0), zp_neg(zp_mul(r[i], r[j]))) for j in range(4))
            for i in range(4)
        )
        assert zp_mat_mul_half(M2, M2) == I2, "H4 generator square != I!"
        gens2.append(M2)
    orth = [
        ((1, 1), (1, 0), (0, 0),  (2, -1)),
        ((1, 1), (1, 0), (0, 0),  (0, 0)),
        ((2, 1), (1, 0), (1, -1), (0, 0)),
        ((1, 0), (0, 0), (0, 0),  (0, 0)),
    ]
    for i in range(4):
        for j in range(4):
            d = zp_dot4(roots2[j], orth[i])
            if i == j:
                assert zp_sign(d) > 0, "Orthoscheme ray dot root <= 0!"
            else:
                assert d == (0, 0), "Orthoscheme ray dot root != 0!"
    return roots2, gens2, orth


def zp_to_mp_unit(w, phi_mp):
    vec = [mp.mpf(a) + mp.mpf(b) * phi_mp for a, b in w]
    nrm = mp.sqrt(sum(c * c for c in vec))
    return [c / nrm for c in vec]

def mp_det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
          - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

def mp_simplex_dist(vecs):
    e1 = [vecs[1][k] - vecs[0][k] for k in range(4)]
    e2 = [vecs[2][k] - vecs[0][k] for k in range(4)]
    e3 = [vecs[3][k] - vecs[0][k] for k in range(4)]
    n = []
    for k in range(4):
        sub = [[e[j] for j in range(4) if j != k] for e in (e1, e2, e3)]
        c = mp_det3(sub)
        if k % 2 == 0: c = -c
        n.append(c)
    d = sum(n[k] * vecs[0][k] for k in range(4))
    if d < 0:
        n = [-c for c in n]; d = -d
    assert d > 0, "Degenerate simplex distance <= 0!"
    nrm = mp.sqrt(sum(c * c for c in n))
    assert nrm > 0, "Degenerate simplex normal!"
    dist = d / nrm
    for v in vecs:
        assert abs(sum(n[k] * v[k] for k in range(4)) / nrm - dist) < mp.mpf("1e-45")
    assert dist > 0, "Non-positive simplex distance!"
    return dist


def parse_pm_strategy(s, expected_len):
    assert len(s) == expected_len, f"Strategy length {len(s)} != {expected_len}"
    out = []
    for c in s:
        if c == "+":
            out.append(1)
        elif c == "-":
            out.append(-1)
        else:
            raise ValueError(f"Invalid strategy character {c!r}; expected '+' or '-'")
    return out


def verify_mpmath(txt_path, mutate=None):
    t0 = time.time()
    print("=== CLEAN-ROOM 55-DIGIT MPMATH + EXACT FRACTION VERIFIER FOR K_G(4) ===", flush=True)
    print(f"  Cert: {txt_path} | mutate={mutate}", flush=True)
    with open(txt_path, "r") as f:
        lines = [line.strip() for line in f if line.strip()]
    pos = 0
    assert lines[pos] == "KG4_H4_CERT_V1"; pos += 1

    tok, ns = lines[pos].split(); assert tok == "SEEDS"; ns = int(ns); pos += 1
    seeds = []
    for _ in range(ns):
        vals = list(map(int, lines[pos].split())); pos += 1
        seeds.append(tuple((vals[2*d], vals[2*d+1]) for d in range(4)))

    tok, m = lines[pos].split(); assert tok == "M"; m = int(m); pos += 1
    pairs = []
    for _ in range(m):
        vals = list(map(int, lines[pos].split())); pos += 1
        pairs.append(tuple((vals[2*d], vals[2*d+1]) for d in range(4)))

    tok, n_bsp = lines[pos].split(); assert tok == "BSP_NODES"; n_bsp = int(n_bsp); pos += 1
    bsp_nodes = []
    for _ in range(n_bsp):
        parts = lines[pos].split(); pos += 1
        if parts[0] == "SPLIT":
            vals = list(map(int, parts[1:]))
            bsp_nodes.append(("SPLIT", tuple((vals[2*d], vals[2*d+1]) for d in range(4))))
        elif parts[0] == "LEAF":
            vals = list(map(int, parts[1:]))
            W = [tuple((vals[8*v + 2*d], vals[8*v + 2*d + 1]) for d in range(4)) for v in range(4)]
            bsp_nodes.append(("LEAF", W))
        else:
            raise ValueError(parts[0])

    tok, v0_num_s, v0_den_s = lines[pos].split(); assert tok == "V0"; pos += 1
    v0_num_i, v0_den_i = int(v0_num_s), int(v0_den_s)
    assert v0_den_i > 0, f"Non-positive V0 denominator: {v0_den_i}"

    tok, K, denom, w0_num = lines[pos].split(); assert tok == "WEIGHTS"; pos += 1
    K, denom, w0_num = int(K), int(denom), int(w0_num)
    assert K > 0 and denom > 0, f"Invalid WEIGHTS header: K={K}, denom={denom}"
    w_nums = []
    A_strs = []
    B_strs = []
    for _ in range(K):
        wn_s, astr, bstr = lines[pos].split(); pos += 1
        w_nums.append(int(wn_s))
        A_strs.append(astr)
        B_strs.append(bstr)

    if mutate == "drop_bsp_leaf":
        bsp_nodes = bsp_nodes[:-1]
        n_bsp -= 1
    elif mutate == "corrupt_bsp_vert":
        for idx, (kind, payload) in enumerate(bsp_nodes):
            if kind == "LEAF":
                W = list(payload)
                v0 = list(W[0])
                v0[0] = (v0[0][0] + 1, v0[0][1])
                W[0] = tuple(v0)
                bsp_nodes[idx] = ("LEAF", W)
                break
    elif mutate == "corrupt_strat_char":
        A_strs[0] = "X" + A_strs[0][1:]
    elif mutate == "negate_v0":
        v0_num_i = -v0_num_i
        A_strs = ["".join("-" if c == "+" else "+" for c in s) for s in A_strs]
    elif mutate is not None:
        raise ValueError(f"Unknown mutation mode: {mutate}")

    assert v0_num_i > 0 and v0_den_i > 0, f"Non-positive V0: {v0_num_i}/{v0_den_i}"
    v0_frac = Fraction(v0_num_i, v0_den_i)
    assert v0_frac > 0, f"Non-positive v0 fraction: {v0_frac}"

    A_s = [parse_pm_strategy(s, m) for s in A_strs]
    B_s = [parse_pm_strategy(s, m) for s in B_strs]

    assert w0_num >= 0 and all(x >= 0 for x in w_nums)
    assert w0_num + sum(w_nums) == denom

    phi_mp = (mp.mpf(1) + mp.sqrt(5)) / 2
    roots2, gens2, orth = build_h4()

    # 1. Exact H_4 orbit reconstruction
    all_verts = set()
    for seed in seeds:
        s2 = tuple((2 * a, 2 * b) for a, b in seed)
        seen = {s2}
        q = deque([s2])
        while q:
            u = q.popleft()
            for M2 in gens2:
                v = zp_vec_half(M2, u)
                if v not in seen:
                    seen.add(v); q.append(v)
        n2 = zp_dot4(s2, s2)
        for v in seen:
            assert zp_dot4(v, v) == n2, "Orbit norm not invariant!"
            assert tuple(zp_neg(c) for c in v) in seen, "Orbit not centrally symmetric!"
            all_verts.add(v)
    assert len(all_verts) == 2 * m
    pair_map = {}
    for i, v in enumerate(pairs):
        assert v in all_verts
        nv = tuple(zp_neg(c) for c in v)
        assert v not in pair_map and nv not in pair_map
        pair_map[v] = (i, 1)
        pair_map[nv] = (i, -1)
    assert len(pair_map) == 2 * m
    assert set(pair_map.keys()) == all_verts

    # 2. Exact Z[phi] BSP cover + 55-digit mpmath simplex inradius
    cursor = [0]
    leaf_dists = []
    def check_bsp(rays_cur):
        assert len(rays_cur) > 0, "Empty ray list in BSP node!"
        assert cursor[0] < n_bsp, "BSP tree truncated (missing node/leaf)!"
        kind, payload = bsp_nodes[cursor[0]]; cursor[0] += 1
        if kind == "LEAF":
            W = payload
            assert len(W) == 4
            for wv in W:
                assert wv in all_verts
            normals = []
            for j in range(4):
                o = [W[i] for i in range(4) if i != j]
                h = zp_cross4(o[0], o[1], o[2])
                s = zp_sign(zp_dot4(h, W[j]))
                assert s != 0
                if s < 0: h = tuple(zp_neg(c) for c in h)
                normals.append(h)
            for r in rays_cur:
                for h in normals:
                    assert zp_sign(zp_dot4(h, r)) >= 0
            vecs_mp = [zp_to_mp_unit(wv, phi_mp) for wv in W]
            leaf_dists.append(mp_simplex_dist(vecs_mp))
        else:
            h = payload
            pos_r, neg_r, zer_r = [], [], []
            for r in rays_cur:
                d = zp_dot4(h, r); s = zp_sign(d)
                if s > 0: pos_r.append((r, d))
                elif s < 0: neg_r.append((r, d))
                else: zer_r.append(r)
            inter = []
            for rp, dp in pos_r:
                for rn, dn in neg_r:
                    mdn = zp_neg(dn)
                    q = zp_gcd_vec(tuple(zp_add(zp_mul(dp, rn[k]), zp_mul(mdn, rp[k])) for k in range(4)))
                    assert zp_dot4(h, q) == (0, 0)
                    inter.append(q)
            r_pos = [r for r, _ in pos_r] + zer_r + inter
            r_neg = [r for r, _ in neg_r] + zer_r + inter
            assert len(r_pos) > 0 and len(r_neg) > 0, "Degenerate BSP split (empty child)!"
            check_bsp(r_pos)
            check_bsp(r_neg)

    check_bsp(list(orth))
    assert cursor[0] == n_bsp
    assert len(leaf_dists) > 0
    eta_mp = min(leaf_dists) - mp.mpf("1e-45")
    assert eta_mp > 0, f"Non-positive eta_mp: {eta_mp}"
    eta2_mp = eta_mp * eta_mp
    assert eta2_mp > 0, f"Non-positive eta2_mp: {eta2_mp}"
    print(f"  [BSP Inradius OK] m={m}, {len(leaf_dists)} exact Z[phi] leaves, "
          f"eta >= {mp.nstr(eta_mp, 14)}, eta^2 >= {mp.nstr(eta2_mp, 14)}", flush=True)

    # 3. Exact orbits
    gen_perm = [[0]*m for _ in range(4)]
    gen_sign = [[0]*m for _ in range(4)]
    for g in range(4):
        for i in range(m):
            j, s = pair_map[zp_vec_half(gens2[g], pairs[i])]
            gen_perm[g][i] = j; gen_sign[g][i] = s

    oid = [[-2]*m for _ in range(m)]
    osg = [[0]*m for _ in range(m)]
    ow = []
    reps = []
    D = 0
    for i0 in range(m):
        for j0 in range(m):
            if oid[i0][j0] != -2: continue
            seen = {(i0, j0): 1}
            q = deque([(i0, j0, 1)])
            ok = True
            while q:
                a, b, s = q.popleft()
                prev = seen.get((b, a))
                if prev is None: seen[(b, a)] = s; q.append((b, a, s))
                elif prev != s: ok = False
                for g in range(4):
                    na, nb = gen_perm[g][a], gen_perm[g][b]
                    ns = s * gen_sign[g][a] * gen_sign[g][b]
                    prev = seen.get((na, nb))
                    if prev is None: seen[(na, nb)] = ns; q.append((na, nb, ns))
                    elif prev != ns: ok = False
            if ok:
                for (a, b), s in seen.items():
                    oid[a][b] = D; osg[a][b] = s
                ow.append(len(seen)); reps.append((i0, j0)); D += 1
            else:
                for (a, b) in seen:
                    oid[a][b] = -1; osg[a][b] = 0
                    assert zp_dot4(pairs[a], pairs[b]) == (0, 0)

    # 4. Exact integer orbit accumulation (exact int64 bincount -> Python arbitrary-precision int, zero floats!)
    import numpy as np
    oid_np = np.array(oid, dtype=np.int32)
    osg_np = np.array(osg, dtype=np.int32)
    mask = oid_np >= 0
    oid_m = oid_np[mask]
    osg_m = osg_np[mask]
    orb_num = [0] * D
    for k in range(K):
        ak = np.array(A_s[k], dtype=np.int32)
        bk = np.array(B_s[k], dtype=np.int32)
        prod = osg_m * np.outer(ak, bk)[mask]
        c_pos = np.bincount(oid_m[prod > 0], minlength=D)
        c_neg = np.bincount(oid_m[prod < 0], minlength=D)
        wk = w_nums[k]
        for o in range(D):
            c_int = int(c_pos[o]) - int(c_neg[o])
            if c_int:
                orb_num[o] += wk * c_int

    pairs_mp = [zp_to_mp_unit(v, phi_mp) for v in pairs]
    v0_mp = mp.mpf(v0_frac.numerator) / mp.mpf(v0_frac.denominator)
    r2 = mp.mpf(0)
    for o in range(D):
        i0, j0 = reps[o]
        p_rep = sum(pairs_mp[i0][d] * pairs_mp[j0][d] for d in range(4))
        x_frac = Fraction(orb_num[o], denom * ow[o])
        x_rep = mp.mpf(x_frac.numerator) / mp.mpf(x_frac.denominator)
        diff = x_rep - v0_mp * p_rep
        r2 += mp.mpf(ow[o]) * diff * diff

    dist_mp = mp.sqrt(r2) + mp.mpf("1e-45")
    nu2_mp = mp.mpf(1) / (mp.mpf(1) + dist_mp)
    assert nu2_mp > 0 and nu2_mp <= 1, f"Invalid nu2_mp: {nu2_mp}"
    assert v0_mp > 0, f"Non-positive v0_mp: {v0_mp}"
    v_cert = eta2_mp * nu2_mp * v0_mp
    assert v_cert > 0, f"Non-positive v_cert: {v_cert}"
    kg4_mp = mp.mpf(1) / v_cert
    assert kg4_mp > 0, f"Non-positive kg4_mp: {kg4_mp}"
    pi_half = mp.pi / 2

    print(f"  [Orbits & Residual OK] D={D}, K={K}, ||X - v0*P||_2 <= {mp.nstr(dist_mp, 6)}, "
          f"nu2 >= {mp.nstr(nu2_mp, 14)}", flush=True)
    print(f"  ========================================================================", flush=True)
    print(f"  RIGOROUSLY CERTIFIED (55-digit mpmath + Exact Fraction):", flush=True)
    print(f"    eta(P)   >= {mp.nstr(eta_mp, 14)}   (eta^2 >= {mp.nstr(eta2_mp, 14)})", flush=True)
    print(f"    v_cert   >= {mp.nstr(v_cert, 14)}", flush=True)
    print(f"    K_G(4)   <= {mp.nstr(kg4_mp, 14)}   (Krivine 1979 pi/2 = {mp.nstr(pi_half, 14)})", flush=True)
    print(f"    Margin   >= {mp.nstr(pi_half - kg4_mp, 12)}", flush=True)
    print(f"  Total mpmath verification time: {time.time()-t0:.2f}s", flush=True)
    print(f"  ========================================================================", flush=True)
    assert v_cert > 0 and kg4_mp > 0
    assert kg4_mp < pi_half
    assert dist_mp < mp.mpf("1e-3")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_txt")
    ap.add_argument("--mutate", default=None,
                    choices=[None, "drop_bsp_leaf", "corrupt_bsp_vert",
                             "corrupt_strat_char", "negate_v0"])
    args = ap.parse_args()
    verify_mpmath(args.cert_txt, mutate=args.mutate)
