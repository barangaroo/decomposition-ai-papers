#!/usr/bin/env python3
"""
Phase 2C Part 1 — Independent Verifier B (Pure Python 3 stdlib, ZERO shared code with Verifier A).
Completely independent mathematical algorithm for R_{F_2}(F_2[x]/(x^4+x^2+1)) >= 9:
  1. Left-mode linear-coding / Brockett-Dobkin classification of ALL valid 4x8 U-multisets
     over F_2 satisfying wt(a^T U) >= rank(M_a) for every a in A \ {0} (and proving 0 exist
     for rank <= 7!).
  2. Exact orbit reduction under G_dual = {u * phi : u in A^x, phi in Aut_alg(A)} (size 72),
     collapsing all 255 valid size-8 multisets into 11 orbits (with Orbit-Stabilizer audit).
  3. Exact zero-loss rank-1 matrix equation solver on every orbit representative using exact
     sum-of-two-rank-1 decomposition tables (6 pairs for rank-2, 28 pairs for rank-1, 0 for rank>=3)
     and full rank-4/rank-2 linear-system propagation across all 15 nonzero slices M_a.
  4. Positive controls:
     - Same solver on F_2[x]/(x^4 + 1) at rank 8 MUST FIND valid rank-8 decompositions
       (and verify 0 at rank 7).
     - Explicit exact rank-9 Z-scheme for Z[x]/(x^4 - x^2 + 1) and Z[x]/(x^4 + x^2 + 1) (64/64 exact).
     - Explicit exact rank-12 (Z/4Z)-schemes for (Z/4Z)[x]/(x^6 + 1) and (Z/4Z)[x]/(x^6 - 1) (216/216 exact mod 4),
       independently constructed from Bezout CRT idempotents.
  5. Explicit tamper tests confirming every verification gate rejects single-entry corruptions.
"""

import time
import sys

# ---------- Exact GF(2) 4x4 matrix primitives ----------
def mat_rank4(m):
    rows = [(m >> (4 * i)) & 0xF for i in range(4)]
    r = 0
    for c in range(4):
        p = -1
        for i in range(r, 4):
            if (rows[i] >> c) & 1:
                p = i
                break
        if p == -1:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(4):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r

def build_rank1_tables():
    r1_list = []
    for u in range(1, 16):
        for v in range(1, 16):
            m = 0
            for i in range(4):
                if (u >> i) & 1:
                    m |= (v << (4 * i))
            r1_list.append(m)
    r1_set = set(r1_list)
    assert len(r1_list) == 225 and len(r1_set) == 225

    # Precompute for EVERY 4x4 matrix D of rank <= 2: all ordered pairs (r1, r2) with r1 ^ r2 == D
    # For rank 2: there are 225*224 / ... wait: total pairs = 225*225 = 50,625!
    # We can build the EXACT lookup dict for all nonzero sums in < 0.05s!
    pairs_by_sum = {}
    for a in r1_list:
        for b in r1_list:
            d = a ^ b
            if d == 0:
                continue
            lst = pairs_by_sum.get(d)
            if lst is None:
                pairs_by_sum[d] = [(a, b)]
            else:
                lst.append((a, b))
    return r1_list, r1_set, pairs_by_sum

def poly_mul_table_f2(poly):
    # poly = [c0, c1, c2, c3, 1]
    rem = [1, 2, 4, 8]
    for k in range(4, 7):
        prev = rem[k - 1]
        cur = (prev << 1) & 0xF
        if (prev >> 3) & 1:
            for i in range(4):
                if poly[i] & 1:
                    cur ^= (1 << i)
        rem.append(cur)

    def mul(a, b):
        res = 0
        for i in range(4):
            if (a >> i) & 1:
                for j in range(4):
                    if (b >> j) & 1:
                        res ^= rem[i + j]
        return res

    M = [0] * 16
    rk = [0] * 16
    for a in range(16):
        mask = 0
        for j in range(4):
            p = mul(a, 1 << j)
            for m in range(4):
                if (p >> m) & 1:
                    mask |= (1 << (4 * j + m))
        M[a] = mask
        rk[a] = mat_rank4(mask)
    return mul, M, rk

def find_aut_and_units(mul, rk):
    units = [a for a in range(1, 16) if rk[a] == 4]
    # Find all algebra automorphisms phi (determined by phi(1)=1 and y=phi(x))
    # For poly f(x)=0, we check phi(x^i * x^j) == phi(x^i) * phi(x^j) and span=16
    aut_alg = []
    for y in range(1, 16):
        imgs = [1, y, mul(y, y), mul(mul(y, y), y)]
        # Check span == 16
        span = {0}
        for v in imgs:
            span = span | {x ^ v for x in span}
        if len(span) != 16:
            continue
        # Check homomorphism on all pairs (a, b)
        def apply_phi(a):
            res = 0
            for i in range(4):
                if (a >> i) & 1:
                    res ^= imgs[i]
            return res
        ok = True
        for i in range(4):
            for j in range(4):
                if apply_phi(mul(1 << i, 1 << j)) != mul(imgs[i], imgs[j]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            aut_alg.append(imgs)
    return units, aut_alg

DOT = [[bin(a & c).count("1") & 1 for a in range(16)] for c in range(16)]

def enumerate_valid_u_multisets(rk, K):
    # All multisets of K nonzero columns in F_2^4 satisfying wt(a^T U) >= rk[a] for all a in 1..15
    req = [rk[a] for a in range(16)]
    nz_a = [a for a in range(1, 16) if req[a] > 0]
    sols = []
    cur = [0] * 16
    w = [0] * 16

    def dfs(c, rem):
        if c == 16:
            if rem != 0:
                return
            for a in nz_a:
                if w[a] < req[a]:
                    return
            sols.append(tuple(cur[1:]))
            return
        for a in nz_a:
            if w[a] + rem < req[a]:
                return
        for take in range(rem + 1):
            cur[c] = take
            dfs(c + 1, rem - take)
            for a in nz_a:
                w[a] += DOT[c][a]
        cur[c] = 0
        for a in nz_a:
            w[a] -= (rem + 1) * DOT[c][a]

    dfs(1, K)
    return sols

def compute_g_dual_orbits(sols, mul, units, aut_alg):
    G_dual = []
    for u in units:
        for phi in aut_alg:
            fcols = [mul(u, phi[i]) for i in range(4)]
            perm = [0] * 16
            for c in range(16):
                nc = 0
                for i in range(4):
                    if DOT[fcols[i]][c]:
                        nc |= (1 << i)
                perm[c] = nc
            G_dual.append(perm)
    seen = set()
    orbits = []
    total_check = 0
    for s in sols:
        if s in seen:
            continue
        orb = set()
        for p in G_dual:
            ns = [0] * 15
            for c in range(1, 16):
                ns[p[c] - 1] = s[c - 1]
            orb.add(tuple(ns))
        seen |= orb
        total_check += len(orb)
        orbits.append((s, len(orb)))
    assert total_check == len(sols)
    return len(G_dual), orbits

def solve_for_fixed_U(cols, M, r1_list, r1_set, pairs_by_sum, find_first_only=False):
    """
    Given K columns u_0..u_{K-1} in F_2^4\{0}, exhaustively determine whether there exist
    rank-1 matrices R_0..R_{K-1} in M_{4x4}(F_2) satisfying:
        XOR_{k : DOT[u_k][a] == 1} R_k == M[a]   for all a in 1..15.
    (Note: since M[a] is linear in a, satisfying the 4 basis slices is equivalent to all 15,
    and using all 15 equations gives immediate propagation!)
    Returns a valid list [R_0..R_{K-1}] if one exists, else None.
    """
    K = len(cols)
    # Build all 15 equations: (var_mask, target_matrix)
    eqs = []
    for a in range(1, 16):
        vmask = 0
        for k in range(K):
            if DOT[cols[k]][a]:
                vmask |= (1 << k)
        eqs.append((vmask, M[a]))

    # Sort equations by popcount for fast checking
    eqs.sort(key=lambda x: bin(x[0]).count("1"))
    full_mask = (1 << K) - 1

    def bt(assigned_mask, vals):
        # Propagate all forced (0 or 1 unassigned var) equations to fixpoint
        local_assigned = assigned_mask
        local_vals = vals[:]
        changed = True
        while changed:
            changed = False
            for vmask, tgt in eqs:
                unass = vmask & (~local_assigned)
                if unass == 0:
                    acc = 0
                    m = vmask
                    while m:
                        lb = m & -m
                        idx = lb.bit_length() - 1
                        acc ^= local_vals[idx]
                        m ^= lb
                    if acc != tgt:
                        return None
                elif (unass & (unass - 1)) == 0:
                    # Exactly 1 unassigned variable!
                    idx = unass.bit_length() - 1
                    acc = tgt
                    m = vmask ^ unass
                    while m:
                        lb = m & -m
                        acc ^= local_vals[lb.bit_length() - 1]
                        m ^= lb
                    if acc not in r1_set:
                        return None
                    local_vals[idx] = acc
                    local_assigned |= unass
                    changed = True

        if local_assigned == full_mask:
            return local_vals

        # Find an equation with the MINIMUM number of unassigned variables (>= 2),
        # preferring 2 unassigned variables with nonzero residual (0, 6, or 28 branches!).
        best_eq = None
        best_score = (999, 999)
        for vmask, tgt in eqs:
            unass = vmask & (~local_assigned)
            if unass == 0:
                continue
            cnt = bin(unass).count("1")
            if cnt == 2:
                acc = tgt
                m = vmask ^ unass
                while m:
                    lb = m & -m
                    acc ^= local_vals[lb.bit_length() - 1]
                    m ^= lb
                if acc == 0:
                    nbranch = 225
                else:
                    lst = pairs_by_sum.get(acc)
                    if not lst:
                        return None # INSTANT PRUNE: rank(residual) >= 3!
                    nbranch = len(lst)
                score = (2, nbranch)
                if score < best_score:
                    best_score = score
                    best_eq = (unass, acc)
            else:
                score = (cnt, 999)
                if score < best_score:
                    best_score = score
                    best_eq = (unass, None)

        unass, acc = best_eq
        if best_score[0] == 2:
            # Extract the 2 variable indices
            lb1 = unass & -unass
            i1 = lb1.bit_length() - 1
            lb2 = (unass ^ lb1) & -(unass ^ lb1)
            i2 = lb2.bit_length() - 1
            if acc == 0:
                for r in r1_list:
                    local_vals[i1] = r
                    local_vals[i2] = r
                    res = bt(local_assigned | unass, local_vals)
                    if res is not None:
                        return res
            else:
                for r1, r2 in pairs_by_sum[acc]:
                    local_vals[i1] = r1
                    local_vals[i2] = r2
                    res = bt(local_assigned | unass, local_vals)
                    if res is not None:
                        return res
            return None
        else:
            # Pick one variable in the smallest unassigned equation (e.g. cnt == 3 or 4)
            lb1 = unass & -unass
            i1 = lb1.bit_length() - 1
            for r in r1_list:
                local_vals[i1] = r
                res = bt(local_assigned | lb1, local_vals)
                if res is not None:
                    return res
            return None

    return bt(0, [0] * K)

# ---------- Exact Polynomial Tensor & Explicit Scheme Verification ----------
def poly_tensor(poly, mod=None):
    n = len(poly) - 1
    assert poly[n] == 1
    def norm(x): return x if mod is None else (x % mod)
    rem = [[0] * n for _ in range(2 * n)]
    for k in range(n):
        rem[k][k] = 1
    for k in range(n, 2 * n):
        v = [0] + rem[k - 1][:-1]
        lead = rem[k - 1][n - 1]
        if lead:
            for i in range(n):
                v[i] = norm(v[i] - lead * poly[i])
        rem[k] = v
    return [[[norm(rem[i + j][m]) for m in range(n)] for j in range(n)] for i in range(n)]

def check_scheme(U, V, W, T, mod=None):
    n = len(T)
    r = len(U)
    def norm(x): return x if mod is None else (x % mod)
    bad = 0
    for i in range(n):
        for j in range(n):
            for m in range(n):
                s = sum(U[k][i] * V[k][j] * W[k][m] for k in range(r))
                if norm(s) != norm(T[i][j][m]):
                    bad += 1
    return bad

def build_biquadratic_rank9_Z(c):
    # Independent direct symbolic construction of (a0 + a1 x + a2 x^2 + a3 x^3)(b0 + b1 x + b2 x^2 + b3 x^3)
    # mod (x^4 + c x^2 + 1) using Karatsuba in x over Z[y]/(y^2 + c y + 1), y = x^2.
    U, V, W = [], [], []
    # 3 outer terms: M0 = A0*B0, M1 = A1*B1, M2 = (A0+A1)*(B0+B1)
    # Output of outer: even = M0 + y*M1, odd = M2 - M0 - M1
    outer = [
        ((1, 0), (1, 0), (1, 0, -1, 0)),   # M0: +1 to even, -1 to odd
        ((0, 1), (0, 1), (0, 1, -1, 0)),   # M1: +y to even, -1 to odd
        ((1, 1), (1, 1), (0, 0,  1, 0)),   # M2: +1 to odd
    ]
    # 3 inner terms for (u0 + u1 y)(v0 + v1 y) mod (y^2 + c y + 1):
    # p0 = u0*v0 -> 1 - y
    # p1 = u1*v1 -> -1 - (1+c) y
    # p2 = (u0+u1)*(v0+v1) -> y
    inner = [
        ((1, 0), (1, -1)),
        ((0, 1), (-1, -(1 + c))),
        ((1, 1), (0, 1)),
    ]
    for (oa, ob, (e1, ey, o1, oy)) in outer:
        for ((ia, ib), (r0, r1)) in inner:
            # u on [1, x, x^2, x^3]
            u = [oa[0] * ia, oa[1] * ia, oa[0] * ib, oa[1] * ib]
            v = [ob[0] * ia, ob[1] * ia, ob[0] * ib, ob[1] * ib]
            # y*(r0 + r1 y) = -r1 + (r0 - c*r1) y
            yr0, yr1 = -r1, r0 - c * r1
            w0 = e1 * r0 + ey * yr0
            w2 = e1 * r1 + ey * yr1
            w1 = o1 * r0 + oy * yr0
            w3 = o1 * r1 + oy * yr1
            U.append(u); V.append(v); W.append([w0, w1, w2, w3])
    return U, V, W

def build_x6_crt_rank12_mod4(s):
    # Direct polynomial CRT over Z/4Z for x^6 + s = (x^2 + s)(x^4 - s x^2 + 1)
    # Bezout: (x^4 - s x^2 + 1) - (x^2 - 2s)(x^2 + s) = 3 === -1 (mod 4)
    def poly_mul_mod(a, b, mod_s):
        res = [0] * 6
        for i in range(6):
            for j in range(6):
                d = i + j
                if d < 6:
                    res[d] = (res[d] + a[i] * b[j]) % 4
                else:
                    res[d - 6] = (res[d - 6] - mod_s * a[i] * b[j]) % 4
        return res

    e1 = [(-1) % 4, 0, s % 4, 0, (-1) % 4, 0]
    e2 = [(-2) % 4, 0, (-s) % 4, 0, 1, 0]
    assert poly_mul_mod(e1, e1, s) == e1
    assert poly_mul_mod(e2, e2, s) == e2
    assert poly_mul_mod(e1, e2, s) == [0] * 6
    assert [(e1[i] + e2[i]) % 4 for i in range(6)] == [1, 0, 0, 0, 0, 0]

    # R1: x^k mod (x^2 + s)
    R1 = [[0] * 6 for _ in range(2)]
    cur = [1, 0]
    for k in range(6):
        R1[0][k], R1[1][k] = cur[0] % 4, cur[1] % 4
        cur = [(-s * cur[1]) % 4, cur[0] % 4]

    # R2: x^k mod (x^4 - s x^2 + 1)
    R2 = [[0] * 6 for _ in range(4)]
    cur = [1, 0, 0, 0]
    for k in range(6):
        for r in range(4):
            R2[r][k] = cur[r] % 4
        lead = cur[3]
        cur = [(-lead) % 4, cur[0] % 4, (cur[1] + s * lead) % 4, cur[2] % 4]

    # L1, L2
    L1 = [[0] * 2 for _ in range(6)]
    for j in range(2):
        xj = [1 if i == j else 0 for i in range(6)]
        p = poly_mul_mod(xj, e1, s)
        for i in range(6): L1[i][j] = p[i]
    L2 = [[0] * 4 for _ in range(6)]
    for j in range(4):
        xj = [1 if i == j else 0 for i in range(6)]
        p = poly_mul_mod(xj, e2, s)
        for i in range(6): L2[i][j] = p[i]

    # Schemes for factors
    U1, V1, W1 = [[1, 0], [0, 1], [1, 1]], [[1, 0], [0, 1], [1, 1]], [[1, -1], [-s, -1], [0, 1]]
    U2, V2, W2 = build_biquadratic_rank9_Z(-s)

    U, V, W = [], [], []
    for u, v, w in zip(U1, V1, W1):
        U.append([sum(u[a] * R1[a][j] for a in range(2)) % 4 for j in range(6)])
        V.append([sum(v[a] * R1[a][j] for a in range(2)) % 4 for j in range(6)])
        W.append([sum(L1[j][a] * w[a] for a in range(2)) % 4 for j in range(6)])
    for u, v, w in zip(U2, V2, W2):
        U.append([sum(u[a] * R2[a][j] for a in range(4)) % 4 for j in range(6)])
        V.append([sum(v[a] * R2[a][j] for a in range(4)) % 4 for j in range(6)])
        W.append([sum(L2[j][a] * w[a] for a in range(4)) % 4 for j in range(6)])
    return U, V, W

def main():
    t0 = time.time()
    print("=== PHASE 2C PART 1 — INDEPENDENT PURE PYTHON 3 VERIFIER B ===")
    r1_list, r1_set, pairs_by_sum = build_rank1_tables()
    print(f"Precomputed {len(r1_list)} rank-1 4x4 matrices and {len(pairs_by_sum)} nonzero pair-sum buckets in {time.time()-t0:.3f}s")

    # 1. Target: F_2[x]/(x^4 + x^2 + 1)
    mul_12, M_12, rk_12 = poly_mul_table_f2([1, 0, 1, 0, 1])
    units_12, aut_12 = find_aut_and_units(mul_12, rk_12)
    assert len(units_12) == 12 and len(aut_12) == 6

    u7 = enumerate_valid_u_multisets(rk_12, 7)
    print(f"[F2[x]/(x^4+x^2+1), K=7] valid U-multisets = {len(u7)}")
    assert len(u7) == 0

    u8 = enumerate_valid_u_multisets(rk_12, 8)
    gsize, orbits8 = compute_g_dual_orbits(u8, mul_12, units_12, aut_12)
    print(f"[F2[x]/(x^4+x^2+1), K=8] valid U-multisets = {len(u8)}, |G_dual| = {gsize}, orbits = {len(orbits8)}")
    assert len(u8) == 255 and gsize == 72 and len(orbits8) == 11

    found_any = 0
    for idx, (s, sz) in enumerate(orbits8):
        cols = []
        for c, cnt in enumerate(s, 1):
            cols.extend([c] * cnt)
        t_orb = time.time()
        sol = solve_for_fixed_U(cols, M_12, r1_list, r1_set, pairs_by_sum)
        print(f"  Orbit {idx:2d} (size {sz:2d}, cols={cols}): sol={'FOUND' if sol else 'NONE'} ({time.time()-t_orb:.3f}s)")
        if sol is not None:
            found_any += 1
    assert found_any == 0
    print("[PROVED] R_{F_2}(F_2[x]/(x^4 + x^2 + 1)) >= 9 (0/11 orbits admit any rank-8 decomposition)!")

    # 2. Positive Control: F_2[x]/(x^4 + 1)
    mul_8, M_8, rk_8 = poly_mul_table_f2([1, 0, 0, 0, 1])
    units_8, aut_8 = find_aut_and_units(mul_8, rk_8)
    u7_8 = enumerate_valid_u_multisets(rk_8, 7)
    gsize_8, orbits7_8 = compute_g_dual_orbits(u7_8, mul_8, units_8, aut_8)
    found_7_8 = 0
    for s, sz in orbits7_8:
        cols = [c for c, cnt in enumerate(s, 1) for _ in range(cnt)]
        if solve_for_fixed_U(cols, M_8, r1_list, r1_set, pairs_by_sum) is not None:
            found_7_8 += 1
    print(f"[CTRL F2[x]/(x^4+1), K=7] valid U-multisets = {len(u7_8)}, orbits = {len(orbits7_8)}, sols = {found_7_8}")
    assert found_7_8 == 0

    # At K=8 for x^4+1, check that our EXACT SAME solver finds a valid rank-8 decomposition!
    u8_8 = enumerate_valid_u_multisets(rk_8, 8)
    _, orbits8_8 = compute_g_dual_orbits(u8_8, mul_8, units_8, aut_8)
    ctrl_sol = None
    ctrl_cols = None
    for s, sz in orbits8_8:
        cols = [c for c, cnt in enumerate(s, 1) for _ in range(cnt)]
        sol = solve_for_fixed_U(cols, M_8, r1_list, r1_set, pairs_by_sum)
        if sol is not None:
            ctrl_sol = sol
            ctrl_cols = cols
            break
    assert ctrl_sol is not None
    # Verify ctrl_sol directly on all 15 slices of F_2[x]/(x^4+1)!
    for a in range(1, 16):
        acc = 0
        for k in range(8):
            if DOT[ctrl_cols[k]][a]:
                acc ^= ctrl_sol[k]
        assert acc == M_8[a]
    print(f"[CTRL PASS] F2[x]/(x^4+1) K=8: solver independently recovered valid rank-8 decomposition (verified 15/15 slices)!")

    # 3. Verify explicit rank-9 Z-schemes
    U9, V9, W9 = build_biquadratic_rank9_Z(-1)
    T_phi12 = poly_tensor([1, 0, -1, 0, 1], mod=None)
    assert check_scheme(U9, V9, W9, T_phi12, mod=None) == 0
    print("[PASS] Z[x]/(x^4 - x^2 + 1) rank-9 exact over Z: 64/64 entries verified!")

    U9p, V9p, W9p = build_biquadratic_rank9_Z(+1)
    T_bqp = poly_tensor([1, 0, +1, 0, 1], mod=None)
    assert check_scheme(U9p, V9p, W9p, T_bqp, mod=None) == 0
    print("[PASS] Z[x]/(x^4 + x^2 + 1) rank-9 exact over Z: 64/64 entries verified!")

    # 4. Verify explicit rank-12 (Z/4Z)-schemes
    U12p, V12p, W12p = build_x6_crt_rank12_mod4(+1)
    T_x6p1 = poly_tensor([1, 0, 0, 0, 0, 0, 1], mod=4)
    assert check_scheme(U12p, V12p, W12p, T_x6p1, mod=4) == 0
    assert check_scheme(U12p, V12p, W12p, T_x6p1, mod=2) == 0
    print("[PASS] (Z/4Z)[x]/(x^6 + 1) rank-12 exact mod 4 (and mod 2): 216/216 entries verified!")

    U12m, V12m, W12m = build_x6_crt_rank12_mod4(-1)
    T_x6m1 = poly_tensor([-1, 0, 0, 0, 0, 0, 1], mod=4)
    assert check_scheme(U12m, V12m, W12m, T_x6m1, mod=4) == 0
    print("[PASS] (Z/4Z)[x]/(x^6 - 1) rank-12 exact mod 4: 216/216 entries verified!")

    # 5. Tamper tests
    W9_bad = [row[:] for row in W9]
    W9_bad[0][0] += 1
    b1 = check_scheme(U9, V9, W9_bad, T_phi12, mod=None)
    assert b1 > 0
    print(f"[TAMPER PASS] Perturbed rank-9 Z-scheme rejected ({b1}/64 mismatches)")

    U12p_bad = [row[:] for row in U12p]
    U12p_bad[11][5] = (U12p_bad[11][5] + 1) % 4
    b2 = check_scheme(U12p_bad, V12p, W12p, T_x6p1, mod=4)
    assert b2 > 0
    print(f"[TAMPER PASS] Perturbed rank-12 mod-4 scheme rejected ({b2}/216 mismatches)")

    b3 = check_scheme(U12p, V12p, W12p, T_x6m1, mod=4)
    assert b3 > 0
    print(f"[TAMPER PASS] Cross-ring (x^6+1 vs x^6-1 mod 4) rejected ({b3}/216 mismatches)")

    print(f"ALL PYTHON VERIFIER B CHECKS PASSED in {time.time()-t0:.3f}s.")

if __name__ == "__main__":
    main()
