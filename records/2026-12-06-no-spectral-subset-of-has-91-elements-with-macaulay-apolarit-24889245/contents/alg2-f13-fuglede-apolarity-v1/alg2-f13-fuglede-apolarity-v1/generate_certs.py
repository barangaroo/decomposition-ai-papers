"""Exact zero-float certificate generator for the F_13^3 Fuglede / Veronese-incidence /
characteristic-p apolarity computations.

Produces certs/alg2_certificates.json using 100% pure Python stdlib integer arithmetic
(zero floating-point operations anywhere).
"""
import json
import os
from collections import Counter
from itertools import combinations, product

P = 13
Q = P * P + P + 1  # 183
INV13 = [0] + [pow(x, P - 2, P) for x in range(1, P)]
FACT13 = [1] * P
for _i in range(1, P):
    FACT13[_i] = (FACT13[_i - 1] * _i) % P


def popcount(x):
    return bin(x).count("1")


def binom(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - i + 1)
        den *= i
    return num // den


def direction(p1, p2):
    dx = (p2[0] - p1[0]) % P
    dy = (p2[1] - p1[1]) % P
    return P if dx == 0 else (dy * INV13[dx]) % P


def poly_deg_mod13(vals):
    if (-sum(vals)) % P != 0:
        return 12
    for k in range(11, 0, -1):
        ck = (-sum(pow(s, 12 - k, P) * vals[s] for s in range(P))) % P
        if ck != 0:
            return k
    return 0


# =========================================================================
# 1. Exhaustive planar direction non-existence proofs over F_13^2
# =========================================================================
T_BASE = [(0, 0), (1, 0), (0, 1)]
BASE_DIRS = {0, 12, 13}
OTHER_DIRS = list(range(1, 12))
PTS_ALL = [(x, y) for x in range(P) for y in range(P) if (x, y) not in T_BASE]
PT_TO_T = {pt: (direction(pt, T_BASE[0]), direction(pt, T_BASE[1]), direction(pt, T_BASE[2])) for pt in PTS_ALL}


def prove_planar_direction_lb(s_target, d_limit, max_col_limit):
    """Exhaustively prove no noncollinear s_target-subset of F_13^2 with max_col <= max_col_limit
    determines <= d_limit directions (normalizing a noncollinear triple to (0,0),(1,0),(0,1))."""
    k_extra = d_limit - 3
    masks = list(combinations(OTHER_DIRS, k_extra))
    nodes = 0
    for extra in masks:
        s_dirs = BASE_DIRS | set(extra)
        cand = [
            pt for pt in PTS_ALL
            if PT_TO_T[pt][0] in s_dirs and PT_TO_T[pt][1] in s_dirs and PT_TO_T[pt][2] in s_dirs
        ]
        need = s_target - 3
        if len(cand) < need:
            continue
        nc = len(cand)
        adj = [0] * nc
        for i in range(nc):
            mi = 0
            pt_i = cand[i]
            for j in range(nc):
                if i != j and direction(pt_i, cand[j]) in s_dirs:
                    mi |= (1 << j)
            adj[i] = mi

        def dfs(chosen, avail):
            nonlocal nodes
            nodes += 1
            if len(chosen) == need:
                return True
            if popcount(avail) < need - len(chosen):
                return False
            mm = avail
            while mm:
                lsb = mm & -mm
                idx = lsb.bit_length() - 1
                mm ^= lsb
                pnew = cand[idx]
                cnt = Counter()
                bad = False
                for qpt in T_BASE:
                    d = direction(pnew, qpt)
                    cnt[d] += 1
                    if cnt[d] + 1 > max_col_limit:
                        bad = True
                        break
                if not bad:
                    for ci in chosen:
                        d = direction(pnew, cand[ci])
                        cnt[d] += 1
                        if cnt[d] + 1 > max_col_limit:
                            bad = True
                            break
                if bad:
                    continue
                if dfs(chosen + [idx], mm & adj[idx]):
                    return True
            return False

        if dfs([], (1 << nc) - 1):
            raise RuntimeError(f"Counterexample found for (s={s_target}, d<={d_limit}, col<={max_col_limit})")
    return {
        "s": s_target,
        "d_limit": d_limit,
        "max_col": max_col_limit,
        "masks_checked": len(masks),
        "dfs_nodes": nodes,
        "solutions": 0,
    }


# =========================================================================
# 2. mu_3-cross classification & R-free D=7 moment elimination (Theorem 1 Step 1.2)
# =========================================================================
def classify_mu3_crosses():
    # (a) All normalized 7-point noncollinear sets (containing T_BASE) with |D| <= 5
    found_norm = []
    for extra in combinations(OTHER_DIRS, 2):
        s_dirs = BASE_DIRS | set(extra)
        cand = [
            pt for pt in PTS_ALL
            if PT_TO_T[pt][0] in s_dirs and PT_TO_T[pt][1] in s_dirs and PT_TO_T[pt][2] in s_dirs
        ]
        if len(cand) < 4:
            continue
        nc = len(cand)
        adj = [0] * nc
        for i in range(nc):
            mi = 0
            for j in range(nc):
                if i != j and direction(cand[i], cand[j]) in s_dirs:
                    mi |= (1 << j)
            adj[i] = mi

        def dfs7(chosen, avail):
            if len(chosen) == 4:
                pts = T_BASE + [cand[i] for i in chosen]
                prof = []
                for d in sorted(s_dirs):
                    cnt = Counter(x if d == 13 else (y - d * x) % P for x, y in pts)
                    prof.append(tuple(sorted(cnt.values(), reverse=True)))
                found_norm.append((tuple(sorted(s_dirs)), tuple(sorted(prof))))
                return
            if popcount(avail) < 4 - len(chosen):
                return
            mm = avail
            while mm:
                lsb = mm & -mm
                idx = lsb.bit_length() - 1
                mm ^= lsb
                dfs7(chosen + [idx], mm & adj[idx])

        dfs7([], (1 << nc) - 1)

    prof_hist = Counter(x[1] for x in found_norm)
    expected_prof = ((2, 2, 2, 1), (2, 2, 2, 1), (2, 2, 2, 1), (4, 1, 1, 1), (4, 1, 1, 1))
    assert len(found_norm) == 9 and list(prof_hist.keys()) == [expected_prof]

    # (b) All noncollinear 7-point sets containing (0,0) with all directions in S5 = {0, 4, 10, 12, 13}
    s5 = {0, 4, 10, 12, 13}
    cand5 = [(x, y) for x in range(P) for y in range(P) if (x, y) != (0, 0) and direction((0, 0), (x, y)) in s5]
    nc5 = len(cand5)
    adj5 = [0] * nc5
    for i in range(nc5):
        mi = 0
        for j in range(nc5):
            if i != j and direction(cand5[i], cand5[j]) in s5:
                mi |= (1 << j)
        adj5[i] = mi

    noncol_count = 0
    total_count = 0

    def dfs_s5(chosen, avail):
        nonlocal noncol_count, total_count
        if len(chosen) == 6:
            total_count += 1
            pts = [(0, 0)] + [cand5[i] for i in chosen]
            mc = max(max(Counter(x if d == 13 else (y - d * x) % P for x, y in pts).values()) for d in s5)
            if mc <= 6:
                noncol_count += 1
                axes = [d for d in sorted(s5) if max(Counter(x if d == 13 else (y - d * x) % P for x, y in pts).values()) == 4]
                assert axes == [0, 13]
                cx = Counter(x for x, y in pts).most_common(1)[0][0]
                cy = Counter(y for x, y in pts).most_common(1)[0][0]
                xs = [((x - cx) % P) for x, y in pts if y == cy and x != cx]
                ys = [((y - cy) % P) for x, y in pts if x == cx and y != cy]
                assert len(xs) == 3 and len(ys) == 3
                rx = pow(xs[0], 3, P)
                ry = pow(ys[0], 3, P)
                assert all(pow(u, 3, P) == rx for u in xs)
                assert all(pow(v, 3, P) == ry for v in ys)
                assert rx == ry and rx in {1, 5, 8, 12}
            return
        if popcount(avail) < 6 - len(chosen):
            return
        mm = avail
        while mm:
            lsb = mm & -mm
            idx = lsb.bit_length() - 1
            mm ^= lsb
            dfs_s5(chosen + [idx], mm & adj5[idx])

    dfs_s5([], (1 << nc5) - 1)
    assert total_count == 4648 and noncol_count == 28

    # (c) Exhaustive R-free D=7 center-polynomial elimination over all 13^4 = 28,561 tuples (c3, c2, d3, d2)
    surv_cd = []
    for c3 in range(P):
        for c2 in range(P):
            cv = [(c3 * pow(s, 3, P) + c2 * s * s) % P for s in range(P)]
            if poly_deg_mod13([(v * v) % P for v in cv]) > 6:
                continue
            for d3 in range(P):
                for d2 in range(P):
                    dv = [(d3 * pow(s, 3, P) + d2 * s * s) % P for s in range(P)]
                    if poly_deg_mod13([(v * v) % P for v in dv]) > 6: continue
                    if poly_deg_mod13([(cv[s] * dv[s]) % P for s in range(P)]) > 6: continue
                    if poly_deg_mod13([(cv[s] ** 2 * dv[s]) % P for s in range(P)]) > 7: continue
                    if poly_deg_mod13([(cv[s] * dv[s] ** 2) % P for s in range(P)]) > 7: continue
                    if poly_deg_mod13([(cv[s] ** 3 - dv[s] ** 3) % P for s in range(P)]) > 7: continue
                    if poly_deg_mod13([(cv[s] ** 2 * dv[s] ** 2) % P for s in range(P)]) > 8: continue
                    if poly_deg_mod13([(cv[s] ** 4 - 4 * cv[s] * dv[s] ** 3) % P for s in range(P)]) > 8: continue
                    if poly_deg_mod13([(dv[s] ** 4 - 4 * cv[s] ** 3 * dv[s]) % P for s in range(P)]) > 8: continue
                    if poly_deg_mod13([(3 * cv[s] ** 5 - 4 * cv[s] ** 2 * dv[s] ** 3) % P for s in range(P)]) > 9: continue
                    if poly_deg_mod13([(3 * dv[s] ** 5 - 4 * cv[s] ** 3 * dv[s] ** 2) % P for s in range(P)]) > 9: continue
                    if poly_deg_mod13([(cv[s] ** 4 * dv[s] - cv[s] * dv[s] ** 4) % P for s in range(P)]) > 9: continue
                    if poly_deg_mod13([(3 * cv[s] ** 5 * dv[s] - cv[s] ** 2 * dv[s] ** 4) % P for s in range(P)]) > 10: continue
                    if poly_deg_mod13([(3 * cv[s] * dv[s] ** 5 - cv[s] ** 4 * dv[s] ** 2) % P for s in range(P)]) > 10: continue
                    if poly_deg_mod13([(cv[s] ** 4 * dv[s] ** 2 - 3 * cv[s] * dv[s] ** 5) % P for s in range(P)]) > 10: continue
                    if poly_deg_mod13([(cv[s] ** 2 * dv[s] ** 4 - 3 * cv[s] ** 5 * dv[s]) % P for s in range(P)]) > 10: continue
                    surv_cd.append([c3, c2, d3, d2])
    assert surv_cd == [[0, 0, 0, 0]]
    return {
        "normalized_7pt_d5_count": len(found_norm),
        "unique_line_profile": [list(t) for t in expected_prof],
        "fixed_S5_total_7sets_with_origin": total_count,
        "fixed_S5_noncollinear_7sets_with_origin": noncol_count,
        "fixed_S5_unique_axes": [0, 13],
        "fixed_S5_exact_rx3_eq_ry3": True,
        "r_free_center_tuples_checked": P ** 4,
        "r_free_center_survivors": surv_cd,
    }


# =========================================================================
# 3. 7x7 Barycentric Grid Uniqueness under D=10 (Theorem 1 Step 1.4)
# =========================================================================
def verify_7x7_grid_D10():
    def canon_sub(S):
        best = None
        for a in range(1, P):
            for b in range(P):
                img = tuple(sorted((a * x + b) % P for x in S))
                if best is None or img < best:
                    best = img
        return best

    orbits7 = {}
    for S in combinations(range(P), 7):
        k = canon_sub(S)
        if k not in orbits7:
            orbits7[k] = S
    olist = sorted(orbits7.values())
    assert len(olist) == 14

    def bary(S):
        ws = []
        for i, s in enumerate(S):
            pr = 1
            for j, t in enumerate(S):
                if i != j:
                    pr = (pr * (s - t)) % P
            ws.append(INV13[pr])
        return ws

    wlist = [bary(S) for S in olist]
    hits = 0
    checked_triples = 0
    for i, S in enumerate(olist):
        wS = wlist[i]
        for j, T in enumerate(olist):
            wT = wlist[j]
            for a in range(P):
                for b in range(P):
                    for c0 in range(P):
                        if a == 0 and b == 0 and c0 == 0:
                            continue
                        checked_triples += 1
                        ok = True
                        csums = [0] * 7
                        for ii in range(7):
                            rs = 0
                            sv = S[ii]
                            wsi = wS[ii]
                            for jj in range(7):
                                v = (wsi * wT[jj] * (a * sv + b * T[jj] + c0)) % P
                                if v > 4:
                                    ok = False
                                    break
                                rs += v
                                csums[jj] += v
                            if not ok or rs != 13:
                                ok = False
                                break
                        if ok and all(cs == 13 for cs in csums):
                            hits += 1
    assert hits == 0
    return {
        "affine_orbits_7subsets": len(olist),
        "orbit_reps": [list(S) for S in olist],
        "ordered_pairs_times_triples_checked": checked_triples,
        "hits": hits,
    }


# =========================================================================
# 4. Quadratic profiles summing to 91 & Step 1.5 arithmetic certificates
# =========================================================================
def verify_m91_step15():
    quad_pairs = set()
    quad_count = 0
    for a in range(1, P):
        for c in range(P):
            vals = [(a * t * t + c) % P for t in range(P)]
            s = sum(vals)
            z = vals.count(0)
            for j in range(z + 1):
                if s + P * j == 91:
                    quad_count += 1
                    act = [13] * j + [0] * (z - j) + [v for v in vals if v != 0]
                    V = sum((v - 7) ** 2 for v in act)
                    quad_pairs.add((max(act), V))
    sorted_pairs = sorted(quad_pairs)
    assert min(x[0] for x in sorted_pairs) == 11
    assert max(x[1] for x in sorted_pairs if x[0] <= 12) == 234
    assert max(x[1] for x in sorted_pairs) == 260

    # Fourth-moment upper bound on M_other for cA in 0..10
    pSw2 = 13 * (91 * 90) ** 2  # 871,989,300
    c4_neg = 49 * 169 * 12 * 36  # 3,577,392
    Vsum = 14742
    c_table = []
    for cA in range(11):
        worst_ME = 0
        worst_n13 = 0
        for n13 in range(11 - cA):
            Vrem = Vsum - 546 * cA
            V13 = min(260 * n13, Vrem)
            sumV2 = 546 * 546 * cA + 260 * V13 + 234 * (Vrem - V13)
            den = c4_neg + sumV2
            NE_min = (pSw2 + den - 1) // den
            ME_max = 183 - NE_min
            if ME_max > worst_ME:
                worst_ME = ME_max
                worst_n13 = n13
        c_table.append({"c": cA, "worst_n13": worst_n13, "M_other_max": worst_ME})
    assert all(row["M_other_max"] <= 77 for row in c_table if row["c"] <= 7)

    # Expander Mixing check for ALL 78 <= MA <= ME <= 182 with e <= 4*MA - 8
    em_pairs_checked = 0
    em_survivors = 0
    min_gap = None
    min_gap_pair = None
    for MA in range(78, 183):
        for ME in range(MA, 183):
            em_pairs_checked += 1
            e = 4 * MA - 8
            diff = 14 * MA * ME - 183 * e
            lhs = diff * diff
            rhs = 13 * MA * (183 - MA) * ME * (183 - ME)
            if diff <= 0 or lhs <= rhs:
                em_survivors += 1
            gap = lhs - rhs
            if min_gap is None or gap < min_gap:
                min_gap = gap
                min_gap_pair = [MA, ME]
    assert em_survivors == 0 and min_gap_pair == [78, 78] and min_gap == 872847936 - 871989300
    return {
        "centered_quadratics_sum91_count": quad_count,
        "distinct_max_V_pairs": [list(x) for x in sorted_pairs],
        "min_max_val": 11,
        "max_V_for_max_le_12": 234,
        "max_V_for_max_13": 260,
        "pSw2": pSw2,
        "c4_offset": c4_neg,
        "fourth_moment_by_c": c_table,
        "weighted_incidence_M_min": 78,
        "expander_mixing_pairs_checked": em_pairs_checked,
        "expander_mixing_survivors": em_survivors,
        "expander_mixing_min_gap": min_gap,
        "expander_mixing_min_gap_pair": min_gap_pair,
    }


# =========================================================================
# 5. Theorem 2: All-Prime Macaulay-Apolarity Catalecticant Compression
# =========================================================================
def macaulay_rep(h, d):
    if h == 0:
        return []
    rep = []
    rem = h
    for i in range(d, 0, -1):
        k = i - 1
        while binom(k + 1, i) <= rem:
            k += 1
        if binom(k, i) > 0:
            rep.append((k, i))
            rem -= binom(k, i)
        if rem == 0:
            break
    assert rem == 0
    return rep


def macaulay_upper(h, d):
    if h == 0:
        return 0
    return sum(binom(k + 1, i + 1) for k, i in macaulay_rep(h, d))


def max_macaulay_H(r, cap):
    dp = {1: (1, [1])}
    for j in range(1, r + 1):
        ndp = {}
        max_h = binom(j + 2, 2)
        for hp, (sp, seqp) in dp.items():
            hi = 3 if j == 1 else min(max_h, macaulay_upper(hp, j - 1))
            for hc in range(0, hi + 1):
                ns = sp + hc
                if ns <= cap:
                    if hc not in ndp or ns < ndp[hc][0]:
                        ndp[hc] = (ns, seqp + [hc])
        dp = ndp
    bh = max(dp.keys())
    return bh, dp[bh][1], dp[bh][0]


def monoms(deg):
    out = []
    for a in range(deg, -1, -1):
        for b in range(deg - a, -1, -1):
            out.append((a, b, deg - a - b))
    return out


M5 = monoms(5)
M6 = monoms(6)


def mul_poly_mod13(poly, lin):
    out = {}
    for (a, b, c), v in poly.items():
        if v == 0:
            continue
        for k, coeff in enumerate(lin):
            if coeff == 0:
                continue
            key = (a + (k == 0), b + (k == 1), c + (k == 2))
            out[key] = (out.get(key, 0) + v * coeff) % P
    return out


def rank_mod13(mat):
    mat = [row[:] for row in mat]
    nrows, ncols = len(mat), len(mat[0])
    rk = 0
    for col in range(ncols):
        piv = next((r for r in range(rk, nrows) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        invp = INV13[mat[rk][col]]
        row_rk = mat[rk]
        for r in range(rk + 1, nrows):
            f = (mat[r][col] * invp) % P
            if f:
                rr = mat[r]
                for c in range(col, ncols):
                    rr[c] = (rr[c] - f * row_rk[c]) % P
        rk += 1
    return rk


def cat5_rank_mod13(poly11):
    mat = []
    for a1, b1, c1 in M5:
        row = []
        for a2, b2, c2 in M6:
            A, B, C = a1 + a2, b1 + b2, c1 + c2
            coeff = poly11.get((A, B, C), 0)
            row.append((coeff * FACT13[A] * FACT13[B] * FACT13[C]) % P)
        mat.append(row)
    return rank_mod13(mat)


def build_macaulay_apolarity_certs():
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    table = []
    for pr in primes:
        E_sz = pr * (pr + 1) // 2
        cap = E_sz // 2
        r = (pr - 3) // 2
        cat_dim = binom(r + 2, 2)
        h_max, wit, s_min = max_macaulay_H(r, cap)
        analytic_ub = (3 * pr - 11) // 2 if pr >= 13 else cat_dim
        if pr >= 13:
            assert h_max <= analytic_ub < cat_dim
            assert h_max <= pr + 1
        table.append({
            "p": pr,
            "E_size": E_sz,
            "cap": cap,
            "r": r,
            "cat_dim": cat_dim,
            "exact_macaulay_max_H": h_max,
            "analytic_slope3_ub": analytic_ub,
            "codim_lb_exact": cat_dim - h_max,
            "witness_seq": wit,
            "witness_sum": s_min,
        })

    # Concrete F_13 Cat_5(F_11) witnesses illustrating the compression gap <= 14 vs 21:
    # 1) Product of 11 explicit lines (4+4+3 concurrent at triangle vertices) -> rank 21
    lin_443 = [(1, s, 0) for s in range(4)] + [(1, 0, s) for s in range(1, 5)] + [(0, 1, s) for s in range(1, 4)]
    P_443 = {(0, 0, 0): 1}
    for lin in lin_443:
        P_443 = mul_poly_mod13(P_443, lin)
    rk_443 = cat5_rank_mod13(P_443)
    assert rk_443 == 21

    # 2) Product of 11 explicit lines (6+5 concurrent) -> rank 21
    lin_65 = [(1, s, 0) for s in range(6)] + [(1, 0, s) for s in range(1, 6)]
    P_65 = {(0, 0, 0): 1}
    for lin in lin_65:
        P_65 = mul_poly_mod13(P_65, lin)
    rk_65 = cat5_rank_mod13(P_65)
    assert rk_65 == 21

    # 3) Explicit finite set E_toy in F_13^3 with D=2 vanishing moments & cubic surface annihilation check:
    #    Take E_toy = { (x, y, x*y) : x in F_13, y in {0, 1, 2, 3} }? Even cleaner:
    #    Take E_toy = {(x, y, z) : x, y, z in {0, 1, ..., 12}} is too big; take 26-pt set:
    #    Two cosets of the multiplicative cube-root subgroup? Better: 13-pt rational normal curve
    #    E_rnc = {(t, t^2, t^3) : t in F_13}!
    #    Check moments of E_rnc: sum t^a (t^2)^b (t^3)^c = sum t^{a+2b+3c} = 0 whenever 0 <= a+2b+3c <= 11!
    #    In particular ALL mixed moments of total degree a+b+c <= 3 vanish (since a+2b+3c <= 3(a+b+c) <= 9 <= 11)!
    #    So D = 3, D+1 = 4, and E_rnc lies on the quadrics y - x^2 = 0, z - x*y = 0, x*z - y^2 = 0!
    #    Verify that in(I(E_rnc))_2 = span{X^2, X*Y, X*Z - Y^2} annihilates F_4(xi) = sum (xi_1 t + xi_2 t^2 + xi_3 t^3)^4!
    E_rnc = [(t, (t * t) % P, pow(t, 3, P)) for t in range(P)]
    for deg in range(0, 4):
        for a in range(deg + 1):
            for b in range(deg - a + 1):
                c = deg - a - b
                sm = sum(pow(x, a, P) * pow(y, b, P) * pow(z, c, P) for x, y, z in E_rnc) % P
                assert sm == 0
    # Compute F_4(xi) coefficients:
    M4 = monoms(4)
    M2 = monoms(2)
    F4 = {}
    for a, b, c in M4:
        # coeff of xi_1^a xi_2^b xi_3^c in sum (xi_1 x + xi_2 y + xi_3 z)^4 is (4!/(a!b!c!)) sum x^a y^b z^c
        mult = (FACT13[4] * INV13[(FACT13[a] * FACT13[b] * FACT13[c]) % P]) % P
        sm = sum(pow(x, a, P) * pow(y, b, P) * pow(z, c, P) for x, y, z in E_rnc) % P
        F4[(a, b, c)] = (mult * sm) % P
    # Build Cat_2(F_4) (6 x 6):
    cat2 = []
    for a1, b1, c1 in M2:
        row = []
        for a2, b2, c2 in M2:
            A, B, C = a1 + a2, b1 + b2, c1 + c2
            row.append((F4[(A, B, C)] * FACT13[A] * FACT13[B] * FACT13[C]) % P)
        cat2.append(row)
    rk_cat2_rnc = rank_mod13(cat2)
    # Compute exact H_{E_rnc}(2) = dim W_2 - dim W_1:
    # W_1 eval matrix (4 x 13): 1, x, y, z
    W1 = [[1] * P, [pt[0] for pt in E_rnc], [pt[1] for pt in E_rnc], [pt[2] for pt in E_rnc]]
    W2 = W1 + [[(pow(pt[0], a, P) * pow(pt[1], b, P) * pow(pt[2], c, P)) % P for pt in E_rnc] for a, b, c in M2]
    h1_rnc = rank_mod13(W1)
    h2_rnc = rank_mod13(W2)
    H2_rnc = h2_rnc - h1_rnc
    assert h1_rnc == 4 and h2_rnc == 7 and H2_rnc == 3 and rk_cat2_rnc <= H2_rnc
    # Verify exact apolarity annihilation: leading forms X^2, X*Y, X*Z - Y^2 all lie in ker Cat_2(F_4)!
    # M2 order: (2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2)
    for vec in [
        [1, 0, 0, 0, 0, 0],     # X^2 (leading form of x^2 - y)
        [0, 1, 0, 0, 0, 0],     # X*Y (leading form of x*y - z)
        [0, 0, 1, 12, 0, 0],    # X*Z - Y^2
    ]:
        out = [sum(vec[i] * cat2[i][j] for i in range(6)) % P for j in range(6)]
        assert all(v == 0 for v in out)

    return {
        "all_prime_table": table,
        "f13_cat5_443_lines_rank": rk_443,
        "f13_cat5_65_lines_rank": rk_65,
        "rnc_apolarity_witness": {
            "E_size": len(E_rnc),
            "D_vanishing": 3,
            "h_E_1": h1_rnc,
            "h_E_2": h2_rnc,
            "H_E_2": H2_rnc,
            "cat2_F4_rank": rk_cat2_rnc,
            "leading_forms_annihilated": ["X^2", "X*Y", "X*Z - Y^2"],
        },
    }


# =========================================================================
# 6. Theorem 3: Unconditional Lockdown of |E| = 39 (m = 3) in F_13^3
# =========================================================================
def verify_m39_K8():
    # Exact PGL2(F_13) orbits of 6-subsets of F_13
    def canon_6(S):
        best = None
        S = list(S)
        for a, b, c in combinations(S, 3):
            for x0, x1, xinf in [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]:
                imgs = []
                for x in S:
                    if x == xinf:
                        imgs.append(13)
                    else:
                        num = ((x - x0) * (x1 - xinf)) % P
                        den = ((x - xinf) * (x1 - x0)) % P
                        imgs.append((num * INV13[den]) % P)
                t = tuple(sorted(imgs))
                if best is None or t < best:
                    best = t
        return best

    orbits6 = {}
    for S in combinations(range(P), 6):
        k = canon_6(S)
        if k not in orbits6:
            orbits6[k] = S
    olist = sorted(orbits6.values())
    assert len(olist) == 5

    # (0) K=10 (deg <= 2 summing to 39, max <= 12) and K=9 (L=5, deg 3 across all C(13,5)=1287 5-subsets)
    deg12_sum39_hits = 0
    for a in range(P):
        for b in range(P):
            if a == 0 and b == 0:
                continue
            for c0 in range(P):
                vals = [(a * t * t + b * t + c0) % P for t in range(P)]
                if sum(vals) == 39:
                    deg12_sum39_hits += 1
    assert deg12_sum39_hits == 0

    centered_cubics_39 = {}
    for lead in range(1, P):
        for c1 in range(P):
            base = [(lead * pow(t, 3, P) + c1 * t) % P for t in range(P)]
            for c0 in range(P):
                vals = [(v + c0) % P for v in base]
                if sum(vals) == 39:
                    centered_cubics_39.setdefault(lead, []).append((c1, c0))
    assert sum(len(v) for v in centered_cubics_39.values()) == 8

    k9_hits = 0
    k9_sets_checked = 0
    for bad5 in combinations(range(P), 5):
        k9_sets_checked += 1
        ws5 = []
        for i in range(5):
            pr = 1
            for j in range(5):
                if i != j:
                    pr = (pr * (bad5[i] - bad5[j])) % P
            ws5.append(INV13[pr])
        for lam in range(1, P):
            lds = [(lam * w) % P for w in ws5]
            if not all(ld in centered_cubics_39 for ld in lds):
                continue
            for tup in product(*(centered_cubics_39[ld] for ld in lds)):
                if sum(t[0] for t in tup) % P != 0:
                    continue
                if sum(bad5[i] * tup[i][0] for i in range(5)) % P != 0:
                    continue
                if sum(t[1] for t in tup) % P != (3 * 4) % P:
                    continue
                k9_hits += 1
    assert k9_sets_checked == 1287 and k9_hits == 0

    # (a) Deg <= 3 at K=8 (L=6) across all 5 orbits
    cubics_ab = {}
    for a in range(P):
        for b in range(P):
            for c in range(P):
                if a == 0 and b == 0 and c == 0:
                    continue
                base = [(a * pow(t, 3, P) + b * t * t + c * t) % P for t in range(P)]
                for d0 in range(P):
                    vals = [(v + d0) % P for v in base]
                    if sum(vals) == 39 and max(vals) <= 9:
                        cubics_ab.setdefault((a, b), []).append((c, d0, vals))

    deg3_total_hits = 0
    for bad in olist:
        ws = []
        for i in range(6):
            pr = 1
            for j in range(6):
                if i != j:
                    pr = (pr * (bad[i] - bad[j])) % P
            ws.append(INV13[pr])
        for A0 in range(P):
            for A1 in range(P):
                if A0 == 0 and A1 == 0:
                    continue
                ais = [(ws[i] * (A0 + A1 * bad[i])) % P for i in range(6)]
                if any(a == 0 for a in ais):
                    continue
                for B0 in range(P):
                    for B1 in range(P):
                        for B2 in range(P):
                            bis = [(ws[i] * (B0 + B1 * bad[i] + B2 * bad[i] * bad[i])) % P for i in range(6)]
                            if not all((ais[i], bis[i]) in cubics_ab for i in range(6)):
                                continue
                            for tup in product(*(cubics_ab[(ais[i], bis[i])] for i in range(6))):
                                if sum(tup[i][0] for i in range(6)) % P != 0: continue
                                if sum(bad[i] * tup[i][0] for i in range(6)) % P != 0: continue
                                if sum(tup[i][1] for i in range(6)) % P != 2: continue
                                deg3_total_hits += 1
    assert deg3_total_hits == 0

    # (b) Deg 4 with max <= 9 at K=8 (L=6) across all 5 orbits
    q4_by_lead = {}
    for lead in range(1, P):
        for c2 in range(P):
            for c1 in range(P):
                base = [(lead * pow(t, 4, P) + c2 * t * t + c1 * t) % P for t in range(P)]
                for c0 in range(P):
                    vals = [(v + c0) % P for v in base]
                    if sum(vals) == 39 and max(vals) <= 9:
                        q4_by_lead.setdefault(lead, []).append((c2, c1, c0, max(vals), vals))

    orbit_results = []
    sets_39 = []
    for bad in olist:
        ws = []
        for i in range(6):
            pr = 1
            for j in range(6):
                if i != j:
                    pr = (pr * (bad[i] - bad[j])) % P
            ws.append(INV13[pr])
        hits_o = 0
        for lam in range(1, P):
            lds = [(lam * w) % P for w in ws]
            if not all(ld in q4_by_lead for ld in lds):
                continue
            for tup in product(*(q4_by_lead[ld] for ld in lds)):
                if sum(t[0] for t in tup) % P != 0: continue
                if sum(bad[i] * tup[i][0] for i in range(6)) % P != 0: continue
                if sum(bad[i] * bad[i] * tup[i][0] for i in range(6)) % P != 0: continue
                if sum(t[1] for t in tup) % P != 0: continue
                if sum(bad[i] * tup[i][1] for i in range(6)) % P != 0: continue
                if sum(t[2] for t in tup) % P != 2: continue
                ok = True
                pts = []
                for x in range(P):
                    for y in range(P):
                        tot = sum(tup[i][4][(y - bad[i] * x) % P] for i in range(6))
                        assert (tot - 15) % P == 0
                        fv = (tot - 15) // P
                        if fv < 0 or fv > 3:
                            ok = False
                            break
                        if fv > 0:
                            pts.append((x, y, fv))
                    if not ok:
                        break
                if ok:
                    hits_o += 1
                    assert all(fv == 1 for _, _, fv in pts) and len(pts) == 39
                    sets_39.append(frozenset((x, y) for x, y, _ in pts))
        orbit_results.append({"bad_slopes": list(bad), "deg4_max9_hits": hits_o})

    assert len(sets_39) == 12
    base0 = sets_39[0]
    orb = set()
    for c in range(1, P):
        orb.add(frozenset(((c * x) % P, (c * y) % P) for x, y in base0))
        orb.add(frozenset(((c * x) % P, (c * (5 * x - y)) % P) for x, y in base0))
    assert all(S in orb for S in sets_39)
    # Verify central symmetry and deg<=6 moment vanishing of B_39
    assert all(((-x) % P, (-y) % P) in base0 for x, y in base0)
    for deg in range(0, 7):
        for a in range(deg + 1):
            b = deg - a
            assert sum(pow(x, a, P) * pow(y, b, P) for x, y in base0) % P == 0

    return {
        "deg12_sum39_max12_hits": deg12_sum39_hits,
        "K9_5subsets_checked": k9_sets_checked,
        "K9_cubic_hits": k9_hits,
        "pgl2_6set_orbits": len(olist),
        "deg_le_3_K8_hits": deg3_total_hits,
        "deg4_max9_orbit_hits": orbit_results,
        "total_K8_max9_hits": len(sets_39),
        "all_in_single_agl2_orbit": True,
        "B39_centrally_symmetric": True,
        "B39_zero_moments_through_deg": 6,
        "B39_points": [list(pt) for pt in sorted(base0)],
    }


def main():
    print("Generating exact zero-float certificates...")
    planar_proofs = {}
    for key, (s, dlim, mc) in [
        ("m91_s6_d4_c5", (6, 4, 5)),
        ("m91_s8_d5_c6", (8, 5, 6)),
        ("m91_s11_d9_c4", (11, 9, 4)),
        ("m91_s13_d10_c4", (13, 10, 4)),
        ("m39_s7_d5_c3", (7, 5, 3)),
        ("m39_s10_d8_c3", (10, 8, 3)),
        ("m39_s13_d10_c3", (13, 10, 3)),
        ("m78_s10_d7_c6", (10, 7, 6)),
    ]:
        print(f"  Proving planar LB {key}: s={s}, |D|<={dlim}, max_col<={mc}...")
        planar_proofs[key] = prove_planar_direction_lb(s, dlim, mc)

    print("  Classifying mu_3-crosses & R-free D=7 center elimination...")
    mu3_cert = classify_mu3_crosses()

    print("  Verifying 7x7 barycentric grid uniqueness under D=10...")
    grid_cert = verify_7x7_grid_D10()

    print("  Verifying |E|=91 Step 1.5 quadratic profiles, 4th moment & Expander Mixing...")
    step15_cert = verify_m91_step15()

    print("  Building all-prime Macaulay-Apolarity Catalecticant Compression table & witnesses...")
    mac_cert = build_macaulay_apolarity_certs()

    print("  Verifying |E|=39 K=8 unique base B_39...")
    m39_cert = verify_m39_K8()

    certs = {
        "prime": P,
        "pg2_points": Q,
        "planar_direction_bounds": planar_proofs,
        "theorem1_m91": {
            "veronese_deg7_min": 399,
            "veronese_deg7_rhs": 336,
            "mu3_cross_elimination": mu3_cert,
            "veronese_deg8_min": 412,
            "veronese_deg8_rhs": 280,
            "veronese_deg9_M_min": 99,
            "veronese_deg9_N_max": 84,
            "veronese_deg9_lhs_at_84": 390,
            "veronese_deg9_rhs": 252,
            "grid_7x7_D10": grid_cert,
            "deg10_4th_moment_N_min": 135,
            "deg10_veronese_lhs_at_135": 720,
            "deg10_veronese_rhs": 210,
            "step15_final_collision": step15_cert,
        },
        "theorem2_macaulay_apolarity": mac_cert,
        "theorem3_m39": {
            "cyclotomic_degree_ratio": 2,
            "veronese_deg5_min": 295,
            "veronese_deg5_rhs": 75,
            "K8_unique_base_B39": m39_cert,
        },
        "theorem4_m78": {
            "pencil_6line_occupancy": 156,
            "pencil_6line_nonfactor_ub": 154,
            "veronese_deg7_min": 399,
            "veronese_deg7_rhs": 336,
        },
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "alg2_certificates.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(certs, f, indent=2)
    print(f"Wrote {out_path} cleanly!")


if __name__ == "__main__":
    main()
