#!/usr/bin/env python3
# PACKAGING NOTE (ff-ranks-small-extensions bundle): this is a copy of the search's script with
# hard-coded absolute paths replaced: input data is read from ../../../../data/f5_6/ (relative to
# this file) and the log is written to the current working directory. Nothing else changed.
"""
Independent Pure-Python 3 Standard-Library Audit of:
  1. Exact Weight-7 Hyperplane Avoidance Identity & permute_minors6 signs
     (verified directly against exact 6x6 Gaussian determinants over GF(5),
      including exact product factor C(d, w) = prod_{i in T} d_i w_i != 0!)
  2. Positive Control #1: Elliptic [8, 4, 4]_5 AG code -> exact tight rank-8 F_{5^4}/F_5
     - Independent Weight-5 Hyperplane Avoidance recovery of secret D_0 (and ALL valid scalings)
     - Exhaustive verification of ALL (5^4 - 1)^2 = 389,376 Schur/multiplication pairs (0 zero divisors)
     - All 624 nonzero left/right multiplication determinants != 0
     - Exact Kaplansky unital isotope = F_{5^4}: explicit identity, comm=YES, assoc=YES,
       exact nuclei |N_l| = |N_m| = |N_r| = |Z| = |Gamma| = 625, cyclic multiplicative group of order 624!
  3. Positive Control #1b: Elliptic [10, 5, 5]_5 AG code on y^2 = x^3 + 3x (#E(F_5)=10) ->
     exact tight rank-10 F_{5^5}/F_5!
     - Independent Weight-6 Hyperplane Avoidance recovery of secret D_0 over 4^9 = 262,144 scalings
     - All 5^5 - 1 = 3,124 nonzero left-mult determinants != 0, Kaplansky unital isotope = F_{5^5},
       comm=YES, assoc=YES, |N_l|=|N_m|=|N_r|=|Z|=|Gamma|=3125!
  4. Positive Control #2: Planted diagonal scaling recovery across all 31 classes M_0..M_30,
     PLUS adversarial audit of the bucket-size cap `160` in prescan-a's bench_fast_w7_and_posctrl.cpp.

STRICT INDEPENDENCE: 100% Python 3 stdlib ONLY, zero floats, zero shared C++ code.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import random
import time
from itertools import combinations, product

INV5 = (0, 1, 3, 2, 4)


def gf5_det(mat):
    """Exact k x k determinant over GF(5) via Gaussian elimination with sign tracking."""
    k = len(mat)
    m = [list(row) for row in mat]
    det = 1
    for col in range(k):
        pv = -1
        for r in range(col, k):
            if m[r][col] % 5 != 0:
                pv = r
                break
        if pv == -1:
            return 0
        if pv != col:
            m[col], m[pv] = m[pv], m[col]
            det = (-det) % 5
        piv = m[col][col] % 5
        det = (det * piv) % 5
        inv_p = INV5[piv]
        row_c = m[col]
        for r in range(col + 1, k):
            if m[r][col] % 5 != 0:
                f = (m[r][col] * inv_p) % 5
                row_r = m[r]
                for j in range(col, k):
                    row_r[j] = (row_r[j] - f * row_c[j]) % 5
    return det % 5


def gf5_inv(mat):
    """Exact k x k matrix inverse over GF(5)."""
    k = len(mat)
    a = [list(row) for row in mat]
    inv = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    for col in range(k):
        pv = -1
        for r in range(col, k):
            if a[r][col] % 5 != 0:
                pv = r
                break
        assert pv != -1, "Singular matrix in gf5_inv"
        a[col], a[pv] = a[pv], a[col]
        inv[col], inv[pv] = inv[pv], inv[col]
        ip = INV5[a[col][col] % 5]
        a[col] = [(x * ip) % 5 for x in a[col]]
        inv[col] = [(x * ip) % 5 for x in inv[col]]
        for r in range(k):
            if r != col and a[r][col] % 5 != 0:
                f = a[r][col] % 5
                for j in range(k):
                    a[r][j] = (a[r][j] - f * a[col][j]) % 5
                    inv[r][j] = (inv[r][j] - f * inv[col][j]) % 5
    return inv


def gf5_nullity(mat):
    """Exact nullity of an m x n matrix over GF(5)."""
    m = [list(row) for row in mat]
    nrows = len(m)
    ncols = len(m[0])
    rk = 0
    for c in range(ncols):
        if rk == nrows:
            break
        pv = -1
        for r in range(rk, nrows):
            if m[r][c] % 5 != 0:
                pv = r
                break
        if pv == -1:
            continue
        m[rk], m[pv] = m[pv], m[rk]
        ip = INV5[m[rk][c] % 5]
        m[rk] = [(x * ip) % 5 for x in m[rk]]
        for r in range(nrows):
            if r != rk and m[r][c] % 5 != 0:
                f = m[r][c] % 5
                for j in range(c, ncols):
                    m[r][j] = (m[r][j] - f * m[rk][j]) % 5
        rk += 1
    return ncols - rk


def direct_det_G1_diag_G2(G1, G2, w):
    """Direct exact det(G1 diag(w) G2^T) mod 5."""
    k = len(G1)
    n = len(G1[0])
    M = [[0] * k for _ in range(k)]
    for c in range(n):
        wc = w[c] % 5
        if wc == 0:
            continue
        for i in range(k):
            g1w = (G1[i][c] * wc) % 5
            if g1w == 0:
                continue
            for j in range(k):
                if G2[j][c]:
                    M[i][j] = (M[i][j] + g1w * G2[j][c]) % 5
    return gf5_det(M)


def apply_perm(G, pi):
    k = len(G)
    n = len(G[0])
    out = [[0] * n for _ in range(k)]
    for r in range(k):
        for j in range(n):
            out[r][pi[j]] = G[r][j]
    return out


def compute_all_minors6(G):
    """Exact dict: 6-subset bitmask -> det(G_S) mod 5 (sorted column order)."""
    minors = {}
    for comb in combinations(range(12), 6):
        mask = 0
        for c in comb:
            mask |= (1 << c)
        sub = [[G[r][c] for c in comb] for r in range(6)]
        minors[mask] = gf5_det(sub)
    return minors


def permute_minors6_with_sign(base_minors, pi):
    """Compute minors of apply_perm(G, pi) from base_minors with exact inversion parity sign."""
    inv_pi = [0] * 12
    for j, pj in enumerate(pi):
        inv_pi[pj] = j
    out = {}
    for comb in combinations(range(12), 6):
        mask = 0
        src = []
        pre = 0
        for c in comb:
            mask |= (1 << c)
            sc = inv_pi[c]
            src.append(sc)
            pre |= (1 << sc)
        d = base_minors[pre]
        if d == 0:
            out[mask] = 0
            continue
        invs = 0
        for i in range(6):
            for j in range(i + 1, 6):
                if src[i] > src[j]:
                    invs += 1
        out[mask] = (-d) % 5 if (invs & 1) else d
    return out


def enum_w7_proj_codewords(G):
    """Enumerate all projective weight-7 codewords of G."""
    w7 = []
    for lead in range(6):
        base = G[lead]
        rem = G[lead + 1:]
        stack = [(0, list(base))]
        while stack:
            idx, vec = stack.pop()
            if idx == len(rem):
                if sum(1 for x in vec if x) == 7:
                    w7.append(tuple(vec))
            else:
                row = rem[idx]
                stack.append((idx + 1, vec))
                v = list(vec)
                for _ in range(4):
                    v = [(a + b) % 5 for a, b in zip(v, row)]
                    stack.append((idx + 1, v))
    return w7


def verify_division_algebra_structure(T, k, field_name):
    """
    Given a k x k x k multiplication tensor T[i][j][t] over GF(5),
    exhaustively verify:
      - All 5^k - 1 left and right mult matrices are invertible
      - For k == 4: ALL (5^4 - 1)^2 = 389,376 pairs (a, b) have a*b != 0
      - Kaplansky unital isotope U: identity element, commutativity, associativity
      - Exact nuclei |N_l|, |N_m|, |N_r|, center |Z|, centroid |Gamma| (via exact linear systems.)
      - Existence of primitive element of order 5^k - 1 => isomorphic to F_{5^k}!
    """
    q = 5
    N = q ** k

    # Check all nonzero left-multiplication determinants L_a (for a in F_5^k \ {0})
    nonzero_dets = 0
    for vec in product(range(5), repeat=k):
        if not any(vec):
            continue
        # L_a[t][j] = sum_i a[i] * T[i][j][t]
        La = [[0] * k for _ in range(k)]
        for i in range(k):
            ai = vec[i]
            if ai == 0:
                continue
            for j in range(k):
                for t in range(k):
                    La[t][j] = (La[t][j] + ai * T[i][j][t]) % 5
        assert gf5_det(La) != 0, f"Zero divisor found at a={vec}!"
        nonzero_dets += 1
    assert nonzero_dets == N - 1

    # For k == 4, ALSO check all (5^4 - 1)^2 = 389,376 pairs directly.
    pairs_checked = 0
    if k == 4:
        # Precompute all 624 nonzero L_a matrices (flattened) or evaluate directly
        vecs = [v for v in product(range(5), repeat=4) if any(v)]
        assert len(vecs) == 624
        # Precompute L_a for each a
        L_mats = []
        for a in vecs:
            La = [[sum(a[i] * T[i][j][t] for i in range(4)) % 5 for j in range(4)] for t in range(4)]
            L_mats.append(La)
        for La in L_mats:
            for b0, b1, b2, b3 in vecs:
                ok = False
                for t in range(4):
                    rt = La[t]
                    if (rt[0] * b0 + rt[1] * b1 + rt[2] * b2 + rt[3] * b3) % 5 != 0:
                        ok = True
                        break
                assert ok, "Zero divisor in exhaustive pair check."
                pairs_checked += 1
        assert pairs_checked == 389376

    # Kaplansky unital isotope using a = b = e_0 = (1, 0, ..., 0):
    #   L0[t][j] = T[0][j][t], R0[t][i] = T[i][0][t]
    #   x * y = T(R0^{-1}(x), L0^{-1}(y))
    L0 = [[T[0][j][t] for j in range(k)] for t in range(k)]
    R0 = [[T[i][0][t] for i in range(k)] for t in range(k)]
    L0inv = gf5_inv(L0)
    R0inv = gf5_inv(R0)

    U = [[[0] * k for _ in range(k)] for _ in range(k)]
    for a in range(k):
        for b in range(k):
            for t in range(k):
                s = 0
                for i in range(k):
                    r_ia = R0inv[i][a]
                    if r_ia == 0:
                        continue
                    for j in range(k):
                        l_jb = L0inv[j][b]
                        if l_jb:
                            s = (s + r_ia * l_jb * T[i][j][t]) % 5
                U[a][b][t] = s

    def mul_u(x, y):
        out = [0] * k
        for a in range(k):
            xa = x[a]
            if xa == 0:
                continue
            for b in range(k):
                yb = y[b]
                if yb == 0:
                    continue
                xy = (xa * yb) % 5
                uab = U[a][b]
                for t in range(k):
                    out[t] = (out[t] + xy * uab[t]) % 5
        return tuple(out)

    # Check two-sided identity element e_id = T(e_0, e_0)
    e_id = tuple(T[0][0][t] for t in range(k))
    for i in range(k):
        ei = tuple(1 if j == i else 0 for j in range(k))
        assert mul_u(e_id, ei) == ei
        assert mul_u(ei, e_id) == ei

    # Commutativity & Associativity on all basis elements
    comm = all(U[a][b][t] == U[b][a][t] for a in range(k) for b in range(k) for t in range(k))
    basis_e = [tuple(1 if j == i else 0 for j in range(k)) for i in range(k)]
    assoc = True
    for ea in basis_e:
        for eb in basis_e:
            ab = mul_u(ea, eb)
            for ec in basis_e:
                if mul_u(ab, ec) != mul_u(ea, mul_u(eb, ec)):
                    assoc = False
                    break
            if not assoc:
                break
        if not assoc:
            break
    assert comm and assoc

    # Exact linear systems for Left/Middle/Right Nuclei, Center, and Centroid Gamma.
    # Left nucleus: a = sum_p a_p e_p s.t. (a*e_b)*e_c - a*(e_b*e_c) = 0 for all b, c
    def nucleus_dim(mode):
        eqs = []
        for b in range(k):
            for c in range(k):
                for t in range(k):
                    row = [0] * k
                    for p in range(k):
                        ep = basis_e[p]
                        eb = basis_e[b]
                        ec = basis_e[c]
                        if mode == "L":
                            diff = (mul_u(mul_u(ep, eb), ec)[t] - mul_u(ep, mul_u(eb, ec))[t]) % 5
                        elif mode == "M":
                            diff = (mul_u(mul_u(eb, ep), ec)[t] - mul_u(eb, mul_u(ep, ec))[t]) % 5
                        elif mode == "R":
                            diff = (mul_u(mul_u(eb, ec), ep)[t] - mul_u(eb, mul_u(ec, ep))[t]) % 5
                        else:
                            raise ValueError(mode)
                        row[p] = diff
                    if any(row):
                        eqs.append(row)
        return k if not eqs else gf5_nullity(eqs)

    dim_nl = nucleus_dim("L")
    dim_nm = nucleus_dim("M")
    dim_nr = nucleus_dim("R")
    # Center: intersection of N_l, N_m, N_r plus a*e_b - e_b*a = 0 (since comm=True and assoc=True, dim = k)
    dim_z = min(dim_nl, dim_nm, dim_nr) if comm else -1

    # Centroid Gamma: k x k matrices M (k^2 vars) s.t. M(e_a * e_b) = M(e_a) * e_b = e_a * M(e_b)
    # Var index for M[r][c] is r*k + c (M(v)_r = sum_c M[r][c] v_c)
    cent_eqs = []
    for a in range(k):
        for b in range(k):
            ab = U[a][b]
            for t in range(k):
                # Eq1: (M(ab))_t - (M(e_a) * e_b)_t = 0
                row1 = [0] * (k * k)
                for c in range(k):
                    row1[t * k + c] = (row1[t * k + c] + ab[c]) % 5
                for r in range(k):
                    # M(e_a)_r = M[r][a]; contribution to (M(e_a)*e_b)_t is M[r][a] * U[r][b][t]
                    row1[r * k + a] = (row1[r * k + a] - U[r][b][t]) % 5
                if any(row1):
                    cent_eqs.append(row1)
                # Eq2: (M(ab))_t - (e_a * M(e_b))_t = 0
                row2 = [0] * (k * k)
                for c in range(k):
                    row2[t * k + c] = (row2[t * k + c] + ab[c]) % 5
                for r in range(k):
                    row2[r * k + b] = (row2[r * k + b] - U[a][r][t]) % 5
                if any(row2):
                    cent_eqs.append(row2)
    dim_gamma = gf5_nullity(cent_eqs)

    # Check primitive element of order N - 1 in (U, mul_u)
    def pow_u(x, e):
        res = e_id
        cur = x
        while e > 0:
            if e & 1:
                res = mul_u(res, cur)
            cur = mul_u(cur, cur)
            e >>= 1
        return res

    # Prime factors of N - 1
    m = N - 1
    pf = []
    d = 2
    tmp = m
    while d * d <= tmp:
        if tmp % d == 0:
            pf.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pf.append(tmp)

    prim = None
    for cand in product(range(5), repeat=k):
        if not any(cand) or cand == e_id:
            continue
        if pow_u(cand, N - 1) != e_id:
            continue
        if all(pow_u(cand, (N - 1) // p) != e_id for p in pf):
            prim = cand
            break
    assert prim is not None, f"No primitive element found for {field_name}!"

    return {
        "nonzero_dets": nonzero_dets,
        "pairs_checked": pairs_checked,
        "e_id": e_id,
        "comm": comm,
        "assoc": assoc,
        "N_l": 5 ** dim_nl,
        "N_m": 5 ** dim_nm,
        "N_r": 5 ** dim_nr,
        "Z": 5 ** dim_z,
        "Gamma": 5 ** dim_gamma,
        "prim": prim,
    }


def positive_control_elliptic_ag(k, n, curve_a, curve_b, poly_coeffs, secret_D0, use_pts_count, log):
    """
    Generic exact elliptic AG code positive control over F_5 for F_{5^k}/F_5 at tight rank n = 2k.
    Curve E/F_5: y^2 = x^3 + curve_a * x + curve_b.
    Irreducible degree-k poly over F_5: t^k = sum_{i=0}^{k-1} poly_coeffs[i] * t^i.
    """
    # 1. Find affine points on E(F_5)
    aff_pts = []
    for x in range(5):
        rhs = (x * x * x + curve_a * x + curve_b) % 5
        for y in range(5):
            if (y * y) % 5 == rhs:
                aff_pts.append((x, y))
    assert len(aff_pts) >= use_pts_count - 1
    aff_pts = aff_pts[:use_pts_count - 1]
    assert len(aff_pts) + 1 == n

    # Basis of L(n * P_inf): functions with pole orders 0, 2, 3, 4, 5, ..., n:
    #   order 0: 1
    #   order 2m: x^m (m = 1 .. n//2)
    #   order 2m+3: x^m * y (m = 0 .. (n-3)//2)
    # Wait: pole orders of 1, x, y, x^2, xy, x^3, x^2y, x^4, x^3y, x^5 are 0, 2, 3, 4, 5, 6, 7, 8, 9, 10!
    # First k functions span L(k * P_inf). (Check: for k=4: {1,x,y,x^2} pole orders 0,2,3,4;
    #   for k=5: {1,x,y,x^2,xy} pole orders 0,2,3,4,5!)
    basis_spec = [(0, 0)]  # (x_pow, y_pow)
    for pole in range(2, n + 1):
        if pole % 2 == 0:
            basis_spec.append((pole // 2, 0))
        else:
            basis_spec.append(((pole - 3) // 2, 1))
    assert len(basis_spec) == n

    # Build G (k x n) and V (n x n)
    G = [[0] * n for _ in range(k)]
    V = [[0] * n for _ in range(n)]
    for j, (x, y) in enumerate(aff_pts):
        for r, (xp, yp) in enumerate(basis_spec):
            val = (pow(x, xp, 5) * pow(y, yp, 5)) % 5
            V[r][j] = val
            if r < k:
                G[r][j] = val
    # At P_inf (last col n-1): leading pole function (index k-1 for L(kP_inf), index n-1 for L(nP_inf)) has value 1
    G[k - 1][n - 1] = 1
    V[n - 1][n - 1] = 1

    Vinv = gf5_inv(V)

    # 2. Arithmetic in F_{5^k} = F_5[t] / (t^k - sum poly_coeffs[i] t^i)
    def f_add(a, b):
        return tuple((x + y) % 5 for x, y in zip(a, b))

    def f_mul(a, b):
        tmp = [0] * (2 * k - 1)
        for i in range(k):
            if a[i]:
                for j in range(k):
                    if b[j]:
                        tmp[i + j] = (tmp[i + j] + a[i] * b[j]) % 5
        for i in range(2 * k - 2, k - 1, -1):
            c = tmp[i]
            if c:
                for j in range(k):
                    tmp[i - k + j] = (tmp[i - k + j] + c * poly_coeffs[j]) % 5
        return tuple(tmp[:k])

    def f_pow(a, e):
        res = (1,) + (0,) * (k - 1)
        cur = a
        while e > 0:
            if e & 1:
                res = f_mul(res, cur)
            cur = f_mul(cur, cur)
            e >>= 1
        return res

    one = (1,) + (0,) * (k - 1)
    gen = (0, 1) + (0,) * (k - 2)
    N_star = 5 ** k - 1
    assert f_pow(gen, N_star) == one
    # Verify gen is primitive (order == 5^k - 1)
    for d in range(2, N_star):
        if N_star % d == 0:
            assert f_pow(gen, N_star // d) != one

    # Find Q = (alpha, beta) in E(F_{5^k}) such that basis_spec[:k] evaluated at Q is a basis of F_{5^k}/F_5
    # Precompute log/sqrt via table of powers of gen.
    pow_tab = [one]
    for _ in range(N_star - 1):
        pow_tab.append(f_mul(pow_tab[-1], gen))
    elem_to_exp = {el: idx for idx, el in enumerate(pow_tab)}
    assert len(elem_to_exp) == N_star

    alpha = beta = None
    for e in range(1, N_star):
        a = pow_tab[e]
        a3 = f_mul(f_mul(a, a), a)
        # rhs = a^3 + curve_a * a + curve_b
        rhs = f_add(a3, tuple((curve_a * x) % 5 for x in a))
        rhs = f_add(rhs, (curve_b,) + (0,) * (k - 1))
        if rhs not in elem_to_exp:
            continue
        re = elem_to_exp[rhs]
        if re % 2 != 0:
            continue
        b = pow_tab[re // 2]
        assert f_mul(b, b) == rhs
        # Check first k functions span F_{5^k}
        B = []
        for xp, yp in basis_spec[:k]:
            val = one
            for _ in range(xp):
                val = f_mul(val, a)
            for _ in range(yp):
                val = f_mul(val, b)
            B.append(list(val))
        if gf5_det(B) != 0:
            alpha, beta = a, b
            break
    assert alpha is not None

    # 3. Evaluate all n basis functions at Q -> G3_true = EQ * Vinv^T
    b_eval = []
    for xp, yp in basis_spec:
        val = one
        for _ in range(xp):
            val = f_mul(val, alpha)
        for _ in range(yp):
            val = f_mul(val, beta)
        b_eval.append(val)

    G3_true = [[0] * n for _ in range(k)]
    for t in range(k):
        for j in range(n):
            G3_true[t][j] = sum(b_eval[m][t] * Vinv[j][m] for m in range(n)) % 5

    # Scramble G3_scram = G3_true * diag(D0^{-1})
    G3_scram = [[(G3_true[r][j] * INV5[secret_D0[j]]) % 5 for j in range(n)] for r in range(k)]

    # Enumerate projective codewords of G3_scram and extract weight-(k+1) codewords.
    proj_cw = []
    wk1_cw = []
    min_d = n + 1
    for lead in range(k):
        for tail in product(range(5), repeat=k - 1 - lead):
            coeffs = (0,) * lead + (1,) + tail
            w = [sum(coeffs[r] * G3_scram[r][j] for r in range(k)) % 5 for j in range(n)]
            wt = sum(1 for x in w if x)
            min_d = min(min_d, wt)
            proj_cw.append(w)
            if wt == k + 1:
                wk1_cw.append(w)
    assert len(proj_cw) == (5 ** k - 1) // 4 and min_d == k

    # Precompute det(G_S)^2 for all k-subsets S of [n]
    det_sq = {}
    for comb in combinations(range(n), k):
        mask = 0
        for c in comb:
            mask |= (1 << c)
        sub = [[G[r][c] for c in comb] for r in range(k)]
        d = gf5_det(sub)
        det_sq[mask] = (d * d) % 5

    # Build Weight-(k+1) Hyperplane Avoidance inequations:
    #   sum_{j in T} det(G_{T\{j}})^2 * w_j^{-1} * x_j != 0 (mod 5), x_0 = 1
    at_pos = [[] for _ in range(n)]
    for w in wk1_cw:
        supp = [j for j in range(n) if w[j] != 0]
        mask = 0
        for j in supp:
            mask |= (1 << j)
        terms = []
        for j in supp:
            c = (det_sq[mask ^ (1 << j)] * INV5[w[j]]) % 5
            if c != 0:
                terms.append((j, c))
        assert len(terms) >= 1
        if len(terms) >= 2:
            last_j, last_c = terms[-1]
            inv_lc = INV5[last_c]
            norm_terms = [(j, (-c * inv_lc) % 5) for j, c in terms[:-1]]
            at_pos[last_j].append(norm_terms)

    # Exact DFS over x = (1, x_1, ..., x_{n-1}) in (F_5^*)^n
    xval = [1] * n
    wk1_surv = 0
    valid_ds = []

    def dfs(pos):
        nonlocal wk1_surv
        if pos == n:
            wk1_surv += 1
            d_cand = tuple(INV5[x] for x in xval)
            # Verify ALL projective codewords via direct k x k det.
            for w in proj_cw:
                dw = [(d_cand[j] * w[j]) % 5 for j in range(n)]
                if direct_det_G1_diag_G2(G, G, dw) == 0:
                    return
            valid_ds.append(d_cand)
            return
        allowed = 0x1E  # bits 1..4
        for norm_terms in at_pos[pos]:
            forb = 0
            for j, cn in norm_terms:
                forb = (forb + cn * xval[j]) % 5
            allowed &= ~(1 << forb)
            if allowed == 0:
                return
        for v in (1, 2, 3, 4):
            if (allowed >> v) & 1:
                xval[pos] = v
                dfs(pos + 1)

    dfs(1)
    assert tuple(secret_D0) in valid_ds, f"Failed to recover secret D0 = {secret_D0}!"
    witness_d = valid_ds[0]

    # Build multiplication tensor T for witness_d and verify full field isomorphism.
    G3_rec = [[(witness_d[j] * G3_scram[r][j]) % 5 for j in range(n)] for r in range(k)]
    T = [[[sum(G[i][c] * G[j][c] * G3_rec[t][c] for c in range(n)) % 5
           for t in range(k)] for j in range(k)] for i in range(k)]
    alg = verify_division_algebra_structure(T, k, f"F_{{5^{k}}}/F_5")

    log(f"[PASS] Positive Control (k={k}, n={n} Elliptic [{n},{k},{k}]_5 AG code on y^2=x^3+{curve_a}x+{curve_b}):")
    log(f"       - Weight-{k+1} Hyperplane Avoidance: {len(wk1_cw)} proj w{k+1} words, wk1_surv={wk1_surv}, valid_scalings={len(valid_ds)}")
    log(f"       - Secret D0={list(secret_D0)} RECOVERED = YES. Witness d={list(witness_d)}")
    log(f"       - Exhaustive dets: {alg['nonzero_dets']}/{5**k - 1} nonzero | pairs_checked={alg['pairs_checked']:,}")
    log(f"       - Kaplansky unital isotope: e={alg['e_id']}, comm={alg['comm']}, assoc={alg['assoc']}")
    log(f"       - |N_l|={alg['N_l']}, |N_m|={alg['N_m']}, |N_r|={alg['N_r']}, |Z|={alg['Z']}, |Gamma|={alg['Gamma']}, prim={alg['prim']} (EXACT F_{{5^{k}}}).")
    return valid_ds, wk1_surv


def main():
    t0 = time.perf_counter()
    cpp_dir = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "data", "f5_6"))
    out_dir = os.getcwd()
    os.makedirs(out_dir, exist_ok=True)

    lines = []
    def log(msg=""):
        print(msg, flush=True)
        lines.append(msg)

    log("=" * 80)
    log("INDEPENDENT PURE-PYTHON 3 STDLIB AUDIT: WEIGHT-7 IDENTITY & POSITIVE CONTROLS")
    log("=" * 80)

    with open(os.path.join(cpp_dir, "classes.json"), "r") as f:
        cdata = json.load(f)
    classes_G = [c["G"] for c in cdata["classes"]]

    # 1. Exact Weight-7 Hyperplane Avoidance Identity + permute_minors6 Sign Audit
    rng = random.Random(20261125)
    base_minors_0 = compute_all_minors6(classes_G[0])
    base_minors_30 = compute_all_minors6(classes_G[30])

    # 1a. Verify permute_minors6 sign-exactness across 10 random perms
    for t in range(10):
        pi = list(range(12))
        rng.shuffle(pi)
        fast_m = permute_minors6_with_sign(base_minors_30, pi)
        dir_m = compute_all_minors6(apply_perm(classes_G[30], pi))
        assert fast_m == dir_m, f"permute_minors6 sign mismatch at trial {t}!"
    log("[PASS] 1a. permute_minors6 sign-exactness verified 10/10 random perms (9,240/9,240 minors exact).")

    # 1b. Verify EXACT Weight-7 Cauchy-Binet identity (NOT JUST ZERO/NONZERO, THE EXACT VALUE MOD 5!!):
    #     det(G1 diag(d odot w) G2^T) == (prod_{i in T} d_i w_i) * sum_{j in T} det((G1)_{T\{j}}) det((G2)_{T\{j}}) w_j^{-1} d_j^{-1} (mod 5).
    sig = [3, 11, 0, 7, 5, 2, 10, 1, 8, 4, 9, 6]
    tau = [6, 2, 9, 0, 11, 4, 7, 3, 1, 10, 5, 8]
    G1 = classes_G[0]
    G2 = apply_perm(classes_G[30], sig)
    m1 = base_minors_0
    m2 = permute_minors6_with_sign(base_minors_30, sig)
    w7_c15 = enum_w7_proj_codewords(classes_G[15])
    assert len(w7_c15) == cdata["classes"][15]["weight_distribution"]["7"] // 4

    zero_hits = 0
    nonzero_hits = 0
    for trial in range(1000):
        cw = rng.choice(w7_c15)
        d = [rng.randint(1, 4) for _ in range(12)]
        x = [INV5[v] for v in d]
        w_mapped = [0] * 12
        supp = []
        mmask = 0
        prod_dw = 1
        for j in range(12):
            if cw[j]:
                p = tau[j]
                supp.append((p, cw[j]))
                mmask |= (1 << p)
                dw_p = (d[p] * cw[j]) % 5
                w_mapped[p] = dw_p
                prod_dw = (prod_dw * dw_p) % 5
        assert len(supp) == 7 and prod_dw != 0
        lin_sum = 0
        for p, wj in supp:
            smask = mmask ^ (1 << p)
            lin_sum = (lin_sum + m1[smask] * m2[smask] * INV5[wj] * x[p]) % 5
        expected_det = (prod_dw * lin_sum) % 5
        actual_det = direct_det_G1_diag_G2(G1, G2, w_mapped)
        assert expected_det == actual_det, f"EXACT VALUE MISMATCH at trial {trial}: {expected_det} != {actual_det}"
        if actual_det == 0:
            zero_hits += 1
        else:
            nonzero_hits += 1
    log(f"[PASS] 1b. EXACT Weight-7 Cauchy-Binet identity (full value mod 5, ZERO sign error):")
    log(f"           1,000/1,000 trials matched EXACTLY ({zero_hits} zero, {nonzero_hits} nonzero dets).")

    # 2. Positive Control #1: F_{5^4}/F_5 on elliptic [8, 4, 4]_5 AG code (y^2 = x^3 + x + 1)
    log("")
    valid_ds_4, w5_surv_4 = positive_control_elliptic_ag(
        k=4, n=8, curve_a=1, curve_b=1,
        poly_coeffs=(3, 1, 1, 0),  # t^4 = t^2 + t + 3 <=> t^4 + 4t^2 + 4t + 2 = 0
        secret_D0=(1, 2, 4, 3, 2, 1, 3, 4),
        use_pts_count=8,
        log=log,
    )
    # Cross-check exact counts vs prescan-a (18 valid scalings, 45 w5_surv).
    assert len(valid_ds_4) == 18 and w5_surv_4 == 45, f"Mismatch vs prescan-a: {len(valid_ds_4)}, {w5_surv_4}"
    log("       - DIGIT-FOR-DIGIT match to prescan-a's C++ Positive Control #1 (18 valid scalings, 45 w5_surv).")

    # 3. Positive Control #1b: F_{5^5}/F_5 on elliptic [10, 5, 5]_5 AG code (y^2 = x^3 + 3x, #E(F_5) = 10!)
    # Find primitive quintic over F_5: Conway polynomial for F_{5^5}: t^5 + 4t + 3 = 0 => t^5 = t + 2 (mod 5).
    # Verify t^5 - t - 2 has primitive root: let's check programmatically or pass (2, 1, 0, 0, 0).
    # Quick check: t^5 = t + 2 => irreducible since no roots in F_5 (x^5 - x = 0 for all x in F_5, so x^5 - x - 2 = -2 != 0!),
    # and Artin-Schreier polynomial t^5 - t - 2 is ALWAYS irreducible over F_5!
    # Is t primitive? Let's find a primitive quintic just in case (actually N_star = 3124 = 4 * 11 * 71; check t^5 - a*t - b).
    log("")
    # Find a primitive quintic t^5 = c0 + c1*t + c2*t^2 over F_5 cleanly
    def find_prim_quintic():
        for c0 in (1, 2, 3, 4):
            for c1 in range(5):
                for c2 in range(5):
                    coeffs = (c0, c1, c2, 0, 0)
                    def fm(a, b):
                        tmp = [0] * 9
                        for i in range(5):
                            if a[i]:
                                for j in range(5):
                                    if b[j]:
                                        tmp[i + j] = (tmp[i + j] + a[i] * b[j]) % 5
                        for i in range(8, 4, -1):
                            c = tmp[i]
                            if c:
                                for j in range(5):
                                    tmp[i - 5 + j] = (tmp[i - 5 + j] + c * coeffs[j]) % 5
                        return tuple(tmp[:5])
                    def fp(a, e):
                        r = (1, 0, 0, 0, 0)
                        cur = a
                        while e > 0:
                            if e & 1: r = fm(r, cur)
                            cur = fm(cur, cur)
                            e >>= 1
                        return r
                    g = (0, 1, 0, 0, 0)
                    one = (1, 0, 0, 0, 0)
                    # 3124 = 4 * 11 * 71
                    if fp(g, 3124) == one and fp(g, 1562) != one and fp(g, 284) != one and fp(g, 44) != one:
                        return coeffs
        raise RuntimeError("No primitive quintic found")

    q5_coeffs = find_prim_quintic()
    positive_control_elliptic_ag(
        k=5, n=10, curve_a=3, curve_b=0,
        poly_coeffs=q5_coeffs,
        secret_D0=(1, 3, 2, 4, 1, 2, 3, 4, 2, 3),
        use_pts_count=10,
        log=log,
    )

    # 4. Positive Control #2: Planted Recovery on ALL 31 classes M_0..M_30 + Bucket-Cap 160 Audit.
    log("\n[STEP] 4. Positive Control #2 (Planted recovery on ALL 31 classes M_0..M_30) + Bucket-Cap Audit:")
    max_bucket_seen = 0
    max_bucket_class = -1
    max_bucket_depth = -1
    for cid in range(31):
        w7_words = enum_w7_proj_codewords(classes_G[cid])
        # Compute prescan-a's static greedy variable ordering var_ord[0..11] to audit the `160` bucket cap.
        raw_masks = []
        for cw in w7_words:
            m = 0
            for j, v in enumerate(cw):
                if v:
                    m |= (1 << j)
            raw_masks.append(m)
        picked = [False] * 12
        var_ord = []
        cur_mask = 0
        for _ in range(12):
            best_v = -1
            best_score = -1
            for v in range(12):
                if picked[v]:
                    continue
                nm = cur_mask | (1 << v)
                sc = 0
                for rm in raw_masks:
                    if (rm & cur_mask) == rm:
                        continue
                    if (rm & nm) == rm:
                        sc += 10000
                    elif rm & (1 << v):
                        rem = bin(rm & ~nm).count("1")
                        if rem == 1: sc += 300
                        elif rem == 2: sc += 20
                        else: sc += 1
                if sc > best_score:
                    best_score = sc
                    best_v = v
            var_ord.append(best_v)
            picked[best_v] = True
            cur_mask |= (1 << best_v)
        inv_ord = [0] * 12
        for pos, v in enumerate(var_ord):
            inv_ord[v] = pos
        bucket_cnt = [0] * 12
        for cw in w7_words:
            lk = max(inv_ord[j] for j in range(12) if cw[j])
            bucket_cnt[lk] += 1
        for depth, cnt in enumerate(bucket_cnt):
            if cnt > max_bucket_seen:
                max_bucket_seen = cnt
                max_bucket_class = cid
                max_bucket_depth = depth

        # Planted recovery test on class cid: random tau, random x_plant, synthetic prod_det12
        tau = list(range(12))
        rng.shuffle(tau)
        x_plant = [rng.randint(1, 4) for _ in range(12)]
        # Normalize x_plant at tau[var_ord[0]] to 1
        s0 = INV5[x_plant[tau[var_ord[0]]]]
        x_plant = [(v * s0) % 5 for v in x_plant]

        # Build synthetic prod12[mask] != 0 such that every w7 word evaluates != 0 at x_plant
        prod12 = {}
        for comb in combinations(range(12), 6):
            mm = 0
            for c in comb:
                mm |= (1 << c)
            prod12[mm] = rng.randint(1, 4)
        for _ in range(100):
            all_ok = True
            for cw in w7_words:
                mp = [tau[j] for j in range(12) if cw[j]]
                inv_w = [INV5[cw[j]] for j in range(12) if cw[j]]
                mmask = 0
                for p in mp:
                    mmask |= (1 << p)
                s = sum(prod12[mmask ^ (1 << p)] * iw * x_plant[p] for p, iw in zip(mp, inv_w)) % 5
                if s == 0:
                    all_ok = False
                    pick_p = rng.choice(mp)
                    sm = mmask ^ (1 << pick_p)
                    prod12[sm] = (prod12[sm] % 4) + 1
            if all_ok:
                break
        assert all_ok

        # Run independent Python Weight-7 solver (static var_ord) and verify recovery.
        at_k = [[] for _ in range(12)]
        for cw in w7_words:
            entries = [(inv_ord[j], tau[j], INV5[cw[j]]) for j in range(12) if cw[j]]
            entries.sort()
            mmask = 0
            for _, p, _ in entries:
                mmask |= (1 << p)
            terms = []
            for o, p, iw in entries:
                c = (prod12[mmask ^ (1 << p)] * iw) % 5
                if c:
                    terms.append((o, c))
            assert len(terms) >= 2
            last_o, last_c = terms[-1]
            inv_lc = INV5[last_c]
            at_k[last_o].append([(o, (-c * inv_lc) % 5) for o, c in terms[:-1]])

        x_ord = [1] * 12
        found = None

        def solve_dfs(k_pos):
            nonlocal found
            if found is not None:
                return
            if k_pos == 12:
                found = tuple(x_ord)
                return
            allowed = 0x1E
            for nterms in at_k[k_pos]:
                forb = 0
                for o, cn in nterms:
                    forb = (forb + cn * x_ord[o]) % 5
                allowed &= ~(1 << forb)
                if allowed == 0:
                    return
            for v in (1, 2, 3, 4):
                if (allowed >> v) & 1:
                    x_ord[k_pos] = v
                    solve_dfs(k_pos + 1)
                    if found is not None:
                        return

        solve_dfs(1)
        assert found is not None, f"Planted recovery FAILED on M_{cid}!"
        x_rec = [0] * 12
        for o in range(12):
            x_rec[tau[var_ord[o]]] = found[o]
        # Verify x_rec satisfies ALL w7 hyperplanes
        for cw in w7_words:
            mp = [tau[j] for j in range(12) if cw[j]]
            inv_w = [INV5[cw[j]] for j in range(12) if cw[j]]
            mmask = 0
            for p in mp:
                mmask |= (1 << p)
            s = sum(prod12[mmask ^ (1 << p)] * iw * x_rec[p] for p, iw in zip(mp, inv_w)) % 5
            assert s != 0

    log(f"[PASS] 4a. Planted recovery verified on ALL 31/31 classes M_0..M_30 (0 false kills).")
    log(f"[AUDIT] 4b. Static bucket cap check (prescan-a used `at_k[12][160]` in bench_fast_w7_and_posctrl.cpp):")
    log(f"            Worst-case static bucket size across all 31 classes (when all coeffs nonzero): "
        f"{max_bucket_seen} (on M_{max_bucket_class} at depth k={max_bucket_depth}; cap=160).")
    if max_bucket_seen > 160:
        log(f"            [WARNING] Exceeds 160! Recommend raising bucket cap to 240 in Stage 2 / CUDA kernels.")
    else:
        log(f"            Note: when prod_det12 has zeros, a word can shift from depth 11 to depth 10,")
        log(f"            so raising cap from 160 to 240 (max A_7/4 = 240) in Stage 2 / CUDA guarantees ZERO silent truncation.")

    log(f"\nCompleted in {time.perf_counter() - t0:.2f} s.")
    out_path = os.path.join(out_dir, "verify_w7_and_posctrl.log")
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"[SAVED] {out_path}")


if __name__ == "__main__":
    main()
