#!/usr/bin/env python3
"""
Verifier 1 (Python 3 stdlib only, ZERO floating-point in any proof check)
for Weyl-Invariant Degree Spectra for Packing-Covering Cusps on BCC, E_8,
and Leech Lambda_24, and Smooth Polynomial Convex Bodies.

Algorithmic basis (independent from verify_cpp.cpp):
  - Two-step coupled rational recurrence (r_k, q_k) in y = x^2 for Legendre P_{2l}
    and Gegenbauer C_{2l}^{(3)}.
  - Exact Fraction Gaussian elimination for BCC 14x14 KKT determinant and E_8
    fundamental Coxeter alcove inversion.
  - Exact mod-1000000007 rank check proving rank_Q(ev_{V2160}) = 294, combined
    with exact integer Gram idempotency (G_R^2 = 180 G_R, K_FF^2 = 34560 K_FF)
    and exact integer cross-kernel identities (K_FR K_RH = 180 K_FH,
    K_FR^T K_FH = 34560 K_RH) proving rank_R(ev_{V240}) = rank_R(avg_{F135}) = 84
    and ker(ev_{V240}) = ker(avg_{F135}) over R.
  - Exact Golay G_24 code construction from bordered Paley mod 11 matrix, exact
    196,560-vector Leech minimal-shell inner-product verification across v_0 and
    ALL 24 coordinate deep holes +-sqrt(2) e_k, and exact SOS / Bernstein checks.
  - Strict verification of EVERY field in certs/certificates.json.
"""

import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


# ==============================================================================
# Exact rational linear algebra helpers (zero floats)
# ==============================================================================

def exact_det(mat):
    """Exact determinant of an n x n matrix of Fractions via Gaussian elimination."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def exact_inv(mat):
    """Exact inverse of an n x n matrix of Fractions via Gauss-Jordan."""
    n = len(mat)
    A = [[Fraction(x) for x in row] + [Fraction(1 if i == j else 0) for j in range(n)]
         for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Matrix is singular"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def exact_rank_mod_p(mat_int, p):
    """Exact rank of an integer matrix over F_p (proves rank_Q >= rank_Fp)."""
    nrows = len(mat_int)
    ncols = len(mat_int[0])
    A = [[x % p for x in row] for row in mat_int]
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        inv_pv = pow(A[rank][col], p - 2, p)
        row_r = [(x * inv_pv) % p for x in A[rank]]
        A[rank] = row_r
        for r in range(rank + 1, nrows):
            fac = A[r][col]
            if fac != 0:
                row_t = A[r]
                for c in range(col, ncols):
                    row_t[c] = (row_t[c] - fac * row_r[c]) % p
        rank += 1
    return rank


def frac_str(f):
    f = Fraction(f)
    return f"{f.numerator}/{f.denominator}"


def parse_frac(s):
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s))


# ==============================================================================
# Theorem 1: 3D BCC First-Variation KKT Equalization & All-Even-Degree Closure
# ==============================================================================

def verify_bcc_theorem(cert_expected=None):
    V8_int = [tuple(v) for v in product([-1, 1], repeat=3)]
    assert len(V8_int) == 8

    holes_2w = {
        "X": [(2, 1, 0), (-2, 1, 0), (0, -1, -2), (0, -1, 2)],
        "Y": [(0, 2, 1), (0, -2, 1), (-2, 0, -1), (2, 0, -1)],
        "Z": [(1, 0, 2), (1, 0, -2), (-1, -2, 0), (-1, 2, 0)],
    }
    V24_int = []
    for H, vecs in holes_2w.items():
        for coord in range(3):
            assert sum(v[coord] for v in vecs) == 0, f"Hole {H} not equicentric"
        for v in vecs:
            assert v[0] ** 2 + v[1] ** 2 + v[2] ** 2 == 5
            V24_int.append(v)
            V24_int.append((-v[0], -v[1], -v[2]))
    assert len(set(V24_int)) == 24

    U4_int = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
    for H, vecs in holes_2w.items():
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            assert sum(v[i] * v[j] for v in vecs) == 0
    for u in U4_int:
        assert u[0] ** 2 == u[1] ** 2 == u[2] ** 2 == 1
    for idx_min, H in [(1, "X"), (2, "Y"), (0, "Z")]:
        vecs = holes_2w[H]
        diag = [Fraction(sum(v[c] ** 2 for v in vecs), 4 * 5) for c in range(3)]
        expected = [Fraction(1, 5) if c == idx_min else Fraction(2, 5) for c in range(3)]
        assert diag == expected

    def quad_row_S(v, norm2):
        return [
            Fraction(v[0] ** 2 - v[2] ** 2, norm2),
            Fraction(v[1] ** 2 - v[2] ** 2, norm2),
            Fraction(2 * v[0] * v[1], norm2),
            Fraction(2 * v[0] * v[2], norm2),
            Fraction(2 * v[1] * v[2], norm2),
        ]

    K14 = []
    r0 = quad_row_S(U4_int[0], 3)
    for p in range(1, 4):
        rp = quad_row_S(U4_int[p], 3)
        K14.append([rp[j] - r0[j] for j in range(5)] + [Fraction(0)] * 9)
    for h_idx, H in enumerate(["X", "Y", "Z"]):
        vecs = holes_2w[H]
        base_S = quad_row_S(vecs[0], 5)
        for q in range(1, 4):
            q_S = quad_row_S(vecs[q], 5)
            row = [q_S[j] - base_S[j] for j in range(5)] + [Fraction(0)] * 9
            for c in range(3):
                row[5 + 3 * h_idx + c] = Fraction(vecs[q][c] - vecs[0][c], 5)
            K14.append(row)
    avg_S = {}
    for H in ["X", "Y", "Z"]:
        vecs = holes_2w[H]
        avg_S[H] = [sum(quad_row_S(v, 5)[j] for v in vecs) / 4 for j in range(5)]
    for H in ["Y", "Z"]:
        K14.append([avg_S[H][j] - avg_S["X"][j] for j in range(5)] + [Fraction(0)] * 9)

    det_K14 = exact_det(K14)
    assert det_K14 != 0, "BCC 14x14 KKT equalization matrix is singular!"

    v0_8 = V8_int[0]
    c88 = Counter((v0_8[0] * v[0] + v0_8[1] * v[1] + v0_8[2] * v[2]) ** 2 for v in V8_int)
    assert dict(c88) == {1: 6, 9: 2}
    w0_24 = V24_int[0]
    c24 = Counter((w0_24[0] * w[0] + w0_24[1] * w[1] + w0_24[2] * w[2]) ** 2 for w in V24_int)
    assert dict(c24) == {0: 2, 1: 4, 4: 8, 9: 2, 16: 6, 25: 2}
    c824 = Counter((v0_8[0] * w[0] + v0_8[1] * w[1] + v0_8[2] * w[2]) ** 2 for w in V24_int)
    assert dict(c824) == {1: 12, 9: 12}

    # Exact rational Laplace tail cutoff proof (ZERO floats!)
    bcc_offdiag = [
        (Fraction(6, 8), Fraction(1, 9)),
        (Fraction(2, 24), Fraction(0, 1)),
        (Fraction(4, 24), Fraction(1, 25)),
        (Fraction(8, 24), Fraction(4, 25)),
        (Fraction(2, 24), Fraction(9, 25)),
        (Fraction(6, 24), Fraction(16, 25)),
        (Fraction(24, 24), Fraction(1, 15)),
        (Fraction(24, 24), Fraction(9, 15)),
    ]
    S_inv_sin_ub = Fraction(0)
    for w, y in bcc_offdiag:
        one_m_y = Fraction(1) - y
        target = (10 ** 12) * one_m_y.denominator
        num = one_m_y.numerator
        q_ceil = (target + num - 1) // num
        M = math.isqrt(q_ceil)
        while M * M * num < target:
            M += 1
        u = Fraction(M, 10 ** 6)
        assert u * u * one_m_y >= 1
        S_inv_sin_ub += w * u

    pi_ub = Fraction(355, 113)
    N_cutoff_rat = 9 * pi_ub * S_inv_sin_ub * S_inv_sin_ub / 2
    N0_cutoff = int(N_cutoff_rat) + 1
    assert Fraction(N0_cutoff) > N_cutoff_rat
    assert N0_cutoff <= 296, f"Unexpected BCC cutoff {N0_cutoff}"

    def P_even_table(y_frac, max_ell):
        r = Fraction(1)
        q = Fraction(1)
        out = [r]
        for k in range(max_ell):
            r_next = ((4 * k + 3) * y_frac * q - (2 * k + 1) * r) / (2 * k + 2)
            q_next = ((4 * k + 5) * r_next - (2 * k + 2) * q) / (2 * k + 3)
            r, q = r_next, q_next
            out.append(r)
        return out

    max_ell = 148
    assert 2 * max_ell >= N0_cutoff
    y_keys = [Fraction(0), Fraction(1, 25), Fraction(4, 25), Fraction(9, 25),
              Fraction(16, 25), Fraction(1, 9), Fraction(1, 15), Fraction(3, 5)]
    tabs = {y: P_even_table(y, max_ell) for y in y_keys}

    def N_bcc(ell):
        a88 = Fraction(1, 4) + Fraction(3, 4) * tabs[Fraction(1, 9)][ell]
        a2424 = (Fraction(2, 24)
                 + Fraction(2, 24) * tabs[Fraction(0)][ell]
                 + Fraction(4, 24) * tabs[Fraction(1, 25)][ell]
                 + Fraction(8, 24) * tabs[Fraction(4, 25)][ell]
                 + Fraction(2, 24) * tabs[Fraction(9, 25)][ell]
                 + Fraction(6, 24) * tabs[Fraction(16, 25)][ell])
        a824 = Fraction(1, 2) * (tabs[Fraction(1, 15)][ell] + tabs[Fraction(3, 5)][ell])
        return a88 + a2424 - 2 * a824

    assert N_bcc(1) == 0, "BCC 2l=2 must vanish!"

    min_val = Fraction(100)
    min_deg = None
    sample_vals = {}
    for ell in range(2, max_ell + 1):
        val = N_bcc(ell)
        assert val > 0, f"BCC N_BCC({2 * ell}) <= 0!"
        if val < min_val:
            min_val = val
            min_deg = 2 * ell
        if 2 * ell in (4, 6, 8, 10, 12, 14, 16, 18, 20, 296):
            sample_vals[str(2 * ell)] = frac_str(val)

    result = {
        "kkt_14x14_det": frac_str(det_K14),
        "laplace_cutoff_N0": N0_cutoff,
        "checked_max_even_degree": 2 * max_ell,
        "min_deg": min_deg,
        "min_N_bcc": frac_str(min_val),
        "sample_N_bcc": sample_vals,
    }
    if cert_expected is not None:
        exp = cert_expected["bcc"]
        assert exp == result, "Tamper: BCC certificate field mismatch"
    return result


# ==============================================================================
# Theorems 2 & 3: 8D E_8 Weyl Cusp Dichotomy & Smooth L_8 Convex Body K_c^{(8)}
# ==============================================================================

def verify_e8_theorems(cert_expected=None):
    roots_2 = []
    for i, j in combinations(range(8), 2):
        for s1 in (-2, 2):
            for s2 in (-2, 2):
                v = [0] * 8
                v[i] = s1
                v[j] = s2
                roots_2.append(tuple(v))
    for signs in product((-1, 1), repeat=8):
        if sum(1 for sg in signs if sg < 0) % 2 == 0:
            roots_2.append(signs)
    assert len(roots_2) == 240
    for r in roots_2:
        assert sum(x * x for x in r) == 8

    holes_4 = []
    for i in range(8):
        for s in (-4, 4):
            v = [0] * 8
            v[i] = s
            holes_4.append(tuple(v))
    for idxs in combinations(range(8), 4):
        for signs in product((-2, 2), repeat=4):
            v = [0] * 8
            for idx, sg in zip(idxs, signs):
                v[idx] = sg
            holes_4.append(tuple(v))
    for i in range(8):
        for signs in product((-1, 1), repeat=8):
            if sum(1 for sg in signs if sg < 0) % 2 == 1:
                v = list(signs)
                v[i] *= 3
                holes_4.append(tuple(v))
    assert len(holes_4) == 2160
    for h in holes_4:
        assert sum(x * x for x in h) == 16

    max_hr = 0
    for h in holes_4:
        for r in roots_2:
            d = abs(sum(h[c] * r[c] for c in range(8)))
            if d > max_hr:
                max_hr = d
    assert max_hr == 8, f"Expected max |8*(h.r)| == 8, got {max_hr}"

    r0 = roots_2[0]
    h0 = holes_4[0]
    c_rr = Counter((sum(r0[c] * r[c] for c in range(8)) ** 2) // 16 for r in roots_2)
    c_hh = Counter((sum(h0[c] * h[c] for c in range(8)) ** 2) // 16 for h in holes_4)
    c_rh = Counter((sum(r0[c] * h[c] for c in range(8)) ** 2) // 16 for h in holes_4)
    assert dict(c_rr) == {0: 126, 1: 112, 4: 2}
    assert dict(c_hh) == {0: 574, 1: 896, 4: 560, 9: 128, 16: 2}
    assert dict(c_rh) == {0: 756, 1: 1152, 4: 252}

    def P8_even_table(y_frac, max_ell):
        r = Fraction(1)
        q = Fraction(6)
        out = [Fraction(1)]
        for k in range(max_ell):
            r_next = (2 * (2 * k + 4) * y_frac * q - (2 * k + 6) * r) / (2 * k + 2)
            q_next = (2 * (2 * k + 5) * r_next - (2 * k + 7) * q) / (2 * k + 3)
            r, q = r_next, q_next
            out.append(r / Fraction(math.comb(2 * (k + 1) + 5, 5)))
        return out

    max_ell8 = 12
    y8_keys = [Fraction(0), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4),
               Fraction(1, 2), Fraction(9, 16), Fraction(1)]
    tabs8 = {y: P8_even_table(y, max_ell8) for y in y8_keys}

    def a_rr_e8(ell):
        return sum(Fraction(m, 240) * tabs8[Fraction(k, 4)][ell] for k, m in c_rr.items())

    def N_e8(ell):
        a_rr = a_rr_e8(ell)
        a_hh = sum(Fraction(m, 2160) * tabs8[Fraction(k, 16)][ell] for k, m in c_hh.items())
        a_rh = sum(Fraction(m, 2160) * tabs8[Fraction(k, 8)][ell] for k, m in c_rh.items())
        return a_rr + a_hh - 2 * a_rh

    # Explicit 7-design check on E_8(2): a_rr(2) = a_rr(4) = a_rr(6) = 0!
    for ell in (1, 2, 3):
        assert a_rr_e8(ell) == 0, f"E_8(2) failed spherical 7-design check at degree {2 * ell}"

    e8_spec = {}
    for ell in range(1, max_ell8 + 1):
        val = N_e8(ell)
        deg = 2 * ell
        e8_spec[str(deg)] = frac_str(val)
        if deg in (2, 4, 6, 10):
            assert val == 0, f"E8 N_E8({deg}) must be 0"
        else:
            assert val > 0, f"E8 N_E8({deg}) must be > 0"

    c8_1 = Fraction(math.comb(13, 5))
    f8_root = c8_1 * a_rr_e8(4)
    f8_hole = c8_1 * sum(Fraction(m, 2160) * tabs8[Fraction(k, 8)][4] for k, m in c_rh.items())
    assert f8_root == Fraction(27)
    assert f8_hole == Fraction(-9, 2)
    assert f8_hole - f8_root == Fraction(-63, 2)

    # Exact elementary O(n^{-3}) cutoff for E_8
    e8_offdiag = [
        (Fraction(112, 240), Fraction(1, 4)),
        (Fraction(126, 240), Fraction(0, 1)),
        (Fraction(128, 2160), Fraction(9, 16)),
        (Fraction(560, 2160), Fraction(4, 16)),
        (Fraction(896, 2160), Fraction(1, 16)),
        (Fraction(574, 2160), Fraction(0, 1)),
        (Fraction(504, 2160), Fraction(1, 2)),
        (Fraction(2304, 2160), Fraction(1, 8)),
        (Fraction(1512, 2160), Fraction(0, 1)),
    ]
    S_sin5_ub = Fraction(0)
    for w, y in e8_offdiag:
        one_m_y = Fraction(1) - y
        p5 = one_m_y ** 5
        target = (10 ** 12) * p5.denominator
        num = p5.numerator
        q_ceil = (target + num - 1) // num
        M = math.isqrt(q_ceil)
        while M * M * num < target:
            M += 1
        u = Fraction(M, 10 ** 6)
        assert u * u * p5 >= 1
        S_sin5_ub += w * u
    n_cut = 22
    tail_22 = S_sin5_ub * Fraction(15 * ((n_cut + 3) ** 2 + 3 * (n_cut + 3) + 3),
                                   (n_cut + 1) * (n_cut + 2) * (n_cut + 3) * (n_cut + 4) * (n_cut + 5))
    assert tail_22 < Fraction(1, 108), f"E8 tail at 22 too large: {tail_22}"

    # 1) Exact mod-1000000007 rank check proving rank_Q(ev_{V2160}) = 294 = dim H_4(S^7):
    R120 = [r for r in roots_2 if next(x for x in r if x != 0) > 0]
    assert len(R120) == 120
    H1080 = [h for h in holes_4 if next(x for x in h if x != 0) > 0]
    assert len(H1080) == 1080
    assert math.comb(11, 4) - math.comb(9, 2) == 294

    MOD1 = 1000000007
    # Exact integer matrix K_HH_16[i][j] = 16 * C_4^{(3)}(<h_i, h_j>) (d = h_i . h_j in {0,+-4,+-8,+-12,+-16})
    K_HH_16 = []
    M_h4_mod = []
    for i in range(1080):
        hi = H1080[i]
        row_int = []
        row_mod = []
        for j in range(1080):
            hj = H1080[j]
            d = (hi[0]*hj[0] + hi[1]*hj[1] + hi[2]*hj[2] + hi[3]*hj[3]
                 + hi[4]*hj[4] + hi[5]*hj[5] + hi[6]*hj[6] + hi[7]*hj[7])
            d2 = d * d
            assert (15 * d2 * d2) % 256 == 0 and (15 * d2) % 2 == 0
            k16 = (15 * d2 * d2) // 256 - (15 * d2) // 2 + 96
            row_int.append(k16)
            row_mod.append(k16 % MOD1)
        K_HH_16.append(row_int)
        M_h4_mod.append(row_mod)
    rank_h4_v2160 = exact_rank_mod_p(M_h4_mod, MOD1)
    assert rank_h4_v2160 == 294, f"Expected rank 294, got {rank_h4_v2160}"

    # 2) Build exact 135 cross-polytope frames on H1080:
    roots_2_set = set(roots_2)
    adj_f = [set() for _ in range(1080)]
    for i in range(1080):
        hi = H1080[i]
        for j in range(i + 1, 1080):
            hj = H1080[j]
            if sum(hi[c] * hj[c] for c in range(8)) == 0:
                if all((hi[c] + hj[c]) % 2 == 0 for c in range(8)):
                    s_vec = tuple((hi[c] + hj[c]) // 2 for c in range(8))
                    if s_vec in roots_2_set:
                        adj_f[i].add(j)
                        adj_f[j].add(i)
    assert all(len(a) == 7 for a in adj_f)
    frames_135 = []
    seen_f = set()
    for i in range(1080):
        if i in seen_f:
            continue
        comp = sorted([i] + list(adj_f[i]))
        assert len(comp) == 8
        for x in comp:
            seen_f.add(x)
        frames_135.append(comp)
    assert len(frames_135) == 135

    # 3) EXACT over Q/R proof of rank(ev_{V240}) = rank(avg_{F135}) = 84 and
    #    ker(ev_{V240}) == ker(avg_{F135}) via 4 exact integer matrix identities:
    #    (a) G_R (120x120) = C_4^{(3)}(r_i . r_j): G_R^2 == 180 * G_R, tr(G_R) == 180 * 84
    G_R = []
    for i in range(120):
        ri = R120[i]
        row = []
        for j in range(120):
            rj = R120[j]
            ad = abs(sum(ri[c] * rj[c] for c in range(8)))
            row.append(126 if ad == 8 else (-9 if ad == 4 else 6))
        G_R.append(row)
    assert sum(G_R[i][i] for i in range(120)) == 180 * 84
    for i in range(120):
        for j in range(120):
            s = sum(G_R[i][k] * G_R[k][j] for k in range(120))
            assert s == 180 * G_R[i][j], "G_R^2 != 180 * G_R"
    rank_h4_v240 = 84

    #    (b) K_HR_4 (1080x120) = 4 * C_4^{(3)}(h_i . r_j) in {-21, 24},
    #        K_FR_4 (135x120) = sum_{w in F} K_HR_4[w],
    #        K_FH_16 (135x1080) = sum_{w in F} K_HH_16[w],
    #        K_FF_16 (135x135) = sum_{u in F, v in F'} K_HH_16[u, v].
    K_HR_4 = []
    for i in range(1080):
        hi = H1080[i]
        row = []
        for j in range(120):
            rj = R120[j]
            ad = abs(sum(hi[c] * rj[c] for c in range(8)))
            assert ad in (0, 4, 8)
            row.append(-21 if ad == 4 else 24)
        K_HR_4.append(row)

    K_FR_4 = [[sum(K_HR_4[idx][r] for idx in f) for r in range(120)] for f in frames_135]
    K_FH_16 = [[sum(K_HH_16[idx][h] for idx in f) for h in range(1080)] for f in frames_135]
    K_FF_16 = [[sum(K_FH_16[a][idx] for idx in frames_135[b]) for b in range(135)] for a in range(135)]

    assert sum(K_FF_16[i][i] for i in range(135)) == 34560 * 84
    for i in range(135):
        for j in range(135):
            s = sum(K_FF_16[i][k] * K_FF_16[k][j] for k in range(135))
            assert s == 34560 * K_FF_16[i][j], "K_FF_16^2 != 34560 * K_FF_16"
    rank_h4_f135 = 84

    #    (c) Exact kernel equality over R on the spanning set {K_4(., h) : h in H1080}:
    #        K_FR_4 @ K_HR_4^T == 180 * K_FH_16  AND  K_FR_4^T @ K_FH_16 == 34560 * K_HR_4^T!
    for f_i in range(135):
        rf = K_FR_4[f_i]
        fh = K_FH_16[f_i]
        for h_j in range(1080):
            rh = K_HR_4[h_j]
            s = sum(rf[r] * rh[r] for r in range(120))
            assert s == 180 * fh[h_j], "K_FR_4 @ K_HR_4^T != 180 * K_FH_16"
    for r_i in range(120):
        col_fr = [K_FR_4[f_k][r_i] for f_k in range(135)]
        for h_j in range(1080):
            s = sum(col_fr[f_k] * K_FH_16[f_k][h_j] for f_k in range(135))
            assert s == 34560 * K_HR_4[h_j][r_i], "K_FR_4^T @ K_FH_16 != 34560 * K_HR_4^T"

    # 4) Explicit 5-term integer harmonic witness psi_4^* in K_210 = ker(ev_{V240}) = ker(avg_{F135}):
    def psi4_star_scaled(vec, norm2):
        def Q_int(a, b):
            xa2 = vec[a] * vec[a]
            xb2 = vec[b] * vec[b]
            return (xa2 - xb2) * (2 * (xa2 + xb2) - norm2)
        p_term = (vec[0] * vec[3] * vec[4] * vec[7] - vec[1] * vec[2] * vec[5] * vec[6])
        return 2 * Q_int(0, 1) + 2 * Q_int(0, 4) + Q_int(0, 5) + Q_int(0, 6) - 2 * p_term

    for r in roots_2:
        assert psi4_star_scaled(r, 8) == 0, "psi_4^* failed to vanish on an E8 root!"
    vals_psi4_h = [psi4_star_scaled(h, 16) for h in H1080]
    frame_mins = []
    for f in frames_135:
        assert sum(vals_psi4_h[idx] for idx in f) == 0, "psi_4^* frame average nonzero!"
        frame_mins.append(min(vals_psi4_h[idx] for idx in f))
    psi4_max_frame_min = Fraction(max(frame_mins), 256)
    assert psi4_max_frame_min == Fraction(-1, 8), f"Expected -1/8, got {psi4_max_frame_min}"

    # Standard B_8 quartic H4_std(x) = sum x_i^4 - 3/10 has exact upward cusp +7/8:
    h4_std_r_min = min(sum(Fraction(r[c] ** 4, 64) for c in range(8)) - Fraction(3, 10) for r in roots_2)
    h4_std_f_max = max(
        min(sum(Fraction(H1080[idx][c] ** 4, 256) for c in range(8)) - Fraction(3, 10) for idx in f)
        for f in frames_135
    )
    assert h4_std_r_min == Fraction(-7, 40)
    assert h4_std_f_max == Fraction(7, 10)
    assert h4_std_f_max - h4_std_r_min == Fraction(7, 8)

    # Theorem 3: Smooth L_8 convex body K_c^{(8)} on E_8
    S_e8 = {}
    for deg, expected_S in [(2, 60), (4, 36), (6, 30)]:
        val = sum(Fraction(r[0], 2) ** deg for r in roots_2)
        assert val == Fraction(expected_S)
        S_e8[deg] = val
    cs_unit_e8 = (S_e8[6] ** 2) / S_e8[4]
    assert cs_unit_e8 == Fraction(25)
    pack_8 = sum(Fraction(sum(r0[c] * r[c] for c in range(8)), 4) ** 8 for r in roots_2)
    assert pack_8 == Fraction(624)
    shell4_cs_lb = cs_unit_e8 * (4 ** 4)
    assert shell4_cs_lb == Fraction(6400) > pack_8

    # Non-adjacent lattice vectors around deep hole h_0 have ||h_0 - w||_2^2 >= 2:
    nonadj_dist2_lb = cs_unit_e8 * (2 ** 4)
    assert nonadj_dist2_lb == Fraction(400) > Fraction(57, 2)

    S_simple = [
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2),
         Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],
    ]
    roots_std_set = {tuple(Fraction(x, 2) for x in r) for r in roots_2}
    for row in S_simple:
        assert tuple(row) in roots_std_set
    theta = [Fraction(0), Fraction(0), Fraction(0), Fraction(0),
             Fraction(0), Fraction(0), Fraction(1), Fraction(1)]
    assert tuple(theta) in roots_std_set
    S_inv = exact_inv(S_simple)
    Omega = [[S_inv[r][c] for r in range(8)] for c in range(8)]
    marks = [sum(Omega[i][c] * theta[c] for c in range(8)) for i in range(8)]
    assert marks == [2, 3, 4, 6, 5, 4, 3, 2]
    alcove_verts = [[Omega[i][c] / marks[i] for c in range(8)] for i in range(8)]

    alcove_norms2 = []
    alcove_K8 = []
    for idx, v in enumerate(alcove_verts):
        n2 = sum(x * x for x in v)
        max_dot = max(abs(sum(v[c] * Fraction(r[c], 2) for c in range(8))) for r in roots_2)
        assert max_dot == Fraction(1), f"Alcove vertex {idx+1} not on Vor(E8) boundary"
        k8 = sum((sum(v[c] * Fraction(r[c], 2) for c in range(8))) ** 8 for r in roots_2)
        alcove_norms2.append(n2)
        alcove_K8.append(k8)

    assert alcove_norms2[0] == Fraction(1)
    assert alcove_K8[0] == Fraction(57, 2)
    for idx in range(1, 8):
        assert alcove_norms2[idx] < Fraction(1)
        assert alcove_K8[idx] < Fraction(57, 2)

    gamma8_pow8 = alcove_K8[0] / (pack_8 / (2 ** 8))
    assert gamma8_pow8 == Fraction(152, 13)
    gamma8_ref_lb = Fraction(14140967, 10000000)
    assert gamma8_pow8 < gamma8_ref_lb ** 8 < Fraction(16)
    # Exact c = 1/50 threshold check:
    c_thresh = Fraction(1, 50)
    gamma_c_thresh_pow8 = Fraction(16) * (160 + 19 * c_thresh) / (160 + 26 * c_thresh)
    assert gamma_c_thresh_pow8 == Fraction(64152, 4013)
    assert gamma_c_thresh_pow8 < gamma8_ref_lb ** 8

    result = {
        "spectrum_N_e8": e8_spec,
        "f8_root": frac_str(f8_root),
        "f8_deep_hole": frac_str(f8_hole),
        "elementary_cutoff_2l": n_cut,
        "tail_bound_at_22": frac_str(tail_22),
        "h4_rank_v2160": rank_h4_v2160,
        "h4_rank_v240": rank_h4_v240,
        "h4_rank_f135": rank_h4_f135,
        "e8_cross_polytope_frames": len(frames_135),
        "psi4_star_max_frame_min": frac_str(psi4_max_frame_min),
        "h4_std_upward_cusp": frac_str(h4_std_f_max - h4_std_r_min),
        "L8_pack_pow8": str(pack_8.numerator),
        "L8_shell4_cs_lb_pow8": str(shell4_cs_lb.numerator),
        "L8_cov_pow8": frac_str(alcove_K8[0]),
        "L8_alcove_K8": [frac_str(x) for x in alcove_K8],
        "L8_gamma_pow8": frac_str(gamma8_pow8),
        "L8_gamma_c_1_50_pow8": frac_str(gamma_c_thresh_pow8),
    }
    if cert_expected is not None:
        exp = cert_expected["e8"]
        assert exp == result, "Tamper: E8 certificate field mismatch"
    return result


# ==============================================================================
# Theorem 4: 24D Leech Lattice Lambda_24 Exact Minimal-Shell & Degree-10 SOS Proof
# ==============================================================================

def verify_leech_theorem(cert_expected=None):
    qr11 = {1, 3, 4, 5, 9}
    G_rows = []
    for i in range(12):
        row = 1 << i
        if i == 0:
            for j in range(1, 12):
                row |= 1 << (12 + j)
        else:
            row |= 1 << 12
            for j in range(11):
                if ((j - (i - 1)) % 11) in qr11 or j == (i - 1):
                    row |= 1 << (13 + j)
        G_rows.append(row)

    for i in range(12):
        assert bin(G_rows[i]).count("1") % 4 == 0
        for j in range(12):
            assert bin(G_rows[i] & G_rows[j]).count("1") % 2 == 0

    codewords = [0]
    for g in G_rows:
        codewords += [c ^ g for c in codewords]
    assert len(codewords) == 4096
    wt_enum = Counter(bin(c).count("1") for c in codewords)
    assert dict(wt_enum) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    octads = [c for c in codewords if bin(c).count("1") == 8]
    assert len(octads) == 759

    # Exact inner-product distribution of ALL 196,560 minimal Leech vectors with:
    #   (a) minimal vector v_0 = (4, 4, 0^22) / sqrt(8)
    #   (b) ALL 24 coordinate deep-hole displacements sqrt(2) e_k = (0,...,4,...,0) / sqrt(8) (k = 0..23)
    cnt_v0 = Counter()
    cnt_ek = [Counter() for _ in range(24)]

    # Shape 1 (1,104 vectors): (+-4)^2, 0^22
    for i in range(24):
        for j in range(i + 1, 24):
            for si in (-4, 4):
                for sj in (-4, 4):
                    x0 = si if i == 0 else (sj if j == 0 else 0)
                    x1 = si if i == 1 else (sj if j == 1 else 0)
                    cnt_v0[Fraction(x0 + x1, 2)] += 1
                    cnt_ek[i][Fraction(si, 2)] += 1
                    cnt_ek[j][Fraction(sj, 2)] += 1
    # Fill zeros for Shape 1 on the remaining 22 coords per vector:
    for k in range(24):
        # 23 * 4 = 92 vectors hit coord k with +-4; 1104 - 92 = 1012 have 0 at coord k
        cnt_ek[k][Fraction(0)] += 1104 - sum(cnt_ek[k].values())

    # Shape 2 (97,152 vectors): (+-2)^8 on an octad (128 even-minus sign patterns)
    for o in octads:
        b0 = o & 1
        b1 = (o >> 1) & 1
        if b0 == 0 and b1 == 0:
            cnt_v0[Fraction(0)] += 128
        elif b0 == 1 and b1 == 0:
            cnt_v0[Fraction(1)] += 64
            cnt_v0[Fraction(-1)] += 64
        elif b0 == 0 and b1 == 1:
            cnt_v0[Fraction(1)] += 64
            cnt_v0[Fraction(-1)] += 64
        else:
            cnt_v0[Fraction(2)] += 32
            cnt_v0[Fraction(0)] += 64
            cnt_v0[Fraction(-2)] += 32
        for k in range(24):
            if (o >> k) & 1:
                cnt_ek[k][Fraction(1)] += 64
                cnt_ek[k][Fraction(-1)] += 64
            else:
                cnt_ek[k][Fraction(0)] += 128

    # Shape 3 (98,304 vectors): c in G_24, flip index idx in 0..23
    for c in codewords:
        s0 = -1 if (c & 1) else 1
        s1 = -1 if (c & 2) else 1
        cnt_v0[Fraction(-3 * s0 + s1, 2)] += 1
        cnt_v0[Fraction(s0 - 3 * s1, 2)] += 1
        cnt_v0[Fraction(s0 + s1, 2)] += 22
        for k in range(24):
            sk = -1 if ((c >> k) & 1) else 1
            cnt_ek[k][Fraction(-3 * sk, 2)] += 1
            cnt_ek[k][Fraction(sk, 2)] += 23

    assert sum(cnt_v0.values()) == 196560
    assert dict(cnt_v0) == {
        Fraction(-4): 1, Fraction(-2): 4600, Fraction(-1): 47104,
        Fraction(0): 93150, Fraction(1): 47104, Fraction(2): 4600, Fraction(4): 1
    }
    expected_h0 = {
        Fraction(-2): 46, Fraction(-3, 2): 2048, Fraction(-1): 16192,
        Fraction(-1, 2): 47104, Fraction(0): 65780, Fraction(1, 2): 47104,
        Fraction(1): 16192, Fraction(3, 2): 2048, Fraction(2): 46
    }
    # Verify ALL 24 coordinate deep-hole displacements +-sqrt(2) e_k have IDENTICAL distribution!
    for k in range(24):
        assert sum(cnt_ek[k].values()) == 196560
        assert dict(cnt_ek[k]) == expected_h0, f"Leech coordinate e_{k} distribution mismatch!"
    cnt_h0 = cnt_ek[0]

    S_unit = {}
    for k in range(1, 6):
        deg = 2 * k
        num = 1
        den = 1
        for j in range(k):
            num *= (2 * j + 1)
            den *= (24 + 2 * j)
        sph = Fraction(196560 * (4 ** k) * num, den)
        val_v = sum(m * (d ** deg) for d, m in cnt_v0.items()) / (4 ** k)
        val_h = sum(m * (d ** deg) for d, m in cnt_h0.items()) / (2 ** k)
        assert val_v == sph and val_h == sph
        S_unit[deg] = sph
    assert [S_unit[2 * k] for k in range(1, 6)] == [32760, 15120, 10800, 10080, 11340]

    S12_v0 = sum(m * (d ** 12) for d, m in cnt_v0.items())
    S12_h0 = sum(m * (d ** 12) for d, m in cnt_h0.items())
    assert S12_v0 == Fraction(71331840)
    assert S12_h0 == Fraction(940680)
    S12_u_min = S12_v0 / (2 ** 12)
    assert S12_u_min == Fraction(17415)

    # Exact Cauchy-Schwarz packing check (shell >= 6) AND non-nearest deep-hole check (dist^2 >= 3):
    cs_lb_unit = (S_unit[10] ** 2) / S_unit[8]
    assert cs_lb_unit == Fraction(25515, 2)
    shell6_lb = (6 ** 6) * cs_lb_unit
    assert shell6_lb == Fraction(595213920) > S12_v0
    dist3_lb = (3 ** 6) * cs_lb_unit
    assert dist3_lb == Fraction(18600435, 2) > S12_h0

    def poly_mul(a, b):
        res = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                res[i + j] += x * y
        return res

    r1 = Fraction(1, 2)
    r2 = Fraction(7, 4)
    sos_diff = poly_mul(
        poly_mul([Fraction(0), Fraction(4), Fraction(-1)],
                 poly_mul([-r1, Fraction(1)], [-r1, Fraction(1)])),
        poly_mul([-r2, Fraction(1)], [-r2, Fraction(1)])
    )
    assert len(sos_diff) == 7 and sos_diff[6] == Fraction(-1)
    P10 = [sos_diff[k] + (Fraction(1) if k == 6 else Fraction(0)) for k in range(7)]
    assert P10[6] == 0 and P10[0] == 0
    expected_P10 = [Fraction(0), Fraction(49, 16), Fraction(-1057, 64),
                    Fraction(499, 16), Fraction(-397, 16), Fraction(17, 2)]
    assert P10[:6] == expected_P10

    g_coeffs = [Fraction(0)] + [P10[k] * S_unit[2 * k] for k in range(1, 6)]
    assert g_coeffs == [Fraction(0), Fraction(200655, 2), Fraction(-998865, 4),
                        Fraction(336825), Fraction(-250110), Fraction(96390)]
    g_at_2 = sum(g_coeffs[k] * (2 ** k) for k in range(6))
    assert g_at_2 == Fraction(979110)

    bern_B = [Fraction(489555), Fraction(4694895, 2), Fraction(9987345, 2),
              Fraction(8889165, 2), Fraction(5702085, 2)]
    assert all(b > 0 for b in bern_B)
    rhs = [Fraction(0)] * 6
    for j in range(5):
        m = 5 - j
        for t in range(m + 1):
            c = Fraction(2) * bern_B[j] * Fraction(((-1) ** t) * math.comb(m, t))
            rhs[j + t] += c
    lhs = [g_at_2] + [-g_coeffs[k] * (2 ** k) for k in range(1, 6)]
    assert rhs == lhs, f"Bernstein identity mismatch: {rhs} != {lhs}"

    gamma24_lb_pow12 = S12_h0 / S12_u_min
    gamma24_ub_pow12 = g_at_2 / S12_u_min
    assert gamma24_lb_pow12 == Fraction(6968, 129)
    assert gamma24_ub_pow12 == Fraction(506, 9)
    assert gamma24_lb_pow12 < gamma24_ub_pow12 < Fraction(64)

    result = {
        "golay_weight_enum": {str(k): v for k, v in sorted(wt_enum.items())},
        "leech_minimal_count": 196560,
        "S_unit_2_to_10": [int(S_unit[2 * k]) for k in range(1, 6)],
        "S12_v0": str(S12_v0.numerator),
        "S12_u_min": str(S12_u_min.numerator),
        "S12_h0_A1_24": str(S12_h0.numerator),
        "shell6_cs_lb": str(shell6_lb.numerator),
        "dist3_cs_lb": frac_str(dist3_lb),
        "sos_roots": [frac_str(r1), frac_str(r2)],
        "sos_g_at_2": str(g_at_2.numerator),
        "bernstein_positive_coeffs": [frac_str(b) for b in bern_B],
        "gamma24_lb_pow12": frac_str(gamma24_lb_pow12),
        "gamma24_ub_pow12": frac_str(gamma24_ub_pow12),
    }
    if cert_expected is not None:
        exp = cert_expected["leech"]
        assert exp == result, "Tamper: Leech certificate field mismatch"
    return result


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(base_dir, "certs", "certificates.json")
    write_cert = False
    for arg in sys.argv[1:]:
        if arg == "--write-cert":
            write_cert = True
        else:
            cert_path = arg

    cert_expected = None
    if not write_cert and os.path.exists(cert_path):
        with open(cert_path, "r") as f:
            cert_expected = json.load(f)

    res_bcc = verify_bcc_theorem(cert_expected)
    res_e8 = verify_e8_theorems(cert_expected)
    res_leech = verify_leech_theorem(cert_expected)

    bundle = {
        "schema": "weyl_cusps_v2",
        "bcc": res_bcc,
        "e8": res_e8,
        "leech": res_leech,
    }
    if cert_expected is not None:
        assert cert_expected == bundle, "Tamper: Top-level certificate bundle mismatch"
    if write_cert:
        os.makedirs(os.path.dirname(cert_path), exist_ok=True)
        with open(cert_path, "w") as f:
            json.dump(bundle, f, indent=2)
        print(f"[verify_py] Wrote exact certificates to {cert_path}")

    print("[verify_py] ALL EXACT ZERO-FLOAT ASSERTIONS VERIFIED:")
    print(f"  Thm 1 (BCC): det(K14) = {res_bcc['kkt_14x14_det']}, cutoff N0 = {res_bcc['laplace_cutoff_N0']}, "
          f"checked all even 2l = 4..{res_bcc['checked_max_even_degree']}, min at 2l={res_bcc['min_deg']}")
    print(f"  Thm 2-3 (E8): N_E8(2,4,6,10)=0, N_E8(8,12..24)>0, cutoff 2l>={res_e8['elementary_cutoff_2l']}, "
          f"ranks(V2160,V240,F135)=({res_e8['h4_rank_v2160']},{res_e8['h4_rank_v240']},{res_e8['h4_rank_f135']}), "
          f"gamma(K_inf, E8)^8 = {res_e8['L8_gamma_pow8']}")
    print(f"  Thm 4 (Leech): S12(v0)={res_leech['S12_v0']}, g(2)={res_leech['sos_g_at_2']}, "
          f"gamma(K_inf, Lambda_24)^12 in [{res_leech['gamma24_lb_pow12']}, {res_leech['gamma24_ub_pow12']}] < 64")


if __name__ == "__main__":
    main()
