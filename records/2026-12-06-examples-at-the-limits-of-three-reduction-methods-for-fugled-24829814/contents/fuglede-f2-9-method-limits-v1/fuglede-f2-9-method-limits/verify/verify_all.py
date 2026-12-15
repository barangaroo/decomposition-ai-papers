#!/usr/bin/env python3
"""Verifier 1 (standard library only, exact integer arithmetic) for the note
"Examples at the limits of three reduction methods for Fuglede's conjecture
over F_2^8 and F_2^9".

Every [OK] line is printed only after the assert statements before it have
succeeded; a failed assertion stops the script with a nonzero exit code. The
script refuses to run under `python -O` (which would strip asserts).

Check 1 (Theorem 1): the 64-point set Lambda** in F_2^9: aperiodic, affine
  span 9, Walsh values in 16Z with the stated multiplicities, hyperplane
  section sizes {16,24,32,40,48}, |supp W| = 101 with affine span 9, exact
  clique number omega(Cay(F_2^9, supp W minus 0)) = 6 by exhaustive
  branch-and-bound; 112 three-dimensional subgroup complements including
  K_0 = <11,21,448>; E_0 = K_0^perp is a spectrum; E_8 is a spectrum with
  periods {0,384} and complement <1,2,64>. Baseline: the set B = L x F_2 of
  Ferguson-Iosevich (arXiv:2610.30712v1, Prop. 7.1) has 7 nonzero periods,
  |supp W| = 29 spanning 6 dimensions, no 3-dimensional subspace in the
  support, and clique number 8.
Check 2 (Theorem 2): Q* in F_2^8: affine span 8, periods {0,144}, c = W/16
  integral, c(0)=4, sum c^2 = 48 off 0, c*c = 16c, |supp c| = 43, clique
  number 4, no 3-dimensional subspace in supp c, no 4-point tiling
  complement; the coset bound (5-dimensional H with at most 4 family members
  per coset) and an explicit 32-member orthogonal family, so the maximum is
  exactly 32; the 17-point dual function h_min with W_h >= 0 giving 128/3.
Check 3 (Theorem 3): f_7 on F_2^4 x F_2^3 and Q_OA in F_2^8 (including that
  each of its eight fibers is an OA(8,5,2,2) affine 3-flat).
Check 4: twelve deliberate mutations, each of which must break an assertion.

Not checked here: the hand-written arguments of the note (the Parseval
argument for h_min and the coset argument are short and written out in the
note) and the cited results of other papers.
"""

from fractions import Fraction
import itertools
import json
import os
import sys

if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")

# Precomputed popcount table for 0..4095 (Python 3.9 compatible, zero float)
POP = [bin(i).count("1") for i in range(4096)]


def popcount(x):
    if x < 4096:
        return POP[x]
    c = 0
    while x:
        c += POP[x & 4095]
        x >>= 12
    return c


def dot2(x, y):
    return popcount(x & y) & 1


def fwht(arr):
    """Exact integer fast Walsh-Hadamard transform (length a power of 2)."""
    a = list(arr)
    n = len(a)
    assert n > 0 and (n & (n - 1)) == 0
    h = 1
    while h < n:
        step = h << 1
        for i in range(0, n, step):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h = step
    return a


def indicator(pts, n):
    v = [0] * n
    for x in pts:
        v[x] = 1
    return v


def aff_dim(pts):
    """Exact affine dimension over F_2 via GF(2) Gaussian elimination."""
    s0 = pts[0]
    basis = []
    for x in pts[1:]:
        v = x ^ s0
        for b in basis:
            vb = v ^ b
            if vb < v:
                v = vb
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


def periods(pts, n):
    ps = set(pts)
    return [t for t in range(1, n) if all((x ^ t) in ps for x in pts)]


def max_clique_cayley(supp_nz):
    """Exact maximum clique size in Cay(F_2^d, supp_nz) containing 0, via
    exhaustive branch-and-bound. Returns (omega, witness_clique)."""
    s_set = set(supp_nz)
    best = [1]
    best_clq = [[0]]

    def rec(cur, cands):
        if len(cur) + len(cands) <= best[0]:
            return
        if not cands:
            if len(cur) > best[0]:
                best[0] = len(cur)
                best_clq[0] = list(cur)
            return
        for idx, v in enumerate(cands):
            if len(cur) + len(cands) - idx <= best[0]:
                return
            nxt = [w for w in cands[idx + 1:] if (v ^ w) in s_set]
            cur.append(v)
            rec(cur, nxt)
            cur.pop()

    rec([0], sorted(supp_nz))
    return best[0], best_clq[0]


def has_2d_and_4pt_complement(pts, n):
    """Exact check for 2D subspace and arbitrary 4-point tiling complements."""
    diff = [False] * n
    for i, a in enumerate(pts):
        for j in range(i, len(pts)):
            diff[a ^ pts[j]] = True
    avail = [v for v in range(1, n) if not diff[v]]
    av_set = set(avail)
    has_2d = False
    for i, a in enumerate(avail):
        for b in avail[i + 1:]:
            if (a ^ b) in av_set:
                has_2d = True
                break
        if has_2d:
            break
    if has_2d:
        return True, True, avail
    has_4pt = False
    for i, a in enumerate(avail):
        bs = [b for b in avail[i + 1:] if (a ^ b) in av_set]
        for j, b in enumerate(bs):
            for c in bs[j + 1:]:
                if (b ^ c) in av_set:
                    has_4pt = True
                    break
            if has_4pt:
                break
        if has_4pt:
            break
    return False, has_4pt, avail


def all_3d_subgroups_in(avail):
    av_set = set(avail)
    subs = set()
    for i, a in enumerate(avail):
        bs = [b for b in avail[i + 1:] if (a ^ b) in av_set]
        for j, b in enumerate(bs):
            ab = a ^ b
            for c in bs[j + 1:]:
                if c != ab and (b ^ c) in av_set and (ab ^ c) in av_set:
                    subs.add(frozenset((0, a, b, c, ab, a ^ c, b ^ c, ab ^ c)))
    return sorted(subs, key=sorted)


def is_spectral_pair(e_pts, lam_pts, n):
    assert len(set(e_pts)) == len(e_pts) and len(set(lam_pts)) == len(lam_pts)
    we = fwht(indicator(e_pts, n))
    for i, a in enumerate(lam_pts):
        for b in lam_pts[i + 1:]:
            if we[a ^ b] != 0:
                return False
    return True


def is_tiling_pair(a_pts, b_pts, n):
    if len(a_pts) * len(b_pts) != n:
        return False
    sums = {x ^ y for x in a_pts for y in b_pts}
    return len(sums) == n



def is_oa_flat(a_pts):
    """True iff a_pts is an affine 3-flat in F_2^5 that is an OA(8,5,2,2):
    W vanishes at every u of Hamming weight 1 or 2."""
    if len(set(a_pts)) != 8 or aff_dim(a_pts) != 3:
        return False
    w = fwht(indicator(a_pts, 32))
    return all(w[u] == 0 for u in range(1, 32) if popcount(u) in (1, 2))


def max_clique_cayley_set(verts, edge_set):
    """Largest set C containing 0 with C minus 0 inside verts and all pairwise
    sums of distinct elements in edge_set (exhaustive branch-and-bound).
    Returns (size including 0, witness)."""
    best = [1]
    best_clq = [[0]]

    def rec(cur, cands):
        if len(cur) > best[0]:
            best[0] = len(cur)
            best_clq[0] = list(cur)
        for idx, v in enumerate(cands):
            if len(cur) + len(cands) - idx <= best[0]:
                return
            cur.append(v)
            rec(cur, [w for w in cands[idx + 1:] if (v ^ w) in edge_set])
            cur.pop()

    rec([0], sorted(v for v in verts if v != 0))
    return best[0], best_clq[0]


def check_1_theorem_1():
    """Verify Theorem 1 (Lambda**, omega=6 < 8) and the FI Proposition 7.1 baseline."""
    a_labels = [0, 4, 2, 1]
    a0 = [16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 44, 45, 52, 53, 60, 61]
    a1 = [1, 2, 4, 7, 16, 19, 21, 22, 32, 36, 40, 44, 48, 52, 56, 60]
    a2 = [4, 7, 13, 14, 21, 22, 28, 31, 32, 34, 36, 38, 40, 42, 44, 46]
    a3 = [0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63]
    fibers = [a0, a1, a2, a3]
    for f in fibers:
        assert len(set(f)) == 16
    lam = sorted((a_labels[i] << 6) | x for i, f in enumerate(fibers) for x in f)
    assert len(lam) == 64

    # 1a. Aperiodicity, full span, triply-evenness, hyperplane sections
    pers_lam = periods(lam, 512)
    assert len(pers_lam) == 0, f"Lambda** not aperiodic: {pers_lam}"
    assert aff_dim(lam) == 9

    wl = fwht(indicator(lam, 512))
    assert wl[0] == 64
    assert all(v % 16 == 0 for v in wl), "Lambda** not triply-even"
    wl_dist = {}
    for v in wl:
        wl_dist[v] = wl_dist.get(v, 0) + 1
    assert wl_dist == {-32: 1, -16: 52, 0: 411, 16: 44, 32: 3, 64: 1}, f"Unexpected WL dist: {wl_dist}"

    # All affine hyperplane section sizes for u != 0: (64 +- WL[u]) / 2
    sec_sizes = sorted({(64 - wl[u]) // 2 for u in range(1, 512)} | {(64 + wl[u]) // 2 for u in range(1, 512)})
    assert sec_sizes == [16, 24, 32, 40, 48], f"Unexpected hyperplane sections: {sec_sizes}"

    supp_nz = [u for u in range(1, 512) if wl[u] != 0]
    assert len(supp_nz) + 1 == 101
    assert aff_dim([0] + supp_nz) == 9

    # 1b. Exact Cayley clique number omega(Cay(F_2^9, supp(W_{Lambda**}) \ {0})) == 6
    om_lam, clq_lam = max_clique_cayley(supp_nz)
    assert om_lam == 6, f"Expected omega=6, got {om_lam}"
    assert len(clq_lam) == 6
    supp_set = set([0] + supp_nz)
    for x in clq_lam:
        for y in clq_lam:
            assert (x ^ y) in supp_set

    # 1c. Exact 3D subgroup complements of Lambda** and exact spectral partners E_0 and E_8
    ldiff = {a ^ b for a in lam for b in lam}
    lav = [v for v in range(1, 512) if v not in ldiff]
    assert len(lav) == 121
    sub3_lam = all_3d_subgroups_in(lav)
    assert len(sub3_lam) == 112

    k0 = sorted({0, 11, 21, 30, 448, 459, 469, 478})
    assert frozenset(k0) in sub3_lam
    assert is_tiling_pair(lam, k0, 512)

    e0 = [x for x in range(512) if all(dot2(x, k) == 0 for k in k0)]
    assert len(e0) == 64 and aff_dim(e0) == 6
    assert is_spectral_pair(e0, lam, 512)

    e8 = [
        0, 39, 43, 45, 51, 53, 62, 71, 75, 77, 83, 85, 89, 94, 96, 121,
        135, 153, 158, 160, 170, 172, 178, 180, 185, 192, 202, 204, 210, 212, 231, 254,
        263, 281, 286, 288, 298, 300, 306, 308, 313, 320, 330, 332, 338, 340, 359, 382,
        384, 423, 427, 429, 435, 437, 446, 455, 459, 461, 467, 469, 473, 478, 480, 505,
    ]
    k_e8 = [0, 1, 2, 3, 64, 65, 66, 67]
    assert len(e8) == 64 and aff_dim(e8) == 8
    assert periods(e8, 512) == [384]
    assert is_spectral_pair(e8, lam, 512)
    assert is_tiling_pair(e8, k_e8, 512)
    # Check K_E8 is a 3D linear subgroup
    assert all((a ^ b) in k_e8 for a in k_e8 for b in k_e8)

    # 1d. Independent baseline check of Ferguson-Iosevich Prop 7.1 (arXiv:2610.30712v1)
    l_fi = [
        0, 128, 120, 248, 68, 196, 60, 188, 34, 162, 90, 218, 153, 25, 225, 97,
        238, 110, 150, 22, 83, 211, 43, 171, 207, 79, 183, 55, 141, 13, 245, 117,
    ]
    a_fi = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 56, 64, 88, 104, 112,
        128, 152, 168, 176, 200, 208, 224, 248, 247, 239, 223, 199, 191, 167, 151, 143,
    ]
    b_fi = sorted((x << 1) | bit for x in l_fi for bit in (0, 1))
    e_fi = sorted((x << 1) | bit for x in a_fi for bit in (0, 1))
    assert is_spectral_pair(e_fi, b_fi, 512)
    assert periods(b_fi, 512) == [1, 240, 241, 256, 257, 496, 497]  # 3D period subspace (cylinder over F_2^6)
    wb_fi = fwht(indicator(b_fi, 512))
    supp_fi_nz = [u for u in range(1, 512) if wb_fi[u] != 0]
    assert len(supp_fi_nz) + 1 == 29
    assert aff_dim([0] + supp_fi_nz) == 6  # inside 6D subspace (annihilator of 3D period subgroup)
    assert len(all_3d_subgroups_in(supp_fi_nz)) == 0  # no 3D subspace
    t_fi = [x << 1 for x in [0, 25, 43, 52, 77, 87, 98, 126]]
    assert len(t_fi) == 8
    assert {x ^ y for x in t_fi for y in t_fi} == set([0] + supp_fi_nz)
    om_fi, _ = max_clique_cayley(supp_fi_nz)
    assert om_fi == 8

    print(
        "[OK] Check 1 (Theorem 1): Lambda** verified spectral, aperiodic, aff_dim=9, "
        "triply-even, min_sec=16, |supp|=101, aff_dim(supp)=9, exact omega=6 < 8 "
        "(6-clique witness=%s); 112 3D subgroup complements, E_0 (6D subspace) and "
        "E_8 (8D non-subspace, K_E8) verified; FI Prop 7.1 baseline confirmed periodic "
        "(7 nonzero periods) with |supp|=29, aff_dim(supp)=6, no 3D subspace, exact omega=8." % (clq_lam,)
    )
    return {
        "lambda_star_star": {
            "card": 64,
            "periods": 0,
            "aff_dim": 9,
            "supp_size": 101,
            "supp_aff_dim": 9,
            "section_sizes": sec_sizes,
            "wl_dist": {str(k): v for k, v in sorted(wl_dist.items())},
            "exact_omega": om_lam,
            "witness_6_clique": clq_lam,
            "num_3d_subgroups": len(sub3_lam),
        },
        "fi_prop_7_1_baseline": {
            "periods": 7,
            "supp_size": 29,
            "supp_aff_dim": 6,
            "num_3d_subspaces_in_supp": 0,
            "exact_omega": om_fi,
        },
    }


def check_2_theorem_2():
    """Verify Theorem 2: Q*, the exact maximum orthogonal family 32, and the 17-point dual."""
    # 2a. Q* in F_2^8
    q_star = [
        0, 6, 7, 19, 22, 23, 29, 30, 34, 41, 42, 43, 44, 49, 56, 63,
        72, 76, 79, 80, 83, 89, 90, 91, 97, 98, 100, 101, 110, 116, 117, 125,
        131, 134, 135, 141, 142, 144, 150, 151, 161, 168, 175, 178, 185, 186, 187, 188,
        192, 195, 201, 202, 203, 216, 220, 223, 228, 229, 237, 241, 242, 244, 245, 254,
    ]
    assert len(set(q_star)) == 64 and aff_dim(q_star) == 8
    wq = fwht(indicator(q_star, 256))
    assert all(v % 16 == 0 for v in wq), "Q* not triply-even"
    c = [v // 16 for v in wq]
    assert c[0] == 4
    assert sum(c[u] * c[u] for u in range(1, 256)) == 48
    # Exact convolution check c * c == 16 * c on all 256 points
    for u in range(256):
        conv = sum(c[v] * c[u ^ v] for v in range(256))
        assert conv == 16 * c[u]

    supp_q_nz = [u for u in range(1, 256) if c[u] != 0]
    assert len(supp_q_nz) + 1 == 43
    assert aff_dim([0] + supp_q_nz) == 7
    assert periods(q_star, 256) == [144]
    c_dist_q = {}
    for u in supp_q_nz:
        c_dist_q[c[u]] = c_dist_q.get(c[u], 0) + 1
    assert c_dist_q == {-2: 1, -1: 14, 1: 26, 2: 1}
    assert len(all_3d_subgroups_in(supp_q_nz)) == 0
    om_q, clq_q = max_clique_cayley(supp_q_nz)
    assert om_q == 4, f"Expected omega(Q*)=4, got {om_q}"

    has_2d_q, has_4pt_q, avail_q = has_2d_and_4pt_complement(q_star, 256)
    assert not has_2d_q and not has_4pt_q
    assert len(avail_q) == 10  # nonzero vectors outside Q* + Q*

    # 2b. Explicit 17-point integer dual certificate h_min = 2*1_P + 1_{0,v}*(2*delta_0 + 1_B)
    p_sub = [0, 100, 189, 217]
    assert (100 ^ 189) == 217  # 2D subspace
    v_shift = 248
    b_quad = [38, 46, 74, 78, 99, 111]
    h_vec = [0] * 256
    for u in p_sub:
        h_vec[u] += 2
    for dv in (0, v_shift):
        h_vec[dv] += 2
        for u in b_quad:
            h_vec[u ^ dv] += 1
    supp_h = [u for u in range(256) if h_vec[u] != 0]
    assert len(supp_h) == 17
    supp_q_set = set([0] + supp_q_nz)
    assert all(u in supp_q_set for u in supp_h), "h_min support outside supp(W_{Q*})"
    assert h_vec[0] == 4 and sum(h_vec) == 24
    wh = fwht(h_vec)
    assert min(wh) == 0, f"W_{{h_min}} has negative entry: {min(wh)}"
    wh_dist = {}
    for val in wh:
        wh_dist[val] = wh_dist.get(val, 0) + 1
    assert wh_dist == {0: 148, 8: 92, 16: 12, 24: 4}, f"Unexpected W_h dist: {wh_dist}"
    dual_bound_q = Fraction(256 * h_vec[0], sum(h_vec))
    assert dual_bound_q == Fraction(128, 3) and dual_bound_q < 48



    # 2c. Exact maximum orthogonal family on Q*: lower bound by an explicit family,
    # the 5-dimensional coordinate subspace, whose nonzero elements are all zeros of W_{Q*}
    zero_set = set(u for u in range(1, 256) if wq[u] == 0)
    sigma_32 = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    ]  # the coordinate subspace F_2^5 x {0}
    assert len(set(sigma_32)) == 32 and aff_dim(sigma_32) == 5
    assert all((a ^ b) in sigma_32 for a in sigma_32 for b in sigma_32)  # a subspace
    for i, s1 in enumerate(sigma_32):
        for s2 in sigma_32[i + 1:]:
            assert wq[s1 ^ s2] == 0, "Sigma_32 is not orthogonal on Q*"
    # Upper bound: H = <1, 2, 36, 104, 144> has dimension 5; within H the
    # frequencies with W_{Q*} = 0 carry no 4-clique of the Cayley graph, so a
    # family meets each of the 8 cosets of H in at most 4 points.
    h_basis = [1, 2, 36, 104, 144]
    h_span = [0]
    for b in h_basis:
        h_span = h_span + [x ^ b for x in h_span]
    assert len(set(h_span)) == 32 and aff_dim(h_span) == 5
    h_zero = [u for u in h_span if u in zero_set]
    best_in_h, _ = max_clique_cayley_set(h_zero, zero_set)
    assert best_in_h == 4, f"coset bound inside H is {best_in_h}, expected 4"
    assert best_in_h * (256 // len(h_span)) == 32 == len(sigma_32)

    print(
        "[OK] Check 2 (Theorem 2): Q* verified (aff_dim=8, periods {0,144}, c=W/16 integral, "
        "c(0)=4, sum c^2=48, c*c=16c, |supp c|=43, omega=4, no 3D subspace in supp c, "
        "%d missing directions, no plane and no 4-point complement); maximum orthogonal "
        "family exactly 32 (coset bound in H=<1,2,36,104,144> and explicit family); "
        "dual h_min verified (17 points, W_h >= 0, bound 128/3)." % len(avail_q)
    )
    return {
        "q_star": {
            "card": 64,
            "aff_dim": 8,
            "supp_size": 43,
            "exact_omega": om_q,
            "witness_4_clique": clq_q,
            "missing_directions": len(avail_q),
            "max_orthogonal_family": len(sigma_32),
            "coset_bound_per_coset": best_in_h,
            "h_min_supp_size": 17,
            "dual_bound": str(dual_bound_q),
        },
    }


def check_3_theorem_3():
    """Verify Theorem 3: exact sharpness at half-density (F_2^7) and quarter-density (F_2^8)."""
    # 3a. Half-density sharpness: f_7(x, z) = (-1)^{a_z . x} on F_2^4 x F_2^3 = F_2^7
    a_seq = [1, 1, 1, 2, 2, 4, 8, 15]
    assert (1 ^ 2 ^ 4 ^ 8 ^ 15) == 0
    f7 = [0] * 128
    for x in range(16):
        for z in range(8):
            idx = (x << 3) | z
            f7[idx] = -1 if dot2(a_seq[z], x) else 1
    assert sum(f7) == 0  # balanced
    # Aperiodic: no t != 0 with f(y ^ t) == f(y) for all y
    pers_f7 = [t for t in range(1, 128) if all(f7[y ^ t] == f7[y] for y in range(128))]
    assert len(pers_f7) == 0
    # Zero antiperiods: no t != 0 with f(y ^ t) == -f(y) for all y
    antipers_f7 = [t for t in range(1, 128) if all(f7[y ^ t] == -f7[y] for y in range(128))]
    assert len(antipers_f7) == 0
    # Full affine span of the support set {y : f_7(y) == -1}
    neg_f7 = [y for y in range(128) if f7[y] == -1]
    assert len(neg_f7) == 64 and aff_dim(neg_f7) == 7

    wf7 = fwht(f7)
    assert wf7[0] == 0
    assert all(v % 16 == 0 for v in wf7)  # hat(f_7) = W / 128 in (1/8)Z
    assert any(v % 32 != 0 for v in wf7)  # genuinely 1/8, not 1/4
    supp_f7 = [u for u in range(1, 128) if wf7[u] != 0]
    supp_f7_set = set(supp_f7)
    # Verify supp(hat(f_7)) is strictly triangle-free
    assert len(supp_f7) == 36
    assert all((u >> 3) in (1, 2, 4, 8, 15) for u in supp_f7)
    for i, u in enumerate(supp_f7):
        for v in supp_f7[i + 1:]:
            assert (u ^ v) not in supp_f7_set, f"Triangle found in supp(f_7): {u}, {v}"

    # 3b. Quarter-density sharpness: doubly-even Q_OA in F_2^8 with 48-char orthogonal family
    q_oa = [
        6, 8, 9, 11, 13, 16, 18, 28, 34, 35, 36, 39, 49, 53, 54, 63,
        68, 79, 83, 85, 87, 89, 90, 94, 96, 97, 106, 109, 110, 120, 123, 124,
        129, 133, 135, 138, 140, 155, 158, 159, 160, 174, 179, 180, 184, 185, 186, 189,
        194, 195, 198, 200, 208, 209, 212, 221, 229, 233, 235, 236, 239, 242, 246, 247,
    ]
    assert len(set(q_oa)) == 64 and aff_dim(q_oa) == 8
    # each fiber A_y = {u : (u << 3) | y in Q_OA} is an OA(8,5,2,2) affine 3-flat
    for y in range(8):
        a_y = [q >> 3 for q in q_oa if (q & 7) == y]
        assert is_oa_flat(a_y), f"fiber {y} of Q_OA is not an OA(8,5,2,2) 3-flat"
    woa = fwht(indicator(q_oa, 256))
    assert all(v % 8 == 0 for v in woa)  # doubly-even
    assert any(v % 16 != 0 for v in woa)  # not triply-even
    sigma_48 = [(u << 3) | v for u in (0, 1, 2, 4, 8, 16) for v in range(8)]
    assert len(set(sigma_48)) == 48
    for i, s1 in enumerate(sigma_48):
        for s2 in sigma_48[i + 1:]:
            assert woa[s1 ^ s2] == 0
    has_2d_oa, has_4pt_oa, avail_oa = has_2d_and_4pt_complement(q_oa, 256)
    assert not has_2d_oa and not has_4pt_oa
    assert len(avail_oa) == 6  # nonzero vectors outside Q_OA + Q_OA

    print(
        "[OK] Check 3 (Theorem 3): Half-density sharpness witness f_7 in F_2^7 verified "
        "(balanced, aperiodic, aff_dim=7, hat(f_7) in (1/8)Z, |supp|=%d triangle-free, "
        "0 antiperiods); Quarter-density sharpness witness Q_OA in F_2^8 verified "
        "(8 fibers are OA(8,5,2,2) 3-flats, aff_dim=8, 8|W, not 16|W, 48-char orthogonal family Sigma_48, 0 2D/4-pt complements)."
        % len(supp_f7)
    )
    return {
        "half_density_f7": {
            "supp_size": len(supp_f7),
            "periods": 0,
            "antiperiods": 0,
            "triangle_free": True,
        },
        "quarter_density_q_oa": {
            "card": 64,
            "aff_dim": 8,
            "ortho_family_size": 48,
            "avail_shifts": len(avail_oa),
        },
    }


def check_4_mutations():
    """Verify that 12 deliberate mutations break their target assertions."""
    mutations_passed = 0

    # Mutation 1: Perturb one point of Lambda** -> breaks triply-evenness and spectrality with E_0
    a_labels = [0, 4, 2, 1]
    fibers = [
        [16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 44, 45, 52, 53, 60, 61],
        [1, 2, 4, 7, 16, 19, 21, 22, 32, 36, 40, 44, 48, 52, 56, 60],
        [4, 7, 13, 14, 21, 22, 28, 31, 32, 34, 36, 38, 40, 42, 44, 46],
        [0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63],
    ]
    lam = sorted((a_labels[i] << 6) | x for i, f in enumerate(fibers) for x in f)
    lam_bad = list(lam)
    lam_bad[0] = 0  # replace 16 with 0 (not in lam)
    assert len(set(lam_bad)) == 64
    assert any(v % 16 != 0 for v in fwht(indicator(lam_bad, 512)))
    k0 = [0, 11, 21, 30, 448, 459, 469, 478]
    e0 = [x for x in range(512) if all(dot2(x, k) == 0 for k in k0)]
    assert not is_spectral_pair(e0, lam_bad, 512)
    mutations_passed += 1

    # Mutation 2: Add one outside vector to supp(W_{Lambda**}) so a 7-clique appears -> omega > 6
    wl = fwht(indicator(lam, 512))
    supp_nz = [u for u in range(1, 512) if wl[u] != 0]
    om_orig, clq6 = max_clique_cayley(supp_nz)
    assert om_orig == 6
    # Pick v outside clq6 and force all v ^ c into supp_nz
    v_new = next(v for v in range(1, 512) if v not in clq6)
    extra = {v_new ^ c for c in clq6} - {0}
    om_mut, _ = max_clique_cayley(sorted(set(supp_nz) | extra))
    assert om_mut >= 7
    mutations_passed += 1

    # Mutation 3: Perturb one point of E_8 -> breaks spectral orthogonality with Lambda**
    e8 = [
        0, 39, 43, 45, 51, 53, 62, 71, 75, 77, 83, 85, 89, 94, 96, 121,
        135, 153, 158, 160, 170, 172, 178, 180, 185, 192, 202, 204, 210, 212, 231, 254,
        263, 281, 286, 288, 298, 300, 306, 308, 313, 320, 330, 332, 338, 340, 359, 382,
        384, 423, 427, 429, 435, 437, 446, 455, 459, 461, 467, 469, 473, 478, 480, 505,
    ]
    e8_bad = list(e8)
    e8_bad[1] = 1  # not in e8
    assert not is_spectral_pair(e8_bad, lam, 512)
    mutations_passed += 1

    # Mutation 4: Perturb one point of Q* -> breaks triply-evenness
    q_star = [
        0, 6, 7, 19, 22, 23, 29, 30, 34, 41, 42, 43, 44, 49, 56, 63,
        72, 76, 79, 80, 83, 89, 90, 91, 97, 98, 100, 101, 110, 116, 117, 125,
        131, 134, 135, 141, 142, 144, 150, 151, 161, 168, 175, 178, 185, 186, 187, 188,
        192, 195, 201, 202, 203, 216, 220, 223, 228, 229, 237, 241, 242, 244, 245, 254,
    ]
    q_bad = list(q_star)
    q_bad[0] = 1
    assert any(v % 16 != 0 for v in fwht(indicator(q_bad, 256)))
    mutations_passed += 1

    # Mutation 5: Increment one weight of h_min by +1 -> breaks W_{h_min} >= 0
    h_vec = [0] * 256
    for u in (0, 100, 189, 217):
        h_vec[u] += 2
    for dv in (0, 248):
        h_vec[dv] += 2
        for u in (38, 46, 74, 78, 99, 111):
            h_vec[u ^ dv] += 1
    h_bad = list(h_vec)
    h_bad[38] += 1
    assert min(fwht(h_bad)) < 0
    mutations_passed += 1

    # Mutation 6: Shift one entry of h_min to an element outside supp(W_{Q*}) -> fails support inclusion
    wq = fwht(indicator(q_star, 256))
    outside_u = next(u for u in range(1, 256) if wq[u] == 0)
    h_out = list(h_vec)
    h_out[outside_u] = 1
    assert any(wq[u] == 0 for u in range(256) if h_out[u] != 0)
    mutations_passed += 1

    # Mutation 7: Change a_seq[7] of f_7 from 15 to 3 (= 1 ^ 2) -> creates triangle in supp(hat(f_7))
    a_bad = [1, 1, 1, 2, 2, 4, 8, 3]
    f7_bad = [-1 if dot2(a_bad[z], x) else 1 for x in range(16) for z in range(8)]
    wf7_bad = fwht(f7_bad)
    supp_bad = {u for u in range(1, 128) if wf7_bad[u] != 0}
    assert ((1 << 3) in supp_bad) and ((2 << 3) in supp_bad) and ((3 << 3) in supp_bad)
    mutations_passed += 1

    # Mutation 8: Replace a_seq of f_7 with only 4 vectors {1,2,4,8} -> creates an antiperiod (t_x=15, t_z=0)
    a_anti = [1, 1, 2, 2, 4, 4, 8, 8]
    f7_anti = [-1 if dot2(a_anti[z], x) else 1 for x in range(16) for z in range(8)]
    t_anti = 15 << 3
    assert all(f7_anti[y ^ t_anti] == -f7_anti[y] for y in range(128))
    mutations_passed += 1

    # Mutation 9: Perturb one point of Q_OA -> breaks orthogonality of Sigma_48
    q_oa = [
        6, 8, 9, 11, 13, 16, 18, 28, 34, 35, 36, 39, 49, 53, 54, 63,
        68, 79, 83, 85, 87, 89, 90, 94, 96, 97, 106, 109, 110, 120, 123, 124,
        129, 133, 135, 138, 140, 155, 158, 159, 160, 174, 179, 180, 184, 185, 186, 189,
        194, 195, 198, 200, 208, 209, 212, 221, 229, 233, 235, 236, 239, 242, 246, 247,
    ]
    q_oa_bad = list(q_oa)
    q_oa_bad[0] = 0
    woa_bad = fwht(indicator(q_oa_bad, 256))
    sigma_48 = [(u << 3) | v for u in (0, 1, 2, 4, 8, 16) for v in range(8)]
    assert any(woa_bad[s1 ^ s2] != 0 for i, s1 in enumerate(sigma_48) for s2 in sigma_48[i + 1:])
    mutations_passed += 1

    # Mutation 12: a 3-flat containing a weight-1 direction is not an OA(8,5,2,2)
    assert not is_oa_flat([0, 1, 2, 3, 4, 5, 6, 7])
    # and an 8-point set that is not a 3-flat is rejected
    assert not is_oa_flat([0, 3, 5, 6, 9, 10, 12, 31])
    mutations_passed += 1

    # Mutation 10: change one member of Sigma_32 -> orthogonality on Q* fails
    sigma_32 = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    ]  # the coordinate subspace F_2^5 x {0}
    s_bad = list(sigma_32)
    s_bad[1] = 64  # 64 is not in Sigma_32
    assert len(set(s_bad)) == 32
    assert any(wq[a ^ b] != 0 for i, a in enumerate(s_bad) for b in s_bad[i + 1:])
    mutations_passed += 1

    # Mutation 11: replace the basis vector 144 of H by 128 -> the per-coset
    # bound becomes 8 and the coset argument gives only 64 > 32
    zero_set = set(u for u in range(1, 256) if wq[u] == 0)
    h_bad = [0]
    for b in (1, 2, 36, 104, 128):
        h_bad = h_bad + [x ^ b for x in h_bad]
    b_bad, _ = max_clique_cayley_set([u for u in h_bad if u in zero_set], zero_set)
    assert b_bad * (256 // len(h_bad)) > 32
    mutations_passed += 1

    assert mutations_passed == 12
    print("[OK] Check 4 (mutations): 12/12 deliberate mutations caught as expected.")
    return {"mutations_caught": mutations_passed}


def main():
    summary = {}
    summary["check_1"] = check_1_theorem_1()
    summary["check_2"] = check_2_theorem_2()
    summary["check_3"] = check_3_theorem_3()
    summary["check_4"] = check_4_mutations()

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "summary.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("[OK] ALL 4 CHECKS COMPLETED (exact integer arithmetic, standard library only); summary written to verify/summary.json.")


if __name__ == "__main__":
    main()
