#!/usr/bin/env python3
"""
Clean-room independent verification and tamper-test suite for the quintic
Eisenstein lower bound R_{Z/4Z}((Z/4Z)[y]/(y^5 - 2 f(y))) >= 12 (f(0) = 1)
and exact rank-13 integer upper bound R_Z(Z[y]/(y^5 - 2)) <= 13.

Design constraints:
  - Pure Python 3 standard library only (zero third-party packages, zero floats).
  - Zero code shared with verify/quintic/ or verify/independent/liftcheck.py.
  - At most 4 worker processes.

Checks performed:
  1. Exact Z verification (125/125 entries) of data/upper/y5m2_r13_z_scheme.json,
     plus exact Z verification (225/225 entries) of Montgomery's (2005) 5-term
     13-product polynomial multiplication formula.
  2. Direct clean-room re-verification of all 658 H_lift orbits (15,434 rank-1
     bases, orbit-weighted total 1,707,520 decompositions) loaded directly from
     data/quintic/orbits_658_hlift.txt:
       - Verifies subspace dimension 11 and containment of all 5 slices of T_5/F_2.
       - Enumerates all 11-element rank-1 bases and uniquely solves for W over F_2.
       - Checks exact mod-2 multiplication tensor on all 125 entries.
       - Extracts Farkas dual certificates A in F_2^{5x5x5} and checks
         A * L = 0 (all 165 Jacobian columns) and <A, rhs> = 1 directly from the
         trilinear product without trusting Gaussian elimination:
           * Detailed dense triple-loop cross-check on a stratified sample of
             66 orbits (every 10th orbit).
           * Full exact direct dual check across all 658 orbits (15,434 bases)
             for all 32 mod-4 deformations (Z/4Z)[y]/(y^5 - 2 f(y)).
  3. Explicit adversarial tamper tests & positive controls:
       - Tamper 1: Corrupting 1 entry of y5m2_r13_z_scheme.json (in a, b, or c)
         MUST fail the exact Z tensor check.
       - Tamper 2: Corrupting 1 bit of a verified Farkas dual certificate A
         MUST fail the direct (A * L = 0 and <A, rhs> = 1) check (tested on
         non-orthogonal perturbations, support-bit removal of weight-1 witness,
         and full 125-bit single-flip sweep).
       - Tamper 3 / Positive Control: Replacing y^5 - 2 with y^5 (f = 0) and
         with y^5 - 2y (f = 2) MUST yield valid mod-4 lifts reconstructed in
         (Z/4Z)^{5x11} and verified on all 125/125 entries mod 4, whereas
         evaluating the y^5 lift against y^5 - 2 MUST fail on the carry entries.
"""

import copy
import json
import multiprocessing as mp
import os
import sys
import time

NWORKERS = 4


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Part 1: Exact Z polynomial tensors & Montgomery rank-13 verification
# ---------------------------------------------------------------------------

def exact_poly_mod_tensor_Z(n, mod_coeffs):
    """
    Exact multiplication tensor T[i][j][m] over Z for Z[y]/(y^n - sum mod_coeffs[r] y^r).
    Computed directly by polynomial remainder without any external helpers.
    """
    T = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            poly = [0] * (2 * n - 1)
            poly[i + j] = 1
            for deg in range(2 * n - 2, n - 1, -1):
                coeff = poly[deg]
                if coeff != 0:
                    poly[deg] = 0
                    shift = deg - n
                    for r in range(n):
                        poly[shift + r] += coeff * mod_coeffs[r]
            for m in range(n):
                T[i][j][m] = poly[m]
    return T


def verify_exact_Z_scheme(scheme_data, target_T):
    """
    Verify an explicit integer decomposition on all na * nb * nc entries over Z.
    Returns (ok, n_matches, n_total, first_mismatch).
    """
    na, nb, nc = scheme_data["dims"]
    terms = scheme_data["terms"]
    if len(terms) != scheme_data["rank"]:
        return False, 0, na * nb * nc, ("rank_mismatch", len(terms), scheme_data["rank"])
    for idx, t in enumerate(terms):
        for key, length in (("a", na), ("b", nb), ("c", nc)):
            vec = t[key]
            if len(vec) != length:
                return False, 0, na * nb * nc, ("len_mismatch", idx, key)
            for x in vec:
                if type(x) is not int:
                    return False, 0, na * nb * nc, ("non_int", idx, key, type(x).__name__)

    matches = 0
    first_bad = None
    for i in range(na):
        for j in range(nb):
            for m in range(nc):
                acc = 0
                for t in terms:
                    acc += t["a"][i] * t["b"][j] * t["c"][m]
                if acc == target_T[i][j][m]:
                    matches += 1
                elif first_bad is None:
                    first_bad = (i, j, m, acc, target_T[i][j][m])
    total = na * nb * nc
    return (matches == total), matches, total, first_bad


def verify_montgomery_full_5term_Z():
    """
    Verify Montgomery's (2005) 13-product exact integer formula for the full
    5-term polynomial product A(y) * B(y) (degree 8, 9 outputs, 225 entries over Z).
    """
    montgomery_terms = [
        ([ 1,  1,  1,  1,  1], [ 0,  0,  0,  1, -1,  1,  0,  0,  0]),
        ([ 1,  0, -1, -1, -1], [ 0,  0,  0, -1,  2, -2,  1,  0,  0]),
        ([ 1,  1,  1,  0, -1], [ 0,  0,  1, -2,  2, -1,  0,  0,  0]),
        ([ 1,  1,  0, -1, -1], [ 0,  0,  0,  1, -2,  1,  0,  0,  0]),
        ([ 1,  0, -1, -1,  0], [ 0,  0,  0,  0, -1,  2, -1,  0,  0]),
        ([ 0,  1,  1,  0, -1], [ 0,  0, -1,  2, -1,  0,  0,  0,  0]),
        ([ 0,  0,  0,  1,  1], [ 0,  0,  0, -1,  1,  0, -1,  1,  0]),
        ([ 1,  1,  0,  0,  0], [ 0,  1, -1,  0,  1, -1,  0,  0,  0]),
        ([ 1,  0,  0,  0, -1], [ 0,  0, -1,  3, -4,  3, -1,  0,  0]),
        ([ 0,  0,  0,  0,  1], [ 0,  0,  1, -3,  3, -2,  1, -1,  1]),
        ([ 0,  0,  0,  1,  0], [ 0,  0,  0,  0,  1, -2,  2, -1,  0]),
        ([ 0,  1,  0,  0,  0], [ 0, -1,  2, -2,  1,  0,  0,  0,  0]),
        ([ 1,  0,  0,  0,  0], [ 1, -1,  1, -2,  3, -3,  1,  0,  0]),
    ]
    assert len(montgomery_terms) == 13
    matches = 0
    for i in range(5):
        for j in range(5):
            for k in range(9):
                acc = sum(u[i] * u[j] * c[k] for u, c in montgomery_terms)
                tgt = 1 if (i + j == k) else 0
                assert acc == tgt, f"Montgomery mismatch at ({i},{j},{k}): {acc} != {tgt}"
                matches += 1
    assert matches == 225
    return matches


# ---------------------------------------------------------------------------
# Part 2: Clean-room F_2 subspace, rank-1 basis, and direct Farkas verification
# ---------------------------------------------------------------------------

def build_mod4_ring_tensor(f_bits):
    """
    Exact multiplication tensor T^{(4,f)}[i][j][m] in {0,1,2,3} for
    (Z/4Z)[y]/(y^5 - 2 * sum_{r=0}^4 f_r y^r), computed by direct reduction mod 4.
    """
    mod_coeffs = [2 * ((f_bits >> r) & 1) for r in range(5)]
    T_Z = exact_poly_mod_tensor_Z(5, mod_coeffs)
    return [[[T_Z[i][j][m] & 3 for m in range(5)] for j in range(5)] for i in range(5)]


# Precompute all 32 exact mod-4 tensors and the 5 standard F_2 slices of T_5/F_2
T4_ALL = tuple(build_mod4_ring_tensor(f) for f in range(32))

# Precompute the 5-bit vector representations and 25-bit rank-1 matrices
RANK1_ALL = []
for _u in range(1, 32):
    _u_bits = tuple((_u >> i) & 1 for i in range(5))
    for _v in range(1, 32):
        _v_bits = tuple((_v >> j) & 1 for j in range(5))
        _mat = 0
        for i in range(5):
            if _u_bits[i]:
                _mat |= _v << (5 * i)
        RANK1_ALL.append((_mat, _u_bits, _v_bits))
RANK1_ALL = tuple(RANK1_ALL)

T5_SLICES = []
for _m in range(5):
    _sl = 0
    for _i in range(5):
        _j = _m - _i
        if 0 <= _j < 5:
            _sl |= 1 << (5 * _i + _j)
    T5_SLICES.append(_sl)
T5_SLICES = tuple(T5_SLICES)


def direct_farkas_check_dense(A_coords, u_vecs, v_vecs, w_vecs, T4):
    """
    Elementary dense-loop Farkas certificate verifier (zero Gaussian elimination).
    Checks:
      1) A * L = 0 on all 165 Jacobian columns (55 dU, 55 dV, 55 dW),
      2) <A, (T4 - S)/2 mod 2> == 1 (mod 2), where S_{i,j,m} = sum_k u_{k,i} v_{k,j} w_{k,m}.
    Returns (orth_ok, pairing_val).
    """
    A_arr = [[[0] * 5 for _ in range(5)] for _ in range(5)]
    for i, j, m in A_coords:
        A_arr[i][j][m] ^= 1

    # 1) All 165 orthogonality checks directly via triple sums
    for k in range(11):
        uk, vk, wk = u_vecs[k], v_vecs[k], w_vecs[k]
        for i in range(5):
            acc = 0
            for j in range(5):
                if vk[j]:
                    for m in range(5):
                        if wk[m]:
                            acc ^= A_arr[i][j][m]
            if acc != 0:
                return False, 0
        for j in range(5):
            acc = 0
            for i in range(5):
                if uk[i]:
                    for m in range(5):
                        if wk[m]:
                            acc ^= A_arr[i][j][m]
            if acc != 0:
                return False, 0
        for m in range(5):
            acc = 0
            for i in range(5):
                if uk[i]:
                    for j in range(5):
                        if vk[j]:
                            acc ^= A_arr[i][j][m]
            if acc != 0:
                return False, 0

    # 2) Direct pairing <A, (T4 - S)/2 mod 2>
    pair = 0
    for i in range(5):
        for j in range(5):
            for m in range(5):
                if A_arr[i][j][m]:
                    s_int = 0
                    for k in range(11):
                        if u_vecs[k][i] and v_vecs[k][j] and w_vecs[k][m]:
                            s_int += 1
                    diff = T4[i][j][m] - s_int
                    assert (diff & 1) == 0, "Not a valid mod-2 decomposition!"
                    pair ^= (diff >> 1) & 1
    return True, pair


def direct_farkas_check_sparse(A_coords, u_vecs, v_vecs, w_vecs, T4):
    """
    Exact sparse-support Farkas certificate verifier (zero Gaussian elimination).
    Evaluates the identical trilinear orthogonality sums over support(A), and
    checks <A, (T4 - S)/2 mod 2> == 1 directly from (u_vecs, v_vecs, w_vecs, T4).
    """
    for k in range(11):
        uk, vk, wk = u_vecs[k], v_vecs[k], w_vecs[k]
        du = [0, 0, 0, 0, 0]
        dv = [0, 0, 0, 0, 0]
        dw = [0, 0, 0, 0, 0]
        for i, j, m in A_coords:
            if vk[j] and wk[m]:
                du[i] ^= 1
            if uk[i] and wk[m]:
                dv[j] ^= 1
            if uk[i] and vk[j]:
                dw[m] ^= 1
        if du[0] or du[1] or du[2] or du[3] or du[4]:
            return False, 0
        if dv[0] or dv[1] or dv[2] or dv[3] or dv[4]:
            return False, 0
        if dw[0] or dw[1] or dw[2] or dw[3] or dw[4]:
            return False, 0

    pair = 0
    for i, j, m in A_coords:
        s_int = 0
        for k in range(11):
            if u_vecs[k][i] and v_vecs[k][j] and w_vecs[k][m]:
                s_int += 1
        diff = T4[i][j][m] - s_int
        assert (diff & 1) == 0
        pair ^= (diff >> 1) & 1
    return True, pair


def decode_dual_coords(mask125):
    coords = []
    x = mask125
    while x:
        lsb = x & -x
        eq = lsb.bit_length() - 1
        coords.append((eq // 25, (eq // 5) % 5, eq % 5))
        x ^= lsb
    return coords


def build_jacobian_and_left_nullspace(u_vecs, v_vecs, w_vecs):
    """
    Build the 125 x 165 Jacobian L over F_2 and compute:
      - rank of L,
      - left-nullspace basis (dual vectors as 125-bit ints),
      - exact integer sum parity carry_S as a 125-bit int,
      - raw L rows (for tamper-test diagnostics).
    """
    L_rows = [0] * 125
    carry_S = 0
    for i in range(5):
        for j in range(5):
            for m in range(5):
                eq = (i * 5 + j) * 5 + m
                s_int = 0
                row_bits = 0
                for k in range(11):
                    ui = u_vecs[k][i]
                    vj = v_vecs[k][j]
                    wm = w_vecs[k][m]
                    if ui and vj and wm:
                        s_int += 1
                    if vj and wm:
                        row_bits |= 1 << (k * 5 + i)
                    if ui and wm:
                        row_bits |= 1 << (55 + k * 5 + j)
                    if ui and vj:
                        row_bits |= 1 << (110 + k * 5 + m)
                assert (s_int & 1) == (1 if (i + j == m) else 0)
                L_rows[eq] = row_bits
                if (s_int >> 1) & 1:
                    carry_S |= 1 << eq

    # Row-reduce a copy while tracking row combinations in combo[r]
    work = list(L_rows)
    combo = [1 << eq for eq in range(125)]
    rk = 0
    for col in range(165):
        if rk == 125:
            break
        cbit = 1 << col
        piv = -1
        for r in range(rk, 125):
            if work[r] & cbit:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            work[rk], work[piv] = work[piv], work[rk]
            combo[rk], combo[piv] = combo[piv], combo[rk]
        w_piv = work[rk]
        c_piv = combo[rk]
        for r in range(rk + 1, 125):
            if work[r] & cbit:
                work[r] ^= w_piv
                combo[r] ^= c_piv
        rk += 1

    dual_masks = combo[rk:]
    for r in range(rk, 125):
        assert work[r] == 0
    return rk, dual_masks, carry_S, L_rows


def solve_explicit_mod4_lift(u_vecs, v_vecs, w_vecs, f_bits):
    """
    Explicitly solve L * x = rhs over F_2, reconstruct (U4, V4, W4) over Z/4Z,
    and verify ALL 125 entries of sum_k U4[k][i]*V4[k][j]*W4[k][m] == T4[i][j][m] (mod 4).
    """
    T4 = T4_ALL[f_bits]
    aug = [0] * 125
    for i in range(5):
        for j in range(5):
            for m in range(5):
                eq = (i * 5 + j) * 5 + m
                s_int = 0
                row_bits = 0
                for k in range(11):
                    ui, vj, wm = u_vecs[k][i], v_vecs[k][j], w_vecs[k][m]
                    if ui and vj and wm:
                        s_int += 1
                    if vj and wm:
                        row_bits |= 1 << (k * 5 + i)
                    if ui and wm:
                        row_bits |= 1 << (55 + k * 5 + j)
                    if ui and vj:
                        row_bits |= 1 << (110 + k * 5 + m)
                diff = T4[i][j][m] - s_int
                assert (diff & 1) == 0
                if (diff >> 1) & 1:
                    row_bits |= 1 << 165
                aug[eq] = row_bits

    piv_cols = []
    rk = 0
    for col in range(165):
        if rk == 125:
            break
        cbit = 1 << col
        piv = -1
        for r in range(rk, 125):
            if aug[r] & cbit:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            aug[rk], aug[piv] = aug[piv], aug[rk]
        p_row = aug[rk]
        for r in range(125):
            if r != rk and (aug[r] & cbit):
                aug[r] ^= p_row
        piv_cols.append(col)
        rk += 1

    for r in range(rk, 125):
        if aug[r] & (1 << 165):
            return None

    x = [0] * 165
    for r, col in enumerate(piv_cols):
        x[col] = (aug[r] >> 165) & 1

    U4 = [[(u_vecs[k][i] + 2 * x[k * 5 + i]) & 3 for i in range(5)] for k in range(11)]
    V4 = [[(v_vecs[k][j] + 2 * x[55 + k * 5 + j]) & 3 for j in range(5)] for k in range(11)]
    W4 = [[(w_vecs[k][m] + 2 * x[110 + k * 5 + m]) & 3 for m in range(5)] for k in range(11)]

    # Verify all 125 entries directly mod 4
    matches = 0
    for i in range(5):
        for j in range(5):
            for m in range(5):
                s4 = sum(U4[k][i] * V4[k][j] * W4[k][m] for k in range(11)) & 3
                if s4 == T4[i][j][m]:
                    matches += 1
    assert matches == 125, f"Expected 125/125 mod-4 matches, got {matches}"
    return U4, V4, W4


# Precompute carry masks for all 32 f for fast dual pairing lookup before direct check
DELTA_MASKS = []
for _f in range(32):
    _T4 = T4_ALL[_f]
    _dm = 0
    for _i in range(5):
        for _j in range(5):
            for _m in range(5):
                if (_T4[_i][_j][_m] >> 1) & 1:
                    _dm |= 1 << ((_i * 5 + _j) * 5 + _m)
    DELTA_MASKS.append(_dm)
DELTA_MASKS = tuple(DELTA_MASKS)


def _verify_orbit_batch(items):
    """
    Worker over assigned (orbit_idx, orb_size, basis_11) tuples.
    Performs full clean-room verification + direct Farkas dual checks.
    """
    lift_cnt = [0] * 32
    unsat_cnt = [0] * 32
    tot_bases = 0
    weighted_bases = 0
    direct_dual_checks_sparse = 0
    direct_dual_checks_dense = 0
    sample_bases_checked = 0
    tamper_witness = None  # Capture (u_vecs, v_vecs, w_vecs, dual_mask_f1, dual_wt1_mask)
    wt1_witness = None
    liftable_f2_base = None

    for orb_idx, orb_sz, basis_11 in items:
        # Verify basis_11 has exact dim 11 over F_2 and spans all 5 slices of T_5
        echelon = {}
        for vec in basis_11:
            x = vec
            while x:
                h = x.bit_length() - 1
                if h in echelon:
                    x ^= echelon[h]
                else:
                    echelon[h] = x
                    break
        assert len(echelon) == 11, f"Orbit {orb_idx}: dim != 11"

        def in_V(mat):
            x = mat
            while x:
                h = x.bit_length() - 1
                if h in echelon:
                    x ^= echelon[h]
                else:
                    return False
            return True

        for sl in T5_SLICES:
            assert in_V(sl), f"Orbit {orb_idx}: T_5 slice not in V!"

        # Collect all rank-1 matrices in V
        r1_in_V = [item for item in RANK1_ALL if in_V(item[0])]
        nr1 = len(r1_in_V)
        is_sample_orbit = (orb_idx % 10 == 0)

        # Enumerate every 11-element linearly independent rank-1 subset
        picked = [0] * 11
        bases_here = 0

        def dfs(pos, depth, piv_map):
            nonlocal tot_bases, bases_here, direct_dual_checks_sparse
            nonlocal direct_dual_checks_dense, sample_bases_checked
            nonlocal tamper_witness, wt1_witness, liftable_f2_base

            if depth == 11:
                bases_here += 1
                tot_bases += 1
                u_vecs = [r1_in_V[picked[k]][1] for k in range(11)]
                v_vecs = [r1_in_V[picked[k]][2] for k in range(11)]

                # Solve uniquely for W_m over F_2 via independent RREF of picked mats
                b_vecs = []
                b_comb = []
                b_piv = []
                for k in range(11):
                    v = r1_in_V[picked[k]][0]
                    c = 1 << k
                    for p in range(k):
                        if (v >> b_piv[p]) & 1:
                            v ^= b_vecs[p]
                            c ^= b_comb[p]
                    assert v != 0
                    pb = v.bit_length() - 1
                    for p in range(k):
                        if (b_vecs[p] >> pb) & 1:
                            b_vecs[p] ^= v
                            b_comb[p] ^= c
                    b_vecs.append(v)
                    b_comb.append(c)
                    b_piv.append(pb)

                w_cols_list = [[0] * 5 for _ in range(11)]
                for m in range(5):
                    v = T5_SLICES[m]
                    c = 0
                    for k in range(11):
                        if (v >> b_piv[k]) & 1:
                            v ^= b_vecs[k]
                            c ^= b_comb[k]
                    assert v == 0
                    for k in range(11):
                        if (c >> k) & 1:
                            w_cols_list[k][m] = 1
                w_vecs = [tuple(wc) for wc in w_cols_list]

                rk, dual_masks, carry_S, _ = build_jacobian_and_left_nullspace(u_vecs, v_vecs, w_vecs)
                assert 102 <= rk <= 112

                # Check every dual vector directly for y^5 - 2 (and all 16 Eisenstein rings)
                # Cache verified dual vectors for this basis so we don't repeat identical checks
                verified_dual_coords = {}
                for f in range(32):
                    rhs_mask = carry_S ^ DELTA_MASKS[f]
                    killer = None
                    for A_mask in dual_masks:
                        if popcount(A_mask & rhs_mask) & 1:
                            killer = A_mask
                            break
                    if killer is not None:
                        unsat_cnt[f] += 1
                        # Directly verify killer WITHOUT trusting Gaussian elimination!
                        if killer not in verified_dual_coords:
                            coords = decode_dual_coords(killer)
                            ok_sp, pair_sp = direct_farkas_check_sparse(
                                coords, u_vecs, v_vecs, w_vecs, T4_ALL[f]
                            )
                            assert ok_sp and pair_sp == 1, f"Direct sparse Farkas check failed! f={f}"
                            direct_dual_checks_sparse += 1
                            verified_dual_coords[killer] = coords
                            if is_sample_orbit and f == 1:
                                ok_dn, pair_dn = direct_farkas_check_dense(
                                    coords, u_vecs, v_vecs, w_vecs, T4_ALL[1]
                                )
                                assert ok_dn and pair_dn == 1, "Dense vs sparse Farkas mismatch!"
                                direct_dual_checks_dense += 1
                        else:
                            # Already verified A * L = 0 directly; still verify direct pairing for this f
                            coords = verified_dual_coords[killer]
                            pair = 0
                            for i, j, m in coords:
                                s_int = sum(
                                    1 for k in range(11)
                                    if u_vecs[k][i] and v_vecs[k][j] and w_vecs[k][m]
                                )
                                pair ^= ((T4_ALL[f][i][j][m] - s_int) >> 1) & 1
                            assert pair == 1

                        if f == 1:
                            if tamper_witness is None and popcount(killer) >= 4:
                                tamper_witness = (u_vecs, v_vecs, w_vecs, killer)
                            if wt1_witness is None and popcount(killer) == 1:
                                wt1_witness = (u_vecs, v_vecs, w_vecs, killer)
                    else:
                        lift_cnt[f] += 1
                        if f == 2 and liftable_f2_base is None:
                            liftable_f2_base = (u_vecs, v_vecs, w_vecs)

                if is_sample_orbit:
                    sample_bases_checked += 1
                return

            if pos == nr1 or depth + (nr1 - pos) < 11:
                return

            v = r1_in_V[pos][0]
            x = v
            while x:
                h = x.bit_length() - 1
                if h in piv_map:
                    x ^= piv_map[h]
                else:
                    break
            if x != 0:
                picked[depth] = pos
                nxt_piv = dict(piv_map)
                nxt_piv[x.bit_length() - 1] = x
                dfs(pos + 1, depth + 1, nxt_piv)
            dfs(pos + 1, depth, piv_map)

        dfs(0, 0, {})
        weighted_bases += orb_sz * bases_here

    return (
        lift_cnt, unsat_cnt, tot_bases, weighted_bases,
        direct_dual_checks_sparse, direct_dual_checks_dense,
        sample_bases_checked, tamper_witness, wt1_witness, liftable_f2_base,
    )


def main():
    t0 = time.time()
    script_dir = os.path.dirname(os.path.abspath(__file__))
    repo_root = os.path.normpath(os.path.join(script_dir, "..", ".."))

    ub13_path = os.path.join(repo_root, "data", "upper", "y5m2_r13_z_scheme.json")
    orbits_path = (
        sys.argv[1]
        if len(sys.argv) > 1
        else os.path.join(repo_root, "data", "quintic", "orbits_658_hlift.txt")
    )

    print("=== Clean-Room Quintic Eisenstein Verifier & Tamper Tests ===", flush=True)

    # -----------------------------------------------------------------------
    # 1. Exact Z rank-13 upper bound verification (Montgomery 2005)
    # -----------------------------------------------------------------------
    m_matches = verify_montgomery_full_5term_Z()
    print(f"[1a] Montgomery (2005) full 5-term product over Z: {m_matches}/225 EXACT", flush=True)

    with open(ub13_path) as f:
        ub13 = json.load(f)
    T_y5m2_Z = exact_poly_mod_tensor_Z(5, [2, 0, 0, 0, 0])
    ok_ub, n_ok, n_tot, first_bad = verify_exact_Z_scheme(ub13, T_y5m2_Z)
    assert ok_ub and n_ok == 125 and n_tot == 125 and first_bad is None
    max_abs = max(abs(x) for t in ub13["terms"] for k in ("a", "b", "c") for x in t[k])
    print(
        f"[1b] Z[y]/(y^5 - 2) rank-13 scheme (y5m2_r13_z_scheme.json): "
        f"{n_ok}/{n_tot} EXACT over Z (rank={ub13['rank']}, max|coef|={max_abs})",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # 2. Independent direct Farkas dual verification across all 658 H_lift orbits
    # -----------------------------------------------------------------------
    t_orb = time.time()
    with open(orbits_path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    n_orbs = int(lines[0])
    assert n_orbs == 658
    orbit_items = []
    for idx, ln in enumerate(lines[1:]):
        parts = ln.split()
        sz = int(parts[0])
        basis_11 = tuple(int(tok, 16) for tok in parts[1:])
        assert len(basis_11) == 11
        orbit_items.append((idx, sz, basis_11))
    assert len(orbit_items) == 658
    assert sum(sz for _, sz, _ in orbit_items) == 146944

    chunks = [orbit_items[i::NWORKERS] for i in range(NWORKERS)]
    with mp.Pool(processes=NWORKERS) as pool:
        batch_res = pool.map(_verify_orbit_batch, chunks)

    lift_cnt = [0] * 32
    unsat_cnt = [0] * 32
    tot_bases = 0
    weighted_bases = 0
    direct_sparse = 0
    direct_dense = 0
    sample_bases = 0
    tamper_witness = None
    wt1_witness = None
    liftable_f2_base = None

    for res in batch_res:
        lc, uc, tb, wb, dsp, ddn, sb, tw, w1w, lf2 = res
        for f in range(32):
            lift_cnt[f] += lc[f]
            unsat_cnt[f] += uc[f]
        tot_bases += tb
        weighted_bases += wb
        direct_sparse += dsp
        direct_dense += ddn
        sample_bases += sb
        if tamper_witness is None and tw is not None:
            tamper_witness = tw
        if wt1_witness is None and w1w is not None:
            wt1_witness = w1w
        if liftable_f2_base is None and lf2 is not None:
            liftable_f2_base = lf2

    assert tot_bases == 15434
    assert weighted_bases == 1707520
    assert tamper_witness is not None and wt1_witness is not None and liftable_f2_base is not None

    eisenstein_unsat = 0
    f01_ok = 0
    f00_ok = 0
    for f in range(32):
        assert lift_cnt[f] + unsat_cnt[f] == 15434
        if f & 1:
            assert lift_cnt[f] == 0 and unsat_cnt[f] == 15434
            eisenstein_unsat += 1
        elif f & 2:
            assert lift_cnt[f] == 5427 and unsat_cnt[f] == 10007
            f01_ok += 1
        else:
            assert lift_cnt[f] == 15434 and unsat_cnt[f] == 0
            f00_ok += 1

    print(
        f"[2] Clean-room Farkas dual verification across ALL 658 H_lift orbits ({time.time() - t_orb:.2f}s):\n"
        f"    Orbits verified: 658 (sum of orbit sizes = 146,944)\n"
        f"    Rank-1 bases verified: {tot_bases} (orbit-weighted total = {weighted_bases})\n"
        f"    Direct zero-GE Farkas checks: {direct_sparse} sparse + {direct_dense} dense cross-checks ({sample_bases} stratified-sample bases)\n"
        f"    32-ring dichotomy: {eisenstein_unsat}/16 Eisenstein (f0=1) -> 0/15434 lifts (15434 Farkas UNSAT);\n"
        f"                       {f01_ok}/8 rings (f0=0,f1=1) -> 5427/15434 lifts;\n"
        f"                       {f00_ok}/8 rings (f0=0,f1=0) -> 15434/15434 lifts.",
        flush=True,
    )

    # -----------------------------------------------------------------------
    # 3. Explicit Adversarial Tamper Tests & Positive Controls
    # -----------------------------------------------------------------------
    print("[3] Adversarial Tamper Tests & Positive Controls:", flush=True)

    # Tamper Test 1: Corrupt 1 entry of rank-13 Z decomposition (in a, b, and c)
    for label, term_i, field_k, pos_i, delta in [
        ("a[0][0]+1", 0, "a", 0, 1),
        ("b[5][2]+1", 5, "b", 2, 1),
        ("c[12][4]-1", 12, "c", 4, -1),
    ]:
        bad_ub = copy.deepcopy(ub13)
        bad_ub["terms"][term_i][field_k][pos_i] += delta
        ok_t, n_match, _, _ = verify_exact_Z_scheme(bad_ub, T_y5m2_Z)
        assert not ok_t and n_match < 125, f"Tamper {label} was NOT caught!"
        print(f"    [TAMPER PASS] UB13 corrupted ({label}): rejected ({125 - n_match} mismatches / 125)", flush=True)

    # Tamper Test 2: Corrupt 1 bit of verified Farkas dual certificates
    u_tw, v_tw, w_tw, A_tw = tamper_witness
    rk_tw, _, carry_tw, L_rows_tw = build_jacobian_and_left_nullspace(u_tw, v_tw, w_tw)
    rhs1_tw = carry_tw ^ DELTA_MASKS[1]
    ok_orig, pair_orig = direct_farkas_check_dense(decode_dual_coords(A_tw), u_tw, v_tw, w_tw, T4_ALL[1])
    assert ok_orig and pair_orig == 1

    # Sweep ALL 125 single-bit flips of A_tw:
    #   - Every flip at eq with L_rows_tw[eq] != 0 MUST fail A * L = 0.
    #   - Every flip at eq with L_rows_tw[eq] == 0 and rhs1_tw bit == 1 MUST fail <A, rhs> = 1.
    failed_orth = 0
    failed_pair = 0
    still_valid_zero_row = 0
    for eq in range(125):
        A_flip = A_tw ^ (1 << eq)
        ok_f, pair_f = direct_farkas_check_sparse(decode_dual_coords(A_flip), u_tw, v_tw, w_tw, T4_ALL[1])
        if L_rows_tw[eq] != 0:
            assert not ok_f, f"Single-bit flip at non-zero Jacobian row {eq} was NOT rejected!"
            failed_orth += 1
        else:
            assert ok_f
            if (rhs1_tw >> eq) & 1:
                assert pair_f == 0, f"Flip at rhs=1 zero-row {eq} did not flip pairing!"
                failed_pair += 1
            else:
                assert pair_f == 1
                still_valid_zero_row += 1
    assert failed_orth > 0 and failed_orth + failed_pair + still_valid_zero_row == 125
    print(
        f"    [TAMPER PASS] Farkas dual 125 single-bit flips (wt={popcount(A_tw)}): "
        f"{failed_orth} rejected by A*L!=0, {failed_pair} rejected by <A,rhs>!=1, "
        f"{still_valid_zero_row} trivial zero-row zero-rhs shifts.",
        flush=True,
    )

    # Also test weight-1 witness corruption (flipping its unique support bit -> A = 0)
    u_w1, v_w1, w_w1, A_w1 = wt1_witness
    assert popcount(A_w1) == 1
    ok_w1, pair_w1 = direct_farkas_check_dense(decode_dual_coords(A_w1), u_w1, v_w1, w_w1, T4_ALL[1])
    assert ok_w1 and pair_w1 == 1
    ok_w1_bad, pair_w1_bad = direct_farkas_check_dense([], u_w1, v_w1, w_w1, T4_ALL[1])
    assert ok_w1_bad and pair_w1_bad == 0
    print(
        f"    [TAMPER PASS] Weight-1 Farkas witness {decode_dual_coords(A_w1)} corrupted to 0: "
        f"rejected (<A, rhs> = {pair_w1_bad} != 1).",
        flush=True,
    )

    # Tamper Test 3 / Positive Control: Change y^5 - 2 -> y^5 (and y^5 - 2y)
    # On the EXACT same F_2 base (u_tw, v_tw, w_tw) where y^5 - 2 was UNSAT:
    assert solve_explicit_mod4_lift(u_tw, v_tw, w_tw, 1) is None
    lift_y5 = solve_explicit_mod4_lift(u_tw, v_tw, w_tw, 0)
    assert lift_y5 is not None
    U4_0, V4_0, W4_0 = lift_y5
    # Verify that the valid y^5 mod-4 lift FAILS against y^5 - 2 on all 10 carry entries!
    mismatches_vs_y5m2 = 0
    for i in range(5):
        for j in range(5):
            for m in range(5):
                s4 = sum(U4_0[k][i] * V4_0[k][j] * W4_0[k][m] for k in range(11)) & 3
                if s4 != T4_ALL[1][i][j][m]:
                    mismatches_vs_y5m2 += 1
    assert mismatches_vs_y5m2 == 10
    print(
        f"    [POS-CTRL PASS] Same F_2 base with y^5 - 2 -> y^5: explicit mod-4 lift verified 125/125 "
        f"(and fails y^5 - 2 on exactly {mismatches_vs_y5m2}/125 carry entries).",
        flush=True,
    )

    # Also test non-isotopic positive control y^5 - 2y (f = 2)
    u_f2, v_f2, w_f2 = liftable_f2_base
    assert solve_explicit_mod4_lift(u_f2, v_f2, w_f2, 1) is None
    lift_y5m2y = solve_explicit_mod4_lift(u_f2, v_f2, w_f2, 2)
    assert lift_y5m2y is not None
    print(
        "    [POS-CTRL PASS] Non-isotopic deformation y^5 - 2y (f=2): explicit rank-11 mod-4 lift verified 125/125.",
        flush=True,
    )

    print(f"\nALL CLEAN-ROOM QUINTIC & TAMPER CHECKS PASSED IN {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
