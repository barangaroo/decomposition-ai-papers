#!/usr/bin/env python3
"""First exact verifier: Python 3 standard library only (no external programs, no floating point in any check).

Verifies Theorem 1 & Theorem 2 for all 9 dimensions d = 7..15 (and BPR base cases d = 7, 8)
using ONLY exact Python `int` and `fractions.Fraction` arithmetic:
  1. Refuses `python3 -O` (assertions cannot be disabled).
  2. Compares with the bounds of Bondarenko-Prymak-Radchenko (arXiv:2011.06398v3, Theorem 1).
  3. Independently counts distinct antipodal orbits and total points |A_d| = 2 k_d, verifying
     no duplicate orbits and cross-checking full explicit point enumeration on d = 7, 8, 9.
  4. Rebuilds the exact integer outer polar polytope P_Q = {x : A x <= b} with S = 2^scale_bits
     and verifies R_j^2 >= S^2 ||v^(j)||_2^2 > (R_j - 1)^2 in exact integer arithmetic.
  5. Verifies exact rational Farkas boundedness certificates A^T lambda^+ = e_1, A^T lambda^- = -e_d
     (lambda^+, lambda^- >= 0), unconditionally proving P_Q is bounded and 0 in int(conv(A_d)).
  6. Verifies exact 1-skeleton completeness of V_d:
     - every v in V_d satisfies A v <= b and rank(A_{I(v)}) = d (hence V_d subset ext(P_Q)),
     - every extreme ray u of the tangent cone K_v = {u : A_{I(v)} u <= 0} (computed via exact
       Gauss-Jordan inverse for simple vertices and exact Fukuda-Prodon DD for degenerate vertices)
       hits a neighbor vertex v + t* u that belongs to V_d.
     By Lemma 4 of the paper this proves V_d = ext(P_Q) without any external solver.
  7. Verifies max_{v in V_d} ||v||_2^2 < 2d / (d - 1) strictly in exact Fraction arithmetic.

Usage:
  python3 verifier_exact.py                  # verify all 9 dimensions d = 7..15
  python3 verifier_exact.py --base           # verify BPR base cases d = 7, 8
  python3 verifier_exact.py --stress         # run all checks + 8 lethal mutation tests
"""
from __future__ import annotations
import argparse
import itertools
import json
import math
import os
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")


# Bondarenko-Prymak-Radchenko, arXiv:2011.06398v3, Theorem 1.
BPR_W = {7: 112, 8: 240, 9: 470, 10: 692, 11: 2024, 12: 3832, 13: 7074, 14: 11132, 15: 16442}


def isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def gcd_list(vals: list[int]) -> int:
    g = 0
    for x in vals:
        g = math.gcd(g, abs(x))
        if g == 1:
            return 1
    return g or 1


def prim_int_vec(vec: list[Fraction]) -> tuple[int, ...]:
    lcm_d = 1
    for x in vec:
        lcm_d = math.lcm(lcm_d, x.denominator)
    ints = [int(x * lcm_d) for x in vec]
    g = gcd_list(ints)
    assert g > 0
    return tuple(x // g for x in ints)


def canonical_orbit_key(v: tuple[int, ...]) -> tuple[int, ...]:
    """Canonical key for the +- S_d-orbit of primitive integer vector v (up to positive scalar)."""
    assert any(x != 0 for x in v), "Zero generator vector!"
    g = gcd_list(list(v))
    vp = tuple(x // g for x in v)
    s_pos = tuple(sorted(vp, reverse=True))
    s_neg = tuple(sorted((-x for x in vp), reverse=True))
    return min(s_pos, s_neg)


def exact_orbit_line_count(v: tuple[int, ...]) -> int:
    c = Counter(v)
    d = len(v)
    n_perm = math.factorial(d)
    for mult in c.values():
        n_perm //= math.factorial(mult)
    neg_c = Counter(-x for x in v)
    if neg_c == c:
        assert n_perm % 2 == 0
        return n_perm // 2
    return n_perm


def explicit_orbit_point_count_small(gens: list[tuple[int, ...]]) -> int:
    """Direct explicit set enumeration of A = union (+- O_{S_d}(v)) for small d <= 9 (exact cross-check)."""
    pts: set[tuple[int, ...]] = set()
    for v in gens:
        g = gcd_list(list(v))
        vp = tuple(x // g for x in v)
        # Generate all distinct permutations of vp and -vp via recursive multiset permutations
        for sign in (1, -1):
            sv = sorted(sign * x for x in vp)
            # Standard next-permutation loop
            while True:
                pts.add(tuple(sv))
                # Find rightmost i with sv[i] < sv[i+1]
                i = len(sv) - 2
                while i >= 0 and sv[i] >= sv[i + 1]:
                    i -= 1
                if i < 0:
                    break
                j = len(sv) - 1
                while sv[j] <= sv[i]:
                    j -= 1
                sv[i], sv[j] = sv[j], sv[i]
                sv[i + 1:] = reversed(sv[i + 1:])
    # Verify exact antipodality: for every p in pts, -p in pts
    for p in pts:
        assert tuple(-x for x in p) in pts
    return len(pts)


def build_exact_H(
    d: int,
    gens: list[tuple[int, ...]],
    scale_bits: int,
    supplied_R_list: list[int] | None = None,
) -> tuple[list[tuple[int, ...]], list[int], list[int]]:
    """Build exact integer outer polar polytope P_Q = {x : A x <= b}. Returns (A, b, R_list).
    If `supplied_R_list` is given, verifies R_j^2 >= S^2 ||v^(j)||_2^2 on the supplied ceilings directly.
    """
    assert scale_bits >= 1
    S = 1 << scale_bits
    A: list[tuple[int, ...]] = []
    b: list[int] = []
    # Chamber inequalities: x_i >= x_{i+1}  <=>  -x_i + x_{i+1} <= 0
    for i in range(d - 1):
        row = [0] * d
        row[i] = -1
        row[i + 1] = 1
        A.append(tuple(row))
        b.append(0)
    # Involution halving wall: sum x_i >= 0  <=>  -sum x_i <= 0
    A.append(tuple([-1] * d))
    b.append(0)

    if supplied_R_list is not None:
        assert len(supplied_R_list) == len(gens), "supplied_R_list length mismatch!"

    seen_rows: set[tuple[int, tuple[int, ...]]] = set()
    R_list: list[int] = []
    for idx_g, v in enumerate(gens):
        n2 = sum(c * c for c in v)
        assert n2 > 0
        if supplied_R_list is not None:
            R = int(supplied_R_list[idx_g])
            assert R > 0 and R * R >= n2 * S * S, "Norm ceiling R is NOT an upper bound!"
        else:
            R = isqrt_ceil(n2 * S * S)
            # Strict integer soundness verification of the minimal norm ceiling
            assert R * R >= n2 * S * S, "Norm ceiling R is NOT an upper bound!"
            assert (R - 1) * (R - 1) < n2 * S * S, "Norm ceiling R is not minimal!"
        R_list.append(R)
        for sign in (1, -1):
            u = tuple(sorted((sign * c for c in v), reverse=True))
            key = (R, u)
            if key not in seen_rows:
                seen_rows.add(key)
                A.append(tuple(S * c for c in u))
                b.append(R)
    return A, b, R_list


def verify_farkas_boundedness(
    d: int,
    A: list[tuple[int, ...]],
    b: list[int],
    lam_e1: list[Fraction],
    lam_neg_ed: list[Fraction],
) -> tuple[Fraction, Fraction]:
    """Verify A^T lam_e1 = e_1 and A^T lam_neg_ed = -e_d with lam >= 0.
    Proves x_1 <= M_+ and -x_d <= M_-, hence -M_- <= x_d <= x_k <= x_1 <= M_+ for all x in P_Q.
    """
    m = len(A)
    assert len(lam_e1) == m and len(lam_neg_ed) == m
    for x in lam_e1:
        assert x >= 0, f"Negative Farkas multiplier in lam_e1: {x}"
    for x in lam_neg_ed:
        assert x >= 0, f"Negative Farkas multiplier in lam_neg_ed: {x}"
    for coord in range(d):
        s_pos = sum(lam_e1[i] * A[i][coord] for i in range(m))
        target_pos = 1 if coord == 0 else 0
        assert s_pos == target_pos, f"Farkas e_1 mismatch at coord {coord}: {s_pos} != {target_pos}"
        s_neg = sum(lam_neg_ed[i] * A[i][coord] for i in range(m))
        target_neg = -1 if coord == d - 1 else 0
        assert s_neg == target_neg, f"Farkas -e_d mismatch at coord {coord}: {s_neg} != {target_neg}"
    M_pos = sum(lam_e1[i] * b[i] for i in range(m))
    M_neg = sum(lam_neg_ed[i] * b[i] for i in range(m))
    assert M_pos >= 0 and M_neg >= 0
    return M_pos, M_neg


def exact_basis_and_inverse(rows: list[tuple[int, ...]], d: int) -> tuple[list[int], list[list[Fraction]]]:
    basis_idx: list[int] = []
    piv_cols: list[int] = []
    echelon: list[list[Fraction]] = []
    for idx, r in enumerate(rows):
        vec = [Fraction(x) for x in r]
        for pc, erow in zip(piv_cols, echelon):
            f = vec[pc]
            if f:
                for c in range(d):
                    vec[c] -= f * erow[c]
        pc_new = -1
        for c in range(d):
            if vec[c] != 0:
                pc_new = c
                break
        if pc_new != -1:
            inv = Fraction(1) / vec[pc_new]
            piv_cols.append(pc_new)
            echelon.append([x * inv for x in vec])
            basis_idx.append(idx)
            if len(basis_idx) == d:
                break
    assert len(basis_idx) == d, f"Active set rank {len(basis_idx)} < d={d}: not a vertex!"

    M = [
        [Fraction(x) for x in rows[i]] + [Fraction(1 if ri == ci else 0) for ci in range(d)]
        for ri, i in enumerate(basis_idx)
    ]
    for col in range(d):
        piv = -1
        for ri in range(col, d):
            if M[ri][col] != 0:
                piv = ri
                break
        assert piv != -1, "Singular basis matrix!"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for ri in range(d):
            if ri != col and M[ri][col] != 0:
                f = M[ri][col]
                M[ri] = [M[ri][j] - f * M[col][j] for j in range(2 * d)]
    B_inv = [M[ri][d:] for ri in range(d)]
    return basis_idx, B_inv


def tangent_cone_extreme_rays(active_rows: list[tuple[int, ...]], d: int) -> list[tuple[int, ...]]:
    """Exact extreme rays of pointed cone {u : r^T u <= 0 for all r in active_rows}."""
    basis_idx, B_inv = exact_basis_and_inverse(active_rows, d)
    basis_set = set(basis_idx)
    rays: list[tuple[int, ...]] = []
    zsets: list[int] = []
    full_mask = 0
    for idx in basis_idx:
        full_mask |= (1 << idx)
    for k in range(d):
        col = [-B_inv[ri][k] for ri in range(d)]
        rays.append(prim_int_vec(col))
        zsets.append(full_mask ^ (1 << basis_idx[k]))

    extra_idx = [i for i in range(len(active_rows)) if i not in basis_set]
    for ei in extra_idx:
        c = active_rows[ei]
        bit = 1 << ei
        pos: list[int] = []
        neg: list[int] = []
        zero: list[int] = []
        dots: list[int] = []
        for ir, u in enumerate(rays):
            val = sum(ci * ui for ci, ui in zip(c, u))
            dots.append(val)
            if val > 0:
                pos.append(ir)
            elif val < 0:
                neg.append(ir)
            else:
                zero.append(ir)
        if not pos:
            for ir in zero:
                zsets[ir] |= bit
            continue
        new_rays: list[tuple[int, ...]] = []
        new_zsets: list[int] = []
        for ir in zero:
            new_rays.append(rays[ir])
            new_zsets.append(zsets[ir] | bit)
        for ir in neg:
            new_rays.append(rays[ir])
            new_zsets.append(zsets[ir])
        n_cur = len(rays)
        for p in pos:
            zp = zsets[p]
            dp = dots[p]
            up = rays[p]
            for n in neg:
                z_inter = zp & zsets[n]
                if bin(z_inter).count("1") < d - 2:
                    continue
                adj = True
                for w in range(n_cur):
                    if w != p and w != n and (zsets[w] & z_inter) == z_inter:
                        adj = False
                        break
                if adj:
                    dn = dots[n]
                    un = rays[n]
                    a_pos = -dn
                    b_pos = dp
                    comb = [a_pos * up[j] + b_pos * un[j] for j in range(d)]
                    g = gcd_list(comb)
                    new_rays.append(tuple(x // g for x in comb))
                    new_zsets.append(z_inter | bit)
        rays = new_rays
        zsets = new_zsets
    return rays


def decode_vertices(enc: list) -> list[tuple[Fraction, ...]]:
    verts = []
    for D, nums in enc:
        assert isinstance(D, int) and D > 0
        verts.append(tuple(Fraction(int(n), D) for n in nums))
    return verts


def verify_record(rec: dict, check_bpr_improvement: bool = True, supplied_R_list: list[int] | None = None) -> dict:
    """Full exact verification of a single dimension record. Raises AssertionError on any failure."""
    t0 = time.perf_counter()
    d = int(rec["d"])
    scale_bits = int(rec["scale_bits"])
    gens = [tuple(int(x) for x in g) for g in rec["generators"]]
    assert d >= 2
    assert len(gens) >= 1
    for g in gens:
        assert len(g) == d

    # 1. Orbit distinctness & cardinality
    seen_orbits: set[tuple[int, ...]] = set()
    k_total = 0
    for g in gens:
        ok = canonical_orbit_key(g)
        assert ok not in seen_orbits, f"Duplicate +- S_d orbit detected at d={d}: {g}"
        seen_orbits.add(ok)
        k_total += exact_orbit_line_count(g)
    assert k_total == int(rec["n_lines"]), f"Line count mismatch: {k_total} != {rec['n_lines']}"
    assert 2 * k_total == int(rec["n_points"]), "Point count != 2 * line count"
    if check_bpr_improvement and d in BPR_W:
        assert 2 * k_total < BPR_W[d], f"Not a strict improvement over BPR at d={d}: {2*k_total} >= {BPR_W[d]}"

    # Cross-check exact explicit point enumeration on small dimensions d <= 9
    if d <= 9:
        n_explicit = explicit_orbit_point_count_small(gens)
        assert n_explicit == 2 * k_total, f"Explicit orbit enumeration mismatch at d={d}: {n_explicit} != {2*k_total}"

    # 2. Exact integer H-representation + norm-ceiling soundness
    A, b, R_list = build_exact_H(d, gens, scale_bits, supplied_R_list=supplied_R_list)

    assert len(b) == int(rec["n_inequalities"]), f"Inequality count mismatch at d={d}"

    # 3. Exact Farkas boundedness (also proves 0 in int(conv(A_d)))
    lam_e1 = [Fraction(int(n), int(den)) for n, den in rec["farkas_e1"]]
    lam_neg_ed = [Fraction(int(n), int(den)) for n, den in rec["farkas_neg_ed"]]
    M_pos, M_neg = verify_farkas_boundedness(d, A, b, lam_e1, lam_neg_ed)

    # 4. Exact 1-skeleton completeness & norm bound
    verts = decode_vertices(rec["vertices_common_den"])
    V_set = set(verts)
    assert len(V_set) == len(verts) and len(V_set) == int(rec["n_vertices"]) and len(V_set) > 0

    m = len(b)
    max_n2 = Fraction(0)
    max_deg = 0
    edges_checked = 0
    for v in verts:
        active_rows: list[tuple[int, ...]] = []
        active_idx: list[int] = []
        slacks: list[Fraction] = []
        for i in range(m):
            ai = A[i]
            sl = Fraction(b[i]) - sum(ai[j] * v[j] for j in range(d))
            assert sl >= 0, f"Infeasible vertex at d={d}, constraint {i}: slack={sl}"
            slacks.append(sl)
            if sl == 0:
                active_rows.append(ai)
                active_idx.append(i)
        deg = len(active_rows) - d
        assert deg >= 0, f"Fewer than d active constraints at vertex (d={d})!"
        if deg > max_deg:
            max_deg = deg
        rays = tangent_cone_extreme_rays(active_rows, d)
        active_set = set(active_idx)
        for u in rays:
            t_min = None
            for i in range(m):
                if i in active_set:
                    continue
                ai = A[i]
                denom = sum(ai[j] * u[j] for j in range(d))
                if denom > 0:
                    step = slacks[i] / denom
                    if t_min is None or step < t_min:
                        t_min = step
            assert t_min is not None and t_min > 0, f"Unbounded or zero-step edge at d={d}!"
            nbr = tuple(v[j] + t_min * u[j] for j in range(d))
            assert nbr in V_set, f"Incomplete 1-skeleton at d={d}: neighbor vertex missing from V!"
            edges_checked += 1
        n2 = sum(c * c for c in v)
        if n2 > max_n2:
            max_n2 = n2

    # 5. Exact threshold verification: max ||v||_2^2 < 2d / (d - 1)
    thresh_num, thresh_den = int(rec["threshold_norm2"][0]), int(rec["threshold_norm2"][1])
    assert Fraction(thresh_num, thresh_den) == Fraction(2 * d, d - 1)
    thresh = Fraction(2 * d, d - 1)
    assert max_n2 < thresh, f"Covering bound FAILED at d={d}: max ||v||^2 = {max_n2} >= {thresh}"
    rec_max_n2 = Fraction(int(rec["max_norm2"][0]), int(rec["max_norm2"][1]))
    assert max_n2 == rec_max_n2, f"Recorded max_norm2 mismatch at d={d}"

    dt = time.perf_counter() - t0
    return {
        "d": d,
        "label": rec["label"],
        "w_d": 2 * k_total,
        "k_d": k_total,
        "m": m,
        "verts": len(verts),
        "max_deg": max_deg,
        "edges_checked": edges_checked,
        "s0_exact_float": float(Fraction(1, 1) / max_n2),
        "s_max_float": (d - 1) / (2 * d),
        "bound_box": (float(M_pos), float(M_neg)),
        "elapsed_s": dt,
    }


def make_d7_cross_polytope_breach_record() -> dict:
    """Valid, Farkas-bounded, 1-skeleton-complete outer polytope for the 7D cross-polytope
    A = {+- e_1, ..., +- e_7} (|A| = 14, S = 2, R_1 = 2). Its exact worst vertex is (1^7)
    with ||v||^2 = 7 >= 14/6 = 7/3, so it passes ALL structural checks and triggers ONLY
    the covering-threshold assertion (`Covering bound FAILED`)."""
    return {
        "d": 7,
        "label": "mutant_d7_cross_polytope",
        "scale_bits": 1,
        "generators": [[1, 0, 0, 0, 0, 0, 0]],
        "n_lines": 7,
        "n_points": 14,
        "n_inequalities": 9,
        "n_vertices": 20,
        "max_norm2": [7, 1],
        "threshold_norm2": [14, 6],
        "farkas_e1": [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 2], [0, 1]],
        "farkas_neg_ed": [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 2]],
        "vertices_common_den": [
            [1, [0, 0, 0, 0, 0, 0, 0]],
            [1, [1, 0, 0, 0, 0, 0, -1]],
            [1, [1, 1, 0, 0, 0, -1, -1]],
            [1, [1, 1, 1, 0, -1, -1, -1]],
            [1, [1, 1, 1, 1, -1, -1, -1]],
            [1, [1, 1, 1, 1, 1, -1, -1]],
            [1, [1, 1, 1, 1, 1, 1, -1]],
            [1, [1, 1, 1, 1, 1, 1, 1]],
            [2, [2, 2, 1, 1, -2, -2, -2]],
            [2, [2, 2, 2, -1, -1, -2, -2]],
            [3, [3, 2, 2, 2, -3, -3, -3]],
            [3, [3, 3, 3, -2, -2, -2, -3]],
            [4, [3, 3, 3, 3, -4, -4, -4]],
            [4, [4, 1, 1, 1, 1, -4, -4]],
            [4, [4, 4, -1, -1, -1, -1, -4]],
            [4, [4, 4, 4, -3, -3, -3, -3]],
            [5, [2, 2, 2, 2, 2, -5, -5]],
            [5, [5, 5, -2, -2, -2, -2, -2]],
            [6, [1, 1, 1, 1, 1, 1, -6]],
            [6, [6, -1, -1, -1, -1, -1, -1]],
        ],
    }


def run_stress_mutations(here: str, records: list[dict]) -> int:
    """Execute 8 targeted lethal mutations and assert EVERY ONE hits its exact expected assertion."""
    import copy
    killed = 0

    # Mutant 1: Drop 1 vertex from d=7 (must fail 1-skeleton completeness)
    m1 = copy.deepcopy(records[0])
    m1["vertices_common_den"].pop()
    m1["n_vertices"] -= 1
    try:
        verify_record(m1)
        raise RuntimeError("Mutant 1 (dropped vertex) was NOT caught!")
    except AssertionError as e:
        assert "Incomplete 1-skeleton" in str(e), f"Mutant 1 wrong failure: {e}"
        killed += 1

    # Mutant 2: Perturb a vertex coordinate by +1/10^6 (must fail feasibility or active rank)
    m2 = copy.deepcopy(records[0])
    D, nums = m2["vertices_common_den"][0]
    m2["vertices_common_den"][0] = [D * 1000000, [n * 1000000 + (1 if i == 0 else 0) for i, n in enumerate(nums)]]
    try:
        verify_record(m2)
        raise RuntimeError("Mutant 2 (perturbed vertex) was NOT caught!")
    except AssertionError as e:
        assert ("Infeasible vertex" in str(e)) or ("Active set rank" in str(e)) or ("Fewer than d active" in str(e)), \
            f"Mutant 2 wrong failure: {e}"
        killed += 1

    # Mutant 3: Pass explicit weakened norm ceiling R_0 - 1 into build_exact_H (must fail R^2 >= S^2 ||v||^2)
    S0 = 1 << int(records[0]["scale_bits"])
    R_tampered = [isqrt_ceil(sum(c * c for c in g) * S0 * S0) for g in records[0]["generators"]]
    R_tampered[0] -= 1
    try:
        verify_record(records[0], supplied_R_list=R_tampered)
        raise RuntimeError("Mutant 3 (weakened norm ceiling) was NOT caught!")
    except AssertionError as e:
        assert "Norm ceiling R is NOT an upper bound" in str(e), f"Mutant 3 wrong failure: {e}"
        killed += 1

    # Mutant 4: Corrupt Farkas boundedness multiplier (must fail A^T lam = e_1)
    m4 = copy.deepcopy(records[0])
    m4["farkas_e1"][0] = [m4["farkas_e1"][0][0] + 1, m4["farkas_e1"][0][1]]
    try:
        verify_record(m4)
        raise RuntimeError("Mutant 4 (corrupted Farkas e_1) was NOT caught!")
    except AssertionError as e:
        assert "Farkas e_1 mismatch" in str(e), f"Mutant 4 wrong failure: {e}"
        killed += 1

    # Mutant 5: Negative Farkas multiplier (must fail nonnegativity)
    m5 = copy.deepcopy(records[0])
    m5["farkas_neg_ed"][0] = [-1, 1]
    try:
        verify_record(m5)
        raise RuntimeError("Mutant 5 (negative Farkas multiplier) was NOT caught!")
    except AssertionError as e:
        assert "Negative Farkas multiplier" in str(e), f"Mutant 5 wrong failure: {e}"
        killed += 1

    # Mutant 6: Duplicate an orbit generator (must fail distinctness check)
    m6 = copy.deepcopy(records[0])
    m6["generators"].append(list(m6["generators"][0]))
    try:
        verify_record(m6)
        raise RuntimeError("Mutant 6 (duplicate orbit) was NOT caught!")
    except AssertionError as e:
        assert "Duplicate +- S_d orbit" in str(e), f"Mutant 6 wrong failure: {e}"
        killed += 1

    # Mutant 7: Valid Farkas-bounded 1-skeleton-complete d=7 cross-polytope (must breach covering threshold!)
    m7 = make_d7_cross_polytope_breach_record()
    try:
        verify_record(m7, check_bpr_improvement=False)
        raise RuntimeError("Mutant 7 (valid polytope breaching covering threshold) was NOT caught!")
    except AssertionError as e:
        assert "Covering bound FAILED" in str(e), f"Mutant 7 wrong failure: {e}"
        killed += 1

    # Mutant 8: Python -O refusal check
    p = subprocess.run([sys.executable, "-O", os.path.abspath(__file__)],
                       capture_output=True, text=True)
    assert p.returncode != 0 and "Disable Python optimization" in p.stderr, \
        f"Mutant 8 (-O refusal) failed! rc={p.returncode}"
    killed += 1

    return killed


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Verify BPR base cases (d=7, 8) instead of new bounds")
    ap.add_argument("--stress", action="store_true", help="Also run 8 lethal mutation tests + -O refusal")
    ap.add_argument("--dims", type=str, default="", help="Optional comma-separated subset of dimensions")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))

    if args.base:
        data = json.load(open(os.path.join(here, "base_cases_bpr.json")))
        recs = data["records"]
        t0 = time.perf_counter()
        for rec in recs:
            res = verify_record(rec, check_bpr_improvement=False)
            print(f"  BASE {res['label']:15s} (d={res['d']}): w={res['w_d']:3d}, verts={res['verts']:3d}, "
                  f"edges={res['edges_checked']:4d}, s0_Q={res['s0_exact_float']:.6f} > {res['s_max_float']:.5f} "
                  f"({res['elapsed_s']:.3f}s)")
        # Specifically assert BPR d=8 E_8 covering radius matches cos^2(pi/4) = 1/2 within outer-polytope ceiling
        e8 = [r for r in recs if r["d"] == 8][0]
        e8_s0 = Fraction(int(e8["max_norm2"][1]), int(e8["max_norm2"][0]))
        assert Fraction(4999, 10000) < e8_s0 <= Fraction(1, 2), f"Unexpected E_8 s0: {float(e8_s0)}"
        print(f"BPR BASE-CASE VERIFICATION COMPLETE ({time.perf_counter() - t0:.2f}s).")
        return 0

    data = json.load(open(os.path.join(here, "certificates_d7_d15.json")))
    recs = data["records"]
    if args.dims:
        want = {int(x) for x in args.dims.split(",")}
        recs = [r for r in recs if int(r["d"]) in want]
        assert len(recs) == len(want)

    t_all = time.perf_counter()
    total_verts = 0
    total_edges = 0
    for rec in recs:
        res = verify_record(rec, check_bpr_improvement=True)
        total_verts += res["verts"]
        total_edges += res["edges_checked"]
        print(f"  d={res['d']:2d} ({res['label']:10s}): w={res['w_d']:5d} (BPR {BPR_W[res['d']]:5d}, "
              f"delta -{BPR_W[res['d']] - res['w_d']:4d}) | m={res['m']:2d} | verts={res['verts']:4d} "
              f"(max_deg={res['max_deg']}) | edges={res['edges_checked']:5d} | "
              f"s0_Q={res['s0_exact_float']:.6f} > {res['s_max_float']:.5f} ({res['elapsed_s']:.3f}s)", flush=True)

    dt_all = time.perf_counter() - t_all
    print(f"EXACT PURE-PYTHON VERIFICATION COMPLETE: {len(recs)} dims, {total_verts} vertices, "
          f"{total_edges} directed 1-skeleton edges verified in {dt_all:.2f}s.")

    if args.stress:
        killed = run_stress_mutations(here, data["records"])
        assert killed == 8
        print(f"STRESS MUTATION SUITE COMPLETE: {killed}/8 lethal mutants killed (including python3 -O refusal).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
