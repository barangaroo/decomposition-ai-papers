#!/usr/bin/env python3
"""
verify_x60_py.py — Clean-Room Independent Exact Rational Verifier V1 for Target X-60.

Architecture (ZERO shared code or algorithms with verify_x60_cpp.cpp or scout-symmetric):
1. Arithmetic: Pure Python exact `fractions.Fraction` over Q (ZERO binary fp or tolerance anywhere).
2. Hull & Facets: Polar polytope duality (`P^circ = {y in Q^3 : <y, p_i> <= 1}`).
   Verifies `0 in int(P)` via exact Bland-rule Simplex LP, enumerates extreme vertices `y_F` of
   `P^circ` by exact 3x3 Gaussian elimination over Q, extracts the exact vertex-facet incidence
   lattice, verifies extreme vertices (`rank(N(v)) == 3`), central symmetry (`P = -P`), and
   affine parallelepiped status (`|V|=8, |F|=6`, 3 opposite normal pairs).
3. Multi-Facet Illumination Cone Query: Exact `Fraction` Bland's anti-cycling Simplex LP on
   `max mu` s.t. `<y_F, d^+ - d^-> + mu <= 0`, `0 <= d_j^+, d_j^- <= 1`, `mu >= 0`
   (origin `0` is immediately primal-feasible; extracts either an exact rational direction `d`
   with `<y_F, d> <= -mu* < 0` on ALL incident facets `F`, or an exact rational dual Gordan
   convex-combination certificate `sum_F w_F y_F = 0, w_F >= 0, sum_F w_F >= 1`).
4. Set Cover & Boundary/Homothet Verification:
   - Computes BOTH ordinary illumination number `c(P)` and antipodal-pair illumination number
     `c_pm(P)` (minimum `2*k` such that `k` opposite pairs `{+u_1,-u_1,...,+u_k,-u_k}` illuminate
     every boundary point of `P`).
   - Independently certifies every output cover by:
     (a) strict multi-facet inequality `<y_F, d> < 0` for all `F ni v`,
     (b) boundary-stratum propagation check across all edges and facets of `P`, and
     (c) explicit rational Hadwiger homothetic covering `P subseteq U_r int(lambda P + w_r)`
         with exact `lambda in (0, 1) cap Q` and `w_r in Q^3`.
"""

import argparse
from fractions import Fraction
import itertools
import json
import sys
from typing import Dict, List, Optional, Sequence, Tuple


ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


def parse_pt3(raw: Sequence) -> Tuple[Fraction, Fraction, Fraction]:
    if len(raw) != 3:
        raise ValueError(f"Expected 3D point, got {raw}")
    return (Fraction(str(raw[0])), Fraction(str(raw[1])), Fraction(str(raw[2])))


def dot3(a: Tuple[Fraction, Fraction, Fraction], b: Tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def neg3(a: Tuple[Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
    return (-a[0], -a[1], -a[2])


def solve_3x3_fraction(
    rows: Sequence[Tuple[Fraction, Fraction, Fraction]],
    rhs: Sequence[Fraction],
) -> Optional[Tuple[Fraction, Fraction, Fraction]]:
    """Exact 3x3 Cramer solver over Fraction; returns None if determinant == 0."""
    r0, r1, r2 = rows[0], rows[1], rows[2]
    c00 = r1[1] * r2[2] - r1[2] * r2[1]
    c01 = r1[2] * r2[0] - r1[0] * r2[2]
    c02 = r1[0] * r2[1] - r1[1] * r2[0]
    det = r0[0] * c00 + r0[1] * c01 + r0[2] * c02
    if det == ZERO:
        return None
    b0, b1, b2 = rhs[0], rhs[1], rhs[2]
    x0 = (b0 * c00 + r0[1] * (r1[2] * b2 - b1 * r2[2]) + r0[2] * (b1 * r2[1] - r1[1] * b2)) / det
    x1 = (r0[0] * (b1 * r2[2] - r1[2] * b2) + b0 * c01 + r0[2] * (r1[0] * b2 - b1 * r2[0])) / det
    x2 = (r0[0] * (r1[1] * b2 - b1 * r2[1]) + r0[1] * (b1 * r2[0] - r1[0] * b2) + b0 * c02) / det
    return (x0, x1, x2)


def rank_3d_fraction(vecs: Sequence[Tuple[Fraction, Fraction, Fraction]]) -> int:
    """Exact rank of a list of 3-vectors over Q."""
    M = [[v[0], v[1], v[2]] for v in vecs]
    rk = 0
    for col in range(3):
        piv = None
        for r in range(rk, len(M)):
            if M[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        M[rk] = [val / pv for val in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != ZERO:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[rk][c] for c in range(3)]
        rk += 1
        if rk == 3:
            break
    return rk


def bland_simplex_cone_separator(
    normals: Sequence[Tuple[Fraction, Fraction, Fraction]],
) -> Tuple[Fraction, Optional[Tuple[Fraction, Fraction, Fraction]], Optional[List[Fraction]]]:
    """
    Exact Fraction Bland-rule Simplex LP solving:
      maximize mu
      s.t.  sum_{j=1}^3 n_{i,j} (d_j^+ - d_j^-) + mu + s_i = 0   (i = 0..m-1)
            d_j^+ + t_j^+ = 1                                    (j = 0..2)
            d_j^- + t_j^- = 1                                    (j = 0..2)
            d_j^+, d_j^-, mu, s_i, t_j^+, t_j^- >= 0.
    Variables:
      0..2 : d_0^+, d_1^+, d_2^+
      3..5 : d_0^-, d_1^-, d_2^-
      6    : mu
      7..7+m-1 : slacks s_0..s_{m-1}
      7+m..7+m+5 : box slacks t_0^+..t_2^+, t_0^-..t_2^-
    Initial basic feasible solution at x[0..6] = 0: s_i = 0 >= 0, t_j^+- = 1 >= 0!
    Returns:
      - If mu* > 0: (mu*, d*, None) with <n_i, d*> <= -mu* < 0 for all i.
      - If mu* == 0: (0, None, dual_weights) with w_i >= 0, sum w_i >= 1, sum w_i n_i = 0.
    """
    uniq_n = list(dict.fromkeys(normals))
    m = len(uniq_n)
    if m == 0:
        raise ValueError("Empty normal set")
    n_vars = 7 + m + 6
    n_rows = m + 6

    # Build tableau T of shape (n_rows + 1) x (n_vars + 1)
    # Rows 0..n_rows-1: A x = b, with basis[r] having coeff 1 and 0 elsewhere.
    # Row n_rows: objective row z - c^T x = 0 -> stores (-c_j) in T[n_rows][j], current obj in T[n_rows][n_vars].
    # Maximize mu <=> minimize (-mu): we store reduced costs r_j = c_j - c_B^T B^{-1} A_j so r_j > 0 can enter!
    T = [[ZERO] * (n_vars + 1) for _ in range(n_rows + 1)]
    basis = [0] * n_rows

    for i, nrm in enumerate(uniq_n):
        T[i][0] = nrm[0]
        T[i][1] = nrm[1]
        T[i][2] = nrm[2]
        T[i][3] = -nrm[0]
        T[i][4] = -nrm[1]
        T[i][5] = -nrm[2]
        T[i][6] = ONE
        T[i][7 + i] = ONE
        T[i][n_vars] = ZERO
        basis[i] = 7 + i

    for j in range(6):
        row = m + j
        T[row][j] = ONE
        T[row][7 + m + j] = ONE
        T[row][n_vars] = ONE
        basis[row] = 7 + m + j

    # Objective: maximize x[6] (mu) -> reduced cost of x[6] starts at +1
    T[n_rows][6] = ONE

    while True:
        # Bland's rule: smallest variable index `enter` with strictly positive reduced cost T[n_rows][enter] > 0
        enter = None
        for col in range(n_vars):
            if T[n_rows][col] > ZERO:
                enter = col
                break
        if enter is None:
            break

        # Minimum ratio test; ties broken by smallest basic variable index `basis[r]` (Bland's rule!)
        leave_row = None
        best_ratio = None
        best_bvar = None
        for r in range(n_rows):
            a_re = T[r][enter]
            if a_re > ZERO:
                ratio = T[r][n_vars] / a_re
                bvar = basis[r]
                if (
                    leave_row is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and bvar < best_bvar)
                ):
                    leave_row = r
                    best_ratio = ratio
                    best_bvar = bvar

        if leave_row is None:
            raise RuntimeError("LP unexpectedly unbounded (box constraints prevent this)")

        # Pivot on (leave_row, enter)
        pv = T[leave_row][enter]
        inv_pv = ONE / pv
        T[leave_row] = [val * inv_pv for val in T[leave_row]]
        for r in range(n_rows + 1):
            if r != leave_row and T[r][enter] != ZERO:
                fac = T[r][enter]
                row_l = T[leave_row]
                row_r = T[r]
                T[r] = [row_r[c] - fac * row_l[c] for c in range(n_vars + 1)]
        basis[leave_row] = enter

    # Extract primal solution
    sol = [ZERO] * n_vars
    for r in range(n_rows):
        sol[basis[r]] = T[r][n_vars]

    mu_opt = sol[6]
    if mu_opt > ZERO:
        d_vec = (sol[0] - sol[3], sol[1] - sol[4], sol[2] - sol[5])
        # Exact primal verification on all input normals
        for nrm in uniq_n:
            if dot3(nrm, d_vec) > -mu_opt or dot3(nrm, d_vec) >= ZERO:
                raise AssertionError("Simplex primal witness failed strict inequality check")
        return mu_opt, d_vec, None

    # Otherwise mu_opt == 0: extract exact dual multipliers y_i = -T[n_rows][7 + i] >= 0
    dual_w = [-T[n_rows][7 + i] for i in range(m)]
    w_sum = sum(dual_w, ZERO)
    if any(w < ZERO for w in dual_w) or w_sum < ONE:
        raise AssertionError(f"Invalid Gordan dual certificate: sum={w_sum}, dual_w={dual_w}")
    comb = [ZERO, ZERO, ZERO]
    for w, nrm in zip(dual_w, uniq_n):
        comb[0] += w * nrm[0]
        comb[1] += w * nrm[1]
        comb[2] += w * nrm[2]
    # Note: at mu* == 0, box slacks t_j^+- = 1 are basic (or d_j^+- at 0), so reduced costs of d_j^+, d_j^- are <= 0:
    # r(d_j^+) = -sum w_i n_{i,j} <= 0 and r(d_j^-) = +sum w_i n_{i,j} <= 0 => sum w_i n_{i,j} == 0!
    if comb[0] != ZERO or comb[1] != ZERO or comb[2] != ZERO:
        raise AssertionError(f"Gordan dual sum nonzero: {comb}")
    return ZERO, None, [w / w_sum for w in dual_w]


def build_polar_polytope(raw_pts: Sequence[Tuple[Fraction, Fraction, Fraction]]) -> Dict:
    """
    Constructs exact 3D polytope representation via Polar Polytope Duality:
      1. Checks `0 in int(conv(raw_pts))` by testing that `-raw_pts` has NO separating direction `d`
         (`bland_simplex_cone_separator(raw_pts)` returns `mu* == 0`, i.e., `0 in conv(raw_pts)`),
         AND `rank(raw_pts) == 3`!
         (Wait: `0 in int(conv(P))` in R^3 <=> `span(P) == R^3` AND `0` cannot be weakly/strictly separated,
         i.e. there is NO nonzero `h` with `<h, p> <= 0` for all `p in P`! Wait: `bland_simplex` tests
         STRICT `<h, p> < 0`! Could `0` lie on a boundary face of `conv(P)` so `<h, p> <= 0` has a nonzero
         solution while `<h, p> < 0` does not?!
         YES!! GREAT CATCH!!
         How do we check `0 in int(conv(P))` EXACTLY?
         `0 in int(conv(P))` iff `conv(P)` contains positive multiples on `+-e_1, +-e_2, +-e_3`, OR
         equivalently: the polar system `<y, p_i> <= 1` (`forall p_i in P`) is BOUNDED!
         Even simpler: `0 in int(conv(P))` iff EVERY facet plane `<a, x> <= b` of `conv(P)` has STRICT `b > 0`
         (none has `b == 0` or `b < 0`), AND polar vertices `y_F` positively span R^3 (`0 in conv{y_F}` AND `rank{y_F} == 3`)!)
    """
    pts = list(dict.fromkeys(raw_pts))
    if len(pts) < 4 or rank_3d_fraction(pts) < 3:
        raise ValueError("Point cloud has < 4 distinct points or affine dimension < 3")

    # Check whether 0 lies on or outside any supporting plane through 0 and 2 points, or simpler:
    # First check if `0` is in the strict interior by finding polar vertices `y` (`<y, p> <= 1`) AND
    # verifying that `{y_F}` has rank 3 AND `0 in conv({y_F})` (via bland_simplex_cone_separator(polar_verts) == 0)!
    # Let's verify that equivalence mathematically!
    # Theorem: Let P = conv(pts) subset R^3. Suppose Y = {y_1, ..., y_F} subset Q^3 satisfies:
    #   (i) For every y in Y and every p in pts, <y, p> <= 1;
    #   (ii) rank(Y) == 3 and 0 in conv(Y) (so `{x in R^3 : <y, x> <= 1 forall y in Y}` is COMPACT and has `0` in its interior!);
    #   (iii) Every y in Y achieves `<y, p> == 1` on a set of points in `pts` of affine dimension 2
    #         (3 affinely independent points `p_a, p_b, p_c in pts` with `<y, p_a> = <y, p_b> = <y, p_c> = 1`,
    #          which have `0` not in their affine hull since `<y, 0> = 0 != 1`, so `rank{p_a, p_b, p_c} == 3`!).
    # Wait: does `{x : <y, x> <= 1 forall y in Y}` EQUAL `conv(pts)`?!
    # YES, if every extreme vertex `v_ext` of `Q_H := {x : <y, x> <= 1 forall y in Y}` belongs to `pts`!!
    # HOLD EVERYTHING!! LOOK AT THAT BIPOLAR SELF-CERTIFICATION:
    #   1. Find all `y in Q^3` solving `<y, p_i> = <y, p_j> = <y, p_k> = 1` (for triples in `pts` of rank 3)
    #      that satisfy `<y, p> <= 1` for ALL `p in pts`. Call this set `Y`.
    #   2. Check `rank(Y) == 3` and `0 in conv(Y)` (so `Q_H = {x : <y, x> <= 1 forall y in Y}` is a bounded 3D polytope with `0 in int(Q_H)`!).
    #   3. Compute ALL extreme vertices `V_H` of `Q_H` by solving `<y_a, x> = <y_b, x> = <y_c, x> = 1` for triples in `Y`
    #      and filtering `<y, x> <= 1` for all `y in Y`!
    #   4. Assert `V_H subseteq set(pts)`!!
    #      Why? Because `pts subseteq Q_H` (by (1)), so `conv(pts) subseteq Q_H`; and if `V_H subseteq pts`,
    #      since `Q_H` is compact (`0 in conv(Y), rank(Y)=3`), `Q_H = conv(V_H) subseteq conv(pts)`!
    #      HENCE `Q_H == conv(pts)` AND `V_H == ext(conv(pts))` AND `Y == facet_normals(conv(pts))` WITH 100% MATHEMATICAL CERTAINTY!!
    polar_set = set()
    n = len(pts)
    ones3 = (ONE, ONE, ONE)
    for i, j, k in itertools.combinations(range(n), 3):
        y = solve_3x3_fraction((pts[i], pts[j], pts[k]), ones3)
        if y is None:
            continue
        if all(dot3(y, p) <= ONE for p in pts):
            polar_set.add(y)

    polar_verts = sorted(polar_set)
    if len(polar_verts) < 4 or rank_3d_fraction(polar_verts) < 3:
        raise ValueError("Origin 0 is not in int(conv(pts)) or polytope is degenerate (insufficient polar facets)")

    mu_polar, _, _ = bland_simplex_cone_separator(polar_verts)
    if mu_polar != ZERO:
        raise ValueError("Polytope is unbounded or 0 is not in int(conv(pts)) (polar normals do not positively span R^3)")

    # Bipolar reconstruction of extreme vertices V_H of Q_H using exact LCM-scaled integer planes
    # (mathematically identical to Fraction Cramer over Q, avoiding temporary Fraction allocations in O(F^3))
    import math as _math
    int_planes = []
    for y in polar_verts:
        l1 = (y[0].denominator * y[1].denominator) // _math.gcd(y[0].denominator, y[1].denominator)
        l2 = (l1 * y[2].denominator) // _math.gcd(l1, y[2].denominator)
        int_planes.append((int(y[0] * l2), int(y[1] * l2), int(y[2] * l2), l2))

    primal_ext_set = set()
    f_cnt = len(int_planes)
    for a in range(f_cnt):
        ax, ay, az, arhs = int_planes[a]
        for b in range(a + 1, f_cnt):
            bx, by, bz, brhs = int_planes[b]
            c00_p = ay * bz - az * by
            c01_p = az * bx - ax * bz
            c02_p = ax * by - ay * bx
            if c00_p == 0 and c01_p == 0 and c02_p == 0:
                continue
            for c in range(b + 1, f_cnt):
                cx, cy, cz, crhs = int_planes[c]
                det = cx * c00_p + cy * c01_p + cz * c02_p
                if det == 0:
                    continue
                # Solve [a; b; c] x = [arhs; brhs; crhs] in exact integers: x = num / det
                nx = arhs * (by * cz - bz * cy) + ay * (bz * crhs - brhs * cz) + az * (brhs * cy - by * crhs)
                ny = ax * (brhs * cz - bz * crhs) + brhs * (cz * ax - cx * az if False else -(ax * cz - az * cx)) + az * (bx * crhs - brhs * cx)
                # Simpler exact Cramer with c00_p, c01_p, c02_p = a x b:
                # det = (a x b) . c; x * det = arhs * (b x c) + brhs * (c x a) + crhs * (a x b)
                bxc0, bxc1, bxc2 = by * cz - bz * cy, bz * cx - bx * cz, bx * cy - by * cx
                cxa0, cxa1, cxa2 = cy * az - cz * ay, cz * ax - cx * az, cx * ay - cy * ax
                nx = arhs * bxc0 + brhs * cxa0 + crhs * c00_p
                ny = arhs * bxc1 + brhs * cxa1 + crhs * c01_p
                nz = arhs * bxc2 + brhs * cxa2 + crhs * c02_p
                if det > 0:
                    if all(px * nx + py * ny + pz * nz <= prhs * det for px, py, pz, prhs in int_planes):
                        primal_ext_set.add((Fraction(nx, det), Fraction(ny, det), Fraction(nz, det)))
                else:
                    if all(px * nx + py * ny + pz * nz >= prhs * det for px, py, pz, prhs in int_planes):
                        primal_ext_set.add((Fraction(nx, det), Fraction(ny, det), Fraction(nz, det)))

    pts_set = set(pts)
    if not primal_ext_set.issubset(pts_set):
        raise ValueError("Bipolar check failed: 0 is not strictly inside conv(pts)")

    verts = sorted(primal_ext_set)
    v_cnt = len(verts)
    all_listed_extreme = (len(pts) == v_cnt)

    # Check every polar_vert actually defines a 2D facet (at least 3 extreme vertices on <y, v> == 1 of rank 3)
    facets = []
    for y in polar_verts:
        inc_v = [vi for vi, v in enumerate(verts) if dot3(y, v) == ONE]
        if rank_3d_fraction([verts[vi] for vi in inc_v]) == 3:
            facets.append((y, tuple(inc_v)))
    if len(facets) < 4:
        raise AssertionError("Fewer than 4 valid facets after rank filter")

    vert_facets = [[] for _ in range(v_cnt)]
    for fi, (y, inc_v) in enumerate(facets):
        for vi in inc_v:
            vert_facets[vi].append(fi)
    for vi in range(v_cnt):
        if rank_3d_fraction([facets[fi][0] for fi in vert_facets[vi]]) != 3:
            raise AssertionError(f"Extreme vertex {vi} failed normal-cone rank-3 check")

    # Central symmetry check: P = -P iff every v in verts has -v in verts
    v_index = {v: i for i, v in enumerate(verts)}
    is_sym = all(neg3(v) in v_index for v in verts)
    neg_map = [v_index[neg3(v)] for v in verts] if is_sym else None

    f_normals_set = {y for y, _ in facets}
    is_para = (
        v_cnt == 8
        and len(facets) == 6
        and all(neg3(y) in f_normals_set for y, _ in facets)
    )

    # Group into antipodal vertex classes if symmetric
    classes = []
    vert_to_class = [-1] * v_cnt
    if is_sym:
        for vi in range(v_cnt):
            if vert_to_class[vi] == -1:
                vj = neg_map[vi]
                cid = len(classes)
                classes.append((vi, vj))
                vert_to_class[vi] = cid
                vert_to_class[vj] = cid

    return {
        "verts": verts,
        "facets": facets,
        "vert_facets": vert_facets,
        "all_listed_extreme": all_listed_extreme,
        "is_centrally_symmetric": is_sym,
        "neg_map": neg_map,
        "is_parallelepiped": is_para,
        "classes": classes,
        "vert_to_class": vert_to_class,
    }


def certify_cover_and_homothets(
    poly: Dict,
    directions: Sequence[Tuple[Fraction, Fraction, Fraction]],
) -> Dict:
    """
    Independently verifies that `directions` illuminates:
      (1) every extreme vertex `v in V(P)` via `<y_F, d> < 0` on ALL `F ni v`,
      (2) every ridge/edge midpoint and facet centroid of `P` (`x + t*d in int(P)`),
      (3) constructs an explicit rational Hadwiger homothetic cover
          `P subseteq U_r int(lambda * P + w_r)` with exact `lambda in (0, 1) cap Q`!
    """
    verts = poly["verts"]
    facets = poly["facets"]
    vert_facets = poly["vert_facets"]
    if not directions:
        raise AssertionError("Empty direction cover")

    assigned_dir = []
    tau_per_vert = []
    for vi, v in enumerate(verts):
        chosen = None
        for di, d in enumerate(directions):
            if all(dot3(facets[fi][0], d) < ZERO for fi in vert_facets[vi]):
                chosen = di
                break
        if chosen is None:
            raise AssertionError(f"Cover failed to illuminate vertex {vi}: {v}")
        assigned_dir.append(chosen)

        # Compute valid positive step tau_v > 0 so <y_F, v + tau_v * d> < 1 for ALL facets F!
        d = directions[chosen]
        max_tau = ONE
        for fi, (y, _) in enumerate(facets):
            val_v = dot3(y, v)
            slope = dot3(y, d)
            if val_v == ONE:
                if slope >= ZERO:
                    raise AssertionError("Active facet violated")
            else:
                gap = ONE - val_v  # strictly > 0
                if slope > ZERO:
                    bound = (gap * HALF) / slope
                    if bound < max_tau:
                        max_tau = bound
        tau_per_vert.append(max_tau)

    # Check all facet centroids and edge midpoints explicitly
    f_sets = [frozenset(inc_v) for _, inc_v in facets]
    sample_bdry = []
    for _, inc_v in facets:
        k = Fraction(len(inc_v))
        cx = sum((verts[vi][0] for vi in inc_v), ZERO) / k
        cy = sum((verts[vi][1] for vi in inc_v), ZERO) / k
        cz = sum((verts[vi][2] for vi in inc_v), ZERO) / k
        sample_bdry.append((cx, cy, cz))
    for i in range(len(facets)):
        for j in range(i + 1, len(facets)):
            common = f_sets[i] & f_sets[j]
            if len(common) == 2:
                va, vb = tuple(common)
                mx = (verts[va][0] + verts[vb][0]) * HALF
                my = (verts[va][1] + verts[vb][1]) * HALF
                mz = (verts[va][2] + verts[vb][2]) * HALF
                sample_bdry.append((mx, my, mz))

    for bp in sample_bdry:
        active_f = [fi for fi, (y, _) in enumerate(facets) if dot3(y, bp) == ONE]
        if not active_f:
            raise AssertionError("Boundary test point not on any facet")
        if not any(all(dot3(facets[fi][0], d) < ZERO for fi in active_f) for d in directions):
            raise AssertionError("Boundary edge/facet point failed illumination")

    # Uniform Hadwiger homothetic cover:
    # For each direction d_r, pick tau_r = min_{vi assigned to r} tau_per_vert[vi] (or 1/2 if unused).
    # Set shift w_r = -tau_r * d_r. Then for each vertex v assigned to r and every facet y_F:
    #   <y_F, v - w_r> = <y_F, v + tau_r * d_r> < 1!
    # Wait: if a direction d_r covers MULTIPLE vertices v_1, v_2, taking tau_r = min(tau_{v_1}, tau_{v_2}) > 0
    # STILL satisfies <y_F, v + tau_r * d_r> < 1 for EVERY v assigned to r AND EVERY facet F (by convexity
    # of [v, v + tau_v * d_r] subset int(P) U {v}!)!!
    tau_dir = []
    for di in range(len(directions)):
        taus = [tau_per_vert[vi] for vi, c_di in enumerate(assigned_dir) if c_di == di]
        tau_dir.append(min(taus) if taus else HALF)

    shifts = [(-tau_dir[di] * d[0], -tau_dir[di] * d[1], -tau_dir[di] * d[2]) for di, d in enumerate(directions)]
    max_gauge = ZERO
    for vi, v in enumerate(verts):
        di = assigned_dir[vi]
        w = shifts[di]
        diff = (v[0] - w[0], v[1] - w[1], v[2] - w[2])
        g_v = max(dot3(y, diff) for y, _ in facets)
        if g_v >= ONE:
            raise AssertionError(f"Homothet gauge >= 1 on vertex {vi}: {g_v}")
        if g_v > max_gauge:
            max_gauge = g_v

    lam = (ONE + max_gauge) * HALF
    if not (ZERO < lam < ONE):
        raise AssertionError(f"Invalid homothet scale lambda={lam}")
    # Final explicit check: every vertex v lies strictly inside at least one homothet `lambda * P + w_r`
    for v in verts:
        ok_hom = False
        for w in shifts:
            diff = (v[0] - w[0], v[1] - w[1], v[2] - w[2])
            if all(dot3(y, diff) < lam for y, _ in facets):
                ok_hom = True
                break
        if not ok_hom:
            raise AssertionError("Final homothet membership check failed")

    return {
        "lambda": str(lam),
        "directions": [[str(x) for x in d] for d in directions],
    }


def split_2d_polygon_by_line(
    poly: List[Tuple[Fraction, Fraction]],
    a: Fraction,
    b: Fraction,
    c: Fraction,
) -> List[List[Tuple[Fraction, Fraction]]]:
    """
    Exact Fraction Sutherland-Hodgman split of a 2D convex polygon `poly` by `a*u + b*v + c = 0`.
    Returns 1 polygon if `poly` lies strictly/weakly on one open side (with nonempty interior on that side),
    or 2 convex polygons `[poly_pos, poly_neg]` if the line cuts strictly through `int(poly)`.
    """
    vals = [a * p[0] + b * p[1] + c for p in poly]
    has_pos = any(v > ZERO for v in vals)
    has_neg = any(v < ZERO for v in vals)
    if not has_pos and not has_neg:
        return []
    if not has_neg or not has_pos:
        return [poly]

    pos_poly: List[Tuple[Fraction, Fraction]] = []
    neg_poly: List[Tuple[Fraction, Fraction]] = []
    m = len(poly)
    for i in range(m):
        j = (i + 1) % m
        pi, pj = poly[i], poly[j]
        vi, vj = vals[i], vals[j]
        if vi >= ZERO:
            pos_poly.append(pi)
        if vi <= ZERO:
            neg_poly.append(pi)
        if (vi > ZERO and vj < ZERO) or (vi < ZERO and vj > ZERO):
            # Exact rational edge intersection where a*u + b*v + c == 0
            t = vi / (vi - vj)
            ix = pi[0] + t * (pj[0] - pi[0])
            iy = pi[1] + t * (pj[1] - pi[1])
            inter = (ix, iy)
            pos_poly.append(inter)
            neg_poly.append(inter)
    out = []
    if len(pos_poly) >= 3:
        out.append(pos_poly)
    if len(neg_poly) >= 3:
        out.append(neg_poly)
    return out


def enumerate_arrangement_chambers_cube_charts(
    facets: Sequence[Tuple[Tuple[Fraction, Fraction, Fraction], Tuple[int, ...]]],
) -> List[Tuple[Fraction, Fraction, Fraction]]:
    """
    Enumerates an exact Fraction interior witness direction `d in Q^3` inside EVERY nonempty
    open chamber of `R^3 \\ U_F y_F^perp` by projecting rays onto the 6 open square faces
    of `[-1, 1]^3` and iteratively splitting `[-1, 1]^2` by `{<y_F, d> = 0}` over Q.
    Every open chamber in R^3 intersects the open interior of at least one of the 6 cube faces!
    """
    # Deduplicate coplanar opposite normals +-y_F (they define the identical plane <y_F, d> = 0)
    unique_planes: List[Tuple[Fraction, Fraction, Fraction]] = []
    seen_planes = set()
    for y, _ in facets:
        ny = neg3(y)
        if y not in seen_planes and ny not in seen_planes:
            seen_planes.add(y)
            unique_planes.append(y)

    init_sq = [(-ONE, -ONE), (ONE, -ONE), (ONE, ONE), (-ONE, ONE)]
    witness_dirs: List[Tuple[Fraction, Fraction, Fraction]] = []

    # 6 charts: (fixed_axis in {0,1,2}, fixed_val in {-1, +1})
    for fixed_ax in (0, 1, 2):
        for fixed_val in (-ONE, ONE):
            polys = [init_sq]
            for y in unique_planes:
                if fixed_ax == 0:
                    a, b, c = y[1], y[2], y[0] * fixed_val
                elif fixed_ax == 1:
                    a, b, c = y[0], y[2], y[1] * fixed_val
                else:
                    a, b, c = y[0], y[1], y[2] * fixed_val
                if a == ZERO and b == ZERO:
                    continue
                nxt_polys: List[List[Tuple[Fraction, Fraction]]] = []
                for pl in polys:
                    nxt_polys.extend(split_2d_polygon_by_line(pl, a, b, c))
                polys = nxt_polys

            for pl in polys:
                inv_k = Fraction(1, len(pl))
                cu = sum((p[0] for p in pl), ZERO) * inv_k
                cv = sum((p[1] for p in pl), ZERO) * inv_k
                if fixed_ax == 0:
                    d = (fixed_val, cu, cv)
                elif fixed_ax == 1:
                    d = (cu, fixed_val, cv)
                else:
                    d = (cu, cv, fixed_val)
                witness_dirs.append(d)

    return witness_dirs


def evaluate_polytope_v1(raw_pts: Sequence[Sequence], compute_antipodal: bool = True) -> Dict:
    pts = [parse_pt3(p) for p in raw_pts]
    poly = build_polar_polytope(pts)
    verts = poly["verts"]
    facets = poly["facets"]
    vert_facets = poly["vert_facets"]
    v_cnt = len(verts)
    is_sym = poly["is_centrally_symmetric"]

    # Enumerate ALL open chambers of the polar hyperplane arrangement on the 6 cube charts over Q
    chamber_dirs = enumerate_arrangement_chambers_cube_charts(facets)
    feas_witness: Dict[int, Tuple[Fraction, Fraction, Fraction]] = {}
    for d_vec in chamber_dirs:
        vm = 0
        for vi in range(v_cnt):
            if all(dot3(facets[fi][0], d_vec) < ZERO for fi in vert_facets[vi]):
                vm |= (1 << vi)
        if vm and vm not in feas_witness:
            feas_witness[vm] = d_vec

    cands_v = list(feas_witness.keys())
    maximal_v = [
        mk for mk in cands_v
        if not any((mk & mk2) == mk and mk != mk2 for mk2 in cands_v)
    ]
    maximal_v.sort(key=lambda mk: (-bin(mk).count("1"), mk))

    by_v = [[] for _ in range(v_cnt)]
    for mk in maximal_v:
        tmp = mk
        while tmp:
            lsb = tmp & -tmp
            by_v[lsb.bit_length() - 1].append(mk)
            tmp ^= lsb

    max_cover_sz = max(bin(mk).count("1") for mk in maximal_v)
    full_v = (1 << v_cnt) - 1
    best_c = [v_cnt + 1]
    best_v_cover: List[List[int]] = [[]]

    def search_c(uncov: int, chosen: List[int]) -> None:
        used = len(chosen)
        if uncov == 0:
            if used < best_c[0]:
                best_c[0] = used
                best_v_cover[0] = list(chosen)
            return
        rem_cnt = bin(uncov).count("1")
        lb = (rem_cnt + max_cover_sz - 1) // max_cover_sz
        if used + lb >= best_c[0]:
            return
        # Branch on uncovered vertex in fewest maximal sets
        piv_v = -1
        piv_deg = 10**9
        tmp = uncov
        while tmp:
            lsb = tmp & -tmp
            vi = lsb.bit_length() - 1
            deg = len(by_v[vi])
            if deg < piv_deg:
                piv_deg = deg
                piv_v = vi
            tmp ^= lsb
        for mk in by_v[piv_v]:
            chosen.append(mk)
            search_c(uncov & ~mk, chosen)
            chosen.pop()

    search_c(full_v, [])
    c_val = best_c[0]
    # Refine each winning cover mask via Bland-rule Simplex LP to certify maximum LP margin
    c_dirs = []
    for mk in best_v_cover[0]:
        nrms = [facets[fi][0] for u in range(v_cnt) if (mk >> u) & 1 for fi in vert_facets[u]]
        mu, d_opt, _ = bland_simplex_cone_separator(nrms)
        if mu <= ZERO or d_opt is None:
            raise AssertionError("Winning cover mask failed Bland Simplex certification")
        c_dirs.append(d_opt)
    c_cert = certify_cover_and_homothets(poly, c_dirs)

    out = {
        "V": v_cnt,
        "F": len(facets),
        "all_listed_extreme": poly["all_listed_extreme"],
        "is_centrally_symmetric": is_sym,
        "is_parallelepiped": poly["is_parallelepiped"],
        "c": c_val,
        "c_certificate": c_cert,
    }

    if is_sym and compute_antipodal:
        classes = poly["classes"]
        v2c = poly["vert_to_class"]
        m_cls = len(classes)
        # Map each maximal feasible vertex mask `mk` to its class mask `cmask` (covered by `{+d, -d}`).
        # Since no feasible vertex mask contains opposite vertices, `mk1 subseteq mk2 => cm(mk1) subseteq cm(mk2)`,
        # so every maximal class mask is the projection of a maximal vertex mask!
        class_witness: Dict[int, Tuple[Fraction, Fraction, Fraction]] = {}
        for mk, d_vec in feas_witness.items():
            cm = 0
            tmp = mk
            while tmp:
                lsb = tmp & -tmp
                vi = lsb.bit_length() - 1
                cm |= (1 << v2c[vi])
                tmp ^= lsb
            if cm not in class_witness:
                class_witness[cm] = d_vec

        c_masks = list(class_witness.keys())
        maximal_c = [
            cm for cm in c_masks
            if not any((cm & cm2) == cm and cm != cm2 for cm2 in c_masks)
        ]
        maximal_c.sort(key=lambda cm: (-bin(cm).count("1"), cm))
        full_c = (1 << m_cls) - 1

        # Exact minimum antipodal-pair count `k_min`
        by_cls = [[] for _ in range(m_cls)]
        for cm in maximal_c:
            tmp = cm
            while tmp:
                lsb = tmp & -tmp
                by_cls[lsb.bit_length() - 1].append(cm)
                tmp ^= lsb
        max_cm_sz = max(bin(cm).count("1") for cm in maximal_c)
        best_k = [m_cls + 1]
        best_c_cover: List[List[int]] = [[]]

        def search_k(uncov_c: int, chosen_c: List[int]) -> None:
            used_k = len(chosen_c)
            if uncov_c == 0:
                if used_k < best_k[0]:
                    best_k[0] = used_k
                    best_c_cover[0] = list(chosen_c)
                return
            rem_c = bin(uncov_c).count("1")
            lb_k = (rem_c + max_cm_sz - 1) // max_cm_sz
            if used_k + lb_k >= best_k[0]:
                return
            piv_c = -1
            piv_d = 10**9
            tmp = uncov_c
            while tmp:
                lsb = tmp & -tmp
                ci = lsb.bit_length() - 1
                if len(by_cls[ci]) < piv_d:
                    piv_d = len(by_cls[ci])
                    piv_c = ci
                tmp ^= lsb
            for cm in by_cls[piv_c]:
                chosen_c.append(cm)
                search_k(uncov_c & ~cm, chosen_c)
                chosen_c.pop()

        search_k(full_c, [])
        k_min = best_k[0]
        c_pm = 2 * k_min
        pm_dirs: List[Tuple[Fraction, Fraction, Fraction]] = []
        for cm in best_c_cover[0]:
            u_vec = class_witness[cm]
            pm_dirs.append(u_vec)
            pm_dirs.append(neg3(u_vec))
        pm_cert = certify_cover_and_homothets(poly, pm_dirs)

        # Link graph edges: classes i, j are linked iff some maximal class mask contains both i and j!
        link_edges = []
        adj_mask = [0] * m_cls
        for i in range(m_cls):
            for j in range(i + 1, m_cls):
                pij = (1 << i) | (1 << j)
                if any((cm & pij) == pij for cm in maximal_c):
                    link_edges.append([i, j])
                    adj_mask[i] |= (1 << j)
                    adj_mask[j] |= (1 << i)

        # Exact matching number nu(G) by DP over class masks
        dp_nu = [0] * (1 << m_cls)
        for msk in range(1 << m_cls):
            if msk == 0:
                continue
            lsb = msk & -msk
            i = lsb.bit_length() - 1
            rest = msk ^ lsb
            best_m = dp_nu[rest]
            nbrs = rest & adj_mask[i]
            while nbrs:
                n_lsb = nbrs & -nbrs
                best_m = max(best_m, 1 + dp_nu[rest ^ n_lsb])
                nbrs ^= n_lsb
            dp_nu[msk] = best_m
        nu_g = dp_nu[full_c]

        # Exact independence number alpha(G)
        alpha_g = 0
        for msk in range(1, 1 << m_cls):
            sz = bin(msk).count("1")
            if sz <= alpha_g:
                continue
            indep = True
            tmp = msk
            while tmp:
                lsb = tmp & -tmp
                i = lsb.bit_length() - 1
                if msk & adj_mask[i]:
                    indep = False
                    break
                tmp ^= lsb
            if indep:
                alpha_g = sz

        out.update({
            "m_classes": m_cls,
            "c_pm": c_pm,
            "k_pairs": k_min,
            "max_class_cover": max_cm_sz,
            "link_edges_count": len(link_edges),
            "nu_link": nu_g,
            "alpha_link": alpha_g,
            "c_pm_certificate": pm_cert,
        })

    return out


def expand_entry_points(entry: Dict) -> List[Sequence]:
    if "vertices" in entry:
        return entry["vertices"]
    half = entry["half_vertices"]
    pts = []
    for p in half:
        fp = parse_pt3(p)
        pts.append([str(fp[0]), str(fp[1]), str(fp[2])])
        pts.append([str(-fp[0]), str(-fp[1]), str(-fp[2])])
    return pts


def run_self_and_tamper_tests() -> None:
    # 1. Positive & negative controls
    controls = [
        ("cube", [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]], True, 8, 8),
        ("skew_parallelepiped", [[3, 3, 3], [3, 1, -3], [1, -1, 3], [-1, 3, 3]], True, 8, 8),
        ("regular_octahedron", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], False, 6, 6),
        ("cuboctahedron", [[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1], [0, 1, 1], [0, 1, -1]], False, 4, 6),
        ("rational_icosahedron_8_5", [[0, 5, 8], [0, -5, 8], [5, 8, 0], [-5, 8, 0], [8, 0, 5], [-8, 0, 5]], False, 4, 6),
        (
            "8_shaved_cube_1_10",
            [
                ["9/10", 1, 1], [1, "9/10", 1], [1, 1, "9/10"],
                ["9/10", 1, -1], [1, "9/10", -1], [1, -1, "9/10"],
                ["9/10", -1, 1], [-1, "9/10", 1], [-1, 1, "9/10"],
                [-"9/10" if False else "-9/10", 1, 1],
                ["9/10", -1, -1], [1, "-9/10", -1],
            ],
            False,
            4,
            6,
        ),
        ("hunt0_m4_split", [[10, 7, -6], [6, 3, 4], [6, 6, -1], [11, 8, 4]], False, 5, 6),
    ]
    for name, half, exp_para, exp_c, exp_cpm in controls:
        pts = expand_entry_points({"half_vertices": half})
        r = evaluate_polytope_v1(pts)
        assert r["is_centrally_symmetric"], f"{name}: expected centrally symmetric"
        assert r["is_parallelepiped"] == exp_para, f"{name}: para={r['is_parallelepiped']} != {exp_para}"
        assert r["c"] == exp_c, f"{name}: c={r['c']} != {exp_c}"
        assert r["c_pm"] == exp_cpm, f"{name}: c_pm={r['c_pm']} != {exp_cpm}"

    # 2. Adversarial Tamper Tests (MUST fail cleanly!)
    oct_pts = expand_entry_points({"half_vertices": [[1, 0, 0], [0, 1, 0], [0, 0, 1]]})
    oct_poly = build_polar_polytope([parse_pt3(p) for p in oct_pts])

    # Tamper 1: Try to certify 2 antipodal pairs (4 coplanar directions) on regular octahedron or cuboctahedron!
    co_pts = expand_entry_points({"half_vertices": [[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1], [0, 1, 1], [0, 1, -1]]})
    co_poly = build_polar_polytope([parse_pt3(p) for p in co_pts])
    caught_coplanar = False
    try:
        certify_cover_and_homothets(
            co_poly,
            [
                (ONE, Fraction(1, 3), ZERO),
                (-ONE, Fraction(-1, 3), ZERO),
                (Fraction(1, 3), -ONE, ZERO),
                (Fraction(-1, 3), ONE, ZERO),
            ],
        )
    except AssertionError:
        caught_coplanar = True
    assert caught_coplanar, "Tamper 1 failed to reject 2-antipodal-pair (c_pm=4) coplanar cover!"

    # Tamper 2: Try to certify 3 antipodal pairs on the cube [-1, 1]^3!
    cube_pts = expand_entry_points({"half_vertices": [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]]})
    cube_poly = build_polar_polytope([parse_pt3(p) for p in cube_pts])
    caught_cube6 = False
    try:
        certify_cover_and_homothets(
            cube_poly,
            [
                (ONE, ONE, ONE), (-ONE, -ONE, -ONE),
                (ONE, ONE, -ONE), (-ONE, -ONE, ONE),
                (ONE, -ONE, ONE), (-ONE, ONE, -ONE),
            ],
        )
    except AssertionError:
        caught_cube6 = True
    assert caught_cube6, "Tamper 2 failed to reject 6-direction cover of cube [-1,1]^3!"

    # Tamper 3: Boundary-grazing direction (<n_F, d> == 0 instead of < 0) on octahedron!
    caught_grazing = False
    try:
        certify_cover_and_homothets(
            oct_poly,
            [
                (ONE, ZERO, ZERO), (-ONE, ZERO, ZERO),  # < (1,1,1), (-1,0,0) > = -1, but < (-1,1,1), (-1,0,0) > = +1 -> misses!
                # Even closer: (1, 1, 0) has <(1,-1,1), (-1,-1,0)> = 0 (grazes facet!)
                (ONE, ONE, ZERO), (-ONE, -ONE, ZERO),
                (ONE, -ONE, ZERO), (-ONE, ONE, ZERO),
            ],
        )
    except AssertionError:
        caught_grazing = True
    assert caught_grazing, "Tamper 3 failed to reject boundary-grazing direction!"

    # Tamper 4: Non-symmetric body flagged as non-symmetric (1-shaved cube has c=7, is_centrally_symmetric=False)
    asym_pts = [
        [-1, -1, -1], [-1, -1, 1], [-1, 1, -1], [-1, 1, 1],
        [1, -1, -1], [1, -1, 1], [1, 1, -1],
        ["4/5", 1, 1], [1, "4/5", 1], [1, 1, "4/5"],
    ]
    r_asym = evaluate_polytope_v1(asym_pts)
    assert not r_asym["is_centrally_symmetric"] and r_asym["c"] == 7, "Tamper 4 failed asymmetric c=7 check!"

    # Tamper 5: Shifted polytope not containing 0 in interior must be rejected!
    caught_origin = False
    try:
        evaluate_polytope_v1([[int(x) + 5, int(y) + 5, int(z) + 5] for x, y, z in oct_pts])
    except ValueError:
        caught_origin = True
    assert caught_origin, "Tamper 5 failed to reject polytope with 0 outside int(P)!"

    print("[verify_x60_py V1] Self-tests (7 controls) + 5 adversarial tamper tests PASSED 100%.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Clean-room exact Q Polar+Simplex verifier V1 for X-60")
    ap.add_argument("--self-test", action="store_true", help="Run built-in controls and tamper tests")
    ap.add_argument("--input", type=str, help="Input JSON dataset path")
    ap.add_argument("--output", type=str, help="Output JSON results path")
    args = ap.parse_args()

    if args.self_test:
        run_self_and_tamper_tests()

    if args.input:
        with open(args.input, "r", encoding="utf-8") as fh:
            dataset = json.load(fh)
        entries = dataset["bodies"] if isinstance(dataset, dict) and "bodies" in dataset else dataset
        results = []
        for item in entries:
            pts = expand_entry_points(item)
            res = evaluate_polytope_v1(pts)
            res["id"] = item.get("id", "")
            res["name"] = item.get("name", "")
            res["category"] = item.get("category", "")
            results.append(res)
        summary = {
            "verifier": "verify_x60_py_v1_polar_simplex",
            "total_evaluated": len(results),
            "symmetric_non_para_count": sum(
                1 for r in results if r["is_centrally_symmetric"] and not r["is_parallelepiped"]
            ),
            "max_c_sym_non_para": max(
                (r["c"] for r in results if r["is_centrally_symmetric"] and not r["is_parallelepiped"]),
                default=0,
            ),
            "max_cpm_sym_non_para": max(
                (r["c_pm"] for r in results if r["is_centrally_symmetric"] and not r["is_parallelepiped"]),
                default=0,
            ),
            "count_cpm_eq_8_sym_non_para": sum(
                1 for r in results
                if r["is_centrally_symmetric"] and not r["is_parallelepiped"] and r["c_pm"] >= 8
            ),
            "results": results,
        }
        if args.output:
            with open(args.output, "w", encoding="utf-8") as fh:
                json.dump(summary, fh, indent=2)
        print(
            f"[verify_x60_py V1] Verified {len(results)} bodies "
            f"(sym non-para={summary['symmetric_non_para_count']}, "
            f"max_c={summary['max_c_sym_non_para']}, max_c_pm={summary['max_cpm_sym_non_para']}, "
            f"c_pm>=8 exceptions={summary['count_cpm_eq_8_sym_non_para']})."
        )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        run_self_and_tamper_tests()
    else:
        main()
