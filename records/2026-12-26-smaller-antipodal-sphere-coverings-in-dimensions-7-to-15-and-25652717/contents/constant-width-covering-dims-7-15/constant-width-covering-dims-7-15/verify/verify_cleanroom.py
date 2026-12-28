#!/usr/bin/env python3
"""Second, separately written exact verifier for the certificates of Theorem 2.

Written without reusing code from verifier_exact.py or verifier_independent.py.
Uses the Python 3 standard library (int, fractions.Fraction) and the external
program `lrs` (found through the environment variable LRS or on the PATH).

Checks performed (each by an assertion that can fail):
  1. Refuses `python3 -O` (assertions cannot be stripped).
  2. Uses the bounds w_7..w_15 of Bondarenko-Prymak-Radchenko (arXiv:2011.06398v3,
     Theorem 1) as the baseline and checks a strict improvement in every dimension.
  3. Verifies the 4-dimensional example of the Remark after Lemma 3 (G = S_2 x S_2):
     two Farkas vectors for e_1 and -e_d do not imply boundedness when r >= 2.
  4. Enumerates all 30,922 points of A_7..A_15 (and of the two base cases d = 7, 8):
     no duplicate directions, exact antipodal symmetry, invariance under adjacent
     transpositions, agreement with the multinomial orbit count and the recorded counts.
  5. Builds the integer H-representation of P_Q, checks the minimal norm ceilings
     R_j^2 >= S^2 ||v^(j)||^2 > (R_j - 1)^2, 0 in P_Q and m <= d + 2M.
  6. Checks the rational Farkas certificates and that every vertex lies in the box they give.
  7. Checks 1-skeleton completeness with fraction-free integer (Bareiss) elimination and the
     cone generators of Lemma 5 (excess 0 and 1), edge symmetry, minimum degree >= d and
     connectivity of the 1-skeleton graph.
  8. Enumerates ext(P_Q) with `lrs` (no recession rays) and compares with the certificate files.
  9. Checks max ||v||^2 < 2d/(d-1) in integer arithmetic, and evaluates <x, a> for all |A_d|
     explicit points (no rearrangement shortcut) at the worst vertex and at 25 unsorted probes.
 10. Rejects 10 deliberately corrupted inputs (including -O).
"""
from __future__ import annotations

import copy
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter, deque
from fractions import Fraction

if not __debug__:
    raise RuntimeError(
        "Verification requires assertions. Disable Python optimization (-O)."
    )

HERE = os.path.dirname(os.path.abspath(__file__))
CAMPAIGN_DIR = HERE
import shutil
LRS_BIN = os.environ.get("LRS") or shutil.which("lrs") or "lrs"

# Bondarenko-Prymak-Radchenko, arXiv:2011.06398v3, Theorem 1 (values read in the source).
BPR_THEOREM1 = {7: 112, 8: 240, 9: 470, 10: 692, 11: 2024, 12: 3832, 13: 7074, 14: 11132, 15: 16442}


# ---------------------------------------------------------------------------
# Pure-integer exact primitives (no code shared with verifier_exact.py)
# ---------------------------------------------------------------------------

def vec_gcd(vals: tuple[int, ...] | list[int]) -> int:
    g = 0
    for x in vals:
        g = math.gcd(g, abs(x))
        if g == 1:
            return 1
    return g


def prim_tuple(vals: list[int] | tuple[int, ...]) -> tuple[int, ...]:
    g = vec_gcd(vals)
    assert g > 0, "Cannot primitivize zero vector"
    return tuple(x // g for x in vals)


def ceil_sqrt_int(n: int) -> int:
    assert n >= 0
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def bareiss_rank_and_basis(rows: list[tuple[int, ...]], d: int) -> tuple[int, list[int]]:
    """Find a d-element linearly independent subset of integer rows using exact rational-free
    row reduction via scaled integer elimination (no Fraction objects)."""
    basis_indices: list[int] = []
    # Store triangularized integer rows with their pivot columns
    piv_cols: list[int] = []
    tri_rows: list[list[int]] = []
    for idx, r in enumerate(rows):
        v = list(r)
        for pc, tr in zip(piv_cols, tri_rows):
            if v[pc] != 0:
                a = tr[pc]
                b = v[pc]
                g = math.gcd(abs(a), abs(b))
                a //= g
                b //= g
                for c in range(d):
                    v[c] = a * v[c] - b * tr[c]
                gv = vec_gcd(v)
                if gv > 1:
                    v = [x // gv for x in v]
        # Locate first nonzero entry
        pc_new = -1
        for c in range(d):
            if v[c] != 0:
                pc_new = c
                break
        if pc_new != -1:
            piv_cols.append(pc_new)
            tri_rows.append(v)
            basis_indices.append(idx)
            if len(basis_indices) == d:
                break
    return len(basis_indices), basis_indices


def bareiss_det_and_neg_adjugate_cols(B: list[tuple[int, ...]]) -> tuple[int, list[tuple[int, ...]]]:
    """Compute exact integer determinant det(B) != 0 and the columns of -B^{-1} as primitive
    integer vectors pointing in the true direction of -B^{-1} e_k, using fraction-free
    Bareiss elimination on [B | -I_d]. The diagonal ends equal to det(B) up to sign,
    so dividing by sign(det) gives positive scalar multiples of the columns of -B^{-1}."""
    d = len(B)
    # Build d x 2d augmented integer matrix [B | -I_d]
    M = [list(B[r]) + [(-1 if r == c else 0) for c in range(d)] for r in range(d)]
    # Fraction-free Gauss-Jordan (Bareiss-Jordan): after step k, pivot is M[k][k],
    # and dividing by prev_piv keeps entries exact integers (Bareiss theorem).
    prev_piv = 1
    for k in range(d):
        # Find nonzero pivot in column k at row >= k
        piv_r = -1
        for r in range(k, d):
            if M[r][k] != 0:
                piv_r = r
                break
        assert piv_r != -1, "Singular basis matrix in Bareiss elimination!"
        if piv_r != k:
            M[k], M[piv_r] = M[piv_r], M[k]
        piv = M[k][k]
        for r in range(d):
            if r == k:
                continue
            mrk = M[r][k]
            for c in range(2 * d):
                if c == k:
                    continue
                val = piv * M[r][c] - mrk * M[k][c]
                assert val % prev_piv == 0, "Bareiss divisibility invariant violated!"
                M[r][c] = val // prev_piv
            M[r][k] = 0
        # For r == k, all entries left of k are already 0 (column cleared), only M[k][k] = piv
        prev_piv = piv

    # Now M[r][r] == prev_piv for all r, and M[r][d+k] / prev_piv == (-B^{-1})_{r, k}.
    # If prev_piv < 0, negate the entire right block so the positive denominator is |prev_piv|.
    det_abs = abs(prev_piv)
    sgn = 1 if prev_piv > 0 else -1
    cols: list[tuple[int, ...]] = []
    for k in range(d):
        raw_col = [sgn * M[r][d + k] for r in range(d)]
        # Verify B * raw_col == -det_abs * e_k EXACTLY!
        for r in range(d):
            dot = sum(B[r][j] * raw_col[j] for j in range(d))
            expected = -det_abs if r == k else 0
            assert dot == expected, f"Bareiss inverse check failed: row {r}, col {k}: {dot} != {expected}"
        cols.append(prim_tuple(raw_col))
    return det_abs, cols


# ---------------------------------------------------------------------------
# Explicit multiset permutation generator & full point-set auditor
# ---------------------------------------------------------------------------

def enumerate_multiset_perms(vec: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Generate all distinct permutations of tuple `vec` via recursive frequency backtracking."""
    counts = Counter(vec)
    keys = sorted(counts.keys())
    n = len(vec)
    out: list[tuple[int, ...]] = []
    buf = [0] * n

    def rec(pos: int) -> None:
        if pos == n:
            out.append(tuple(buf))
            return
        for k in keys:
            if counts[k] > 0:
                counts[k] -= 1
                buf[pos] = k
                rec(pos + 1)
                counts[k] += 1

    rec(0)
    return out


def audit_orbits_explicitly(d: int, gens: list[list[int]], claimed_lines: int, claimed_points: int) -> list[tuple[int, ...]]:
    """Explicitly enumerate ALL normalized directions (stored as primitive integer tuples)
    of A_d = union_{j} +- O_{S_d}(v^(j)/||v^(j)||_2) across ALL dimensions d = 7..15."""
    all_pts: set[tuple[int, ...]] = set()
    sum_formula_lines = 0
    for g in gens:
        assert len(g) == d, f"Generator length {len(g)} != d={d}"
        assert any(x != 0 for x in g), "Zero generator vector!"
        gp = prim_tuple(g)
        # Multinomial count for O_{S_d}(gp)
        cnt = Counter(gp)
        n_perm = math.factorial(d)
        for mult in cnt.values():
            n_perm //= math.factorial(mult)
        neg_cnt = Counter(-x for x in gp)
        self_antipodal = (neg_cnt == cnt)
        orbit_lines = (n_perm // 2) if self_antipodal else n_perm
        sum_formula_lines += orbit_lines

        # Explicitly enumerate both +gp and -gp
        pts_pos = set(enumerate_multiset_perms(gp))
        assert len(pts_pos) == n_perm, f"Permutation count mismatch: {len(pts_pos)} != {n_perm}"
        if self_antipodal:
            orbit_pts = pts_pos
            assert len(orbit_pts) == 2 * orbit_lines
        else:
            pts_neg = set(enumerate_multiset_perms(tuple(-x for x in gp)))
            assert pts_pos.isdisjoint(pts_neg), "Non-self-antipodal orbit intersected its negative!"
            orbit_pts = pts_pos | pts_neg
            assert len(orbit_pts) == 2 * orbit_lines

        # Assert pairwise disjointness from all previous orbits (NO duplicate normalized directions!)
        overlap = all_pts.intersection(orbit_pts)
        assert not overlap, f"Duplicate normalized unit vector detected across orbits at d={d}: {next(iter(overlap))}"
        all_pts.update(orbit_pts)

    assert sum_formula_lines == claimed_lines, f"Line count mismatch: {sum_formula_lines} != {claimed_lines}"
    assert 2 * sum_formula_lines == claimed_points, f"Point count mismatch: {2*sum_formula_lines} != {claimed_points}"
    assert len(all_pts) == claimed_points, f"Explicit total point count {len(all_pts)} != {claimed_points}"

    # Verify exact antipodality: p in A <=> -p in A
    for p in all_pts:
        assert tuple(-x for x in p) in all_pts, f"Missing antipode for {p}!"

    # Verify exact S_d invariance under all d-1 adjacent transpositions (generating S_d)
    for i in range(d - 1):
        for p in all_pts:
            sw = list(p)
            sw[i], sw[i + 1] = sw[i + 1], sw[i]
            assert tuple(sw) in all_pts, f"Not S_d-invariant at transposition ({i},{i+1})!"

    return list(all_pts)


# ---------------------------------------------------------------------------
# Independent H-representation, Farkas, 1-skeleton, and LRS verification
# ---------------------------------------------------------------------------

def build_outer_polytope_H(
    d: int,
    gens: list[list[int]],
    scale_bits: int,
    explicit_R: list[int] | None = None,
) -> tuple[list[tuple[int, ...]], list[int], list[int]]:
    """Build exact integer system M x <= c for P_Q (G = S_d)."""
    assert scale_bits >= 1
    S = 1 << scale_bits
    M: list[tuple[int, ...]] = []
    c: list[int] = []
    # Monotonicity walls: x_i >= x_{i+1}  <=>  -x_i + x_{i+1} <= 0
    for i in range(d - 1):
        row = [0] * d
        row[i] = -1
        row[i + 1] = 1
        M.append(tuple(row))
        c.append(0)
    # Sum wall: sum x_i >= 0  <=>  -sum x_i <= 0
    M.append(tuple([-1] * d))
    c.append(0)

    R_used: list[int] = []
    seen_orbit_walls: set[tuple[int, tuple[int, ...]]] = set()
    for idx, g in enumerate(gens):
        n2 = sum(x * x for x in g)
        assert n2 > 0
        R = ceil_sqrt_int(n2 * S * S) if explicit_R is None else explicit_R[idx]
        assert R >= 1, f"Non-positive norm ceiling R={R}"
        assert R * R >= n2 * S * S, f"UNSOUND norm ceiling: R^2={R*R} < S^2 ||v||^2={n2*S*S}"
        if explicit_R is None:
            assert (R - 1) * (R - 1) < n2 * S * S, "Norm ceiling R is not minimal"
        R_used.append(R)
        for sign in (+1, -1):
            u = tuple(sorted((sign * x for x in g), reverse=True))
            key = (R, u)
            if key not in seen_orbit_walls:
                seen_orbit_walls.add(key)
                M.append(tuple(S * x for x in u))
                c.append(R)

    # Theorem 1(1) bound on inequality count for r = 1: m <= d + 2 * len(gens)
    assert len(c) <= d + 2 * len(gens), f"Inequality count {len(c)} exceeds d + 2M = {d + 2*len(gens)}"
    # Nonemptiness: 0 in P_Q
    for ci in c:
        assert 0 <= ci, "Origin not in P_Q!"
    return M, c, R_used


def check_farkas_compactness(
    d: int,
    M: list[tuple[int, ...]],
    c: list[int],
    lam_pos: list[Fraction],
    lam_neg: list[Fraction],
) -> tuple[Fraction, Fraction]:
    m = len(M)
    assert len(lam_pos) == m and len(lam_neg) == m, "Farkas vector length mismatch"
    for x in lam_pos:
        assert x >= 0, f"Negative multiplier in lam^+: {x}"
    for x in lam_neg:
        assert x >= 0, f"Negative multiplier in lam^-: {x}"
    for j in range(d):
        s_p = sum(lam_pos[i] * M[i][j] for i in range(m))
        s_n = sum(lam_neg[i] * M[i][j] for i in range(m))
        assert s_p == (1 if j == 0 else 0), f"A^T lam^+ != e_1 at coord {j}: {s_p}"
        assert s_n == (-1 if j == d - 1 else 0), f"A^T lam^- != -e_d at coord {j}: {s_n}"
    M_pos = sum(lam_pos[i] * c[i] for i in range(m))
    M_neg = sum(lam_neg[i] * c[i] for i in range(m))
    assert M_pos >= 0 and M_neg >= 0
    return M_pos, M_neg


def lemma15_cone_generators(active_rows: list[tuple[int, ...]], d: int) -> tuple[list[tuple[int, ...]], int]:
    """Compute generating rays R_v of K_v = {u : A_{I(v)} u <= 0} directly from Lemma 5
    for simple (|I(v)| = d) and excess-1 (|I(v)| = d + 1) vertices using fraction-free Bareiss."""
    rk, basis_idx = bareiss_rank_and_basis(active_rows, d)
    assert rk == d, f"Active rank {rk} < d={d}: not an extreme point!"
    excess = len(active_rows) - d
    assert excess in (0, 1), f"Vertex has excess {excess} > 1 (not covered by Lemma 5!)"

    B = [active_rows[i] for i in basis_idx]
    _, base_rays = bareiss_det_and_neg_adjugate_cols(B)

    if excess == 0:
        rays = base_rays
    else:
        basis_set = set(basis_idx)
        extra_list = [i for i in range(len(active_rows)) if i not in basis_set]
        assert len(extra_list) == 1
        c_row = active_rows[extra_list[0]]
        s_vals = [sum(c_row[j] * u[j] for j in range(d)) for u in base_rays]
        rays = []
        for k, u in enumerate(base_rays):
            if s_vals[k] <= 0:
                rays.append(u)
        for p, sp in enumerate(s_vals):
            if sp > 0:
                up = base_rays[p]
                for n, sn in enumerate(s_vals):
                    if sn < 0:
                        un = base_rays[n]
                        comb = [(-sn) * up[j] + sp * un[j] for j in range(d)]
                        rays.append(prim_tuple(comb))

    # Independently verify EVERY generated ray lies in K_v and is nonzero
    for u in rays:
        assert any(x != 0 for x in u), "Zero ray in R_v!"
        for r in active_rows:
            assert sum(r[j] * u[j] for j in range(d)) <= 0, "Ray violates active cone inequality!"
    return rays, excess


def run_lrs_cleanroom(d: int, M: list[tuple[int, ...]], c: list[int]) -> set[tuple[Fraction, ...]]:
    """Invoke `lrs` on b + (-M) x >= 0 and verify 0 rays."""
    lines = ["H-representation", "begin", f"{len(c)} {d + 1} rational"]
    for row, rhs in zip(M, c):
        lines.append(" ".join([str(rhs)] + [str(-x) for x in row]))
    lines.append("end")
    with tempfile.NamedTemporaryFile("w", suffix=".ine", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        ine_path = tf.name
    try:
        proc = subprocess.run([LRS_BIN, ine_path], capture_output=True, text=True, timeout=120, check=True)
    finally:
        os.unlink(ine_path)

    verts: set[tuple[Fraction, ...]] = set()
    inside = False
    for raw in proc.stdout.splitlines():
        s = raw.strip()
        if s == "begin":
            inside = True
            continue
        if s == "end":
            inside = False
            continue
        if inside and s and not s.startswith("*") and not s.endswith("rational"):
            toks = s.split()
            if len(toks) == d + 1:
                assert toks[0] == "1", f"Unbounded recession ray returned by lrs: {s}"
                verts.add(tuple(Fraction(t) for t in toks[1:]))
    assert len(verts) > 0, "lrs returned empty polytope!"
    return verts


def verify_record_cleanroom(
    rec: dict,
    bpr_w: dict[int, int] | None = None,
    explicit_R: list[int] | None = None,
    run_lrs_check: bool = True,
    run_explicit_orbits: bool = True,
) -> dict:
    t0 = time.perf_counter()
    d = int(rec["d"])
    sb = int(rec["scale_bits"])
    gens = [[int(x) for x in g] for g in rec["generators"]]

    # 1. Orbit audit (explicit full enumeration of ALL |A_d| points!)
    all_pts: list[tuple[int, ...]] = []
    if run_explicit_orbits:
        all_pts = audit_orbits_explicitly(d, gens, int(rec["n_lines"]), int(rec["n_points"]))
    if bpr_w is not None and d in bpr_w:
        assert int(rec["n_points"]) < bpr_w[d], f"No strict BPR improvement at d={d}"

    # 2. Outer polytope H-representation & norm ceilings
    M, c, R_used = build_outer_polytope_H(d, gens, sb, explicit_R=explicit_R)
    assert len(c) == int(rec["n_inequalities"]), f"Inequality count mismatch at d={d}"

    # 3. Farkas compactness certificate
    lam_pos = [Fraction(int(a), int(b)) for a, b in rec["farkas_e1"]]
    lam_neg = [Fraction(int(a), int(b)) for a, b in rec["farkas_neg_ed"]]
    M_pos, M_neg = check_farkas_compactness(d, M, c, lam_pos, lam_neg)

    # 4. Decode vertices (keeping common integer denominator D for integer slack checks)
    enc = rec["vertices_common_den"]
    verts_frac: list[tuple[Fraction, ...]] = []
    verts_int: list[tuple[int, tuple[int, ...]]] = []
    for D, nums in enc:
        assert isinstance(D, int) and D > 0
        assert len(nums) == d
        v_f = tuple(Fraction(int(n), D) for n in nums)
        # Check vertex lies inside Farkas bounding box [-M_-, M_+]^d
        for coord in v_f:
            assert -M_neg <= coord <= M_pos, f"Vertex outside Farkas box at d={d}!"
        verts_frac.append(v_f)
        verts_int.append((D, tuple(int(n) for n in nums)))

    V_set = set(verts_frac)
    assert len(V_set) == len(verts_frac) == int(rec["n_vertices"]) and len(V_set) > 0

    # 5. Exact 1-skeleton completeness (integer slacks + Bareiss + Lemma 5)
    m = len(c)
    adj: dict[tuple[Fraction, ...], set[tuple[Fraction, ...]]] = {v: set() for v in verts_frac}
    max_excess = 0
    excess1_count = 0
    directed_edges = 0
    max_norm2 = Fraction(0)
    worst_v: tuple[Fraction, ...] | None = None

    for v_f, (D, v_i) in zip(verts_frac, verts_int):
        active_rows: list[tuple[int, ...]] = []
        active_idx: set[int] = set()
        slacks_int: list[int] = []  # D * (c_i - M_i . v_f) >= 0
        for i in range(m):
            row = M[i]
            sl_i = D * c[i] - sum(row[j] * v_i[j] for j in range(d))
            assert sl_i >= 0, f"Infeasible vertex at d={d}, constraint {i}: D*slack={sl_i}"
            slacks_int.append(sl_i)
            if sl_i == 0:
                active_rows.append(row)
                active_idx.add(i)

        rays, excess = lemma15_cone_generators(active_rows, d)
        if excess > max_excess:
            max_excess = excess
        if excess == 1:
            excess1_count += 1
        assert len(rays) >= d, f"Balinski violation: vertex degree {len(rays)} < d={d}"

        for u in rays:
            # Find t* = min { (slacks_int[i] / D) / (M_i . u) : i not in active_idx, M_i . u > 0 }
            best_num = -1
            best_den = -1
            for i in range(m):
                if i in active_idx:
                    continue
                row = M[i]
                denom = sum(row[j] * u[j] for j in range(d))
                if denom > 0:
                    num = slacks_int[i]
                    if best_num < 0 or num * best_den < best_num * denom:
                        best_num = num
                        best_den = denom
            assert best_num > 0 and best_den > 0, f"Unbounded or degenerate step at d={d}!"
            # Neighbor = v_f + (best_num / (D * best_den)) * u
            t_star = Fraction(best_num, D * best_den)
            nbr = tuple(v_f[j] + t_star * u[j] for j in range(d))
            assert nbr in V_set, f"Incomplete 1-skeleton at d={d}: neighbor missing from V!"
            assert nbr != v_f
            adj[v_f].add(nbr)
            directed_edges += 1

        n2 = sum(x * x for x in v_f)
        if n2 > max_norm2:
            max_norm2 = n2
            worst_v = v_f

    # 6. Extra structural graph invariants (not checked by verifier_exact.py)
    # (a) Exact undirected symmetry of 1-skeleton edges
    for v_f, nbrs in adj.items():
        for w_f in nbrs:
            assert v_f in adj[w_f], f"Asymmetric 1-skeleton edge at d={d}!"
    assert directed_edges % 2 == 0, "Directed edge count of undirected 1-skeleton must be even!"
    # (b) Full BFS connectivity of 1-skeleton
    visited: set[tuple[Fraction, ...]] = set()
    q = deque([verts_frac[0]])
    visited.add(verts_frac[0])
    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if nxt not in visited:
                visited.add(nxt)
                q.append(nxt)
    assert len(visited) == len(V_set), f"Disconnected 1-skeleton at d={d}: {len(visited)} != {len(V_set)}"

    # 7. Exact integer covering threshold check: max_norm2 < 2d / (d - 1)
    assert max_norm2.numerator * (d - 1) < 2 * d * max_norm2.denominator, (
        f"COVERING THRESHOLD BREACHED at d={d}: max ||v||^2 = {max_norm2} >= {Fraction(2*d, d-1)}"
    )
    assert max_norm2 == Fraction(int(rec["max_norm2"][0]), int(rec["max_norm2"][1]))

    # 8. Independent LRS cross-check
    if run_lrs_check:
        v_lrs = run_lrs_cleanroom(d, M, c)
        assert v_lrs == V_set, f"lrs vertex set != certificate V at d={d}!"

    # 9. Brute-force explicit point-set check (NO rearrangement shortcut!) at worst_v + 25 unsorted signed probes
    if run_explicit_orbits and worst_v is not None:
        # Confirm outer polytope inclusion at worst_v: max_{a in A_d} <worst_v, a>^2 / ||a||^2 >= 1
        # (since worst_v lies on an orbit facet of P_Q, it sits on or outside K^o!)
        w_n2 = sum(x * x for x in worst_v)
        best_polar_sq = Fraction(0)
        for p in all_pts:
            p_n2 = sum(x * x for x in p)
            dot = sum(worst_v[j] * p[j] for j in range(d))
            val = (dot * dot) / p_n2
            if val > best_polar_sq:
                best_polar_sq = val
        assert best_polar_sq >= 1, f"Worst vertex strictly inside K^o?! polar_sq={best_polar_sq}"
        # And exact true s_0 at worst_v >= certified outer-polytope s_{0,Q} = 1 / max_norm2 > (d-1)/(2d)
        true_s_at_worst = best_polar_sq / w_n2
        assert true_s_at_worst >= Fraction(1, 1) / max_norm2, "Outer polytope bound violated at worst_v!"
        assert true_s_at_worst > Fraction(d - 1, 2 * d), "Worst vertex fails true covering threshold!"

        # Check 25 arbitrary UNSORTED, MIXED-SIGN probes against ALL |A_d| explicit points!
        s_thresh = Fraction(d - 1, 2 * d)
        for seed in range(1, 26):
            probe = tuple(((seed * 97 + j * 31 + seed * j * 17) % 29) - 14 for j in range(d))
            if all(x == 0 for x in probe):
                continue
            pr_n2 = sum(x * x for x in probe)
            best_s = Fraction(0)
            for p in all_pts:
                p_n2 = sum(x * x for x in p)
                dot = sum(probe[j] * p[j] for j in range(d))
                s_val = Fraction(dot * dot, pr_n2 * p_n2)
                if s_val > best_s:
                    best_s = s_val
            assert best_s > s_thresh, f"Unsorted signed probe {seed} uncovered at d={d}!"

    return {
        "d": d,
        "label": rec["label"],
        "w_d": int(rec["n_points"]),
        "m": m,
        "verts": len(V_set),
        "edges": directed_edges,
        "max_excess": max_excess,
        "excess1_count": excess1_count,
        "s0_Q": float(Fraction(1, 1) / max_norm2),
        "elapsed": time.perf_counter() - t0,
    }


# ---------------------------------------------------------------------------
# Example for a Young subgroup with r >= 2 (Remark after Lemma 3)
# ---------------------------------------------------------------------------

def verify_young_subgroup_r2_counterexample() -> None:
    """Explicit 4D counterexample for G = S_2 x S_2 (r = 2):
    v^(1) = (1, 0, 0, 0), v^(2) = (0, 0, 1, -1), S = 1, R_1 = 1, R_2 = 2.
    Proves A_H^T lam^+ = e_1 and A_H^T lam^- = -e_4 BOTH hold with lam^+, lam^- >= 0,
    YET P_Q contains the infinite ray t * (0, 0, 1, 1) for all t >= 0 (unbounded!)
    and 0 not in int(conv(A)) (all points of A lie in {x_3 + x_4 = 0})."""
    A_H = [
        (-1, 1, 0, 0),    # x_1 >= x_2  (block 1)
        (0, 0, -1, 1),    # x_3 >= x_4  (block 2)
        (-1, -1, -1, -1), # sum x_i >= 0
        (1, 0, 0, 0),     # v^(1) sorted blockwise
        (0, -1, 0, 0),    # -v^(1) sorted blockwise
        (0, 0, 1, -1),    # +-v^(2) sorted blockwise (self-antipodal)
    ]
    b_H = [0, 0, 0, 1, 1, 2]
    lam_pos = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)]
    lam_neg = [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(0), Fraction(1, 2)]

    # Both Farkas identities hold EXACTLY with nonnegative multipliers
    assert all(x >= 0 for x in lam_pos) and all(x >= 0 for x in lam_neg)
    for j in range(4):
        assert sum(lam_pos[i] * A_H[i][j] for i in range(6)) == (1 if j == 0 else 0)
        assert sum(lam_neg[i] * A_H[i][j] for i in range(6)) == (-1 if j == 3 else 0)

    # Yet u = (0, 0, 1, 1) != 0 lies in the recession cone of P_Q
    u = (0, 0, 1, 1)
    for i in range(6):
        assert sum(A_H[i][j] * u[j] for j in range(4)) <= 0
    # And every point in the G-orbits of +-v^(1), +-v^(2) is orthogonal to u
    A_pts = [
        (1, 0, 0, 0), (0, 1, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0),
        (0, 0, 1, -1), (0, 0, -1, 1),
    ]
    for a in A_pts:
        assert sum(a[j] * u[j] for j in range(4)) == 0
    print("  [COUNTEREXAMPLE VERIFIED] G = S_2 x S_2 (d=4): A_H^T lam^+ = e_1 & A_H^T lam^- = -e_4 hold, "
          "yet t*(0,0,1,1) in P_Q for all t>=0 and A subset u^perp (0 not in int(conv(A))).")


# ---------------------------------------------------------------------------
# Baseline values
# ---------------------------------------------------------------------------

def baseline_bpr() -> dict[int, int]:
    bpr_w = dict(BPR_THEOREM1)
    assert sorted(bpr_w) == list(range(7, 16))
    print(f"  [BASELINE] Bondarenko-Prymak-Radchenko Thm. 1, w_7..w_15 = {[bpr_w[d] for d in range(7, 16)]}")
    return bpr_w


# ---------------------------------------------------------------------------
# Mutation tests
# ---------------------------------------------------------------------------

def run_cleanroom_mutations(records: list[dict], bpr_w: dict[int, int]) -> int:
    killed = 0

    def expect_kill(name: str, expected_substr: str, fn) -> None:
        nonlocal killed
        try:
            fn()
            raise RuntimeError(f"LETHAL MUTANT SURVIVED: {name}")
        except AssertionError as e:
            msg = str(e)
            assert expected_substr in msg, (
                f"Mutant {name} died for WRONG reason! Expected '{expected_substr}' in '{msg}'"
            )
            print(f"  [MUTANT KILLED] {name} -> {msg}")
            killed += 1

    # Mutant 1: Drop 1 vertex from d=7 -> must fail 1-skeleton completeness
    m1 = copy.deepcopy(records[0])
    m1["vertices_common_den"].pop()
    m1["n_vertices"] -= 1
    expect_kill("M1_drop_vertex_d7", "Incomplete 1-skeleton",
                lambda: verify_record_cleanroom(m1, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 2: Perturb vertex 0 to (-1/10^9, 0, ..., 0) -> violates sum x_i >= 0 (infeasible!)
    m2 = copy.deepcopy(records[0])
    m2["vertices_common_den"][0] = [10**9, [-1, 0, 0, 0, 0, 0, 0]]
    expect_kill("M2_infeasible_vertex_d7", "Infeasible vertex",
                lambda: verify_record_cleanroom(m2, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 2b: Perturb vertex 0 into strict interior (7,6,5,4,3,2,1)/10^9 -> feasible, rank 0 < d!
    m2b = copy.deepcopy(records[0])
    m2b["vertices_common_den"][0] = [10**9, [7, 6, 5, 4, 3, 2, 1]]
    expect_kill("M2b_interior_nonvertex_rank_fail_d7", "Active rank",
                lambda: verify_record_cleanroom(m2b, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 3: covering-threshold breach (a valid polytope that must fail only the threshold check)
    # Construct a genuinely valid compact outer polytope at d=7 by dropping the 35-line orbit (-6^3, 5^4),
    # leaving only (6, 1^6) [7 lines] and (-5, 2^6) [7 lines] -> 28 points, 0 in int(K), compact P_Q,
    # true vertices enumerated by lrs, true Farkas multipliers -> MUST pass feasibility, Farkas,
    # 1-skeleton completeness, and die SPECIFICALLY at COVERING THRESHOLD BREACHED!
    gens_weak = [[6, 1, 1, 1, 1, 1, 1], [-5, 2, 2, 2, 2, 2, 2]]
    M_w, c_w, _ = build_outer_polytope_H(7, gens_weak, 10)
    v_w = sorted(run_lrs_cleanroom(7, M_w, c_w))
    # Build exact Farkas multipliers for M_w:
    # M_w rows: 0..5 chamber (-e_i + e_{i+1}), 6 sum (-1), 7: S*(6,1^6), 8: S*(-1^6,-6), 9: S*(2^6,-5), 10: S*(5,-2^6)
    # Solve for the multipliers by exact linear algebra on the active basis at max x_1 / min x_7.
    max_x1_v = max(v_w, key=lambda v: v[0])
    min_x7_v = min(v_w, key=lambda v: v[6])
    def solve_farkas_from_opt(opt_v, target_vec):
        act = [i for i in range(len(c_w)) if sum(M_w[i][j] * opt_v[j] for j in range(7)) == c_w[i]]
        # Solve A_act^T lam = target using Fraction Gauss-Jordan (tiny 7x7)
        rk, b_rel = bareiss_rank_and_basis([M_w[i] for i in act], 7)
        assert rk == 7
        b_abs = [act[i] for i in b_rel]
        aug = [[Fraction(M_w[b_abs[col]][r]) for col in range(7)] + [Fraction(target_vec[r])] for r in range(7)]
        for col in range(7):
            piv = next(r for r in range(col, 7) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            inv = Fraction(1) / aug[col][col]
            aug[col] = [x * inv for x in aug[col]]
            for r in range(7):
                if r != col and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [aug[r][k] - f * aug[col][k] for k in range(8)]
        lam = [[0, 1] for _ in range(len(c_w))]
        for k, idx in enumerate(b_abs):
            val = aug[k][7]
            assert val >= 0
            lam[idx] = [val.numerator, val.denominator]
        return lam
    lam_p_w = solve_farkas_from_opt(max_x1_v, [1, 0, 0, 0, 0, 0, 0])
    lam_n_w = solve_farkas_from_opt(min_x7_v, [0, 0, 0, 0, 0, 0, -1])
    enc_w = []
    for v in v_w:
        D = 1
        for x in v:
            D = math.lcm(D, x.denominator)
        enc_w.append([D, [int(x * D) for x in v]])
    max_n2_w = max(sum(x * x for x in v) for v in v_w)
    m3 = {
        "d": 7, "label": "mutant_weak_d7_w28", "scale_bits": 10,
        "generators": gens_weak, "n_lines": 14, "n_points": 28,
        "n_inequalities": len(c_w), "n_vertices": len(v_w),
        "max_norm2": [max_n2_w.numerator, max_n2_w.denominator],
        "threshold_norm2": [14, 6],
        "farkas_e1": lam_p_w, "farkas_neg_ed": lam_n_w,
        "vertices_common_den": enc_w,
    }
    expect_kill("M3_valid_polytope_threshold_breach", "COVERING THRESHOLD BREACHED",
                lambda: verify_record_cleanroom(m3, bpr_w, run_lrs_check=True, run_explicit_orbits=True))

    # Mutant 4: Weakened norm ceiling R_0 -> R_0 - 1
    S0 = 1 << int(records[0]["scale_bits"])
    R_list_0 = [ceil_sqrt_int(sum(x * x for x in g) * S0 * S0) for g in records[0]["generators"]]
    R_bad = list(R_list_0)
    R_bad[0] -= 1
    expect_kill("M4_weakened_norm_ceiling", "UNSOUND norm ceiling",
                lambda: verify_record_cleanroom(records[0], bpr_w, explicit_R=R_bad, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 5: Corrupted Farkas e_1 identity
    m5 = copy.deepcopy(records[0])
    m5["farkas_e1"][0] = [m5["farkas_e1"][0][0] + 1, m5["farkas_e1"][0][1]]
    expect_kill("M5_corrupt_farkas_identity", "A^T lam^+ != e_1",
                lambda: verify_record_cleanroom(m5, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 6: Exact-equality Farkas vector with a negative multiplier (construct A_H^T lam = -e_d with a <0 entry!)
    # Use a linear dependence among the rows of M so that the identity still holds exactly.
    m6 = copy.deepcopy(records[0])
    M0, c0, _ = build_outer_polytope_H(7, records[0]["generators"], int(records[0]["scale_bits"]))
    # Find a nonzero null vector z of M0^T using 8 rows
    rk0, b0 = bareiss_rank_and_basis(M0, 7)
    extra_r = next(i for i in range(len(M0)) if i not in set(b0))
    # Solve (M0[b0])^T w = M0[extra_r]
    aug = [[Fraction(M0[b0[col]][r]) for col in range(7)] + [Fraction(M0[extra_r][r])] for r in range(7)]
    for col in range(7):
        piv = next(r for r in range(col, 7) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(7):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][k] - f * aug[col][k] for k in range(8)]
    # Null vector z: z[b0[k]] = aug[k][7], z[extra_r] = -1 -> M0^T z == 0!
    z = [Fraction(0)] * len(M0)
    for k, idx in enumerate(b0):
        z[idx] = aug[k][7]
    z[extra_r] = Fraction(-1)
    lam_orig = [Fraction(a, b) for a, b in m6["farkas_neg_ed"]]
    # Add 100 * z so A^T lam_signed == -e_d EXACTLY, yet entry extra_r is <= -100 < 0!
    lam_signed = [lam_orig[i] + 100 * z[i] for i in range(len(M0))]
    for j in range(7):
        assert sum(lam_signed[i] * M0[i][j] for i in range(len(M0))) == (-1 if j == 6 else 0)
    assert any(x < 0 for x in lam_signed)
    m6["farkas_neg_ed"] = [[x.numerator, x.denominator] for x in lam_signed]
    expect_kill("M6_signed_exact_farkas_negative", "Negative multiplier in lam^-",
                lambda: verify_record_cleanroom(m6, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 7: Scaled, negated, permuted duplicate orbit generator!
    # (-2, -2, -2, -2, -2, -2, -12) is -2 * permutation of (6, 1, 1, 1, 1, 1, 1)!
    m7 = copy.deepcopy(records[0])
    m7["generators"].append([-2, -2, -2, -2, -2, -2, -12])
    m7["n_lines"] += 7
    m7["n_points"] += 14
    expect_kill("M7_scaled_negated_permuted_dup_orbit", "Duplicate normalized unit vector",
                lambda: verify_record_cleanroom(m7, bpr_w, run_lrs_check=False, run_explicit_orbits=True))

    # Mutant 8: Excess-1 degenerate vertex neighbor drop on d=10 (tests Lemma 5 excess-1 branch!)
    rec10 = [r for r in records if r["d"] == 10][0]
    M10, c10, _ = build_outer_polytope_H(10, rec10["generators"], int(rec10["scale_bits"]))
    # Find an excess-1 vertex in d=10 and a neighbor reached via an excess-1 combined ray
    target_drop_idx = None
    for idx_v, (D, nums) in enumerate(rec10["vertices_common_den"]):
        act = [M10[i] for i in range(len(c10)) if D * c10[i] - sum(M10[i][j] * nums[j] for j in range(10)) == 0]
        if len(act) == 11:
            target_drop_idx = idx_v
            break
    assert target_drop_idx is not None, "Expected an excess-1 vertex in d=10!"
    m8 = copy.deepcopy(rec10)
    m8["vertices_common_den"].pop(target_drop_idx)
    m8["n_vertices"] -= 1
    expect_kill("M8_drop_excess1_vertex_d10", "Incomplete 1-skeleton",
                lambda: verify_record_cleanroom(m8, bpr_w, run_lrs_check=False, run_explicit_orbits=False))

    # Mutant 9: `python3 -O` refusal check
    p = subprocess.run([sys.executable, "-O", os.path.abspath(__file__)], capture_output=True, text=True)
    assert p.returncode != 0 and "Disable Python optimization" in p.stderr, f"-O refusal failed: rc={p.returncode}"
    print(f"  [MUTANT KILLED] M9_python_minus_O_refusal -> rc={p.returncode}")
    killed += 1

    return killed


def main() -> int:
    t_start = time.perf_counter()
    print("=== SECOND EXACT VERIFIER (Bareiss + lrs + explicit points) ===")
    assert shutil.which(LRS_BIN) or os.path.exists(LRS_BIN), "lrs not found: set LRS or put lrs on the PATH"

    print("\n1. Baseline:")
    bpr_w = baseline_bpr()

    print("\n2. Young-subgroup example with r = 2:")
    verify_young_subgroup_r2_counterexample()

    print("\n3. Verification of the new bounds d = 7..15 (Explicit Orbits + Bareiss + Lemma 5 + LRS + Brute-Force Probes):")
    certs = json.load(open(os.path.join(CAMPAIGN_DIR, "certificates_d7_d15.json")))
    records = certs["records"]
    assert [r["d"] for r in records] == list(range(7, 16)), "Expected dimensions 7..15!"
    tot_pts = 0
    tot_verts = 0
    tot_edges = 0
    for rec in records:
        res = verify_record_cleanroom(rec, bpr_w=bpr_w, run_lrs_check=True, run_explicit_orbits=True)
        tot_pts += res["w_d"]
        tot_verts += res["verts"]
        tot_edges += res["edges"]
        print(f"  d={res['d']:2d} ({res['label']:10s}): |A|={res['w_d']:5d} < BPR {bpr_w[res['d']]:5d} | "
              f"m={res['m']:2d} | V={res['verts']:4d} (excess1={res['excess1_count']:2d}) | "
              f"E_dir={res['edges']:5d} (sym+conn OK) | s0_Q={res['s0_Q']:.6f} > {(res['d']-1)/(2*res['d']):.5f} "
              f"| LRS=MATCH | probes=25+worst OK ({res['elapsed']:.2f}s)", flush=True)

    print(f"  TOTALS (d=7..15): {tot_pts} explicit sphere points, {tot_verts} vertices, {tot_edges} symmetric directed edges.")

    print("\n4. Verification of the BPR base cases (d = 7, 8):")
    bases = json.load(open(os.path.join(CAMPAIGN_DIR, "base_cases_bpr.json")))
    for rec in bases["records"]:
        res = verify_record_cleanroom(rec, bpr_w=None, run_lrs_check=True, run_explicit_orbits=True)
        print(f"  BASE {res['label']:15s} (d={res['d']}): |A|={res['w_d']:3d} | m={res['m']:2d} | "
              f"V={res['verts']:3d} (excess1={res['excess1_count']:2d}) | E_dir={res['edges']:4d} | "
              f"s0_Q={res['s0_Q']:.6f} > {(res['d']-1)/(2*res['d']):.5f} | LRS=MATCH ({res['elapsed']:.2f}s)", flush=True)

    print("\n5. Mutation tests (10 required):")
    killed = run_cleanroom_mutations(records, bpr_w)
    assert killed == 10

    dt = time.perf_counter() - t_start
    print(f"\nSECOND VERIFIER COMPLETE: 9 dims + 2 bases + 10/10 mutants + r=2 example verified in {dt:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
