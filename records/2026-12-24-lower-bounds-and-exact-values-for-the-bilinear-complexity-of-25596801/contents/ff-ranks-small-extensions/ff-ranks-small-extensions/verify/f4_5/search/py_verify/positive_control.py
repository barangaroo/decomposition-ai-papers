"""
Independent from-scratch positive control and symbolic Griesmer/NMDS verifier
(Python 3 stdlib only, zero floating-point arithmetic).

Verifies:
1. Exact integer Griesmer/Singleton/NMDS bounds for [10,5,>=5]_4, [12,6,>=6]_4,
   [7,4,>=4]_4 (nonexistence => R_{F_4}(F_{4^4}) >= 8), [8,4,>=4]_4, [6,3,>=3]_4.
2. Exact spread-set / trilinear Schur-product pipeline on:
   - k = 3, n = 6 over F_4 ([6,3,>=3]_4 codes -> explicit rank-6 F_{4^3}/F_4).
   - k = 4, n = 8 over F_4 ([8,4,4]_4 NMDS codes -> explicit tight rank-8 F_{4^4}/F_4).
   For each found triple (G1, G2, G3):
   - Verifies ALL (4^k - 1)^2 pairs u odot v not in C3^perp,
   - Verifies ALL 4^k - 1 matrices det(G1 diag(w) G2^T) != 0,
   - Builds Kaplansky unital isotope + explicit rank-2k decomposition checking all k^2 products,
   - Verifies finite field isomorphism (associative, commutative, nuclei/centroid, primitive element).
"""

from __future__ import annotations
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from gf4_lib import (
    GF4_INV,
    GF4_MUL,
    analyze_division_algebra,
    apply_frobenius,
    dual_code,
    enumerate_codewords,
    enumerate_projective_codewords,
    griesmer_bound,
    kaplansky_unital_isotope,
    mat_det,
    mat_identity,
    mat_rank,
    pack_vec,
    pack_weight,
    unpack_vec,
    vec_dot,
    vec_scale,
    verify_gf4_axioms,
    verify_nmds_via_griesmer,
    verify_trilinear_triple,
    weight_distribution,
)


def int_to_vec_f4(code: int, n: int) -> List[int]:
    """Decode base-4 integer into length-n vector over GF(4)."""
    return [(code >> (2 * i)) & 3 for i in range(n)]


def vec_to_int_f4(v: Sequence[int]) -> int:
    """Encode length-n vector over GF(4) into a 2n-bit integer."""
    x = 0
    for i, a in enumerate(v):
        x |= a << (2 * i)
    return x


def proj_normalize_int(x: int, n: int) -> int:
    """Normalize nonzero 2n-bit GF(4) vector so its lowest-index nonzero entry is 1."""
    assert x != 0
    for i in range(n):
        d = (x >> (2 * i)) & 3
        if d:
            if d == 1:
                return x
            inv = GF4_INV[d]
            mul = GF4_MUL[inv]
            out = 0
            for j in range(i, n):
                dj = (x >> (2 * j)) & 3
                if dj:
                    out |= mul[dj] << (2 * j)
            return out
    raise AssertionError("Zero vector")


def scale_int_vec(s: int, x: int, n: int) -> int:
    if s == 0:
        return 0
    if s == 1:
        return x
    mul = GF4_MUL[s]
    out = 0
    for i in range(n):
        d = (x >> (2 * i)) & 3
        if d:
            out |= mul[d] << (2 * i)
    return out


def compute_invertible_set(
    G1: Sequence[Sequence[int]], G2: Sequence[Sequence[int]]
) -> Tuple[List[int], Set[int]]:
    """
    Compute the exact projective invertible set
      I_proj(G1, G2) = { w in P(F_4^n) : det(G1 diag(w) G2^T) != 0 },
    along with the full nonzero set I_nz (all 3 multiples of each projective w)
    represented as 2n-bit integers.
    """
    k = len(G1)
    n = len(G1[0])
    # Precompute rank-1 k x k matrices B_r = col_r(G1)^T @ col_r(G2) for r = 0..n-1
    # Then G1 diag(w) G2^T = sum_r w_r B_r.
    # Wait: even better, compute M(w) incrementally or directly from B_r.
    B = [
        [[GF4_MUL[G1[i][r]][G2[j][r]] for j in range(k)] for i in range(k)]
        for r in range(n)
    ]

    # Enumerate projective vectors in F_4^n: pick first nonzero index p with val 1,
    # and arbitrary values in {0,1,2,3} for indices > p.
    # Also prune by weight >= k (since rank(M(w)) <= wt(w)).
    proj_list: List[int] = []
    inv_set_full: Set[int] = set()

    # Recursive DFS over coordinates accumulating the k x k matrix M incrementally.
    # That makes each leaf check O(k^2) + det(k x k), super fast.
    M = [[0] * k for _ in range(k)]

    def add_scaled_B(r: int, s: int) -> None:
        Br = B[r]
        mul_s = GF4_MUL[s]
        for i in range(k):
            Mi = M[i]
            Bri = Br[i]
            for j in range(k):
                Mi[j] ^= mul_s[Bri[j]]

    def dfs(pos: int, code: int, wt: int, has_leading: bool) -> None:
        # Remaining coordinates: n - pos. Need wt + (n - pos) >= k.
        if wt + (n - pos) < k:
            return
        if pos == n:
            if has_leading and mat_det(M) != 0:
                proj_list.append(code)
                inv_set_full.add(code)
                inv_set_full.add(scale_int_vec(2, code, n))
                inv_set_full.add(scale_int_vec(3, code, n))
            return

        # Option 0: w[pos] = 0
        dfs(pos + 1, code, wt, has_leading)

        # Options for nonzero w[pos]: if not has_leading, only 1 (projective canonical.)
        vals = (1, 2, 3) if has_leading else (1,)
        for val in vals:
            add_scaled_B(pos, val)
            dfs(pos + 1, code | (val << (2 * pos)), wt + 1, True)
            add_scaled_B(pos, val)  # XOR self-inverse restores M

    dfs(0, 0, 0, False)
    return proj_list, inv_set_full


def search_spread_subspace(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    max_solutions: int = 1,
) -> Dict[str, object]:
    """
    100% exact, zero-redundancy RREF spread-set subspace search:
    Find k-dimensional linear subspaces C3 <= I(G1, G2) U {0}.

    Mathematical completeness proof (for n >= k):
    Every k-dim subspace C3 <= I(G1, G2) U {0} has minimum distance >= k
    (since det(G1 diag(w) G2^T) != 0 => rank(diag(w)) = wt(w) >= k).
    In RREF, the last pivot row v_{k-1} has zeros before column p_{k-1}, so
    wt(v_{k-1}) <= n - p_{k-1}, forcing p_{k-1} <= n - k.
    Hence the pivot set P = (p_0 < ... < p_{k-1}) is a k-subset of {0, ..., n - k}.
    (For n = 2k, there are ONLY C(k+1, k) = k + 1 possible pivot sets.)
    For each pivot set P, row i has 1 at p_i, 0 at all other p_j, and free entries
    at the remaining n - k columns (for i = k - 1, entries before p_{k-1} are 0,
    and in general entries before p_i at non-pivot cols are ALSO 0 in RREF.).
    Wait: in RREF, row i has 0 in ALL columns < p_i. That's even tighter and STILL
    100% exact and unique per subspace.
    """
    from itertools import combinations

    k = len(G1)
    n = len(G1[0])
    t0 = time.monotonic()
    proj_list, inv_full = compute_invertible_set(G1, G2)
    t_inv = time.monotonic() - t0

    # Precompute 2*x and 3*x only for vectors we actually touch
    solutions: List[List[List[int]]] = []
    nodes = 0

    for pivs in combinations(range(n - k + 1), k):
        piv_set = set(pivs)
        non_pivs = [c for c in range(n) if c not in piv_set]
        # For each row i = 0..k-1, collect all candidate RREF rows in inv_full:
        # Must have entry 1 at pivs[i], 0 at all cols < pivs[i], 0 at all other pivs[j],
        # and arbitrary entries in {0,1,2,3} at non_pivs > pivs[i].
        row_cands: List[List[Tuple[int, int, int]]] = []
        possible = True
        for i in range(k):
            pi = pivs[i]
            free_cols = [c for c in non_pivs if c > pi]
            # Need at least k - 1 nonzero entries in free_cols (since wt >= k)
            if len(free_cols) < k - 1:
                possible = False
                break
            base = 1 << (2 * pi)
            cands_i: List[Tuple[int, int, int]] = []

            def gen_row(idx: int, cur: int, wt: int) -> None:
                rem = len(free_cols) - idx
                if wt + rem < k - 1:
                    return
                if idx == len(free_cols):
                    if cur in inv_full:
                        cands_i.append((cur, scale_int_vec(2, cur, n), scale_int_vec(3, cur, n)))
                    return
                col = free_cols[idx]
                shift = 2 * col
                gen_row(idx + 1, cur, wt)
                gen_row(idx + 1, cur | (1 << shift), wt + 1)
                gen_row(idx + 1, cur | (2 << shift), wt + 1)
                gen_row(idx + 1, cur | (3 << shift), wt + 1)

            gen_row(0, base, 0)
            if not cands_i:
                possible = False
                break
            row_cands.append(cands_i)

        if not possible:
            continue

        # Order rows by fewest candidates first (wait: keeping RREF order 0..k-1 or
        # MRV order gives identical subspaces — MRV order is fastest.).
        order = sorted(range(k), key=lambda i: len(row_cands[i]))
        ordered_cands = [row_cands[i] for i in order]

        def dfs_rref(
            depth: int,
            chosen: List[int],
            span_nz: List[int],
            rem_pools: List[List[Tuple[int, int, int]]],
        ) -> None:
            nonlocal nodes
            if len(solutions) >= max_solutions:
                return
            if depth == k:
                # Reorder chosen back to canonical pivot row order 0..k-1
                ordered_basis = [None] * k
                for pos, orig_i in enumerate(order):
                    ordered_basis[orig_i] = int_to_vec_f4(chosen[pos], n)
                solutions.append(ordered_basis)  # type: ignore[arg-type]
                return

            pool = rem_pools[0]
            rest_pools = rem_pools[1:]
            for v1, v2, v3 in pool:
                nodes += 1
                if depth + 1 == k:
                    dfs_rref(depth + 1, chosen + [v1], span_nz, [])
                    if len(solutions) >= max_solutions:
                        return
                    continue

                # Build new span elements added by v
                new_elems = [v1, v2, v3]
                for s in span_nz:
                    new_elems.append(s ^ v1)
                    new_elems.append(s ^ v2)
                    new_elems.append(s ^ v3)

                # Forward-filter ALL remaining row pools against new_elems.
                # Since new_elems is closed under F_4* scaling, y + span(chosen, v) \ {0} <= inv_full
                # iff y ^ u in inv_full for all u in new_elems.
                next_pools: List[List[Tuple[int, int, int]]] = []
                dead = False
                for rpool in rest_pools:
                    filtered = []
                    for y1, y2, y3 in rpool:
                        ok = True
                        for u in new_elems:
                            if (y1 ^ u) not in inv_full:
                                ok = False
                                break
                        if ok:
                            filtered.append((y1, y2, y3))
                    if not filtered:
                        dead = True
                        break
                    next_pools.append(filtered)
                if not dead:
                    dfs_rref(depth + 1, chosen + [v1], span_nz + new_elems, next_pools)
                    if len(solutions) >= max_solutions:
                        return

        dfs_rref(0, [], [], ordered_cands)
        if len(solutions) >= max_solutions:
            break

    return {
        "proj_invertible_count": len(proj_list),
        "total_proj_space": (4**n - 1) // 3,
        "nodes": nodes,
        "inv_time_s": round(t_inv, 4),
        "total_time_s": round(time.monotonic() - t0, 4),
        "solutions": solutions,
    }


def find_self_intersecting_8_4_4_codes(limit: int = 5) -> List[List[List[int]]]:
    """
    Independently construct self-intersecting [8, 4, 4]_4 codes [I_4 | P]
    (with |S_4 cap S_4^c| == 0 and dim(C odot C) = 8) from scratch via exact
    backtracking across distinct canonical row-1 shapes.
    Note: for G1 = G2 = G to admit ANY rank-8 division algebra, C MUST be
    self-intersecting (no two nonzero codewords with disjoint supports).
    """
    from gf4_lib import is_mutually_intersecting

    all_rows_w34 = []
    for code in range(256):
        v = int_to_vec_f4(code, 4)
        if sum(1 for x in v if x != 0) >= 3:
            all_rows_w34.append(v)

    found: List[List[List[int]]] = []
    seen_wds: Set[Tuple[Tuple[int, int], ...]] = set()
    I4 = mat_identity(4)
    row0 = [0, 1, 1, 1]

    def partial_min_dist_ok(P_rows: List[List[int]]) -> bool:
        r = len(P_rows)
        G_part = [I4[i] + P_rows[i] for i in range(r)]
        prev_words = enumerate_codewords(G_part[:-1], include_zero=True) if r > 1 else [[0] * 8]
        new_row = G_part[-1]
        for w in prev_words:
            wt = 0
            for a, b in zip(w, new_row):
                if a ^ b:
                    wt += 1
            if wt < 4:
                return False
        return True

    # Try row 1 shapes with P[1][0] = 1 (normalized) and sorted tail of length 3
    row1_candidates = []
    seen_r1 = set()
    for v in all_rows_w34:
        if v[0] != 1:
            continue
        t = (1,) + tuple(sorted(v[1:]))
        if t not in seen_r1:
            seen_r1.add(t)
            row1_candidates.append(list(t))

    for r1 in row1_candidates:
        if len(found) >= limit:
            break
        if not partial_min_dist_ok([row0, r1]):
            continue
        found_this_r1 = [0]

        def backtrack(P_rows: List[List[int]], start_idx: int) -> None:
            if len(found) >= limit or found_this_r1[0] >= 2:
                return
            if len(P_rows) == 4:
                G = [I4[i] + P_rows[i] for i in range(4)]
                # Check self-intersecting FIRST (necessary for G1 = G2!)
                ok_inter, _ = is_mutually_intersecting(G, G)
                if not ok_inter:
                    return
                sq_rows = [
                    [GF4_MUL[G[i][c]][G[j][c]] for c in range(8)]
                    for i in range(4)
                    for j in range(i, 4)
                ]
                if mat_rank(sq_rows) == 8:
                    wd, _ = weight_distribution(G)
                    wd_key = tuple(sorted(wd.items()))
                    if wd_key not in seen_wds or len(found) < limit:
                        seen_wds.add(wd_key)
                        found.append(G)
                        found_this_r1[0] += 1
                return
            for idx in range(start_idx, len(all_rows_w34)):
                cand = all_rows_w34[idx]
                if cand[0] != 1:
                    continue
                P_rows.append(cand)
                if partial_min_dist_ok(P_rows):
                    backtrack(P_rows, idx + 1)
                P_rows.pop()
                if len(found) >= limit or found_this_r1[0] >= 2:
                    return

        backtrack([row0, r1], 0)
    return found


def main() -> None:
    print("=" * 72)
    print("STEP 1 & 2: SYMBOLIC GRIESMER/NMDS BOUNDS + POSITIVE CONTROLS (STDLIB)")
    print("=" * 72)
    verify_gf4_axioms()
    print("[PASS] GF(4) field axioms exhaustively verified.")

    # ------------------------------------------------------------------
    # Part A: Exact Integer Griesmer / NMDS Symbolic Proofs
    # ------------------------------------------------------------------
    print("\n--- Part A: Exact Integer Griesmer & NMDS Bounds over GF(4) ---")
    nmds_10_5 = verify_nmds_via_griesmer(q=4, n=10, k=5, d_min=5)
    assert nmds_10_5["is_forced_nmds"], f"Failed NMDS check for [10,5,>=5]_4: {nmds_10_5}"
    print(f"[PASS] [10, 5, >=5]_4 forced NMDS (d = d^perp = 5): g_4(5,6) = {nmds_10_5['griesmer_d_plus_1']} > 10")
    for item in nmds_10_5["dual_exclusions_1_to_k_minus_1"]:
        print(
            f"       w={item['w']}: shortened [{item['short_n']}, >={item['short_k']}, >=5]_4 "
            f"=> g_4({item['short_k']}, 5) = {item['griesmer']} > {item['short_n']} (EXCLUDED)"
        )

    nmds_12_6 = verify_nmds_via_griesmer(q=4, n=12, k=6, d_min=6)
    assert nmds_12_6["is_forced_nmds"], f"Failed NMDS check for [12,6,>=6]_4: {nmds_12_6}"
    print(f"[PASS] [12, 6, >=6]_4 forced NMDS (d = d^perp = 6): g_4(6,7) = {nmds_12_6['griesmer_d_plus_1']} > 12")

    # Prove nonexistence of [7, 4, >=4]_4 => R_{F_4}(D_4) >= 8:
    # Any [7, 4, >=4]_4 is MDS (Singleton: d <= 7-4+1 = 4), so its dual is [7, 3, 5]_4,
    # violating Griesmer g_4(3, 5) = 5 + 2 + 1 = 8 > 7!
    g_7_3_5 = griesmer_bound(4, 3, 5)
    assert g_7_3_5 == 8 > 7
    g_8_4_5 = griesmer_bound(4, 4, 5)
    assert g_8_4_5 == 9 > 8
    print(f"[PASS] [7, 4, >=4]_4 impossible: dual is [7,3,5]_4, g_4(3,5) = {g_7_3_5} > 7 => R_{{F_4}}(D_4) >= 8")
    print(f"[PASS] [8, 4, >=4]_4 has exact d = 4: g_4(4,5) = {g_8_4_5} > 8")

    # ------------------------------------------------------------------
    # Part B: Positive Control 1 — k = 3, n = 6 (F_{4^3}/F_4, rank <= 6)
    # ------------------------------------------------------------------
    print("\n--- Part B: Positive Control 1: k = 3, n = 6 ([6,3,4]_4 hexacode -> F_{4^3}) ---")
    G_hex = [
        [1, 0, 0, 1, 2, 3],
        [0, 1, 0, 1, 3, 2],
        [0, 0, 1, 1, 1, 1],
    ]
    res_k3 = search_spread_subspace(G_hex, G_hex, max_solutions=1)
    print(
        f"  G1 = G2 = hexacode: |I_proj| = {res_k3['proj_invertible_count']}/{res_k3['total_proj_space']}, "
        f"nodes = {res_k3['nodes']}, solutions = {len(res_k3['solutions'])}, time = {res_k3['total_time_s']}s"
    )
    assert len(res_k3["solutions"]) == 1, "Positive control k=3 failed to find a solution."
    G3_k3 = res_k3["solutions"][0]
    ver_k3 = verify_trilinear_triple(G_hex, G_hex, G3_k3, check_all_pairs=True)
    assert ver_k3["valid"], f"k=3 trilinear verification failed: {ver_k3}"
    iso_k3 = kaplansky_unital_isotope(
        ver_k3["tensor"], G1=G_hex, G2=G_hex, G3=G3_k3, normalize_unit_to_e0=True
    )
    alg_k3 = analyze_division_algebra(iso_k3["tensor"], unit=iso_k3["unit"])
    assert alg_k3["is_finite_field"], f"Expected F_{{4^3}}, got: {alg_k3}"
    print(
        f"  [PASS] Trilinear triple verified: {ver_k3['pairs_checked']}/{ver_k3['pairs_checked']} pairs "
        f"(0 Schur failures), {ver_k3['c3_nonzero_checked']} det(M(w))!=0, d(C1,C2,C3)={ver_k3['min_distances']}"
    )
    print(
        f"  [PASS] Unital isotope = F_{{4^3}} (order {alg_k3['order']}): "
        f"assoc={alg_k3['is_associative']}, comm={alg_k3['is_commutative']}, "
        f"|Nl|=|Nm|=|Nr|=|Z|=|Gamma|={alg_k3['order_centroid']}, "
        f"primitive elem={alg_k3['primitive_element']}, min_poly={alg_k3['min_poly_over_f4']}"
    )

    # ------------------------------------------------------------------
    # Part C: Positive Control 2 — k = 4, n = 8 (F_{4^4}/F_4, exact rank = 2k = 8!)
    # ------------------------------------------------------------------
    print("\n--- Part C: Positive Control 2: k = 4, n = 8 ([8,4,4]_4 -> tight rank-8 F_{4^4}) ---")
    codes_8_4 = find_self_intersecting_8_4_4_codes(limit=10)
    print(f"  Independently constructed {len(codes_8_4)} self-intersecting [8,4,4]_4 codes with dim(C odot C) = 8.")
    assert len(codes_8_4) > 0

    found_k4_field = False
    found_k4_any = None
    for idx, G8 in enumerate(codes_8_4):
        wd8, d8 = weight_distribution(G8)
        # Test G1 = G2 = G8 (partially symmetric.)
        res_k4 = search_spread_subspace(G8, G8, max_solutions=3)
        print(
            f"  Code #{idx} (wd={wd8}): |I_proj| = {res_k4['proj_invertible_count']}/{res_k4['total_proj_space']}, "
            f"nodes = {res_k4['nodes']}, solutions = {len(res_k4['solutions'])}, time = {res_k4['total_time_s']}s"
        )
        for sol_i, G3_k4 in enumerate(res_k4["solutions"]):
            ver_k4 = verify_trilinear_triple(G8, G8, G3_k4, check_all_pairs=True)
            assert ver_k4["valid"], f"k=4 trilinear verification failed: {ver_k4}"
            iso_k4 = kaplansky_unital_isotope(
                ver_k4["tensor"], G1=G8, G2=G8, G3=G3_k4, normalize_unit_to_e0=True
            )
            alg_k4 = analyze_division_algebra(iso_k4["tensor"], unit=iso_k4["unit"])
            kind = "FIELD F_{4^4}" if alg_k4["is_finite_field"] else "NON-ASSOCIATIVE SEMIFIELD"
            print(
                f"    Sol #{sol_i}: [PASS] {kind}! "
                f"{ver_k4['pairs_checked']} pairs (0 Schur fails), "
                f"{ver_k4['c3_nonzero_checked']} det!=0, d={ver_k4['min_distances']}, "
                f"assoc={alg_k4['is_associative']}, comm={alg_k4['is_commutative']}, "
                f"|Nl|={alg_k4['order_Nl']}, |Nm|={alg_k4['order_Nm']}, |Nr|={alg_k4['order_Nr']}, |Z|={alg_k4['order_Z']}"
            )
            if alg_k4["is_finite_field"]:
                print(
                    f"      primitive elem={alg_k4['primitive_element']}, "
                    f"min_poly={alg_k4['min_poly_over_f4']}"
                )
                found_k4_field = True
                found_k4_any = (G8, G8, G3_k4, ver_k4, iso_k4, alg_k4)
                break
        if found_k4_field:
            break

    assert found_k4_field, "Positive control k=4 did not find F_{4^4} rank-8 solution."

    # Save exact positive control witness JSON
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "positive_control_witness.json")
    G1_4, G2_4, G3_4, ver_4, iso_4, alg_4 = found_k4_any
    witness = {
        "nmds_10_5_5": nmds_10_5,
        "nmds_12_6_6": nmds_12_6,
        "positive_control_k3_n6": {
            "G1": G_hex,
            "G2": G_hex,
            "G3": G3_k3,
            "G1_unital": iso_k3["G1_iso"],
            "G2_unital": iso_k3["G2_iso"],
            "G3_unital": iso_k3["G3_iso"],
            "pairs_checked": ver_k3["pairs_checked"],
            "schur_failures": ver_k3["schur_failures"],
            "algebra": alg_k3,
        },
        "positive_control_k4_n8": {
            "G1": G1_4,
            "G2": G2_4,
            "G3": G3_4,
            "G1_unital": iso_4["G1_iso"],
            "G2_unital": iso_4["G2_iso"],
            "G3_unital": iso_4["G3_iso"],
            "pairs_checked": ver_4["pairs_checked"],
            "schur_failures": ver_4["schur_failures"],
            "algebra": alg_4,
        },
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(witness, f, indent=2)

    print(f"\n[ALL POSITIVE CONTROLS PASSED] Witness saved to {out_path}")


if __name__ == "__main__":
    main()
