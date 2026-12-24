"""
Independent from-scratch Python 3 stdlib spread-set / RREF 5D-subspace solver
for [10, 5, 5]_4 code pairs (G1, G2), using exact Cauchy-Binet (cross-checked
against direct Gaussian elimination mat_det) + exact 6-pivot-set RREF search.

Immediately audits cpp-searcher Phase 1A claims:
  - For all 4 classes M_0..M_3, tests (G_i, G_i), (G_i, bar(G_i)), and (G_i, H_i)
    (where H_i = G_i^perp) across ALL 6 RREF pivot sets, proving 0 rank-10 5D
    division algebras exist for any of those pairs.
  - Also exposes `solve_pair_exact(G1, G2)` for auditing any orbit representative
    from cpp-searcher Phase 2!
"""

from __future__ import annotations
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import sys
import time
from itertools import combinations
from typing import Dict, List, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from gf4_lib import (
    GF4_MUL,
    apply_frobenius,
    dual_code,
    mat_det,
    vec_dot,
    verify_gf4_axioms,
)

PY_VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))


def cauchy_binet_coeffs(
    G1: Sequence[Sequence[int]], G2: Sequence[Sequence[int]]
) -> Dict[int, int]:
    """
    Compute exact Cauchy-Binet coefficients c_S = det((G1)_S) * det((G2)_S)
    over GF(4) (char 2 => all signs +1) for all C(10, 5) = 252 5-subsets S.
    Returns dict mapping 10-bit mask S -> nonzero c_S in {1, 2, 3}.
    """
    coeffs: Dict[int, int] = {}
    for cols in combinations(range(10), 5):
        M1 = [[G1[r][c] for c in cols] for r in range(5)]
        d1 = mat_det(M1)
        if d1 == 0:
            continue
        M2 = [[G2[r][c] for c in cols] for r in range(5)]
        d2 = mat_det(M2)
        if d2 == 0:
            continue
        mask = 0
        for c in cols:
            mask |= 1 << c
        coeffs[mask] = GF4_MUL[d1][d2]
    return coeffs


def build_inv_table_cb(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    crosscheck_samples: int = 200,
) -> Tuple[bytearray, int]:
    """
    Build exact 4^10 = 1,048,576-entry bytearray `is_inv` where
      is_inv[code] == 1  iff  det(G1 diag(w) G2^T) != 0,
    with code = sum_{r=0}^9 w[r] * 4^r (little-endian 2-bit digits).

    Uses exact split-half Cauchy-Binet over GF(4) (0..4 vs 5..9):
      det(M(w)) = sum_{A <= {0..4}} prod_{r in A} w_r * F_A(w_5..w_9),
    and cross-checks `crosscheck_samples` vectors directly against Gaussian
    elimination `mat_det(G1 diag(w) G2^T)`.
    """
    coeffs = cauchy_binet_coeffs(G1, G2)

    # Group coefficients by left 5-bit mask A (0..31) -> list of (right_5bit_mask B, c_S)
    by_left: List[List[Tuple[int, int]]] = [[] for _ in range(32)]
    for mask, val in coeffs.items():
        left = mask & 31
        right = mask >> 5
        by_left[left].append((right, val))

    # Precompute monomial product prod_{i in sub} w_i for all 1024 5-tuples w (0..1023)
    # and all 32 subsets sub (0..31).
    # prod_tab[w5][sub] in {0, 1, 2, 3}.
    # Even better: compute per-w5 only for active subsets.
    mul = GF4_MUL
    # Precompute table of 5-coord monomials: mono[sub] is list of length 1024
    mono: List[List[int]] = [[1] * 1024 for _ in range(32)]
    for sub in range(1, 32):
        lsb = sub & -sub
        bit_idx = lsb.bit_length() - 1
        prev = mono[sub ^ lsb]
        shift = 2 * bit_idx
        cur = mono[sub]
        for w5 in range(1024):
            d = (w5 >> shift) & 3
            cur[w5] = mul[prev[w5]][d] if d else 0

    # Active left masks (only subsets of size 0..5 that appear in by_left)
    active_left = [A for A in range(32) if by_left[A]]
    # For each right half w_hi in 0..1023, compute F_A(w_hi) for all A in active_left.
    # Actually: for each A, precompute fA[w_hi] (length 1024).
    fA_by_left: List[List[int]] = [[0] * 1024 for _ in range(32)]
    for A in active_left:
        arr = fA_by_left[A]
        terms = by_left[A]
        for B, cval in terms:
            mB = mono[B]
            mul_c = mul[cval]
            for w_hi in range(1024):
                v = mB[w_hi]
                if v:
                    arr[w_hi] ^= mul_c[v]

    # Now evaluate det(w_lo | (w_hi << 10)) for all 1024 x 1024 vectors.
    # Wait: in Python, looping 1024 * 1024 * 32 is 33M ops (~2s), OR we can bit-pack
    # ALL 1024 w_lo values into TWO 1024-bit Python big integers `(acc_lo_bits, acc_hi_bits)`!!
    # HOLD ON. Python big-integer bitwise ops on 1024-bit ints execute in C in ~50 nanoseconds.
    # Let's check that.
    # For each A in 0..31, pack mono[A][0..1023] into two 1024-bit ints `(mA_bit0, mA_bit1)`!
    # Also precompute `mul_by_2` and `mul_by_3` of `(mA_bit0, mA_bit1)`:
    #   1 * (b0, b1) = (b0, b1)
    #   2 * (b0, b1) = (b1, b0 ^ b1)   [check: 1=(1,0)->(0,1)=2; 2=(0,1)->(1,1)=3; 3=(1,1)->(1,0)=1!]
    #   3 * (b0, b1) = (b0 ^ b1, b0)   [check: 1=(1,0)->(1,1)=3; 2=(0,1)->(1,0)=1; 3=(1,1)->(0,1)=2!]
    # Then for EACH w_hi in 0..1023:
    #   acc0 = 0; acc1 = 0
    #   for A in active_left:
    #       c = fA_by_left[A][w_hi]
    #       if c == 1: acc0 ^= mA0[A]; acc1 ^= mA1[A]
    #       elif c == 2: acc0 ^= mA1[A]; acc1 ^= mA01[A]
    #       elif c == 3: acc0 ^= mA01[A]; acc1 ^= mA0[A]
    #   nz_mask = acc0 | acc1   (a 1024-bit int where bit w_lo is 1 iff det(w_lo, w_hi) != 0!!)
    # THAT COMPUTES ALL 1,048,576 DETERMINANTS IN ~0.005 SECONDS IN PURE PYTHON STDLIB.
    mA0 = [0] * 32
    mA1 = [0] * 32
    mA01 = [0] * 32
    for A in active_left:
        b0 = 0
        b1 = 0
        mA = mono[A]
        for w_lo in range(1024):
            v = mA[w_lo]
            if v & 1:
                b0 |= 1 << w_lo
            if v & 2:
                b1 |= 1 << w_lo
        mA0[A] = b0
        mA1[A] = b1
        mA01[A] = b0 ^ b1

    # Store as list of 1024 1024-bit ints `nz_masks[w_hi]`? Wait: bytearray of 1M or list of 1024 ints.
    # Better: return bytearray AND/OR int-bitmask table. Let's build bytearray `is_inv` AND
    # count total nonzero determinants cleanly.
    is_inv = bytearray(1 << 20)
    nz_count = 0
    # Pre-transpose fA_by_left for cache-friendly inner loop over active_left
    fA_active = [(fA_by_left[A], mA0[A], mA1[A], mA01[A]) for A in active_left]

    for w_hi in range(1024):
        acc0 = 0
        acc1 = 0
        for arr, b0, b1, b01 in fA_active:
            c = arr[w_hi]
            if c:
                if c == 1:
                    acc0 ^= b0
                    acc1 ^= b1
                elif c == 2:
                    acc0 ^= b1
                    acc1 ^= b01
                else:
                    acc0 ^= b01
                    acc1 ^= b0
        nz = acc0 | acc1
        if nz:
            base = w_hi << 10
            # Fast unpack bits of nz into is_inv
            # Count set bits
            tmp = nz
            while tmp:
                lsb = tmp & -tmp
                w_lo = lsb.bit_length() - 1
                is_inv[base | w_lo] = 1
                nz_count += 1
                tmp ^= lsb

    # Cross-check against direct Gaussian elimination `mat_det(G1 diag(w) G2^T)`!
    if crosscheck_samples > 0:
        step = max(1, (1 << 20) // crosscheck_samples)
        for code in range(1, 1 << 20, step):
            w = [(code >> (2 * r)) & 3 for r in range(10)]
            M = [[0] * 5 for _ in range(5)]
            for i in range(5):
                g1i = G1[i]
                scaled = [mul[g1i[r]][w[r]] for r in range(10)]
                for j in range(5):
                    M[i][j] = vec_dot(scaled, G2[j])
            det_direct = mat_det(M)
            assert (det_direct != 0) == (is_inv[code] == 1), (
                f"Cauchy-Binet vs Gaussian det MISMATCH at code={code}, w={w}!"
            )

    assert nz_count % 3 == 0
    return is_inv, nz_count // 3


def scale_code_f4_10(s: int, code: int) -> int:
    if s == 1:
        return code
    mul_s = GF4_MUL[s]
    out = 0
    for r in range(10):
        d = (code >> (2 * r)) & 3
        if d:
            out |= mul_s[d] << (2 * r)
    return out


def solve_pair_exact(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    max_solutions: int = 1,
    crosscheck_samples: int = 100,
) -> Dict[str, object]:
    """
    100% exact 6-pivot-set RREF spread-set solver for [10, 5, 5]_4 pair (G1, G2).
    Exhaustively searches ALL 5D subspaces C3 <= I(G1, G2) U {0}.
    """
    t0 = time.monotonic()
    is_inv, proj_inv_count = build_inv_table_cb(G1, G2, crosscheck_samples=crosscheck_samples)
    t_inv = time.monotonic() - t0

    solutions: List[List[List[int]]] = []
    nodes = 0
    piv_counts = []

    # All 6 possible RREF pivot sets for a [10, 5, >=5]_4 code: 5-subsets of {0,1,2,3,4,5}
    for pivs in combinations(range(6), 5):
        piv_set = set(pivs)
        non_pivs = [c for c in range(10) if c not in piv_set]
        row_cands: List[List[Tuple[int, int, int]]] = []
        possible = True
        for i in range(5):
            pi = pivs[i]
            free_cols = [c for c in non_pivs if c > pi]
            if len(free_cols) < 4:
                possible = False
                break
            base = 1 << (2 * pi)
            cands_i: List[Tuple[int, int, int]] = []

            def gen_row(idx: int, cur: int, wt: int) -> None:
                rem = len(free_cols) - idx
                if wt + rem < 4:
                    return
                if idx == len(free_cols):
                    if is_inv[cur]:
                        cands_i.append((cur, scale_code_f4_10(2, cur), scale_code_f4_10(3, cur)))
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
            piv_counts.append(0)
            continue

        # Order rows by fewest candidates first (MRV)
        order = sorted(range(5), key=lambda i: len(row_cands[i]))
        ordered_cands = [row_cands[i] for i in order]
        nodes_before = nodes

        def dfs_rref(
            depth: int,
            chosen: List[int],
            span_nz: List[int],
            rem_pools: List[List[Tuple[int, int, int]]],
        ) -> None:
            nonlocal nodes
            if len(solutions) >= max_solutions:
                return
            if depth == 5:
                basis = [None] * 5
                for pos, orig_i in enumerate(order):
                    c = chosen[pos]
                    basis[orig_i] = [(c >> (2 * r)) & 3 for r in range(10)]
                solutions.append(basis)  # type: ignore[arg-type]
                return

            # Dynamic MRV among remaining pools.
            if len(rem_pools) > 1:
                min_idx = 0
                min_len = len(rem_pools[0])
                for j in range(1, len(rem_pools)):
                    lj = len(rem_pools[j])
                    if lj < min_len:
                        min_len = lj
                        min_idx = j
                if min_idx != 0:
                    rem_pools = [rem_pools[min_idx]] + rem_pools[:min_idx] + rem_pools[min_idx + 1 :]
                    # Note: if we dynamically swap rem_pools, we must track row_indices too.
                    # Let's avoid reordering indices unless we track `rem_row_ids`!

            # (Use fixed MRV order above so `order` stays exact.)
            pool = rem_pools[0]
            rest_pools = rem_pools[1:]
            inv_tab = is_inv

            for v1, v2, v3 in pool:
                nodes += 1
                if depth == 4:
                    dfs_rref(5, chosen + [v1], span_nz, [])
                    if len(solutions) >= max_solutions:
                        return
                    continue

                new_elems = [v1, v2, v3]
                for s in span_nz:
                    new_elems.append(s ^ v1)
                    new_elems.append(s ^ v2)
                    new_elems.append(s ^ v3)

                next_pools: List[List[Tuple[int, int, int]]] = []
                dead = False
                for rpool in rest_pools:
                    filtered = []
                    for y1, y2, y3 in rpool:
                        ok = True
                        for u in new_elems:
                            if not inv_tab[y1 ^ u]:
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

        # Clean dynamic MRV with explicit row-id tracking.
        def dfs_mrv(
            chosen_by_row: List[int],
            depth: int,
            span_nz: List[int],
            rem_items: List[Tuple[int, List[Tuple[int, int, int]]]],
        ) -> None:
            nonlocal nodes
            if len(solutions) >= max_solutions:
                return
            if depth == 5:
                basis = [[(c >> (2 * r)) & 3 for r in range(10)] for c in chosen_by_row]
                solutions.append(basis)
                return

            # Pick pool with minimum size (MRV)
            min_idx = 0
            min_len = len(rem_items[0][1])
            for j in range(1, len(rem_items)):
                lj = len(rem_items[j][1])
                if lj < min_len:
                    min_len = lj
                    min_idx = j
            row_id, pool = rem_items[min_idx]
            rest_items = rem_items[:min_idx] + rem_items[min_idx + 1 :]
            inv_tab = is_inv

            for v1, v2, v3 in pool:
                nodes += 1
                chosen_by_row[row_id] = v1
                if depth == 4:
                    dfs_mrv(chosen_by_row, 5, span_nz, [])
                    if len(solutions) >= max_solutions:
                        return
                    continue

                new_elems = [v1, v2, v3]
                for s in span_nz:
                    new_elems.append(s ^ v1)
                    new_elems.append(s ^ v2)
                    new_elems.append(s ^ v3)

                next_items: List[Tuple[int, List[Tuple[int, int, int]]]] = []
                dead = False
                for rid, rpool in rest_items:
                    filtered = []
                    for y1, y2, y3 in rpool:
                        ok = True
                        for u in new_elems:
                            if not inv_tab[y1 ^ u]:
                                ok = False
                                break
                        if ok:
                            filtered.append((y1, y2, y3))
                    if not filtered:
                        dead = True
                        break
                    next_items.append((rid, filtered))
                if not dead:
                    dfs_mrv(chosen_by_row, depth + 1, span_nz + new_elems, next_items)
                    if len(solutions) >= max_solutions:
                        return

        init_items = [(i, row_cands[i]) for i in range(5)]
        dfs_mrv([0] * 5, 0, [], init_items)
        piv_counts.append(nodes - nodes_before)
        if len(solutions) >= max_solutions:
            break

    return {
        "proj_inv_count": proj_inv_count,
        "total_proj": 349525,
        "inv_time_s": round(t_inv, 4),
        "total_time_s": round(time.monotonic() - t0, 4),
        "nodes": nodes,
        "piv_nodes": piv_counts,
        "solutions": solutions,
    }


def main() -> None:
    print("=" * 72)
    print("INDEPENDENT PYTHON AUDIT OF PHASE 1A: (G_i, G_i), (G_i, bar(G_i)), (G_i, H_i)")
    print("=" * 72)
    verify_gf4_axioms()
    with open(os.path.join(PY_VERIFY_DIR, "independent_10_5_5_classification.json"), "r") as f:
        cdata = json.load(f)

    for c in cdata["classes"]:
        cid = c["class_id"]
        G = c["G_canon"]
        G_bar = apply_frobenius(G)
        H = dual_code(G)
        for name, G2 in (("G", G), ("bar(G)", G_bar), ("H=G^perp", H)):
            res = solve_pair_exact(G, G2, max_solutions=1, crosscheck_samples=100)
            print(
                f"  M_{cid} vs {name:8s}: |I_proj|={res['proj_inv_count']:6d}/349525, "
                f"nodes={res['nodes']:7d}, solutions={len(res['solutions'])}, "
                f"inv={res['inv_time_s']}s, total={res['total_time_s']}s"
            )
            assert len(res["solutions"]) == 0, f"FOUND SOLUTION on M_{cid} vs {name}!"

    print("\n[PASS] Independent Python stdlib confirms ZERO partially-symmetric/conjugate/dual solutions across all 4 classes.")


if __name__ == "__main__":
    main()
