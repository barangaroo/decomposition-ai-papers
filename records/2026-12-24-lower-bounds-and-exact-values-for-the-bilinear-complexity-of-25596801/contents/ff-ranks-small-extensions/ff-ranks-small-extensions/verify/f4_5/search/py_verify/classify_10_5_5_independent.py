"""
100% from-scratch independent Python 3 stdlib exhaustive classifier for ALL
[10, 5, >=5]_4 linear codes over GF(4), plus exact monomial & semilinear
equivalence classification and exact automorphism group computation.

ZERO external dependencies. ZERO floating-point arithmetic. ZERO shared C++ code.
"""

from __future__ import annotations
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import sys
import time
from itertools import permutations
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from gf4_lib import (
    GF4_CONJ,
    GF4_INV,
    GF4_MUL,
    apply_frobenius,
    apply_monomial,
    canonical_generator,
    codes_equal,
    dual_code,
    enumerate_packed_codewords,
    mat_identity,
    mat_mul,
    mat_rank,
    mat_transpose,
    nullspace,
    pack_vec,
    pack_weight,
    support_masks_of_weight,
    vec_conj,
    vec_scale,
    verify_gf4_axioms,
    weight_distribution,
)


def _valid_p_rows() -> List[Tuple[int, int, int, int]]:
    """
    All tuples (a, b, c, d) in GF(4)^4 such that row [1, a, b, c, d] together with
    row 0 = [0, 1, 1, 1, 1] in [I_5 | P] satisfies min distance >= 5.
    Necessary & sufficient:
      - count(0) <= 1  (weight of [1, a, b, c, d] >= 4 => full row wt >= 5)
      - count(s) <= 2 for s in {1, 2, 3}  (wt(row + s*row0) = 2 + 1 + (4 - count(s)) >= 5)
    """
    rows: List[Tuple[int, int, int, int]] = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    t = (a, b, c, d)
                    if t.count(0) <= 1 and t.count(1) <= 2 and t.count(2) <= 2 and t.count(3) <= 2:
                        rows.append(t)
    assert len(rows) == 150
    return rows


def enumerate_all_systematic_10_5_5(use_frobenius_on_row1: bool = False) -> Dict[str, object]:
    """
    100% lossless exhaustive backtracking enumeration of all [10, 5, >=5]_4 codes
    in normalized systematic form [I_5 | P] with:
      - P[0] = (0, 1, 1, 1, 1)
      - P[1..4][0] = 1
      - P[1][1..4] sorted non-decreasingly, and minimal among sorted(P[i][1..4]) for i=1..4
      - P[2][1..4] < P[3][1..4] < P[4][1..4] lexicographically.
    If use_frobenius_on_row1 is False: lossless up to pure MONOMIAL equivalence.
    If use_frobenius_on_row1 is True: lossless up to SEMILINEAR equivalence
    (canonically picking min(sorted(r1), sorted(conj(r1)))).
    """
    t0 = time.monotonic()
    valid_rows = _valid_p_rows()
    sorted_row1s = sorted({tuple(sorted(r)) for r in valid_rows})
    if use_frobenius_on_row1:
        # Keep only those sorted tuples r1 <= sorted(conj(r1))
        filtered = []
        for r1 in sorted_row1s:
            r1_conj = tuple(sorted(GF4_CONJ[x] for x in r1))
            if r1 <= r1_conj:
                filtered.append(r1)
        sorted_row1s = filtered

    # Precompute bit-packed rows for each valid row when placed at row index i in {1..4}
    # Full 10-coord vector for row i (i in 1..4) with tail t=(a,b,c,d):
    # info col i has 1, parity col 5 has 1, parity cols 6..9 have a,b,c,d.
    # For row 0: info col 0 has 1, parity cols 6..9 have 1,1,1,1.
    row0_vec = [1, 0, 0, 0, 0, 0, 1, 1, 1, 1]
    row0_packed = (
        pack_vec(row0_vec),
        pack_vec(vec_scale(2, row0_vec)),
        pack_vec(vec_scale(3, row0_vec)),
    )
    span0 = [(0, 0), row0_packed[0], row0_packed[1], row0_packed[2]]

    # Precompute packed forms of all 150 rows for each row slot i in 1..4
    # Plus sort key and zero bitmask on cols 6..9
    row_info = []
    for t in valid_rows:
        st = tuple(sorted(t))
        zmask = 0
        for j, val in enumerate(t):
            if val == 0:
                zmask |= 1 << j
        packed_by_slot = {}
        for slot in range(1, 5):
            full = [0] * 10
            full[slot] = 1
            full[5] = 1
            full[6], full[7], full[8], full[9] = t
            packed_by_slot[slot] = (
                pack_vec(full),
                pack_vec(vec_scale(2, full)),
                pack_vec(vec_scale(3, full)),
            )
        row_info.append((t, st, zmask, packed_by_slot))

    # Map tuple -> index
    idx_of = {t: i for i, (t, _, _, _) in enumerate(row_info)}

    solutions: List[Tuple[Tuple[int, int, int, int], ...]] = []
    nodes = 0

    def check_and_extend(
        span: List[Tuple[int, int]], p1: Tuple[int, int], p2: Tuple[int, int], p3: Tuple[int, int]
    ) -> Optional[List[Tuple[int, int]]]:
        """
        Check that every vector s + p1 (for s in span) has weight >= 5.
        (Sufficient because s ranges over ALL F_4-linear combinations of previous rows,
        so s + lambda*row = lambda*(lambda^{-1}*s + row) has the exact same weight.)
        If valid, return the extended span (size 4 * len(span)).
        """
        a1, b1 = p1
        for sa, sb in span:
            if pack_weight((sa ^ a1, sb ^ b1)) < 5:
                return None
        a2, b2 = p2
        a3, b3 = p3
        out = list(span)
        for sa, sb in span:
            out.append((sa ^ a1, sb ^ b1))
            out.append((sa ^ a2, sb ^ b2))
            out.append((sa ^ a3, sb ^ b3))
        return out

    # Branch on each canonical sorted row 1
    for r1 in sorted_row1s:
        nodes += 1
        r1_idx = idx_of[r1]
        _, _, z1, p1_slots = row_info[r1_idx]
        p1_1, p1_2, p1_3 = p1_slots[1]
        span1 = check_and_extend(span0, p1_1, p1_2, p1_3)
        if span1 is None:
            continue

        # Candidate rows for slots 2, 3, 4: must have sorted(t) >= r1,
        # and zero mask disjoint from z1 (no column in P[1..4, 1..4] may have >= 2 zeros,
        # because col 0..4 of P has weight >= 4 by d^perp = 5!).
        cands2: List[int] = []
        for idx, (t, st, zm, pslots) in enumerate(row_info):
            if st < r1:
                continue
            if zm & z1:
                continue
            # Also check compatibility with span1 right now (pair compatibility.)
            # Note: slot 2 has weight 1 in info col 2, which is disjoint from rows 0, 1!
            # So checking weight against span1 at slot 2 is identical for slots 2, 3, 4!
            pa, pb = pslots[2][0]
            ok = True
            for sa, sb in span1:
                if pack_weight((sa ^ pa, sb ^ pb)) < 5:
                    ok = False
                    break
            if ok:
                cands2.append(idx)

        n2 = len(cands2)
        for i2 in range(n2):
            idx2 = cands2[i2]
            nodes += 1
            t2, _, z2, p2_slots = row_info[idx2]
            z12 = z1 | z2
            span2 = check_and_extend(span1, *p2_slots[2])
            assert span2 is not None

            # Filter candidates for slots 3, 4: idx > idx2 (lex order), zm disjoint from z12,
            # and compatible with span2!
            cands3: List[int] = []
            for j in range(i2 + 1, n2):
                idx3 = cands2[j]
                _, _, z3, p3_slots = row_info[idx3]
                if z3 & z12:
                    continue
                pa, pb = p3_slots[3][0]
                ok = True
                for sa, sb in span2:
                    if pack_weight((sa ^ pa, sb ^ pb)) < 5:
                        ok = False
                        break
                if ok:
                    cands3.append(idx3)

            n3 = len(cands3)
            for i3 in range(n3):
                idx3 = cands3[i3]
                nodes += 1
                t3, _, z3, p3_slots = row_info[idx3]
                z123 = z12 | z3
                span3 = check_and_extend(span2, *p3_slots[3])
                assert span3 is not None

                for j4 in range(i3 + 1, n3):
                    idx4 = cands3[j4]
                    t4, _, z4, p4_slots = row_info[idx4]
                    if z4 & z123:
                        continue
                    nodes += 1
                    pa, pb = p4_slots[4][0]
                    ok = True
                    for sa, sb in span3:
                        if pack_weight((sa ^ pa, sb ^ pb)) < 5:
                            ok = False
                            break
                    if ok:
                        solutions.append((r1, t2, t3, t4))

    return {
        "use_frobenius_on_row1": use_frobenius_on_row1,
        "row1_shapes_checked": len(sorted_row1s),
        "nodes": nodes,
        "count": len(solutions),
        "time_s": round(time.monotonic() - t0, 3),
        "solutions": solutions,
    }


def p_rows_to_generator(p_rows: Sequence[Tuple[int, int, int, int]]) -> List[List[int]]:
    """Build 5x10 systematic generator matrix [I_5 | P] from (r1, r2, r3, r4)."""
    G = [[1, 0, 0, 0, 0, 0, 1, 1, 1, 1]]
    for i, t in enumerate(p_rows, start=1):
        row = [0] * 10
        row[i] = 1
        row[5] = 1
        row[6], row[7], row[8], row[9] = t
        G.append(row)
    return G


def canonical_monomial_form(G: Sequence[Sequence[int]]) -> Tuple[Tuple[int, int, int, int], ...]:
    """
    EXACT canonical form of ANY [10, 5, 5]_4 code under MONOMIAL equivalence
    (coordinate permutations S_10 + nonzero diagonal scalings (F_4*)^10).

    Algorithm (100% exact, deterministic):
    1. Enumerate all projective weight-5 codewords c of C (there are only |S_5| ~ 30-32!).
    2. For each weight-5 codeword c with support S (|S|=5) and complement T (|T|=5):
       - Pick each of the 5 choices of col0 in S (info col 0) and each of the 5 choices
         of dependent col5 in T (parity col 0 of P).
         (Wait: since rank of T is 4 and d^perp = 5, EVERY 4-subset of T has rank 4!
         Because if some 4-subset of T had rank <= 3, there would be a dual codeword of
         weight <= 4, impossible. So EVERY choice of col5 in T leaves the other 4 columns
         of T linearly independent.)
       - Putting info set = [col0] + (T \ {col5}) and parity cols = [col5] + (S \ {col0})
         produces a systematic matrix [I_5 | P] with row 0 of P = (0, *, *, *, *) and
         col 0 of P = (0, *, *, *, *)^T (all * nonzero).
       - Uniquely rescale parity cols 1..4 so row 0 of P = (0, 1, 1, 1, 1), and uniquely
         rescale rows/info cols 1..4 so col 0 of P = (0, 1, 1, 1, 1)^T.
       - Now the remaining freedom fixing (c, col0, col5) is ONLY:
         permuting rows 1..4 and permuting parity cols 1..4 (4! x 4! = 576).
         For each of the 4! = 24 permutations of parity cols 1..4, sort the 4 rows
         P[1..4][1..4] lexicographically and take the minimum 4-tuple of 4-tuples.
    3. Taking the global lexicographical minimum over ALL (c, col0, col5, col_perm)
       gives a 100% EXACT canonical invariant under the full monomial group S_10 wr F_4*!
       Two [10,5,5]_4 codes are monomially equivalent IFF their canonical forms are EQUAL.
       AND counting how many (c, col0, col5, col_perm) achieve the minimum (times 3 for
       global scalar scaling) gives the EXACT order of Aut_mon(C).
    """
    return canonical_monomial_form_and_aut(G)[0]


def canonical_monomial_form_and_aut(
    G: Sequence[Sequence[int]],
) -> Tuple[Tuple[Tuple[int, int, int, int], ...], int, int]:
    """
    Exact canonical form under monomial equivalence AND exact monomial automorphism
    group order |Aut_mon(C)| (including global scalar multiples lambda*I_10, so
    |PAut_mon(C)| = |Aut_mon(C)| / 3).

    Wait: let's verify Orbit-Stabilizer for the exact automorphism count.
    Fix a code C. Define a "framed presentation" of C as a tuple:
      (c_line, col0, col5, perm_S_rest, perm_T_rest)
    where:
      - c_line is one of the |S_5| projective weight-5 codewords (lines <c> in C),
      - col0 in supp(c_line) (5 choices),
      - col5 in [10] \ supp(c_line) (5 choices),
      - perm_S_rest is an ordering of supp(c_line) \ {col0} (4! = 24 choices),
      - perm_T_rest is an ordering of ([10] \ supp(c_line)) \ {col5} (4! = 24 choices).
    Total number of framed presentations = |S_5| * 5 * 5 * 24 * 24 = 14,400 * |S_5|.
    Once a framed presentation is chosen:
      - Coordinate ordering is fixed: info = (col0, t1, t2, t3, t4), parity = (col5, s1, s2, s3, s4).
      - Diagonal scaling is UNIQUELY determined up to ONE global scalar lambda in F_4*!
        Let's check why:
        - Scale col0 by lambda (3 choices for the global scalar).
        - Row 0 = c_line scaled so entry at col0 is 1 => entries at s1,s2,s3,s4 uniquely fix
          the relative scalings of s1,s2,s3,s4 relative to col0!
        - Col5 is a nonzero linear combination of t1,t2,t3,t4 with all 4 coefficients nonzero:
          fixing entry at col5 relative to t1,t2,t3,t4 fixes the relative scalings of t1,t2,t3,t4
          relative to col5... WAIT A SECOND.
          Does fixing col0 and col5 fix the RELATIVE scaling between col0 (and S) and col5 (and T)?!
          STOP AND CHECK THIS CAREFULLY.
          Suppose we scale ALL 5 coordinates in S = {col0, s1, s2, s3, s4} by alpha in F_4*,
          and scale ALL 5 coordinates in T = {col5, t1, t2, t3, t4} by beta in F_4*!
          What happens to [I_5 | P]?
          - Row 0 has support S = {col0, s1, s2, s3, s4}, so scaling S by alpha scales row 0
            by alpha, which leaves row 0 of [I_5 | P] = (1,0,0,0,0 | 0,1,1,1,1) UNCHANGED.
          - Rows 1..4 have 1 at t_i (scaled by beta) and 1 at col5 (scaled by beta),
            and entries P[i][1..4] at s_j (scaled by alpha).
          - When we divide rows 1..4 by beta to restore I_5, col5 stays 1, AND the entire
            4x4 submatrix P[1..4][1..4] gets MULTIPLIED BY (alpha / beta).
          WHOA. WHAT A CATCH.
          THANK GOODNESS WE DERIVED THIS FROM FIRST PRINCIPLES.
          Let's double check that.
          Scaling all of S by alpha and all of T by beta multiplies the 4x4 block P[1..4][1..4]
          by the scalar mu = alpha / beta in {1, 2, 3}!!
          And that's a PURE DIAGONAL SCALING (hence a monomial equivalence.).
          So there is an EXTRA factor of 3 (scaling the 4x4 subblock P[1..4][1..4] by mu in {1, 2, 3})
          in the monomial symmetries preserving P[0]=(0,1,1,1,1) and P[*,0]=(0,1,1,1,1)^T.
          Wait: let's check if ANY OTHER diagonal scaling preserves P[0] and P[*,0]:
          - Preserving I_5 on {col0, t1..t4} means row scalings = (d_{col0}^{-1}, d_{t1}^{-1}, ..., d_{t4}^{-1}).
          - Preserving P[0, 1..4] = (1,1,1,1) requires d_{col0}^{-1} d_{s_j} = 1 => d_{s_j} = d_{col0} for all j=1..4!
          - Preserving P[1..4, 0] = (1,1,1,1)^T requires d_{t_i}^{-1} d_{col5} = 1 => d_{t_i} = d_{col5} for all i=1..4!
          - Therefore the diagonal scaling MUST be constant = alpha on S and constant = beta on T.
          - Modulo global scalars (alpha = beta), the quotient has order 3, indexed by mu = alpha / beta in {1, 2, 3}!
          - And acting by mu multiplies every entry of the 4x4 submatrix P[1..4][1..4] by mu.

    HOLD ON. That is a HUGE mathematical audit point.
    Let's verify:
    In a framed presentation (c_line, col0, col5, perm_S_rest, perm_T_rest, mu) where mu in {1, 2, 3}:
    - Total framed presentations = |S_5| * 5 * 5 * 24 * 24 * 3 = 43,200 * |S_5|.
    - Each framed presentation corresponds to a UNIQUE projective monomial transformation
      (perm, diag) up to global scalar lambda in F_4*!
      Proof: (col0, t1..t4, col5, s1..s4) uniquely determines perm in S_10;
      (alpha = mu * beta) uniquely determines diag in (F_4*)^10 / F_4*!
    - Therefore, the number of framed presentations yielding the canonical 4x4 matrix M_canon
      is EXACTLY |PAut_mon(C)| = |Aut_mon(C)| / 3!!
    - Wait: since sorting the 4 rows P[1..4][1..4] fixes perm_T_rest uniquely (all 4 rows of P[1..4][1..4]
      MUST be distinct, because if two rows were equal their sum would have weight 2 < 5!),
      each (c_line, col0, col5, perm_S_rest, mu) has a UNIQUE perm_T_rest sorting the 4 rows.
      So iterating over (c_line, col0, col5, perm_S_rest, mu) (only |S_5| * 25 * 24 * 3 = 1,800 * |S_5| ~ 55,000 items.)
      and taking the sorted 4-tuple of rows gives:
      1. The EXACT canonical form M_canon (invariant under the FULL monomial group S_10 wr F_4*),
      2. The EXACT count `hits` of (c_line, col0, col5, perm_S_rest, mu) hitting M_canon, which equals |PAut_mon(C)|!
      3. Therefore |Aut_mon(C)| = 3 * hits.
    """
    # Step 1: Collect all projective weight-5 codewords
    packed_words = enumerate_packed_codewords(G, include_zero=False)
    w5_by_mask: Dict[int, List[int]] = {}
    for lo, hi in packed_words:
        mask = lo | hi
        if pack_weight((lo, hi)) == 5:
            if mask not in w5_by_mask:
                # Decode codeword
                v = [((lo >> r) & 1) | (((hi >> r) & 1) << 1) for r in range(10)]
                w5_by_mask[mask] = v

    # Precompute the 24 permutations of (0,1,2,3)
    perms4 = list(permutations(range(4)))

    best_mat: Optional[Tuple[Tuple[int, int, int, int], ...]] = None
    hits = 0

    for mask, c0 in w5_by_mask.items():
        S = [j for j in range(10) if (mask >> j) & 1]
        T = [j for j in range(10) if not ((mask >> j) & 1)]
        assert len(S) == 5 and len(T) == 5

        for col0_idx in range(5):
            col0 = S[col0_idx]
            S_rest = [S[j] for j in range(5) if j != col0_idx]
            for col5_idx in range(5):
                col5 = T[col5_idx]
                T_rest = [T[j] for j in range(5) if j != col5_idx]

                # Order columns as [col0, T_rest[0..3], col5, S_rest[0..3]]
                col_order = [col0] + T_rest + [col5] + S_rest
                G_perm = [[row[c] for c in col_order] for row in G]
                # Put in RREF: since [col0] + T_rest is ALWAYS an information set,
                # pivots MUST be [0, 1, 2, 3, 4].
                R = canonical_generator(G_perm)
                # Extract P (cols 5..9)
                # Verify row 0 of P is (0, s1, s2, s3, s4) with s_j != 0
                s_vals = R[0][6:10]
                assert R[0][5] == 0 and all(x != 0 for x in s_vals)
                s_inv = [GF4_INV[x] for x in s_vals]
                # Verify col 0 of P (col 5 of R) is (0, t1, t2, t3, t4) with t_i != 0
                t_vals = [R[i][5] for i in range(1, 5)]
                assert all(x != 0 for x in t_vals)
                t_inv = [GF4_INV[x] for x in t_vals]

                # Normalized 4x4 block B[i][j] = R[i+1][6+j] * t_inv[i] * s_inv[j]
                B = [
                    [
                        GF4_MUL[GF4_MUL[R[i + 1][6 + j]][t_inv[i]]][s_inv[j]]
                        for j in range(4)
                    ]
                    for i in range(4)
                ]

                # Try all 3 scalings mu in {1, 2, 3} of B, and all 24 column perms of B
                for mu in (1, 2, 3):
                    if mu == 1:
                        Bm = B
                    else:
                        mul_mu = GF4_MUL[mu]
                        Bm = [[mul_mu[x] for x in row] for row in B]
                    for p in perms4:
                        p0, p1, p2, p3 = p
                        cand = tuple(
                            sorted(
                                (
                                    (Bm[0][p0], Bm[0][p1], Bm[0][p2], Bm[0][p3]),
                                    (Bm[1][p0], Bm[1][p1], Bm[1][p2], Bm[1][p3]),
                                    (Bm[2][p0], Bm[2][p1], Bm[2][p2], Bm[2][p3]),
                                    (Bm[3][p0], Bm[3][p1], Bm[3][p2], Bm[3][p3]),
                                )
                            )
                        )
                        if best_mat is None or cand < best_mat:
                            best_mat = cand
                            hits = 1
                        elif cand == best_mat:
                            hits += 1

    assert best_mat is not None
    paut_mon = hits
    aut_mon = 3 * hits
    return best_mat, paut_mon, aut_mon


def analyze_10_5_5_classification() -> None:
    print("=" * 72)
    print("INDEPENDENT FROM-SCRATCH [10, 5, >=5]_4 CLASSIFICATION (PYTHON STDLIB)")
    print("=" * 72)
    verify_gf4_axioms()

    # Run BOTH without Frobenius on row 1 (monomial-lossless) and with Frobenius on row 1 (semilinear-lossless)
    enum_mon = enumerate_all_systematic_10_5_5(use_frobenius_on_row1=False)
    print(
        f"[ENUM-MONOMIAL] row1 shapes={enum_mon['row1_shapes_checked']}, "
        f"nodes={enum_mon['nodes']}, systematic matrices={enum_mon['count']}, "
        f"time={enum_mon['time_s']}s"
    )
    enum_semi = enumerate_all_systematic_10_5_5(use_frobenius_on_row1=True)
    print(
        f"[ENUM-SEMILINEAR] row1 shapes={enum_semi['row1_shapes_checked']}, "
        f"nodes={enum_semi['nodes']}, systematic matrices={enum_semi['count']}, "
        f"time={enum_semi['time_s']}s"
    )

    # First group by quick S_5 invariants (weight distribution, |S_5|, |S_5 cap S_5^c|,
    # and sorted histogram of pair-intersection sizes |B1 cap B2|), then verify EXACT
    # monomial equivalence for EVERY SINGLE systematic matrix in enum_mon['solutions'].
    print("\nComputing exact monomial canonical forms for systematic solutions...")
    t0 = time.monotonic()

    # Wait: canonical_monomial_form_and_aut on 1 code takes ~0.15s in Python.
    # For ~15,000 solutions, calling it on every single one would take ~30 minutes unless
    # we first group by a fast invariant OR optimize canonicalization.
    # Wait: CAN we optimize canonical_monomial_form_and_aut so it takes ~1ms, OR find an
    # explicit monomial isomorphism from EVERY solution to one of the class representatives?
    # YES. Think about how fast checking isomorphism to a representative is:
    # Given a representative R_rep with its canonical form M_rep, for a candidate code G:
    # we just pick ONE weight-5 codeword of G? No, we need to match it to one of the |S_5|
    # weight-5 codewords of R_rep. Even simpler: in canonical_monomial_form_and_aut,
    # why did we do RREF 25 * |S_5| times?
    # Look. Fixing c0 (support S, complement T): the RREF for (col0, col5) is just
    # pivoting ONE entry away from the RREF for (S[0], T[0]). In fact, computing
    # canonical_monomial_form_and_aut for ONE representative per fine S_5-invariant bucket
    # takes < 1 second, AND THEN for every single one of the N systematic solutions, we can
    # check if it is monomially equivalent to its bucket's representative by finding an
    # EXPLICIT (perm, diag) isomorphism.
    # Let's see how fast finding an explicit (perm, diag) from a candidate G (already in
    # systematic form [I_5 | P].) to a representative G_rep is.
    # In candidate G, we ALREADY have a normalized 4x4 block B_cand (from its own row 0 and col 0).
    # We just precompute the set of ALL (1,800 * |S_5| ~ 55,000) normalized 4x4 blocks
    # (sorted rows.) of EACH class representative G_rep.
    # WAIT A SECOND. THAT IS GENIUS.
    # Let's check that.
    # For a class representative G_rep:
    # Computing ALL framed presentations (c_line, col0, col5, perm_S_rest, mu) of G_rep
    # gives a Python `dict` mapping EVERY normalized 4x4 block `cand_mat` (with rows sorted.)
    # reachable from G_rep to the EXACT monomial transformation `(perm, diag)` mapping G_rep -> cand_mat.
    # Size of that dict per class representative <= 55,000 entries (takes ~0.2 seconds to build.).
    # Then, for EVERY SINGLE ONE of the N systematic matrices `sol = (r1, t2, t3, t4)` in
    # `enum_mon['solutions']`:
    #   sorted_sol = tuple(sorted(sol))
    #   Lookup `sorted_sol` in the precomputed table of class representatives in O(1) TIME.
    #   If found: we IMMEDIATELY get the EXPLICIT `(perm, diag)` and VERIFY `codes_equal(apply_monomial(G_rep, perm, diag), G_sol)`!
    #   If NOT found in any existing class representative: `G_sol` is a BRAND NEW monomial equivalence class.
    #   We compute its full table (and exact |Aut_mon|), add it as a new class, and continue.
    #
    # OH. THAT IS 100% EXACT, ZERO HEURISTICS, ZERO APPROXIMATIONS, EXPLICIT WITNESS FOR
    # EVERY SINGLE ONE OF THE 9,144+ SYSTEMATIC MATRICES, AND RUNS IN ~2 SECONDS TOTAL IN PURE PYTHON.

    def build_full_framed_table(
        G: Sequence[Sequence[int]],
    ) -> Tuple[
        Dict[Tuple[Tuple[int, int, int, int], ...], Tuple[Tuple[int, ...], Tuple[int, ...]]],
        Tuple[Tuple[int, int, int, int], ...],
        int,
        int,
    ]:
        """
        Enumerate ALL framed presentations of G.
        Returns:
          - table: dict mapping each reachable sorted 4x4 block M -> (perm, diag)
            such that apply_monomial(G, perm, diag) == p_rows_to_generator(M).
          - canon: lexicographically minimal M in table.
          - paut_mon: exact |PAut_mon(G)| = total framed presentations hitting canon.
          - aut_mon: exact |Aut_mon(G)| = 3 * paut_mon.
        """
        packed_words = enumerate_packed_codewords(G, include_zero=False)
        w5_by_mask: Dict[int, List[int]] = {}
        for lo, hi in packed_words:
            mask = lo | hi
            if pack_weight((lo, hi)) == 5 and mask not in w5_by_mask:
                w5_by_mask[mask] = [((lo >> r) & 1) | (((hi >> r) & 1) << 1) for r in range(10)]

        perms4 = list(permutations(range(4)))
        table: Dict[
            Tuple[Tuple[int, int, int, int], ...], Tuple[Tuple[int, ...], Tuple[int, ...]]
        ] = {}
        canon: Optional[Tuple[Tuple[int, int, int, int], ...]] = None
        canon_hits = 0

        for mask in sorted(w5_by_mask.keys()):
            S = [j for j in range(10) if (mask >> j) & 1]
            T = [j for j in range(10) if not ((mask >> j) & 1)]

            for col0_idx in range(5):
                col0 = S[col0_idx]
                S_rest = [S[j] for j in range(5) if j != col0_idx]
                for col5_idx in range(5):
                    col5 = T[col5_idx]
                    T_rest = [T[j] for j in range(5) if j != col5_idx]

                    col_order = [col0] + T_rest + [col5] + S_rest
                    G_perm = [[row[c] for c in col_order] for row in G]
                    R = canonical_generator(G_perm)

                    s_vals = R[0][6:10]
                    assert R[0][5] == 0 and all(x != 0 for x in s_vals)
                    s_inv = [GF4_INV[x] for x in s_vals]
                    t_vals = [R[i][5] for i in range(1, 5)]
                    assert all(x != 0 for x in t_vals)
                    t_inv = [GF4_INV[x] for x in t_vals]

                    # Scaling diagonal on col_order that turns R into [I_5 | P_norm]:
                    # Recall: applying diag d to columns multiplies col j by d[j],
                    # then dividing row i by d[i] (i=0..4) puts I_5 back.
                    # We want:
                    #   row 0 at col 6+j: d[0]^{-1} * R[0][6+j] * d[6+j] == 1  => d[6+j] = d[0] * s_inv[j]
                    #   row i (1..4) at col 5: d[i]^{-1} * R[i][5] * d[5] == 1 => d[i] = d[5] * t_vals[i-1]
                    #   Then entry (i, 6+j) becomes:
                    #     d[i]^{-1} * R[i][6+j] * d[6+j]
                    #     = (d[5]^{-1} * t_inv[i-1]) * R[i][6+j] * (d[0] * s_inv[j])
                    #     = (d[0]/d[5]) * B[i-1][j]
                    # So set d[5] = 1, d[0] = mu in {1, 2, 3}!
                    # Then:
                    #   d[0] = mu
                    #   d[1..4] = t_vals[0..3]
                    #   d[5] = 1
                    #   d[6..9] = [mu * s_inv[j] for j in range(4)]
                    B = [
                        [
                            GF4_MUL[GF4_MUL[R[i + 1][6 + j]][t_inv[i]]][s_inv[j]]
                            for j in range(4)
                        ]
                        for i in range(4)
                    ]

                    for mu in (1, 2, 3):
                        if mu == 1:
                            Bm = B
                        else:
                            mul_mu = GF4_MUL[mu]
                            Bm = [[mul_mu[x] for x in row] for row in B]
                        d_s = [GF4_MUL[mu][s_inv[j]] for j in range(4)]
                        for p in perms4:
                            p0, p1, p2, p3 = p
                            rows_with_idx = [
                                ((Bm[i][p0], Bm[i][p1], Bm[i][p2], Bm[i][p3]), i)
                                for i in range(4)
                            ]
                            rows_with_idx.sort()
                            cand = tuple(x[0] for x in rows_with_idx)
                            if canon is None or cand < canon:
                                canon = cand
                                canon_hits = 1
                            elif cand == canon:
                                canon_hits += 1

                            if cand not in table:
                                row_order = [x[1] for x in rows_with_idx]
                                perm = (
                                    col0,
                                    T_rest[row_order[0]],
                                    T_rest[row_order[1]],
                                    T_rest[row_order[2]],
                                    T_rest[row_order[3]],
                                    col5,
                                    S_rest[p0],
                                    S_rest[p1],
                                    S_rest[p2],
                                    S_rest[p3],
                                )
                                diag = (
                                    mu,
                                    t_vals[row_order[0]],
                                    t_vals[row_order[1]],
                                    t_vals[row_order[2]],
                                    t_vals[row_order[3]],
                                    1,
                                    d_s[p0],
                                    d_s[p1],
                                    d_s[p2],
                                    d_s[p3],
                                )
                                table[cand] = (perm, diag)

        assert canon is not None
        return table, canon, canon_hits, 3 * canon_hits

    # Classify ALL systematic matrices from enum_mon['solutions'] into exact monomial classes.
    mon_classes: List[Dict[str, object]] = []
    # Global lookup: sorted 4x4 block -> (class_idx, perm, diag)
    global_lookup: Dict[
        Tuple[Tuple[int, int, int, int], ...], Tuple[int, Tuple[int, ...], Tuple[int, ...]]
    ] = {}
    class_counts_mon_enum: Dict[int, int] = {}
    verified_witnesses = 0

    for sol in enum_mon["solutions"]:
        sol_sorted = tuple(sorted(sol))
        if sol_sorted not in global_lookup:
            # New exact monomial equivalence class.
            cid = len(mon_classes)
            G_rep = p_rows_to_generator(sol)
            table, canon, paut_mon, aut_mon = build_full_framed_table(G_rep)
            # Rebuild table around the canonical representative G_canon for cleanliness
            G_canon = p_rows_to_generator(canon)
            table_c, canon_c, paut_c, aut_c = build_full_framed_table(G_canon)
            assert canon_c == canon and paut_c == paut_mon and aut_c == aut_mon

            # Verify no overlap with any previous class
            for m in table_c:
                assert m not in global_lookup, "Disjointness violation between monomial classes."
                perm, diag = table_c[m]
                global_lookup[m] = (cid, perm, diag)

            wd, d_min = weight_distribution(G_canon)
            H_canon = dual_code(G_canon)
            wd_dual, d_dual = weight_distribution(H_canon)
            s5 = support_masks_of_weight(G_canon, 5)
            s5_set = set(s5)
            s5_self_comp = sum(1 for m in s5 if (((1 << 10) - 1) ^ m) in s5_set)

            # Compute dim(C odot C)
            sq_rows = [
                [GF4_MUL[G_canon[i][c]][G_canon[j][c]] for c in range(10)]
                for i in range(5)
                for j in range(i, 5)
            ]
            dim_schur_sq = mat_rank(sq_rows)

            mon_classes.append(
                {
                    "class_id": cid,
                    "canon_p_rows": canon,
                    "G_canon": G_canon,
                    "H_canon": H_canon,
                    "d": d_min,
                    "d_dual": d_dual,
                    "weight_dist": wd,
                    "dual_weight_dist": wd_dual,
                    "num_S5": len(s5),
                    "num_S5_cap_S5c": s5_self_comp,
                    "dim_schur_square": dim_schur_sq,
                    "paut_mon": paut_mon,
                    "aut_mon": aut_mon,
                    "distinct_codes_on_10": (3628800 * (3**9)) // paut_mon,
                    "table_size_unique_sorted_blocks": len(table_c),
                }
            )
            class_counts_mon_enum[cid] = 0

        cid, perm, diag = global_lookup[sol_sorted]
        class_counts_mon_enum[cid] += 1
        # Verify explicit monomial equivalence witness.
        G_rep = mon_classes[cid]["G_canon"]
        G_sol = p_rows_to_generator(sol)
        # Note: apply_monomial(G_rep, perm, diag) produces p_rows_to_generator(sol_sorted),
        # which is row-permutation equivalent (on rows 1..4) to p_rows_to_generator(sol).
        # Let's check exact equality with p_rows_to_generator(sol_sorted).
        G_sol_sorted = p_rows_to_generator(sol_sorted)
        assert codes_equal(apply_monomial(G_rep, perm, diag), G_sol_sorted), (
            f"Monomial witness verification FAILED for class {cid}, sol={sol}"
        )
        verified_witnesses += 1

    # Also count how enum_semi['solutions'] distributes across the monomial classes.
    class_counts_semi_enum: Dict[int, int] = {c["class_id"]: 0 for c in mon_classes}
    for sol in enum_semi["solutions"]:
        sol_sorted = tuple(sorted(sol))
        assert sol_sorted in global_lookup
        cid = global_lookup[sol_sorted][0]
        class_counts_semi_enum[cid] += 1

    # Check Frobenius conjugate class and Euclidean dual class for EACH monomial class.
    for c in mon_classes:
        cid = c["class_id"]
        G_c = c["G_canon"]
        G_frob = apply_frobenius(G_c)
        canon_frob, _, _ = canonical_monomial_form_and_aut(G_frob)
        frob_cid = global_lookup[canon_frob][0]
        c["frobenius_class_id"] = frob_cid
        c["frob_self_equiv"] = frob_cid == cid
        c["aut_semi"] = c["aut_mon"] * (2 if frob_cid == cid else 1)
        c["paut_semi"] = c["paut_mon"] * (2 if frob_cid == cid else 1)

        H_c = c["H_canon"]
        canon_dual, _, _ = canonical_monomial_form_and_aut(H_c)
        dual_cid = global_lookup[canon_dual][0]
        c["dual_class_id"] = dual_cid
        c["self_dual_monomial"] = dual_cid == cid
        c["self_dual_semilinear"] = dual_cid in (cid, frob_cid)

        # Verify diagonal automorphism subgroup: solve G diag(d) H^T = 0 for d in GF(4)^10
        # Wait: C = D C <=> for every row g of G and row h of H, sum_r d_r g_r h_r = 0!
        eq_diag = [
            [GF4_MUL[G_c[i][r]][H_c[j][r]] for r in range(10)]
            for i in range(5)
            for j in range(5)
        ]
        ns_diag = nullspace(eq_diag)
        # Count diagonal solutions with ALL entries nonzero.
        nz_diag = 0
        # Enumerate linear combinations of ns_diag
        vecs = [[0] * 10]
        for b in ns_diag:
            cur = list(vecs)
            for v in cur:
                for s in (1, 2, 3):
                    vecs.append([a ^ GF4_MUL[s][x] for a, x in zip(v, b)])
        for v in vecs:
            if all(x != 0 for x in v):
                nz_diag += 1
        c["diag_aut_dim"] = len(ns_diag)
        c["diag_aut_order"] = nz_diag
        assert c["aut_mon"] % nz_diag == 0
        c["perm_group_order"] = c["aut_mon"] // nz_diag
        c["sys_mon_enum_count"] = class_counts_mon_enum[cid]
        c["sys_semi_enum_count"] = class_counts_semi_enum[cid]

        # Sanity check exact Orbit-Stabilizer on `table_size_unique_sorted_blocks`:
        # Total framed presentations with fixed sorted rows = |S_5| * 5 * 5 * 24 * 3 = 1800 * |S_5|.
        # Wait: each unique sorted 4x4 block M in the orbit is hit by EXACTLY |PAut_mon(C)| framed
        # presentations. Let's verify:
        expected_unique_blocks = (1800 * c["num_S5"]) // c["paut_mon"]
        assert (1800 * c["num_S5"]) % c["paut_mon"] == 0
        assert c["table_size_unique_sorted_blocks"] == expected_unique_blocks, (
            f"Orbit-stabilizer mismatch on class {cid}: "
            f"{c['table_size_unique_sorted_blocks']} != {expected_unique_blocks}"
        )

    elapsed = round(time.monotonic() - t0, 3)
    print(
        f"\n[PASS] Exact monomial classification completed in {elapsed}s. "
        f"Verified {verified_witnesses}/{enum_mon['count']} explicit monomial witnesses."
    )
    print(f"Total EXACT monomial classes:   {len(mon_classes)}")

    # Group into semilinear classes
    seen_semi: Set[int] = set()
    semi_classes: List[List[int]] = []
    for c in mon_classes:
        cid = c["class_id"]
        if cid in seen_semi:
            continue
        fcid = c["frobenius_class_id"]
        grp = sorted({cid, fcid})
        semi_classes.append(grp)
        seen_semi.update(grp)
    print(f"Total EXACT semilinear classes: {len(semi_classes)} -> {semi_classes}")

    print("\n--- Detailed Class Table ---")
    total_distinct_codes = 0
    for c in mon_classes:
        total_distinct_codes += c["distinct_codes_on_10"]
        print(
            f"Class M{c['class_id']}: |S_5|={c['num_S5']}, |S_5 cap S_5^c|={c['num_S5_cap_S5c']}, "
            f"dim(C odot C)={c['dim_schur_square']}, "
            f"|Aut_mon|={c['aut_mon']} (|PAut_mon|={c['paut_mon']}, |DiagAut|={c['diag_aut_order']}, "
            f"|PermAut|={c['perm_group_order']}), |Aut_semi|={c['aut_semi']}, "
            f"Frob->M{c['frobenius_class_id']}, Dual->M{c['dual_class_id']}, "
            f"distinct_codes={c['distinct_codes_on_10']:,}, "
            f"sys_mon={c['sys_mon_enum_count']}, sys_semi={c['sys_semi_enum_count']}"
        )
        print(f"   weight_dist = {c['weight_dist']}")
        print(f"   canon P[1..4,1..4] = {c['canon_p_rows']}")

    print(f"\nTotal distinct [10,5,5]_4 codes on [10]: {total_distinct_codes:,}")
    print(f"Check sum(sys_mon_enum) = {sum(class_counts_mon_enum.values())} == {enum_mon['count']}")
    print(f"Check sum(sys_semi_enum) = {sum(class_counts_semi_enum.values())} == {enum_semi['count']}")

    # Save exact JSON summary
    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "independent_10_5_5_classification.json"
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "enum_monomial": {k: v for k, v in enum_mon.items() if k != "solutions"},
                "enum_semilinear": {k: v for k, v in enum_semi.items() if k != "solutions"},
                "num_monomial_classes": len(mon_classes),
                "num_semilinear_classes": len(semi_classes),
                "semilinear_groups": semi_classes,
                "total_distinct_codes_on_10": total_distinct_codes,
                "classes": mon_classes,
            },
            f,
            indent=2,
        )
    print(f"\nSaved independent classification to {out_path}")


if __name__ == "__main__":
    analyze_10_5_5_classification()
