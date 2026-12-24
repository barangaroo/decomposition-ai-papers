# Referee report: g8-b's degree-pair method (claude/exact-g8-b, bfa9970)

Files refereed: `FILTERS.md`, `pairs.py`, `encode_loc.py` (with and without `--rows`), `run_pairs.py`, and the parts of
`run_plan.py` / `run_types.py` they call. **Verdict: PASS. No defect that affects soundness.** g8-d did not write any of these files.

## Proofs (own)
Notation: rows i of degree r_i, columns j of degree c_j, e edges, girth >= 8, K(i) = rows sharing a column with i.

**Distance-3 lemma.** The graph within distance 3 of i is a tree: if two different paths of length <= 3 start at i and end at the same vertex,
their union contains a cycle of length <= 6. So the r_i columns next to i and the sum_{k in K(i)} (r_k-1) columns at distance 3 are all
distinct, giving sum_{k in K(i)} (r_k-1) <= n-r_i. For the same reason |K(i)| = sum_{j in N(i)} (c_j-1).

**F1.** N(i) has r_i distinct columns, so |K(i)| >= s, the sum of the r_i smallest c_j-1. If min R >= 1 then s(min R-1) <= |K(i)|(min R-1) <= n-r_i.
*Zeros.* `FILTERS.md` assumes degrees >= 1, but `run_pairs.py` does not enforce it, and the plan has colmin = rowmin = 0 for (6,11), (7,10), (8,9). The
code is still sound there: if min R = 0 the test reads -s <= n-r_i, and -s is at most the number of columns of degree 0, none of which is
in N(i), so -s <= n-r_i holds for every real graph. If only min C = 0, s is still a lower bound for |K(i)|.

**F2.** Summing the lemma over i: sum_{edges kj} (r_k-1)(c_j-1) <= sum_i (n-r_i) = mn-e. The left side pairs the two edge-indexed lists
(r_k-1) and (c_j-1) by a bijection, so by rearrangement it is at least the oppositely sorted sum. Vertices of degree 0 contribute nothing.

**F3.** Deleting any s rows and t columns removes at most the sum of their degrees, and the rest has at most U(m-s,n-t) edges. It is applied to the
smallest degrees. It needs every U used to be a proved bound; the values themselves are never checked by this code.

**Reduction.** Exactly e edges, with c_j >= e-U(m,n-1) and r_i >= e-U(m-1,n), and both sequences sorted: this covers every graph up to
relabelling, because rows and columns may be permuted independently.

**Encoder with `--rows`.** The orders are imposed only inside classes of equal degree; the lexicographically largest matrix under class-preserving
permutations satisfies them. Constraints A, B, C, E follow from the lemma: A uses c_j-1 >= g for every column, so sum_{i in w} (r_i-1) <= (m-c_w)/g, rounded down; E uses
|K(i)| >= g r_i. The auxiliary variables d, v, u, q are forced true only in the needed direction, so setting them to their meaning
satisfies every clause. `weighted` divides by the gcd and rounds the bound down, which is exact for integers. TCAP affects only the mode without
`--rows`. It drops non-negative terms from the left side of an upper bound, so it can only weaken.

## Tests (own code, `ref_*.py`)
| Test | Result |
|---|---|
| Own pair enumerator and filters vs `pairs.py`, 14 cells: (16,16) (17,17) (17,18) (18,18) (19,19) (20,20) (20,23) (16,22) (21,26) (19,25) (17,25) (22,24) (20,21) (25,28) | surviving lists equal in all 14 |
| Brute force: (D,R) realised iff SAT, degree 0 included, plus the mode without `--rows`: 3x3, 3x4, 4x3, 4x4 | 1,316 CNFs, 0 mismatches |
| Planted graphs, both orientations, both modes, plus one spoiled copy each (must be UNSAT) | 670 checks over 3 seeds, 0 failures |
| Lemma, F1, F2, F3 evaluated directly on generated graphs | 14,189 checks, 0 violations; the lemma is met with equality 1,275 times |
| Mutants of `encode_loc.py` (bounds off by one, wrong weights, lex across classes, wrong variable layout, ...) | 17 of 17 caught |

The planted graphs include Tutte's 8-cage (every distance-3 bound tight), trees with a vertex of degree 9 and 10 (above TCAP), degree-1 vertices, and published witnesses.

## Remarks (none affects soundness)
1. The ledger `pairs_*.csv` does not record the U values used. They are read from `plan_full.txt` at run time, and a smaller U gives a shorter pair
   list. A cell must therefore be audited by recomputing its pair list from *proved* values, including all 24 F3 inputs.
2. `FILTERS.md` should state the degree-0 case (above), or `pairs()` should assert minima >= 1.
3. In `pairs.py`, the F2 comment has "..." in place of the definition; `FILTERS.md` is correct.

## Not checked
Any certified cell of the ledger itself, any `cake_lpr` run, and `counting_only.py`.
