# Referee report

**Verdict**
- z(23,25;2,2) = 121: **confirmed**. No gap found.
- z(24,26;2,2) = 129: **confirmed**. No gap found.

Method: every step of `README.md` read and re-derived by hand; `check.py` read line by line; a separate checker,
`referee_check.py`, written without reusing code (about 15 s, exact integers; OR-tools only for one cross-check); mutation tests.

## Argument checked by hand
- Excluding exactly e = 122 / 130 is enough, since deleting ones keeps the matrix C4-free.
- sum C(d_j,2) <= C(P,2): correct direction. Both pruning rules in `check.py` are safe. Sizes 0 and 1 are in the search; large sizes are
  excluded only by the pair cap (largest size that occurs: 10, in both cells).
- Reach constraint, t_i <= n_i, the equalities and the pair caps are all necessary conditions. For columns of size 0 `check.py`
  allows more types than needed, which only makes its test stricter.
- Farkas step: signs are right. gamma, delta >= 0 multiply "<=" caps, alpha and beta multiply equalities, F >= 0 on all types and
  TOT < 0 contradict. The bound x_t <= floor(TOT/F(t)) is right.
- Last sequence {6:3, 5:16, 4:6}: the three double rows must be AB, AC, BC, and no 4-column contains two of them, so D <= 6. This kills
  D = 7, 8. For D = 6 the row (1,2,3) puts two 4-columns through both p and the opposite double row. Correct.

## Recomputed independently
| | (23,25), e=122 | (24,26), e=130 |
|---|---|---|
| sequences, multiplicity recursion | 524 | 495 |
| sequences, forward DP count (only the pair cap) | 524 | 495 |
| certificates valid | 523 | 495 |
| type inequalities checked | 83967 | 78777 |
| largest (weakest) total | -1 | -1 |
| left over | {6:3, 5:16, 4:6} | none |

(`check.py` reports 84267 and 78865 inequalities; the difference is the extra size-0 types above.)

- Last sequence, without `survivor_bounds.jsonl`: complete CP-SAT enumeration over all 61 types gives 6 solutions; an exhaustive exact
  search (536594 nodes) gives the same 6. They match `CHECK_OUTPUT.txt`, and all are killed (D = 6, 7, 8, 8, 8, 8).
- `survivor_bounds.jsonl` itself: all 61 bounds valid, 10 types live.
- Both witness files: right shape, 121 and 129 ones, no 2x2 all-ones submatrix.
- Sanity: every inequality used holds for all 79 graphs in `zarankiewicz-rect/certs` in both orientations (158 cases).
  `test_filter.py` (run with 2 processes) also accepts all 79.

## Mutation tests on copies of `check.py`
23 deliberate faults, all rejected: dropped, altered, swapped, shortened, negative, non-integer and foreign certificates; dropped, altered and
relabelled survivor bounds; one flipped bit in each witness. The unmodified copy passes. In 12 random +-1 changes to a beta, `check.py`
rejected 9; the other 3 are still valid certificates by the referee's own test.

No bug found in `check.py` that could make it pass wrongly. It uses explicit failures, not `assert`, so `python -O` is safe.

## Not checked
The attribution of the lower bounds to Borsik's thesis, novelty, and the files `PRIOR_ART.md`, `certified.csv`, `deps.csv`,
`lp_bound_priorart.py` (added while this check was running).
