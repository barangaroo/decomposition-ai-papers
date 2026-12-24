# Second referee report, thread g8-b (degree-sequence pairs, filters, balls, plan)

By a separate agent; own code in `referee2_check.py`. **No error that loses a graph or certifies a non-refutation was found.**
The cells themselves were not finished when I looked, so this accepts the method, not the open cells.

| component | verdict |
|---|---|
| filters F1-F3 (`FILTERS.md`, `pairs.py`) | accepted |
| encoder (`encode_loc.py --rows`) | accepted |
| ball split (`ball.py`) | accepted |
| driver (`run_pairs.py`, `run_types.run`) | accepted, but a pair counts only after the full audit (with hashes) |
| plan implications, deletions, `counting_only.py` | accepted as implications only |

## 1. Reading
- **F1, F2.** The distance-3 lemma and both consequences are correct, rows and columns are the right way round.
- **F3.** Direction correct: e - (degree sum) <= edges left <= U. `f3_inputs` returns every bound used, including the colmin and rowmin ones.
- **Encoder.** The offset of p(a,b) matches `encode_type.build`. Lex is imposed only inside classes of equal degree, which the lex-max argument allows.
  One-directional helpers (q) are sound, since they occur only in upper bounds. Floor after gcd division, `need > m-1` and the weights are right; with exact rows no bound is negative.
- **Balls.** Distance <= 3 is a tree at girth >= 8, so the type list is complete. Free rows and columns are 0 on every fixed line, so permuting them inside a class is allowed.
  Zero-degree vertices are left out of the children, correctly. Any root class that exists is sound, so `choose` and `sample_roots.py` are only heuristics.
- **Driver.** `s VERIFIED UNSAT` needs solver code 20, checker code 0, that exact last line and an unbroken pipe. A pair is done by balls only if all indices 0..N-1 of one root are verified.
- **Weak point, no wrong result found.** `balls_done` trusts the N and index in the ledger key. If `types()` changed its order, old lines would keep their names.
  `audit_conditional.py` recomputes N and the hashes; `--nohash` does not catch this. Run the full audit before claiming a cell.
- If a root had no ball types at all, the pair would stay uncertified. That is a false negative, not an unsound step.

## 2. Independent checks
- **(a) Pairs.** My enumerator gives the same set as `pairs.py` for all 28 cells of `cells.txt` (up to 559 pairs).
- **(b) Ball types.** Same number and same trees in 38 cases, including 26x21 `4x14,3x7 | 3x25,2x1` r2d3 (100) and 25x25 `5x2,4x5,3x18 | 4x9,3x16` c5d3 (25).
  25 of the cases are small random sequences, some with zero degrees. Not compared: c3d3 (190634 types) and r3d3 (141843) of the 25x25 pair, too large.
- **(c) Completeness on real graphs.** 248 graphs (certificates, up to 20 random edges removed, both orientations; 230 with sides 7 to 20, 18 with sides 20 to 33). No graph lost.
  - F1 and F2 keep every pair, and every pair CNF accepts the graph itself, relabelled, as a full assignment (248/248).
  - The real ball type occurs exactly once in `types()` and its CNF accepts the graph itself (841/841; all four of r/c, depth 2/3).
  - Solved without the graph given: 252 ball CNFs and 60 pair CNFs SAT, 4 and 3 timeouts, no UNSAT.
  - Control: the same matrix in the CNF of a neighbouring, wrong ball type is rejected 310/310.
  - 42 root choices with more than 40000 types were skipped, mostly depth 3 at sides 20 and up.
- **(d) Refutation by another encoder.** Column-side meet variables, own counters and own ball labelling. All balls UNSAT for three pairs:

  | shape | D \| R | root | balls UNSAT |
  |---|---|---|---|
  | 26x21 | 4x14,3x7 \| 3x25,2x1 | r2d3 | 100/100 |
  | 25x25 | 5x2,4x5,3x18 \| 4x9,3x16 | c5d3 | 25/25 |
  | 25x28 | 5x1,4x4,3x23 \| 4x15,3x10 | c5d3 | 10/10 |

  These are bare CaDiCaL answers, not checked proofs. Four balls timed out at 60 or 100 s and were UNSAT with a longer limit.
  Unfinished: 22x25 `4x2,3x23 | 4x12,3x9,2x1`, 25 of 105 balls UNSAT, 2 timeouts, the rest not run.
  The first version of this encoder had a bug (wrong variable in the row-meet clauses) and called real graphs UNSAT. My control caught it, I discarded those runs,
  and the fixed version is SAT on 40/40 real graphs. The table is from the fixed version.
- **Cardinality.** PySAT totalizer and seqcounter, with repeated literals as `weighted` uses them: exact on 8464 assignments.
- **Ledger.** 40 of 1661 verified pair lines and 20 ball lines regenerate to the recorded CNF hash.

## 3. Counting-only cells
(23,31), (24,32), (24,33): 1, 1 and 3 candidate pairs. By hand: 30 > 26; 24 > 20; 42 > 26, 36 > 27, 30 > 28. All excluded. `counting_only.py` agrees.

## 4. Plan
- All 567 lines: every colmin and rowmin is right for its orientation, every deletion-only line follows from a smaller cell, and the 66 rows of `deletions.csv` are correct.
- No circularity: every input has smaller m+n. Every F3 input of the 28 cells is in `deletions.csv`, `external_inputs.txt` or `cells.txt`.
- No plan bound is below any of the 182 certificate graphs (edges and girth recomputed).
- The results are conditional. 16 SAT inputs in `external_inputs.txt` belong elsewhere, and their own inputs are not traced there.

## 5. State when I looked (still running)
`audit_conditional.py --nohash` reported 10 of 28 cells incomplete: (21,26), (23,27), (23,28), (24,25), (24,26), (24,27), (25,25), (25,28), (25,29), (25,30).

## Not checked
- No `cake_lpr` proof was rerun, and the full hash audit was not run (it uses 4 processes).
- The external SAT inputs were not verified.
- `run_pairs.py`, `audit_conditional.py` and `sample_roots.py` changed during the review. I read the changed `run_pairs.py`, the audit diff and `sample_roots.py`; later edits are not covered.
- `lp_open.py`, `conditional/farkas_*.jsonl` and `conditional/lp_bounds.csv` appeared at the end of the review and were not read. They need their own referee.
