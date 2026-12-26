# Second reading of the audit thread's largest-root method, as used for (27,27) at 92 edges

Read: `claude/exact-audit` fa92c4a, `audit/aenc.py`, `lp-referee/` `refute_types.py` (`cnf`), `maxsat.py` (`cnf2`), `maxroot.py`, `lpcheck2.py` (`table`), `maxcheck.py`, `maxcube.py`, `maxties.py`, and the proofs in `MAXROOT.md`.
**Verdict: no error found.** The refutation of (27,27) at 92 is complete *given* the 51 input bounds of g10-c's `assumes_27_27.csv` (47efe8c) and the verdicts `s VERIFIED UNSAT` of the 33 CNFs. The second run of all 33 is the coordinator's (`claude/stoic-pasteur-l7fg7w` b3c0329, `coordinator-checks/g8_27_27`): I compared the ledgers, 33 of 33 CNF hashes and 33 of 33 proof hashes are equal, all `s VERIFIED UNSAT`.
What closes the five pairs left by g10-c's certificates: pairs 0 and 1 `maxcheck.py`, pairs 2 and 3 are their transposes, pair 4 `maxties.py`.

## Lemmas
- *Largest root type* (pairs 0, 1): correct. The largest type T that occurs exists; the numbers of the other vertices solve the LP with right side h - A_T and are zero on larger types.
- *Step S*: correct. The CNF assumes about the other rows only w <= w(T) (one count per row, limit w(T)), so T has to be of largest w in L, and among types of equal w any order is allowed. A column of type T is a row of type T in the transpose, which is
  a graph for the same pair because R = C, and the bounds used in the CNF are symmetric.
- *Step P*: correct for T of any w, since the certificate is tested on every type still in L on both sides, T included.
- *Order clauses of the CNF*: all of them hold together in the labelling whose outer part is largest in row-major order. Share literals are forced true only, so their least values satisfy every added clause.
- *Cubes* (not used for (27,27)): finished CNF plus K unit clauses with all sign patterns of the same variables, checked clause by clause for three types (`ref_cubes.py`).

## Own replay of pair 4 (`ref_ties.py`)
Own code for the type list, the LP rows, the certificates (Python integers) and the order of the steps. Only the CNF text is taken from the audit's encoder.
- Types: 294 in all; 155 have a ball that does not fit, 33 have a part of the ball that meets fewer edges than the bounds allow, **106 remain. They are exactly the 106 types that the steps remove.** The list is the same for both sides, because R = C and there is one table of bounds.
- Steps: 19 S and 87 P. Each S is at a largest w still in L, with a verified row whose CNF hash regenerates (19 different CNFs). Each P holds against all types still in L on both sides. L is empty at the end. PASS.
- `maxties.py ... check` asserts R = C, symmetric bounds, the largest w, the hash and the certificates itself, and says PASS too.
- What `maxties.py` does not look at is the proof hash of a ledger row; `g8-chain/adapters.py` does that.

## Tests
| test | result |
|---|---|
| `ref_maxsat.py`: known extremal graphs, (27,27) with 91 edges among them | 9 graphs, 18 roots accepted; 18 of 18 improvable labellings and 16 of 16 smaller roots refused |
| `ref_maxsat.py`: random graphs, seed 11 | 40 graphs, 139 roots accepted; 139 of 139 improvable labellings and 72 of 72 smaller roots refused |
| the same with 7 damaged encoders, 12 graphs with 41 roots | each noticed: 41, 41, 37, 33, 5, 37, 16 roots refused |
| `ref_tiesplant.py`: step P on 20 square graphs with R = C | 275 of 1506 types dropped, never one that occurs in the graph. Most of the graphs are small or the generalized quadrangle on 15 + 15 |
| `ref_maxlp.py`: certificates of `maxroot.py` on both sides of real graphs | 25 graphs (5 known extremal ones, the rest up to 20 vertices a side), 50 sides: 4186 of 7603 types excluded, never the largest one that occurs; `maxcheck.py` passes none of them |
| `../../g8-chain/selftest_ties.py`: damaged proofs of pair 4 | 16 of 16 refused, the undamaged one accepted |
| `../../g8-chain/selftest_audit.py`: damaged splits of (24,27) | 14 of 14 refused |

Not covered: `cake_lpr` itself, and graphs with vertices of degree 1, for which the format of the types is not meant (all degrees of the five pairs are 3 or more).

## The cell
- Lower bound: `results/bipartite-girth8-rect/certs/b46_m27_n27_e91.g6`, own reader and own breadth-first search: 27 + 27 vertices, 91 edges, bipartite, girth 8.
- All 51 input bounds are proved in the strict derivation of `g8-chain`.
- Not a one-line consequence: deleting a vertex of least degree from 92 edges leaves 89, which (26,27) = 89 allows.

## "Two sets" (`maxtwo.py`, audit) and `twoside.py` (g10-c), for (28,29) and (29,29)
Read: `maxtwo.py` and MAXROOT.md "Two sets" (429df03), `twoside.py` and `TWOSIDE.md` (d83c466). **Both steps, the end condition and the use of transposition are correct; no error found.** Step S assumes nothing about the types of the other side, step P is tested on both lists, and one empty side is enough because both sides have vertices.
- Own replay `ref_two.py` (own type lists for both sides, own LP rows): (27,27) pair 4, 19 S and 87 P, PASS; (28,29) at 99, pair 0, 423 steps, all P, no CNF, PASS. My list for that pair has 410 types, theirs 425: the 15 more are types that I exclude by a deletion bound, so their list is only larger. None of mine is missing.
- `../../g8-chain/selftest_two.py`: 15 of 15 damaged proofs refused (pair 1 of (27,27), R and C different, 13 CNFs), the undamaged one accepted.
- (28,29) at 99, pair 1 (g10-c 47d05f3, `two_28_29/`): own replay, 292 steps, 14 S and 278 P, 14 different CNF hashes regenerated, PASS. Second run of the 14 CNFs: not seen yet.
- Open: (28,29) pair 2 and (29,29). Nothing is said about these cells.

## Step Q of `maxlive.py` (g8-c), for (28,29) and (28,30)
Read: `MAXLIVE.md` and `maxlive.py` (g8-c 43208db), all of `live()`. **Correct; no error found.** In a graph whose vertices all have types in the list after k steps, a vertex of largest w satisfies the CNF of `cnf2`, and "every vertex has a type in the list" does not depend on the labelling. In `live()` the counters and the categories
are equivalences; a chosen type forces at least its number of neighbours in each category, and the numbers add up to the degree, so "at least" is enough.
- Own replay (`ref_two.py ... live`): own type lists, LP rows, order and states; only the CNF text comes from the audit's and g8-c's encoders. (28,29) pair 2: 27 S, 103 P, 1 Q, 28 different CNF hashes, PASS. (28,30) pair 5: 32 S, 131 P, 21 Q, 53 different CNF hashes, PASS. My type lists have no type that the proofs do not remove or carry.
- `../../g8-chain/selftest_live.py`: 13 of 13 damaged proofs refused, the undamaged one accepted.
- `chain.py` accepts both whole cells. Inputs not proved yet: (28,29): (26,29) <= 93. (28,30): (26,29) <= 93, (26,30) <= 95, (28,29) <= 98. Neither cell is pinned: the second runs of their CNFs are not all in.
