# Referee summary, g8-hard2

A separate agent reviewed bounds.py, cases.py, encode_block.py, run_cell.py, check_cover.py (state of commit 8b72146) with its own code. Its scripts are not in the repo.

- **(23,32) <= 93 as an implication: could not be broken.** Own enumeration of block sequences, root types and cover: 0 uncovered, 1828 of 1828 leaves used. All 1828 CNF
  hashes regenerated. 25 random leaves (recorded time <= 25 s) re-solved: CNF hash, proof hash and `s VERIFIED UNSAT` all match.
- **(25,34) <= 102 as an implication: could not be broken.** Own cover: 0 uncovered, 18 of 18 leaves, all 18 re-solved with matching hashes. This cover depends on Lemma R.
- **Graphs:** about 3500 real graphs, most with bounds as tight as the graph itself allows, both modes: no lemma violated, no case lost, canonical matrix satisfies every CNF on its path.
- **Small cells:** all table cells with 5 <= m <= 10, m+n <= 22, at e = ex-1, ex, ex+1 agree with an independent plain CNF.
- **Planted errors:** 18 of 19 off-by-one errors in the older lemmas were detected (one run hung). **Four planted errors in Lemma R / constraint C7 were NOT detected** by the CNF-level
  test. Lemma R rests on the written proof (checked by hand) and on a direct test of the inequality on 155 graphs, some with equality.

Limitations found, none affecting these two cells:
1. `dmax` (Lemma N in `Cell.extra` mode) and Lemma H are false if blocks of size 1 exist. Do not use this mode with minimum block size below 2.
2. `cubes` raises an IndexError for n < 11 in that mode; `basic_cuts` can loop forever for very tight bounds or e > 3n.
3. For an all-triples root in that mode, `ball` also uses the choice "largest degree sum". This is valid but is not said in README.
4. Validation C: the logged runs stopped before the largest cells listed in README.

**Not reviewed:** lpcut.py, wcases.py, run_w.py, check_w.py (Lemma W), which no finished result uses; the leaves of (26,33); 1803 of the 1828 proofs of (23,32) beyond their CNF hash; the table
values used as inputs. BRIEF.md does not allow table values as proved upper bounds, so both results stay implications until their inputs are certified.
