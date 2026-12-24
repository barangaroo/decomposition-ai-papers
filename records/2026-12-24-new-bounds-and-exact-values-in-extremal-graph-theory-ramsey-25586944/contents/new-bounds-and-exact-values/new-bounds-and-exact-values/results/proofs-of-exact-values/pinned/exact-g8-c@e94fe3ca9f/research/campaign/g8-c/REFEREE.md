# Referee summary, thread g8-c

A separate agent read the proof and code and wrote its own tools (not kept in the repo). It reported no error that invalidates the method.
It ran while only level (15,22,56) was complete, so it refereed the method and samples, not every finished level.

- **Proof:** every lemma, the tie-break and the normal form checked by hand. It put 2140 random graphs (3534 roots) and extremal/perturbed graphs
  of 10 table cells, including the four targets, into normal form with its own code. Each type was listed and the full CNF was satisfied.
- **Type lists:** its own enumerator, written from the README, gave identical lists for all 14 levels of the n=22 and n=23 chains.
- **End to end:** its own unrooted CNF agreed with "some type is SAT" on small levels (rowmin 2 and 3, m 5-9, n up to 14), 0 mismatches.
- **Recorded types:** 45 random types of (15,22,56) and (16,22,58) re-run. CNF hash, proof hash and `s VERIFIED UNSAT` all matched.
- **`run_level.py`:** cannot record VERIFIED wrongly in a fresh run. `cake_lpr` exits 0 on most failures, but the driver tests its last line.

Gaps found, and what was done:
1. Peeling lemma needed the hypothesis k-2(m-1) > n: now stated.
2. Resuming a `.part` file does not compare CNF hashes: covered by `check_hashes.py` on every level.
3. `make_certified.py` did not test that the type list is complete: it now does.

Not covered: the encoder and the type list are not formally verified. They rest on the written proof and these tests.

# Second referee (final rows)

A second separate agent checked the final rows and found no error in the seven values.
- All five deletion steps, and the cited g8-b values against commit 9b0ab4d.
- All seven levels used: every line VERIFIED, lists equal to its own enumeration, totals and hashes match, no m uncovered by chain plus star bound.
- 120 random types of the levels with m <= 14 re-run: CNF hash, proof hash and `s VERIFIED UNSAT` all matched.
- The seven lower-bound graphs, with its own decoder: right sides, right edge count, girth exactly 8.

Problems it found, and what was done:
1. Types reduced to `1 0 / -1 0` by `simplify()` had no real `cake_lpr` check: all of them were proved again from the full CNF (`run_raw.py`, `raw/`).
2. Three README sentences were false or too broad (use of Afzaly-McKay graphs, dependency of the aux cells, validation range): corrected.
