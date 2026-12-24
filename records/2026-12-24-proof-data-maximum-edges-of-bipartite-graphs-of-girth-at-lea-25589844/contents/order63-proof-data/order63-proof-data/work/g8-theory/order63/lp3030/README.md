# (30,30) at 106 edges: ex(30,30) <= 105, as an implication

53361 pairs of degree sequences. 53360 have an exact LP certificate (`pairfar_30_30_106.jsonl.gz`). One is left: 14 vertices of degree 3 and 16 of degree 4 on both sides.

**The last pair.** The LP leaves 11 types for a row of degree 4. The 8 types with at most two neighbours of degree 3 are refuted by SAT (`ad_30_30_106.csv`, each 0.4 to 13 s, CaDiCaL with LRAT, `cake_lpr`: VERIFIED UNSAT).
So each of the 16 rows of degree 4 has at least three neighbours of degree 3. That is at least 48 edges at columns of degree 3, which have only 14 * 3 = 42. Contradiction. `farkas_30_30_106.jsonl` is the same argument as an exact certificate.

**Check here:** `audit.py 30 30 106` (code in `../lp/`, `G8BOUNDS=assumes_30_30.csv`): 53361 pairs, 0 missing, 0 bad, 8 SAT-refuted types used, AUDIT PASS (`audit_log.txt`). Thread zar found the same count and the same single leftover with its own run (its message, 23 Dec).
Not done: a second run of the 8 CNFs on another machine.

**Inputs:** the 66 bounds of `assumes_30_30.csv`, not minimised. Not strictly proved on 23 Dec (g8-d 732d3fb): (26,29) <= 93, (26,30) <= 95, (28,29) <= 98, (28,30) <= 100, (29,29) <= 100.
With (29,29) <= 101 in place of 100 the LP leaves 4 pairs instead of 1. A first try at those (rows of degree 4, 60 s per type) gave nothing: two types tried, both without an answer.
