# (30,33) at 113 edges: ex(30,33) <= 112, as an implication

169425 pairs of degree sequences. 169424 have an LP certificate (`pairfar_30_33_113.jsonl.gz`). The last pair, rows 3x7, 4x23 and columns 3x19, 4x14 (`pairs_30_33_113.txt`), is closed by two SAT refutations and the certificate
`farkas_30_33_113.jsonl`: column types 4:3.3.3 4:3.3.3 4:3.3.4 4:3.3.4 (0.9 s) and 3:4.4 4:3.3.3 4:3.3.4 4:3.3.4 (157 s), both `s VERIFIED UNSAT` (`ad_30_33_113.csv`). The two types were chosen with g10-a's `minset.py`.
`live_0.txt`, `live_after_1.txt`: root types left by the LP before and after the first refutation.
Bounds: `inputs.csv` (G8BOUNDS), code `../lp/`. The cell uses at most the 79 bounds of `assumes_30_33.csv` (not minimised); ten of them were not strictly proved on 23 Dec:
(26,29) 93, (26,30) 95, (27,33) 105, (28,29) 98, (28,30) 100, (28,32) 105, (29,29) 100, (29,31) 105, (29,32) 107, (30,30) 105.

**Exact audit here:** `audit.py 30 33 113`: 169425 pairs, 0 missing, 0 bad, 2 SAT-refuted types used, AUDIT PASS (`audit_log.txt`).
**Two independent closings of the last pair:** zar, one SAT row (claude/exact-zar, `g8-hard/pair_30_33/`), repeated here with equal CNF and proof hashes and VERIFIED UNSAT (`second_run_zar_row.csv`; its first line is an attempt whose checker
was killed for lack of memory); audit thread, live types in the CNF (claude/exact-audit 1a90f357, `lp-referee/live_30_33/`). Not done: an outside check of all 169424 LP certificates (asked of the audit thread).
