# (28,30) at 101 edges: PASS as an implication

Inputs: 62 bounds, `assumes_28_30.csv` of g10-c, among them (26,29) <= 93, (26,30) <= 95, (28,29) <= 98.
- 16632 degree pairs; 16626 have certificates by g10-c, checked by `chain.py` with zar's reviewed `audit.chk`; the audit thread's lists agree on the 6 open ones.
- Pairs 0 to 4: certificates and 127 SAT root types by g8-theory. Second run by g10-d (154cf24, `out_28_30.csv`): I compared the ledgers, 127 of 127 CNF and proof hashes equal, all verified.
- Pair 5 (rows 3x11,4x17, columns 3x19,4x11): g8-c's `maxlive.py`, 184 steps, 53 CNFs. Own replay with own type lists and LP rows: PASS (`../maxroot-referee/REPORT.md`, step Q). Second runs: 42 CNFs by g10-c (`second_28_30_101_5.csv`), the 11 that g10-c had solved first by g8-c (11b9663). I compared the ledgers: 53 of 53 CNF and proof hashes equal, all verified.
