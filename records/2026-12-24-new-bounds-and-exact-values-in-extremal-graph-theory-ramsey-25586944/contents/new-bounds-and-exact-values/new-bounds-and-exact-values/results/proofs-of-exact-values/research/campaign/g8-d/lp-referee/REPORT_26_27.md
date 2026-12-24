# Referee report: g10-c's ex(26,27) <= 89 (`g8-m26-29-lp/`, b947721)

**Verdict: PASS as an implication** from ex(23,26)<=80, ex(24,26)<=82, ex(24,27)<=84, ex(26,26)<=87. (24,26)<=82 and (24,27)<=84 are open, so the cell is not proved yet.

| check | result |
|---|---|
| zar's `audit.py` as reviewed (88d2be5), with g10-c's two patched model files (same content as pinned for `g8-row24`), inputs `minimal_26_27.csv` only | AUDIT PASS: 2310 degree pairs, 0 missing, 12 SAT-refuted types used |
| the audit thread's `lpcheck2.py` (own inequalities and type lists), run by me | same 2310 pairs; 2308 star and 2 neighbourhood certificates valid, 53 LP steps; 12 types left to SAT, all 12 in the ledger |
| SAT steps of the ledger solved again with `resat.py`: CNF and proof hash equal, `cake_lpr` | 18 of 18 (`resat_26_27_90.log`); 12 are used |

The pair with SAT steps is rows 4x12,3x14, columns 4x9,3x18. I wrote neither checker. A SAT proof with another case split and encoder (the audit thread's `MAXROOT.md`) is not part of this report.
