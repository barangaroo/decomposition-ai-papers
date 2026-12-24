# Rows finished after their referee's report: g8-e (17,25), (19,22) and g8-c `raw/`

g8-d is a separate agent from both threads. `late_rows.py` rebuilt each CNF with the thread's encoder, solved it, checked the proof with `cake_lpr`, and compared CNF hash,
proof hash, proof size and verdict with the ledger. **280 of 280 rows reproduced exactly** (`late_rows.csv`).

| ledger | rows in it | re-solved here |
|---|---|---|
| g8-e `S17_25_16.csv` | 885 | 25, among them both cases that were missing when the referee reported (7,1-1-1-1-1-1-1 and 7,2-1-1-1-1-1) |
| g8-e `S19_22_21.csv` | 1267 | 80, among them the 10 slowest of those under 40 s |
| g8-c `raw/*_22_*_3` | seven levels | 25 random per level, 175 in all |

What this rests on from others: the methods, encoders and case lists were refereed before (g8-e `referee/REPORT.md`, whose own enumeration gave 885 and 1267 cases; g8-c `REFEREE.md`, both
parts). `chain.py` compares each full case list with the ledger. The remaining rows were not re-solved. The sample excludes cases over 40 s, except the two late ones.
