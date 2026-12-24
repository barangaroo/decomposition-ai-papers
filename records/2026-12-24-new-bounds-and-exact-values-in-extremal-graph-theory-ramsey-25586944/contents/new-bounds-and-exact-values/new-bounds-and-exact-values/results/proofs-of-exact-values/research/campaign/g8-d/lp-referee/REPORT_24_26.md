# Referee report: g8-b's ex(24,26) <= 82 (`g8-b/lp/`, e4c293b)

**State: LP side PASS; SAT side: 242 of the 367 rows of the ledger repeated here; the others are the coordinator's part (21 of them on line 8 not yet confirmed to me at 13:25).** An implication from the 46 bounds in `assumes_24_26.csv`, all for smaller cells.

| check | result |
|---|---|
| degree pairs, listed by zar's reviewed code and by the audit thread's `lpcheck2.py` | 3080 |
| LP certificates valid, both programs | 3079 of 3079 (3063 star, 5 neighbourhood without SAT, 11 with SAT), 1631 LP steps |
| root types left to SAT, own type lists of `lpcheck2.py` | 300, all in the ledger (367 distinct rows) |
| pair without certificate | 1: rows 4x11,3x13, columns 4x5,3x21, refuted by g8-e (`col4/run_24_26.csv`, 12 root types; encoder referee: `col4/referee/REPORT.md`) |

Assembly by `adapters.mixed` in `../../g8-chain/`, without g8-b's coverage table: every pair has a route. The programs are zar's and the audit thread's; I ran them and wrote neither.

SAT steps solved again by me with `resat.py`: the two longest rows of line 8 (3673 s and 2521 s, no time limit): CNF hash, proof hash and size equal, `cake_lpr` verified (`resat_24_26_83_line8_long.log`). Lines 0 to 5: 222 of 222 rows, all equal (`resat_24_26_83_lines0-5.log`).
The coordinator repeats the other rows.
