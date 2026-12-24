# Second runs of the three y = 6 tables of (26,30)@96

Checked 24 Dec 2026 from the ledgers (CNF sha256 compared case by case):

| pair | first run (g8-e) | second run | covered | CNF hash equal |
|---|---|---|---|---|
| P1 5x2,4x14,3x10 | col4/run_26_30_C2.csv, 5335 | zar g8-hard/coarse_26_30/run_26_30_C2_zar.csv (4001) + coordinator coarse_26_30/coord_C_26_30.csv (1805); 471 overlap | 5335 of 5335 | 5335 of 5335 |
| P2 5x1,4x16,3x9 | col4/run_26_30_C.csv, 1242 | g8-b assembly/run_26_30_C_b.csv, 1242 | 1242 of 1242 | 1414 of 1414 (P2 and P3 together) |
| P3 4x18,3x8 | col4/run_26_30_C.csv, 172 | g8-b assembly/run_26_30_C_b.csv, 172 | 172 of 172 | (counted with P2) |

All verdicts "s VERIFIED UNSAT". These are the routes listed in g8-b assembly/routes_26_30.json. So every case of the three pairs ran on two machines.
