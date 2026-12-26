# Implication scan (g10-e's share)

**Conditional results only. No cell is proved here.** Method and code: g10-theory, commit 729ac59.
Each line says what follows for ex+1 edges IF the bounds in `assumes` (scan.jsonl) hold. These are table values of cells with smaller m+n and elementary bounds from them.

| cell | side as rows | row types | column types | configurations | live | one-sided LP | table values read (derived ones in scan.jsonl) |
|---|---|---|---|---|---|---|---|
| (25,32)=79 | 25 | 3 | 12 | 63 | 53 | feasible | (25,26)=70 (25,27)=71 (25,28)=73 (25,29)=75 (25,30)=76 (25,31)=78 and 105 smaller |
| (25,32)=79 | 32 | 31 | 977 | 21429 | 4737 | feasible | (25,26)=70 (25,27)=71 (25,28)=73 (25,29)=75 (25,30)=76 (25,31)=78 and 86 smaller |
| (26,32)=81 | 26 | 4 | 20 | 108 | 46 | feasible | (26,26)=71 (26,27)=73 (26,28)=75 (26,29)=76 (26,30)=78 (26,31)=80 and 105 smaller |
| (26,32)=81 | 32 | 31 | 1252 | 19127 | 2814 | feasible | (26,26)=71 (26,27)=73 (26,28)=75 (26,29)=76 (26,30)=78 (26,31)=80 and 93 smaller |
| (27,31)=81 | 27 | 27 | 2578 | 35123 | 2960 | feasible | (26,30)=78 (26,31)=80 (27,27)=75 (27,28)=76 (27,29)=78 (27,30)=80 and 106 smaller |
| (27,31)=81 | 31 | - | - | - | - | too big: configs | (26,30)=78 (26,31)=80 (27,27)=75 (27,28)=76 (27,29)=78 (27,30)=80 and 72 smaller |
| (27,32)=83 | 27 | 0 | 0 | 0 | 0 | LP infeasible | (26,32)=81 (27,31)=81 |
| (27,32)=83 | 32 | 0 | 0 | 0 | 0 | LP infeasible | (26,32)=81 (27,31)=81 |
| (29,30)=83 | 29 | 39 | 6011 | 43069 | 2762 | feasible | (27,29)=78 (27,30)=80 (28,28)=78 (28,29)=80 (28,30)=82 (29,29)=82 and 97 smaller |
| (29,30)=83 | 30 | 46 | 8675 | 121082 | 10877 | feasible | (27,29)=78 (27,30)=80 (28,28)=78 (28,29)=80 (28,30)=82 (29,29)=82 and 91 smaller |

## Two-sided LP with SAT elimination (`implied.py`)

- (25,32) <= 79 follows from its `assumes` list: two-sided, 10 refuted configurations (all `s VERIFIED UNSAT`), 44 s.
- (26,32) <= 81 follows from its `assumes` list: two-sided, 19 refuted configurations (all `s VERIFIED UNSAT`), 153 s.

Both records pass `referee_check.py` of g10-theory at ce63301 (enumeration, Farkas certificate, CNF hashes), and every stored refutation was rerun with the current solver and checker pipeline: `check_cond.log`, made by `check_cond.py`. The run used stub files for the assumed cells.

**Update 23 Dec, 13:25 UTC:** g10-theory has since proved (25,32)=79 and (26,32)=81 from proved inputs (its commit 45f8c63). The two records above are now a second confirmation; they were made with the same code, so they are not an independent method.
