# Bounds that follow by counting alone from strictly proved bounds

Start: the column `strict_bound` of g8-d's `status.csv` (732d3fb, copy here), and ex(22,26) <= 78, ex(23,25) <= 78, ex(25,34) <= 102, ex(26,36) <= 109. For each cell whose table value was not strictly proved, the profile
enumeration of `../prof.py` (Lemmas in `../README.md` and `../order63/PROFILES.md`, code refereed at 29b493e) was run with these bounds only. For 13 steps **no profile exists at all**: no SAT solver, no LP.
`counts.jsonl`, in order; each line lists every bound it reads.

| cell | bound now | strict bound before | table value |
|---|---|---|---|
| **(26,31)** | **98** | 99 | 98 |
| **(27,33)** | **105** | 106 | 105 |
| **(28,33)** | **108** | 109 | 108 |
| (28,30) | 101 | 102 | 100 |
| (29,30) | 104 | 105 | 103 |
| (30,30) | 107 | 108 | 105 |
| (29,33) | 111 | 112 | 110 |
| (30,32) | 111 | 112 | 110 |
| (31,31) | 111 | 112 | 110 |
| (27,34), (27,35), (28,34) | 107, 109, 111 | - | not table cells |

So the table values of (26,31), (27,33), (28,33) need neither (26,29) <= 93 nor (26,30) <= 95 nor any other open cell.

**Checks.** `../referee/audit.py counts.jsonl --recert 0`: all 13 lines replayed from their recorded inputs alone, 0 profiles each, RESULT CLEAN. That script calls the same `prof.py`; it is not an independent enumeration.
Every recorded input was compared with the strict list plus the lines before it: none is stronger. **Not done:** an outside enumeration with own code. Until then these are results of this thread only.
`count_all.py` repeats the search (about 2 minutes per round on 3 cores).
