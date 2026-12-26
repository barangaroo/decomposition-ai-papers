# What follows from (24,26) <= 82 (checked 23 Dec, 11:50 UTC)

Start: `strict_bound` of g8-d's `g8-chain/status.csv` (claude/exact-g8-d 46c25e6), plus (24,26) <= 82 from this folder. A cell is listed only if every input is available at that point.
"Audit" = zar's exact `audit.py`, run here with only the inputs shown. LRAT proofs were not re-run. Everything below stands or falls with (24,26) <= 82.

| cell | from | evidence |
|---|---|---|
| (24,27) <= 84 | (23,27)<=82, (24,26)<=82 | `coverage.py` here, 505 pairs |
| (25,26) <= 85, (25,27) <= 87 | (24,26)<=82, (24,27)<=84 | deletion of a vertex on the 25-side |
| (25,28) <= 89 | (24,27)<=84, (25,25)<=83 | audit PASS, 1936 pairs, no SAT (g8-theory `lp/`) |
| (25,29) <= 91 | (23,28)<=84, (24,27)<=84, (24,29)<=89, (25,28)<=89 | audit PASS, 2079 pairs, no SAT (`lp/` here and g8-theory) |
| (25,30) <= 93 | (19,25)<=69, (23,28)<=84, (24,27)<=84, (24,30)<=91, (25,29)<=91 | audit PASS, 2450 pairs, 2 SAT root types (g8-theory) |
| (25,32) <= 98 | (6,11)<=20, (21,26)<=76, (24,30)<=91, (24,32)<=96, (25,30)<=93 | audit PASS, 2526 pairs, no SAT (g8-theory) |
| (25,33) <= 100 | (6,11)<=20, (21,26)<=76, (23,32)<=93, (24,30)<=91, (24,33)<=98, (25,32)<=98 | audit PASS, 2276 pairs, no SAT (g8-theory) |
| (26,26) <= 87 | (25,26)<=85 | **not re-checked here**; refereed at g10-c `g8-m26-29/` (257 cases) |
| (26,27) <= 89 | (23,26)<=80, (24,26)<=82, (24,27)<=84, (26,26)<=87 | audit PASS with g10-c's version of the code, 2310 pairs, 12 SAT root types (g10-c `g8-m26-29-lp/`, 04b84d6) |
| (25,31) <= 96, (26,28) <= 92 | (25,30)<=93; (26,27)<=89 | deletion |

Audited but still waiting for (26,30) <= 95: (26,32) <= 100, 8785 pairs, audit PASS.
