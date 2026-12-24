# (23,31) <= 74 without ex(23,30) = 72

Three cells, each closed by covers alone: no p-distribution survives, so there is no graph search. Every cover is `s VERIFIED UNSAT`.

| step | refutes | needs |
|---|---|---|
| (23,30) <= 73 | 74 edges | (22,27) <= 66, (22,29) <= 69 |
| (23,31) <= 74 | 75 edges | (22,27) <= 66, (22,29) <= 69, (22,31) <= 72, (23,30) <= 73 (row above) |
| (23,29) <= 71 | 72 edges | (22,25) <= 63, (22,27) <= 66, (22,29) <= 69, (23,28) <= 70; not used by the other two |

At 75 edges Lemma 1 only needs ex(23,30) <= 73 to give every column degree >= 2; the exact value 72 is not needed. At 74 edges on (23,30) it needs
ex(23,29) <= 72, which follows from (22,29) <= 69 by one minimum-degree row deletion (73 edges on 23 rows has a row of degree <= 3).

**Status: conditional. Refereed: PASS (`../REFEREE2.md`).** The outside inputs (`inputs.csv`) are values that g10-theory lists as complete; this thread has not checked those proofs.
In `assumes_*.csv` the label "ASSUMED table value" means "taken from `inputs.csv` or an earlier step"; for (23,30) it is the 73 of the
first row, not a table value. (23,30) = 72 itself is not proved here.
