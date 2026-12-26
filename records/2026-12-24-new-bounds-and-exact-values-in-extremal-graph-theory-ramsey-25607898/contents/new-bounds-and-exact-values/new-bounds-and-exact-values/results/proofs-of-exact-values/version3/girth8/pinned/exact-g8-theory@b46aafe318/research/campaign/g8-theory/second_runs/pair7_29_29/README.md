# Second runs of (29,29) at 101 edges, pair 7: count by machine, 23 Dec 2026, 21:25 UTC. COMPLETE: 69 of 69

The proof (g10-a 8158b949) has 69 CNFs: 43 of the base, 26 split cases (types B and D). "First machine" is taken from the git history: the branch on which the row appeared first.

| CNFs | first machine | second machine | state |
|---|---|---|---|
| base, 34 | c4star | g10-a 91de628e `second_base.csv` | all equal |
| base, 6 (k = 1, 1, 2, 3, 4, 5) | g10-a | c4star a87c34dc `second_run_BD/` | all equal |
| base, k = 45, row 3:3.3 4:3.3.3 4:3.3.3 4:3.3.4 | g10-a | **here**, `second_base_g8theory.csv` | equal |
| base, k = 7, row 3:3.4 3:3.4 3:4.4 4:3.4.4 | g10-a | c4star 25271bd2 | equal |
| base, k = 51, row 3:4.4 4:3.4.4 4:3.4.4 | zar | g10-a 549f6736 | equal |
| B, 13 | g10-a, g10-c | c4star a87c34dc | all equal |
| D, 12 | g10-a, g10-c | c4star a87c34dc | all equal |
| D, case 10 | g10-c | c4star 25271bd2 | equal |

"Equal": CNF and proof sha256 as in the first run, `s VERIFIED UNSAT`; compared here from the files. g10-a's `second_base.csv` also holds k = 45, but g10-a had solved that row first itself, so that is no second machine; no thread had it on its list.
The first row of the file (k = 45, row 3:3.3 3:3.4 4:3.3.4 4:3.4.4) is an extra. The rebuild used g10-a's `second_run.py` and the `livegen_s.py` of `subv/pair7/`.
