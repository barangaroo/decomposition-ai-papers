# LP certificates for the 25 row (zar's method)

Method and code: thread zar, `research/campaign/g8-hard/` on `claude/exact-zar` (8993efd); only its programs were run here, with a bounds file that adds
(22,26)<=78 and (23,25)<=78 to the table values (`inputs_all.csv`). **Every cell here is an implication** from smaller cells.

| cell | degree pairs | without LP certificate | SAT-refuted root types used | exact audit | smallest input list found |
|---|---|---|---|---|---|
| (25,28)@90 | 1936 | 0 | 0 | pass | `minimal_25_28.csv` (2 bounds) |
| (25,29)@92 | 2079 | 0 | 0 | pass | `minimal_25_29.csv` (4 bounds) |
| (25,30)@94 | 2450 | 1, closed by adaptive.py | 2 | pass | `minimal_25_30.csv` (5 bounds) |
| (25,32)@99 | 2526 | 0 | 0 | pass | `minimal_25_32.csv` (5 bounds) |
| (25,33)@101 | 2276 | 0 | 0 | pass | `minimal_25_33.csv` (6 bounds) |

To repeat: unzip `pairfar_*`, put the files of a cell next to zar's code and run `G8BOUNDS=<bounds file> python3 audit.py 25 29 92`. The audit is exact integer
arithmetic; for (25,30) it also regenerates the CNF hashes, while the LRAT proofs were checked by cake_lpr when made and not kept.
