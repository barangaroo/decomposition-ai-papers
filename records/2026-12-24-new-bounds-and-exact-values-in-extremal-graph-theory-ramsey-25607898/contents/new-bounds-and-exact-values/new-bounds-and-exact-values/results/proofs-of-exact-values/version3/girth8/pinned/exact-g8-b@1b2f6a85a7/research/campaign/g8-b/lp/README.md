# LP certificates (method and code of thread zar, claude/exact-zar 88d2be5, research/campaign/g8-hard)

Implications only: the cell holds **if** the bounds in `minimal_M_N.csv` hold.
| cell | needs | proof |
|---|---|---|
| (25,29) <= 91 | (23,28)<=84, (24,27)<=84, (24,29)<=89, (25,28)<=89 | 2079 integer Farkas certificates, no SAT |
| (25,25) <= 83 | (22,23)<=72, (22,24)<=74, (23,25)<=78 | 900 certificates; one pair also uses 7 root types refuted with cake_lpr |

Both pass zar's `audit.py` (exact, CNF hashes included) and `referee_check.py` (separate code). g8-d refereed both: PASS (claude/exact-g8-d 4280b4c, `lp-referee/REPORT.md`).
To repeat: copy these files into a checkout of g8-hard and run `G8BOUNDS=<minimal file> python3 audit.py 25 29 92` (or `25 25 84`).

## Cells with mixed routes (`certified_mixed.csv`)

`coverage.py` enumerates every degree pair, gives each one route, and re-checks LP certificates and CNF hashes. `coverage_M_N_E.csv` lists pair, route, file, line.
| cell | needs | routes |
|---|---|---|
| (23,27) <= 82 | (19,25)<=69, (21,26)<=76, (22,24)<=74, (22,25)<=76, (22,26)<=78, (23,26)<=80 | 617 LP, 3 pair CNFs, 1 adaptive, 1 plain pair CNF by g8-d (`plain_g8d_23_27_83.csv`, from 58184ec) |
| (23,28) <= 84 | (19,25)<=69, (21,26)<=76, (22,26)<=78, (23,27)<=82 | 521 LP, 5 pair CNFs, 1 adaptive, 1 adaptive using a root type refuted by g8-e |
| (24,27) <= 84 | (23,27)<=82, (24,26)<=82 | 501 LP, 3 adaptive, 1 pair refuted by g8-e (`col4`, encoder refereed at 78ef1a5) |

`lemma_types_*.csv` and `lemma_pairs_*.csv` name what comes from g8-e. **`coverage.py` does not check those sources**: the evidence is on claude/exact-g8-e. zar's `audit.py`
fails on (23,28) and (24,27) for that reason. The `ad_*.csv` files hold only this thread's own cake_lpr results.
To repeat: `ZAR=<g8-hard checkout> G8BOUNDS=$PWD/minimal_23_28.csv python3 coverage.py 23 28 85` (needs ortools and scipy only for zar's imports).

**(24,26) <= 82**: all 3080 pairs covered (`coverage_24_26_83.csv`), 0 bad records. 3068 LP certificates; 11 adaptive (lines 0-5 here, 6-10 by g8-theory, claude/exact-g8-theory
8330c5a); 1 pair refuted by g8-e (line 11, `col4`, claude/exact-g8-e 8e9ee4c, encoder refereed at 78ef1a5). Inputs: the 46 bounds in `assumes_24_26.csv`. The root-type CNFs were built
with those bounds, so they need this list until a smaller one is computed. Line numbers are 0-based in `pairs_24_26_83.txt`.
