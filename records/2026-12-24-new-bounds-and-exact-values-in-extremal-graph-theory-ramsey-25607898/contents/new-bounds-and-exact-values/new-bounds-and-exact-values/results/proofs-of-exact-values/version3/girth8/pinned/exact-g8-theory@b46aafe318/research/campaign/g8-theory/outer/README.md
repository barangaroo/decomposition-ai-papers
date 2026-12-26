# ex(26,36) = 109 and ex(25,34) = 102 for {C4,C6}, as implications

Method and code: zar's LP certificates, version of thread g10-c (claude/exact-g10-c f7012a5, `research/campaign/g8-m26-29-lp/`). Same file format as `../lp/`.
| cell | k refuted | degree pairs | LP certificates | SAT steps | exact audit |
|---|---|---|---|---|---|
| (26,36) | 110 | 5482 | 5482 | 0 | pass, 0 missing, 0 bad |
| (25,34) | 103 | 1520 | 1519 | 1 (20 s) | pass, 0 missing, 0 bad |

Inputs: `minimal_26_36.csv` (69 bounds, **without** the open cells (26,29) <= 93 and (26,30) <= 95; only 94, 96 and (26,31) <= 99 are used. An earlier version had 98 for (26,31), which was not proved. The audit thread found that every certificate stays valid with 99, 5482 of 5482; this is its list, `inputs69_26_36.csv`, 8822ef6b) and `assumes_25_34.csv` (63).
The certificates of (26,36) were made again for that weaker list (the first set, with `assumes_26_36.csv`, is in the history at 2b63cb6). Thread g8-d reported all other inputs as proved in its strict chain.
To repeat: put the files next to that code, set G8BOUNDS to
`minimal_26_36.csv` or `assumes_25_34.csv`, run `audit.py 26 36 110`.
Lower bounds: (25,34) >= 102 and (26,36) >= 109: explicit graphs `graph_25_34_102.txt`, `graph_26_36_109.txt`, one step from Afzaly-McKay graphs on 60 and 61 vertices; `check_graphs.py` checks them.
Literature not searched here.
