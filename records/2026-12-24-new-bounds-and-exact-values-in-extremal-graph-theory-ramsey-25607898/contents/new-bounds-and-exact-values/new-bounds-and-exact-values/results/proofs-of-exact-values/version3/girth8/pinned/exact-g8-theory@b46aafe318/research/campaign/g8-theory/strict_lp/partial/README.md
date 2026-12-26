# Paused, 23 Dec 20:30 UTC: LP runs from proved bounds only

`pairfar_*`: LP certificates, `left_*`: pairs without one, `in_*`: bounds used. `liverun_*`: live-type steps for single pairs (audit thread's `liverun.py`; it goes on from the `.json` file). **Exact audits not run yet.**

| cell | pairs | left | state |
|---|---|---|---|
| (29,31) <= 105 (at 106) | 115640 | 2 | pair 0 closed, pair 1 open with 104 live types |
| (28,30) <= 100 (at 101) | 16632 | 6 | pairs 0, 1, 2 closed; 3 (165 live), 5 (191 live) open, 4 not started |

Paused because (26,29) <= 93 is about to be proved, and then these follow from finished implications. To go on: `../live.sh`, `../runall.py`.
