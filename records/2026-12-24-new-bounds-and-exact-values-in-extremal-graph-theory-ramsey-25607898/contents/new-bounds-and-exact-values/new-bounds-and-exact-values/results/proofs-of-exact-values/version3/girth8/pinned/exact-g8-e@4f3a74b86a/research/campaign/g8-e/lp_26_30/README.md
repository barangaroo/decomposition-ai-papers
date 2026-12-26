# (26,30) at 96 edges: degree pairs

Method and code: thread zar, `research/campaign/g8-hard/` at 88d2be5, unchanged. Everything here is conditional on the bounds in `assumes_26_30.csv`.
- `pairfar_26_30_96.jsonl.gz`: integer Farkas certificates for 4230 of the 4235 degree pairs. `pairs_26_30_96.txt`: the other five (columns 3x24,4x6).
- Pair 0 of that file (rows 5x4,4x10,3x12): closed with `adaptive.py`: final certificate in `farkas_26_30_96.jsonl`, SAT types in `ad_26_30_96.csv` (the rows of that file for
  pairs 1 to 4 are an unfinished attempt).
- Pair 1 (rows 5x3,4x12,3x11): closed the same way (4 types of the degree-5 row with `rootkill.py`, certificate by `cert.py`).
- zar's `audit.py 26 30 96` on these files, 12:35 UTC: 4235 degree pairs, 4232 certificates checked, 0 bad, 3 missing (pairs 2, 3 and 4).
- Pairs 2 (rows 5x2,4x14,3x10), 3 (5x1,4x16,3x9) and 4 (4x18,3x8): split by the full arrangement of the six size-4 columns, `../col4/PROOF4.md`: 5335/5335, 1242/1242 and 172/172 cases verified by `cake_lpr`
  (`../col4/run_26_30_C2.csv` for pair 2, `../col4/run_26_30_C.csv` for 3 and 4). Referee: `../col4/referee/REPORT_C.md`, no error found. Pair 4 has a second route, `../col4/PROOF3.md`.
- `assemble.py` puts the cell together: zar's audit must find no bad certificate and exactly these three pairs missing, and each of them must have a complete table whose CNFs all regenerate.
  Result, 23 Dec 16:41 UTC (`assemble.log`): **ASSEMBLY PASS**.

**Status, 23 Dec 2026, 19:40 UTC: complete on first runs, not yet confirmed.** ex(26,30) <= 95 follows from the 58 bounds of `assumes_26_30.csv`. 57 of them are in g8-d's strict tables (267da66).
The 58th, ex(26,29) <= 93, now has its own assembly: g8-b, `assembly/26_29/ASSEMBLY_26_29.txt` (claude/exact-g8-b a2496ad), ASSEMBLY PASS: 8547 degree pairs, 0 open, 0 bad certificates, 55 input bounds, all 55 in the strict tables.
Outstanding before either value counts: second runs on another machine (for (26,29): about 2000 cases when that assembly was made; for this cell: the three tables of `runC.py`), the audit's reading of Lemmas D7 and D8 in `../col4/PROOF5.md`
(read so far by g8-b and, D8, by the coordinator: no error), and the entry in g8-d's strict chain. The coordinator's outside review of PROOF4 and PROOF5 (without D6 to D8) found no error.
Three earlier runs with `rootkill.py`/`run4.py` failed: the checker stopped early (largest proof 17 GB); most likely its heap, not confirmed.

`live_1.txt` to `live_4.txt`: root types left for pairs 1 to 4 at 11:50 after LP steps (`live26.py`, which also uses types verified with enc4). For pairs 1, 2, 3 it is enough to refute the
`row 5` types (4, 15 and 5 of them), because a row of degree 5 exists. For pair 4 one type of `../col4` is left: 4.0 4.0 4.0 3.0.
