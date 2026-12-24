# (26,30) at 96 edges: degree pairs

Method and code: thread zar, `research/campaign/g8-hard/` at 88d2be5, unchanged. Everything here is conditional on the bounds in `assumes_26_30.csv`.
- `pairfar_26_30_96.jsonl.gz`: integer Farkas certificates for 4230 of the 4235 degree pairs. `pairs_26_30_96.txt`: the other five (columns 3x24,4x6).
- Pair 0 of that file (rows 5x4,4x10,3x12): closed with `adaptive.py`: final certificate in `farkas_26_30_96.jsonl`, SAT types in `ad_26_30_96.csv` (the rows of that file for
  pairs 1 to 4 are an unfinished attempt).
- Pair 1 (rows 5x3,4x12,3x11): closed the same way (4 types of the degree-5 row with `rootkill.py`, certificate by `cert.py`).
- zar's `audit.py 26 30 96` on these files, 12:35 UTC: 4235 degree pairs, 4232 certificates checked, 0 bad, 3 missing (pairs 2, 3 and 4).
- Pairs 3 (rows 5x1,4x16,3x9) and 4 (rows 4x18,3x8): split by the full arrangement of the six size-4 columns, `../col4/PROOF4.md`: 1242/1242 and 172/172 cases verified by `cake_lpr`
  (`../col4/run_26_30_C.csv`; `runC.py run_26_30_C.csv --check PAIR` regenerates every CNF, 14:22 UTC: all equal). These two pairs therefore have no entry in `farkas_26_30_96.jsonl`, and `audit.py` lists them as missing.
  Pair 4 has a second route, `../col4/PROOF3.md` (12 types and 12 arrangements). **The referee's report on PROOF3 and PROOF4 is pending.**
  Three runs with `rootkill.py`/`run4.py` failed before that: the checker stopped early (largest proof 17 GB); most likely its heap, not confirmed.
- Pair 2 (rows 5x2,4x14,3x10): in progress at g8-b. **ex(26,30) <= 95 is not proved yet.**

`live_1.txt` to `live_4.txt`: root types left for pairs 1 to 4 at 11:50 after LP steps (`live26.py`, which also uses types verified with enc4). For pairs 1, 2, 3 it is enough to refute the
`row 5` types (4, 15 and 5 of them), because a row of degree 5 exists. For pair 4 one type of `../col4` is left: 4.0 4.0 4.0 3.0.
