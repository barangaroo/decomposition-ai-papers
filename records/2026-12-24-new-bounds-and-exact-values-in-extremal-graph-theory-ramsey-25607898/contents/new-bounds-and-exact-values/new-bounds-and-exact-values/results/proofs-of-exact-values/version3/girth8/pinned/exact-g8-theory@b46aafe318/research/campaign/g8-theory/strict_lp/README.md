# LP proofs from strictly proved bounds only

The LP method of thread zar (all pairs of degree sequences, exact integer certificates), run for open cells with g8-d's strict bounds (732d3fb), (22,26) <= 78, (23,25) <= 78, (25,34) <= 102, (26,36) <= 109 and the gains of
`../strict_counts/`; no open cell is assumed. Code: `../order63/lp/`. `strictB.csv`: the list. `runall.py`: the driver; `pair.sh`, `kill.sh`, `aud.sh`: pairs left, SAT steps, exact audit.

| cell | pairs | without certificate | state |
|---|---|---|---|
| **(27,29) <= 96** | 9702 at 97 edges | 0, no SAT | exact audit here: 0 missing, 0 bad, PASS; inputs `27_29/assumes_27_29.csv`, 58 bounds, none open |
| **(27,30) <= 98** | 11550 at 99 edges | 1: rows 3x9 4x18, columns 3x21 4x9 | that pair closed by the audit thread's `liverun.py` (live types in the CNF; 108 steps, 7 CNFs, each `s VERIFIED UNSAT`, 0.6 to 38 s): `27_30/live_*.json.gz`, `liverun_*.csv`. Exact audit of the LP part: PASS with 1 named gap |
| **(28,29) <= 98** | 13552 at 99 edges | 3 | pair 0 (3x15 4x11 5x2) closed by LP steps alone, pair 1 (3x14 4x13 5x1) by live types, both here; pair 2 (3x13 4x15) by g10-c, 21 live-type CNFs, replay PASS (claude/exact-g10-c 4d1fe4e, `g8-m26-29-lp/two_28_29/strict94/`). Exact audit of the LP part: PASS with 3 named gaps |
| **(28,32) <= 105** | 42084 at 106 edges | 1: rows 3x6 4x22, columns 3x22 4x10 | closed by one live-type CNF, 2.7 s, and LP steps. Exact audit of the LP part: PASS with 1 named gap. Uses (26,31) <= 98, (27,29) <= 96, (27,30) <= 98, (28,29) <= 98 from this folder and `../strict_counts/` |
| **(29,30) <= 103** | 40095 at 104 edges | 1: rows 3x12 4x17, columns 3x16 4x14 | closed by live-type CNFs (`29_30/liverun_*.csv`) and LP steps. Exact audit of the LP part: PASS with 1 named gap |
| **(30,31) <= 108** | 113190 at 109 edges | 0, no SAT | exact audit here: 0 missing, 0 bad, PASS (`30_31/`); 68 inputs, none open. Its (30,30) <= 106 follows by deletion from (29,30) <= 103 |
| (29,32) <= 108 | 101202 at 109 edges | 0, no SAT | exact audit PASS (`29_32/`). Table value is 107 |
| (30,30) <= 106 | 88209 at 107 edges | 0, no SAT | exact audit PASS (`30_30/`). Table value is 105 |

g10-c's pair 2 also reads (15,21) <= 53. That cell is not in `status.csv`, because it is no table cell; it is proved by g8-b (`g8-b/REFEREE.md`).
(27,30) uses (27,29) <= 96, and (28,29) uses (27,29) <= 96: without it rows of degree 2 are possible in (28,29) and there are 31339 pairs, as g10-c found.
Replay with the audit thread's `liveown.py` (own LP check in integers, own second encoding, every root type solved again), one thread, on this machine: PASS for the pairs of (27,30), (28,29) (0 and 1), (28,32), (29,30); for the partial cells (28,30) and (29,31) the steps were replayed without solving (`replay_log.txt`). Not done: an outside check of the LP certificates.

(27,29) <= 96 and (27,30) <= 98 are table values that waited for (26,29) <= 93 and (26,30) <= 95. So did (28,29) <= 98 and (28,32) <= 105. An outside check is still missing.
