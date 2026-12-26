# (28,29) at 99 edges, pair 2 (rows 3x13,4x15; columns 3x17,4x12), with (26,29) <= 94 in place of 93
**Closed.** `live_28_29_99_2.json.gz`: 114 steps, 93 LP steps P and 21 steps R of `../../livegen.py` (CNF with live types; proof in `../../LIVEGEN.md`, refereed by the audit thread). All 21 CNFs `s VERIFIED UNSAT` (`live_28_29_99_2.csv`).
Bounds: `bounds/minimal_28_29.csv` = `../bounds/minimal_28_29.csv` with the single change (26,29) <= 93 -> 94 (proved). The other 57 bounds are as before (reported pinned in the strict chain).
Replay: `python3 ../../livegen.py AUD bounds 28 29 99 2 check` (after `gunzip -k`), AUD = a folder with the audit's lp-referee programs and `gaps_28_29_99.json` (copy here).
For the whole cell with strictly proved bounds, the other 13551 degree pairs come from g8-theory (claude/exact-g8-theory f8100769, `research/campaign/g8-theory/strict_lp/28_29/`): LP certificates, pair 0 by LP steps, pair 1 by the audit's liverun.py.
g8-theory's pair list uses also (27,29) <= 96, which removes rows of degree 2 (31339 -> 13552 pairs). The proof here uses only the file in `bounds/`, so it holds a fortiori.
