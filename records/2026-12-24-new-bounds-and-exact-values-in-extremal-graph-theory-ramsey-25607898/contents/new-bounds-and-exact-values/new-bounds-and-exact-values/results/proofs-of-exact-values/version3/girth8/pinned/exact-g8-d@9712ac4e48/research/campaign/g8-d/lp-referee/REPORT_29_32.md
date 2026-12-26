# (29,32) at 108 edges: LP side, coverage and caps PASS

Data: zar `g8-hard/` at cc5039e, with the 72 bounds of `assumes_29_32.csv`. Checked with the audit's `lpcheck2.py`, `capcheck.py`, `closure.py`; the encoder and LP code (`audit.py`, `bounds.py`, `caps.py`, `nbhd_lp.py`, `star_lp.py`, `rooted.py`, `run_rooted.py`) are byte for byte the pinned files.
- 60984 degree pairs, own list: 60979 star certificates, 1 neighbourhood certificate without SAT, 4 with SAT types. No pair without a certificate, no bad certificate, none off the list.
- Class caps of the 4 pairs (22, 20, 17, 10) and 94 root-cap records: all valid. Root caps lean on earlier rows only.
- 74 root types are left to SAT, 100 rows with those that the caps lean on. All are in the ledger as `s VERIFIED UNSAT`, all 100 CNF hashes regenerate.

**Update, 20:10 UTC.** zar's final data (2ea0166) with `minimal_29_32.csv` (71 bounds, without (29,29)): the same check again, same result: 60984 degree pairs, none missing, 100 rows needed, all hashes equal, caps PASS. Second runs: c4star repeated zar's 21 rows (cb69416), zar repeated c4star's 83 (2ea0166). I compared the names with the ledger: all 104 rows, so also the 100 needed ones, are repeated with equal CNF and proof hash.
Inputs that were open when this was written: (26,29) <= 93, (26,30) <= 95, (28,30) <= 100, (29,31) <= 105. The cell counts when they are proved.
