# (28,28) at 97 edges and (27,31) at 101 edges

**(28,28) <= 96: PASS.** Data: g10-c `g8-m26-29-lp/` (47efe8c), `pairfar_28_28_97.jsonl`, with only the inputs (24,27) <= 84 and (27,27) <= 91. The audit thread's `lpcheck2.py` (own rows, own lists) was run by me on exactly these two inputs: 10201 degree
pairs, 10201 valid star certificates, no pair without a certificate, no certificate off the list, no SAT step. The audit thread's own run (its `REPORT.md`) used the longer input list and agrees. Both inputs are proved in the strict derivation.

**(27,31) <= 100: PASS.** Data: zar `g8-hard/` (ebe8f6b), inputs `minimal_27_31.csv` (58 bounds).
- LP certificates, coverage of the 111474 degree pairs, 60 root caps: audit thread, `audit/lp-referee/REPORT.md`, section "(27,31) at 101 edges".
- Encoder and LP code (`audit.py`, `bounds.py`, `caps.py`, `nbhd_lp.py`, `star_lp.py`, `rooted.py`, `run_rooted.py`): byte for byte the files already pinned for (26,34).
- SAT steps: 60 rows, 58 of them used. Second run by g10-c (67ddf36, `second_runs/second_27_31_101.csv`): I compared the two ledgers, 60 of 60 CNF hashes, proof hashes and verdicts are equal, and 54 of the 60 running times differ, so it is a separate run.
