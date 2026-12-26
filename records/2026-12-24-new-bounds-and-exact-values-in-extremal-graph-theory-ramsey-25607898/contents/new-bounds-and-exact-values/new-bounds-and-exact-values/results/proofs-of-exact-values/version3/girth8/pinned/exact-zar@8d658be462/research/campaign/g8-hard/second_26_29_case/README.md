# Second run of g8-c's case proof for (26,29)@94

`rep_case.py` replays all steps of one degree pair with g8-c's own check (LP certificates in integers, every CNF regenerated and compared), writes each CNF to disk and solves it again with cadical --lrat and `cake_lpr`.
Program and proof files: `g8-26-29-case/` of claude/exact-g8-c at dede168, `audit/` of claude/exact-audit at 17ec7d8. It confirms the runs and the replay, not g8-c's encoder.

- `second_pair2.csv`: pair 2 (rows 3x11,4x14,5x1), 118 CNFs. Columns: file; side; type; k; CNF sha256; equal to the ledger; proof sha256; equal; verdict; seconds.
  Result, 23 Dec 2026: replay 30 of 30 cases PASS; 118 of 118 `s VERIFIED UNSAT`, all CNF and proof hashes equal.
- Pair 3 is solved again by the audit thread. Pairs 1 and 0 follow when g8-c has closed them.
