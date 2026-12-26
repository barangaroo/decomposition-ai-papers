# Second runs on this thread's machine
- `second_26_29_94.csv` (driver `second_26_29.py`): the 11 SAT root types of pairs 4, 5, 6 of (26,29) at 94 edges, from g8-b `assembly/26_29` (32b69c3, files unchanged at c5f2e6e), encoder `rooted.build` of zar 516ea7f.
  11 of 11 CNF hashes equal, 11 of 11 `s VERIFIED UNSAT`, 11 of 11 proof hashes equal. Longest 784 s, 3.3 GB. The function `chk` of zar's `audit.py`, run on these three pairs only with the bounds of `assumes_26_29.csv`,
  accepts the LP certificates and root caps; they use exactly these 7 + 3 + 1 rows. The cell (26,29) itself is not claimed here: other pairs of it were open.
- `second_27_27_92_4_0.csv`: types 3:3.4 3:3.4 3:4.4 3:4.4 and 3:3.3 3:4.4 3:4.4 3:4.4 of (27,27) at 92 edges, pair 4, rows (audit thread, `maxsat.py`): CNF and proof hashes equal to the audit's ledger. Two more types (3:3.4 3:3.4 3:3.4 4:3.3.4 and
  3:3.4 3:3.4 3:4.4 4:3.3.3) had no answer after about 50 min here and were stopped, because the audit excludes them by LP (`maxties.py`, fa92c4a); a fourth, 3:3.4 3:3.4 4:3.3.3 4:3.3.3, was not started.
- `second_27_31_101.csv`: all 60 SAT rows of zar's (27,31) at 101 edges (`claude/exact-zar` ebe8f6b, `rerun.py` with `minimal_27_31.csv` as the only bounds): 60 of 60 CNF hashes equal, 60 of 60 `s VERIFIED UNSAT`,
  60 of 60 proof hashes equal; 3854 s of solver time, longest 794 s. The hashes are those of zar's ledger, which `rerun.py` compared with the new ones. zar's `audit.py 27 31 101` passes here as well: 111474 degree pairs, 0 missing,
  58 of the 60 rows used. So ex(27,31) <= 100 follows from the bounds in `minimal_27_31.csv`; those bounds are not checked here.
- `second_28_30_101_5.csv`: the last degree pair of (28,30) at 101 edges, g8-c's proof (`claude/exact-g8-c` 76bf2b4, `g8-28-30-l5/maxlive_28_30_101_5.json`), run with g8-c's `repeat.py` and the bounds of `../assumes_28_30.csv`:
  the 42 S and Q steps that were not this thread's own rows (21 S on columns, 21 Q). 42 of 42 CNF hashes equal to the steps file, 42 of 42 `s VERIFIED UNSAT`; longest 387 s. g8-c repeated the other 11 (this thread's rows).
