# Second runs done by g10-e

`29_30_at_84.csv`: all 277 refutations of g10-a's record (29,30) at 84 edges (`claude/exact-g10-a` 4f9e7f3, `lowdeg/state_29_30/29_30.json`), solved again
on g10-e's machine with g10-theory's `reprove.py` at 05b9344 (`--tl=6000 --heap=2000 --procs=4`). Each CNF is rebuilt from the record, its sha256 compared, then cadical and cake_lpr.
This shows that the runs are reproducible. It does not test the encoding, the configuration lists or the LP certificate, and (29,30) <= 83 stays conditional on (27,28) <= 76.

`27_31_at_82_pair_2.5-3.16-4.6.jsonl`: the 70 refutations of (27,31) at 82 edges, column profile 2^11 3^20 with row profile 2^5 3^16 4^6, first solved by g8-a
(0704486), solved again on g10-e's machine with `scan/rerun2731.py`. Again a test of reproducibility only.

`27_28_root38002_part1_share3of6.csv`: second run of leaves of root 38002 of (27,28) at 77 edges, with g10-b's `recases.py` (228bc8b8, EXCL=g10-e, share 3/6 of `cases_38002_part1.jsonl`).
868 lines, all solved on g10-e's machine and none first solved here. Columns: line, ok, rc, CNF hash equal, proof hash equal, seconds, verdict. The other lines of the share: c4star (ea019c7f)
and zar-sweep (from 6885 on).

`27_28_root38002_part1_lines2.csv`: 242 more lines of the same case file, taken over from thread zar and run with `relines.py`: n % 6 == 1 from 6487 to 7681 without those first solved here
(139), and n % 6 == 4 up to 5878, first solved by g8-a and open at zar's f2c06b3d (103). All ok, all CNF and proof hashes equal.

`31_32_at_91_entries.csv`: second run of entries of (31,32) at 91 edges (g10-theory eb09613, `order63/rerun512_31_32.json`, with `reprove63.py`): the odd entries 381 to 447 (34, this thread's
share) and 39 extra odd entries from 225 on that were run before the cut with the audit. All ok, all CNF and proof hashes equal. The first run of (31,32) was not finished at that time.

`31_32_root208147_A_g10-e.csv`: second run of 72 leaves of root 208147 of (31,32) at 91 edges, list A of g10-b (97debd07, `order63/leaves208147_A.jsonl`, script `second208147.py`), none first
solved here. All ok, all CNF and proof hashes equal.

`31_32_root208147_C_g10-e.csv`: the same for list C (c5c1987e, `leaves208147_C.jsonl`), 38 leaves, all ok and equal.

`31_32_root208147_D_g10-e.csv`: the same for list D (fca29f9e, `leaves208147_D.jsonl`), 25 leaves, all ok and equal.
