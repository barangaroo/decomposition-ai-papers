# (28,30) at 101 edges, line 5 (pair 5) (thread g8-c)

**CLOSED on 23 Dec 2026, 18:13 UTC, by the two-sided largest-root method with live types (`maxlive.py`, proof in `MAXLIVE.md`).** Pair: rows {3:11, 4:17}, columns {3:19, 4:11}.
- 184 steps that empty the list of column types: 32 S and 21 Q (53 CNFs, all `s VERIFIED UNSAT` by cake_lpr) and 131 P (integer LP certificates). Replay: `check` prints PASS (34 s).
- **An implication** from the 62 upper bounds in `minimal_28_30.csv` (g10-c's `assumes_28_30.csv`), among them ex(26,29) <= 93 and ex(27,27) <= 91. It covers this degree pair only; the other pairs of the cell are g8-theory's.
- `cnf_list.csv`: the 53 CNFs with hashes, for the repeat on a second machine. 11 of the 32 S rows were solved by g10-c (`maxsat_28_30_101_5_0.csv`) and repeated here with `repeat.py`: 11 of 11 equal and verified (`repeat_g8c_rows.csv`). The other 42 were solved here and repeated by g10-c (claude/exact-g10-c d2b0b82, `g8-m26-29-lp/second_runs/second_28_30_101_5.csv`): all equal and verified. So all 53 have run on two machines.
- To check: copy `maxlive_28_30_101_5.*` and `maxsat_28_30_101_5_*.csv` into the audit's `lp-referee` folder, `minimal_28_30.csv` into a folder DIR, then there `python3 PATH/maxlive.py . DIR 28 30 101 5 check`.

Everything below is the older split attempt. It is **not used** in this result.

---

# (28,30) at 101 edges, line 5 only (thread g8-c): work in progress

Pair: rows {3:11, 4:17}, columns {3:19, 4:11}. Handed over by g8-theory (`claude/exact-g8-theory` daba434) with 22 refuted root types.
Code: thread zar's method and encoder (option b), copied from `claude/exact-g10-c` `research/campaign/g8-m26-29-lp/`. Only change: `run_rooted.py` reads the `cake_lpr` heap size from CAKEHEAP.
Plan: refute every remaining type of a degree-4 row (31 at the start, each leaves at most 4 columns outside the tree). 17 such rows exist, so an empty class closes the pair. The degree-3 row class was tried first: 5 types refuted, 4 not finished in 600 s.
**A result here is an implication from ex(26,29) <= 93 and ex(27,27) <= 91**, both open at the time of writing, and from table values of smaller cells.
Inputs (`inputs.py`): of the open cells, this line uses (26,29) <= 93 and (27,27) <= 91; it does not use (26,30), (28,28) or (28,29).
`ad_28_30_101.csv` is the shared ledger; rows with pair = 5 after the first 22 of them are from this thread.

(Older text.) The split run was paused at 14:28 UTC for a girth-10 cell and is resumed when cores are free. Resume with `SCR=/tmp/scr28 python3 run_split.py` after copying
`split_log.jsonl` and `split_leaves.csv` to `live/`. Left at the pause: 15 types of a degree-3 row (2579 vectors) and 21 of a degree-4 row (5982 vectors); emptying either class closes it.

Tests of `rooted_full.py` (mode 'r'), `validation_split_log.txt`: 521 planted real graphs are SAT, 8 undecided within the conflict budget, 0 rejected; on 20099 random small pairs (7107 SAT, 12992 UNSAT) it
agrees with `rooted.py`, taken over all column-degree vectors. These pairs use a trivial bounds table, so the deletion cuts are tested only by the planted graphs with m + n < 70. No planted errors were tried.
Still missing: a checker for the split (LP certificates and leaves), a test of mode 'p' with its three deletion cuts, and a referee. Nothing here counts before that.
