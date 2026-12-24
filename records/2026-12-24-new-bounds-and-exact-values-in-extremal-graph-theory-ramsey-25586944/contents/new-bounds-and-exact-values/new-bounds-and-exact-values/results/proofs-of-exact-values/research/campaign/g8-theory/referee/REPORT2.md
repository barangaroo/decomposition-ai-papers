# Referee report 2: implied.py and discharge.py (commit b0d8fd7), and the first 59 lines of the clean run

## Verdict
**Sound. No unrecorded bound, no circularity, no table value counted as proved, no missing case.** I found no error that affects a result.
`discharge.py` trusts its input files, so its output is only as good as an audit of the implications file: run `audit.py` on the final file.
This covers a snapshot of 59 lines (clean.jsonl, 23 Dec, still growing). It relies on `prof.py`/`penc.py` being sound (REPORT.md):
audit.py calls them for the case list and the CNFs, so an error in them would not be seen here.

## Points checked by reading
| question | result |
|---|---|
| Reads through caches | OK. `Rec` is created per job. `TreeSets.memo` and the caches in `profiles` live inside one call; `joint` is a global cache but takes no U; `climb._cache/_B` is not used by implied.py. `Bounds` reads other cells internally, but only the returned value enters the proof, and that is recorded. |
| Reads in workers, plan, splits, timed-out CNFs | OK. Each returns `U.used`, merged before the verdict is looked at. `plan` records the reads of all configurations, so lines may list more than needed (harmless). A failed configuration writes nothing. |
| Several k for one cell | OK. Every step is a full proof by itself: U(m,n) of the cell is never read (the replay would raise). The k+1 step and the upper deletion bound only choose where to start. |
| More than k edges | OK. Such a graph contains a subgraph with exactly k edges and girth >= 8, and the assumptions concern all graphs of the smaller sizes. |
| Equal m+n | OK. The table is entered only for a+b < m+n, and every query has smaller m+n (enforced in the replay). |
| Monotonicity | OK. A line is a statement about ex: the proof uses only ex(a,b) <= v. From ex <= U_proved <= v the premise holds. No monotonicity of the method in U is needed. |
| Table values | OK. In discharge.py the table is used for printing and for the check "bound >= table", not in U. In implied.py it supplies recorded assumptions and the stopping rule. |
| Zero profiles | `ok` is true for an empty list. That is right for a counting refutation (33 of 59 lines; all recomputed as empty), but discharge.py cannot tell it from lost entries. |

## Replay (audit.py)
U = recorded assumptions only; any other query raises.
- 59 of 59 lines pass: 275 profiles, 14 of them split, 280 CNFs. Every profile, or every row split, has exactly one `s VERIFIED UNSAT` entry.
- 280 of 280 CNF hashes match. No assumption is below a table value. No duplicate (m,n,ub).
- 40 random CNFs of the 253 with seconds < 10 were certified again: 40 verified, 40 identical proof hashes. The 27 slower ones were not re-run.
- `audit_mut.py`: all 11 tampered lines are rejected (deleted or doubled entries, changed verdict, ub - 1, assumption at equal m+n).
  In three small lines (195 assumptions) deleting one assumption is rejected in 166 cases; in the other 29 the value is not needed.

## Discharge
Own version: one pass by m+n, elementary bounds, deletion written as floor(m ex(m-1,n)/(m-1)), only audited lines. It fires 49 of 59 lines and
agrees with discharge.py on every cell with m+n <= 62. The upper bound equals the table value in 122 of 182 table cells (8 of them by
elementary bounds alone). Targets reached: (22,24) (21,26) (22,25) (21,28) (21,29) (21,30). Not fired: 10 lines, whose assumptions are still open.
"Proved" here means the upper bound; the lower bounds (witness graphs) were not checked.

## Weaknesses, none affecting the current result
1. discharge.py checks only verdict strings. With all entries of the (17,25) line deleted it still fires 49 lines and reports the same targets. Store the number
   of profiles and splits in each line and compare, or require a clean audit.py run.
2. The first argument of discharge.py is trusted without any check. With interim_ledger.jsonl and no implications it prints the same 6
   "unconditional" targets, although that ledger has stale hashes (REPORT.md). For the final claim give it an EMPTY ledger, and say so in README.
3. "proved as implications only" ignores `ok`, and it uses table values. It is a progress display, not a result.
4. The safety checks are `assert`s and vanish under `python -O`. Use explicit raises.
5. An exception in a cell's thread only prints a traceback. The cell is then missing, which is safe but easy to overlook.
6. Lines do not store the code commit. audit.py makes up for this by rebuilding the CNFs.

## Rerun on the final file
`TMP2=<scratch dir> taskset -c 3 python3 audit.py FILE --recert 40` (add `--budget 80` for short resumable steps; repeat while the exit code is 2).
Exit code 0 and `RESULT CLEAN` are required. The 59 lines took about 100 s without certification.
