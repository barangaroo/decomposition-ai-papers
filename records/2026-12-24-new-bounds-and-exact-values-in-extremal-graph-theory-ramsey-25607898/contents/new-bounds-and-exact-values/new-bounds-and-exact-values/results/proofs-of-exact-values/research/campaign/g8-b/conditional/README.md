# Conditional implications, girth >= 8, m = 20..25

Each row of `conditional.csv` proves: **if** every bound in `assumes` holds, **then** ex(m,n) <= bound. No row is an unconditional result by itself; it becomes one
when its inputs are proved. `assumes` lists every input used, those of the multi-deletion filter F3 included. The pair list depends on them, so recompute it if
an input is only proved with a larger value.

- Method: `../FILTERS.md` (degree-sequence pairs), `../encode_loc.py`, and `../ball.py` (split of a hard pair by the ball around a root; no row listed so far uses it).
- `pairs_ROWS_COLS_E.csv`: one line per pair D|R, also attempts that were NOT CERTIFIED. A pair counts if it has a `s VERIFIED UNSAT` line.
- Three cells need no SAT: `../counting_only.py`.
- `deletions.csv`: the deletion steps that link the inputs. `external_inputs.txt`: SAT steps they rest on that are not in `conditional.csv`.
- `../audit_conditional.py` rebuilds all of this; output in `audit_log.txt`. `plan_full.txt` is the plan (goals, not facts).
- Only cells listed in `conditional.csv` are claimed. The other `pairs_*`, `balls_*` and `farkas_*` files are **partial** ledgers of unfinished cells. `farkas_*`
  come from `../lp_open.py` with the bounds in `lp_bounds.csv` (table values plus (22,26)<=78 and (23,25)<=78) and have not been audited.
