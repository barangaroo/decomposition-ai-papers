# Second referee report (part 1: 89872b9; part 2 at the end: the frozen version c84b769): later parts of `g8-chain/chain.py` (claude/exact-g8-d, 89872b9)

Scope: pins (`refereed.csv`), hash cache, claim rule, ball splits, g8-hard adapter. Every attack was real damage on copies, run through the script's own `main()`
(`attack2.py`) or adapter (`attack3.py`); output in `attack2_log.txt`. In `attack2.py` the pass over the table is stubbed, so its "182 of 182" lines mean nothing.

**Verdict: PASS for the adapters, the pins and the claim rule. FAIL for `--cache`: it can report a hash as matching when it no longer does.**
I found no sign that today's total, 124 of 182 (51 new), is wrong: a fresh run without cache and without `--hashes` gives the same 124 and 51 with 0 defects.
Quote it from one `--hashes all` run **without** `--cache`, or with a new cache file.

## Can a cell be counted wrongly?
| question | attack | result |
|---|---|---|
| missing case | ball set with the last ball missing, one ball repeated, one index too many, first ball replaced | not counted |
| missing case | g8-hard: a Farkas certificate or a SAT row deleted | defect |
| unproved input | g8-hard: an assumption weakened by 1, or deleted from the list | defect |
| invented rows | complete ball set with random hashes | not refereed; every hash fails under `--hashes all` |
| invented file | complete type file for (18,23) in g8-b's folder, not in its certified.csv | not used (fixed since report 1) |
| file altered after its pin | one empty line added to a pinned file | loses "refereed" at once |
| **stale cache, encoder changed** | `encode_type.py`, which `encode_loc.py` imports, broken on purpose | **"1 of 1 match", 0 defects, still refereed**. Without cache: 0 of 1 |
| **stale cache, row changed** | profiles of two g8-theory cases exchanged under the same hashes | **"3 of 3 match", 0 defects**. Without cache: 1 of 3. The pin does notice this one |
| **referee report missing** | `--pin` without `--by` | **counted as refereed with an empty referee field** |

## Fixes
1. **Imported helper files are neither pinned nor in the cache key** (`imports.py` lists them). It matters for `g8-chain/encode_type.py`, used by all pair ledgers: `encode_loc.py` takes `build`
   and `parse` from it. Also unlisted: g8-c `run_level.py`, g8-e `validate.py`, `validate2.py`, g8-a `lb.py`, which I did not examine for effect on a case list. Add every imported local file to `files`.
   Today `g8-chain/encode_type.py` equals the pinned g8-b file byte for byte. A cached entry made with that same content is still valid, so I see no effect on the current count.
2. **g8-theory cache keys use the line and profile number, not the content.** Put the hash of the line into the key.
3. **Refuse a pin without a referee**, both in `--pin` and in `set_ref`. No pin in the present file has an empty field.
4. The "all" line prints without PROVISIONAL after a full hash run although it contains unrefereed rows. Label it "not refereed".

## Do the named reports cover the pinned rows?
Read against `refereed.csv`; I did not repeat their work. They cover them, at different depth:
- g8-theory lines 1-48: all 280 proofs rerun and all lists re-enumerated. Lines 49-59 have no CNF, only counting.
- g8-e (17,25) and (19,22): method and case lists refereed, then 105 of the 2152 rows re-solved. g8-c `raw/`: 175 rows. These are **samples**; report 1's objection to (19,22) is met to that extent.
- The two pair ledgers: rows reproduced by both threads with equal proof hashes. The encoder is the same file, so this confirms the records, not the encoder.
- g8-theory `penc.py`: its last change was read by g8-d itself, not by a separate agent (said to be one docstring word).
- g8-hard: at the present branch head `audit.py`, `bounds.py` and `referee_check.py` no longer match their pins, so (23,32) is not refereed right now. The strict total is 124 all the same.

## Not done
No `--hashes all` run, no `cake_lpr` rerun, no review of the proofs behind `ball.py`, g8-hard or `penc.py`.


# Part 2: the frozen version c84b769 (`.audited` cache, minimal inputs for g8-hard, `hard.csv`)

Own attacks, written before opening the thread's `selftest.py` additions or `selftest_hard.py`: `attack4.py` (g8-hard), `attack5.py` (hard.csv), logs next to them. The two `--cache` attacks of part 1 were
repeated on this version and **still succeed**.

**Can `.audited` keep a PASS after the folder, `audit.py` or the minimal bounds file changed? No.** I traced every file `audit.py` opens (12). All are in the key, and changing any one of them forces a new run.

**But the key does not contain the cell or the bound**, and this can be used:
| attack | result |
|---|---|
| (23,32) files copied under the names of the open cell (26,29), warm cache | **accepted as ex(26,29) <= 93, `audit.py` not run** |
| the same as a proof of the FALSE bound ex(23,32) <= 92 | **accepted by the adapter**; the later check against known graphs should catch this one |
| the same with the cache off, as under `--hashes all` without `--cache` | caught |
| **input file with an extra column `ex`** | **accepted, cache on or off**: `bounds.py` reads `ex` first, the adapter reports `ex_at_most`. The audit used ex(23,31) <= 92, chain.py was told <= 97 was enough |
| one input weakened by 1 in `ex_at_most` | caught |
| `audit.py` replaced by a script that always passes | accepted; only the pin can stop this |
| hard.csv: other edge number, transposed pair, cell order exchanged, timeout, hash of the empty file | caught |
| hard.csv: right pair with an invented hash | not refereed, and the hash fails when regenerated |

**Effect today: none on the strict total.** No g8-hard file is pinned at c84b769, and neither published `minimal_*.csv` has a column `ex`. Both holes must be closed before g8-hard is pinned.

Fixes: put m, n and the bound into the `.audited` key; make `bounds.py` and the adapter read the same column, and reject an input file whose header is not exactly `m,n,ex_at_most`.
The fixes of part 1 (imported helpers in `files`, line content in the g8-theory cache key, no pin without a referee) are still open.

Not tested: transposition in a square cell with hard.csv, because the (21,21) ledger I used has no pair with D different from R. The LP model behind the Farkas certificates (`nbhd_lp.py`, `star_lp.py`) was not reviewed.

# Addendum: the last change of g8-theory `penc.py` (8036589 -> d0ffc87)

Read separately, as asked by the coordinator. **One character changes, in the module docstring: "Lemma 6" becomes "Lemma 5".** The syntax trees without docstrings are identical, and the
file reads neither its docstring nor its own source, so no CNF can change. The two hashes in `refereed.csv` (b8e441b1..., 9e0d9b2d...) are these two versions. The pin is justified.
This covers the change only. I did not review the encoder.

# Part 3: the fixes at 6b23da0

| item | result |
|---|---|
| 1. encoder's imported file changed, warm cache | **fixed**: cache misses, 0 of 1 match, defect, no longer refereed |
| 2. g8-theory row changed, warm cache | **fixed**: 1 of 3 match, 2 defects, as without a cache |
| 3. `--pin` without `--by` | **fixed**: refused, file stays unrefereed. By reading: an existing pin with an empty referee field is ignored too |
| 4. label | **fixed**: a run with `--cache` is PROVISIONAL, and "all" says NOT ALL REFEREED |
| A, B. `.audited` key, `ex` / `ex_at_most` clash | **not in this commit** |
| **5. new attack (`attack6.py`)** | **succeeds** |

**New hole.** The import closure starts from the files an adapter lists. The g8-m26-29 adapter takes its case list from `run_root.py`, called from a code string, and does not list that file. With the
cases file, `shapes.py` and `encode_root.py` pinned, I removed 60 of the 257 verified cases of (26,26) and changed `run_root.py` to leave them out: **accepted, "197 cases", REFEREED, 0 defects**. With the real
generator the same damage is a defect. Nothing of g8-m26-29 is pinned at 6b23da0, so no total is affected, but the thread's newest commit has a certified.csv. Fix: list `run_root.py`. I checked
the code strings of the other adapters (g8-a, g8-c, g8-e, g8-theory, balls): the modules they import are listed.

**The five helper pins are justified.**
| file | checked |
|---|---|
| g8-chain/encode_type.py | same sha256 as g8-b's file at 9b0ab4d, which g8-b/REFEREE.md covers |
| g8-a/lb.py | one version in the thread's history; used only in `driver.auto` (raising lower bounds), which `audit.py` does not call |
| g8-c/run_level.py | one version; read in g8-c/REFEREE.md. chain.py takes only the constant TRIV from `run_raw.py`, which takes paths and the file hash function from it |
| g8-e/validate.py, validate2.py | one version each, the one at the report's commit; `check.py` uses them only in the witness test, not for the case list. The report does not name them, so the pin rests on that, not on a review |

# Part 4: the fixes at fb963fe

Holes A and B are **closed**. Logs: `attack4_log_fb963fe.txt`, `attack6_log_fb963fe.txt`.
| attack | now |
|---|---|
| (23,32) files renamed as a proof of (26,29) | refused: input file of another cell |
| the same as a proof of the false bound (23,32) <= 92, warm cache | `audit.py` is run again and fails |
| extra column `ex` | refused: header must be m,n,ex_at_most |
| any of the 12 files changed; one input weakened | new run, or defect, as before |
| **`run_root.py` shortened, 60 of 257 cases of (26,26) missing** | **still accepted as REFEREED** (reported after this fix was made) |

So the g8-m26-29 adapter is the only hole I know of that is still open. The five helper pins are justified (part 3).

# Part 5: recorded file sets at 7a0a089

**Verdict: PASS for today's ledgers.** The g8-m26-29 hole is closed: `run_root.py` is now among the needed files. All ten g8-hard attacks give the same results as at fb963fe. The recorded-file idea is right, because it
replaces lists written by hand. Two constructed attacks still get through (`attack7.py`, `attack7_log.txt`). **No current ledger has either pattern**, so no total is affected.

| attack (60 of 257 cases missing, all files the adapter asks for pinned) | result |
|---|---|
| generator shortened in place | not refereed |
| **generator replaced by a symbolic link to a file outside `research/`** | **REFEREED**. The hook resolves the link, then drops the path because it lies outside. Fix: record the path as opened as well as the resolved one, or refuse links. There is no symbolic link under `research/` on any of the eight branches |
| **generator that takes its list from a file named `conditional.csv`, then that file shortened** | **REFEREED**. The exemption goes by file name for every reader. Fix: exempt only the two files the adapter itself opens for the claim test, not what child processes open. I found no generator that reads such a file |
| generator that reads through `cat` | my test did not work as built, so it shows nothing. The hook cannot see such a read by design, as g8-d says |

**The exemption of g8-hard's `certified.csv`:** by reading and by the earlier attacks it can only choose among pinned files. A changed bound looks for other file names, and an input file of another cell or with another header is refused.

**Pin of `certified_upper_derived.csv`: confirmed.** Its seven values, (9,16), (10,15), (11,14), (11,15), (12,15), (12,16) and (13,15), are all in my own re-proved list. g8-a's replay also declares the bounds it uses, and chain.py tests those against proved values.

`refereed_counts.csv` was read, not verified against the reports. A ledger without an entry ("not stated") gets no count test.

# Part 6: 89ccd67

Both attacks of part 5 are **blocked** (`attack7_log_89ccd67.txt`): the linked generator and the shortened `conditional.csv` are now listed as unpinned files, so the row is not refereed. By reading only: a child process that
starts a non-Python program is recorded as `PROGRAM ...` and can never be pinned; my test 4 still does not exercise this. **I know of no open hole.** The g8-hard attacks were last run at 7a0a089.
