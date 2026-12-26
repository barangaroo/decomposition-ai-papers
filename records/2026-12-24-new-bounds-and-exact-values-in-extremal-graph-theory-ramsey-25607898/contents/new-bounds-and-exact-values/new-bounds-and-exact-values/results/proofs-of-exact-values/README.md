# Proofs of the exact values new since version 1

The paper proves 118 exact values without the lists of Afzaly and McKay: 61 of ex(m,n;{C4,C6}) (girth at least 8),
55 of ex(m,n;{C4,C6,C8}) (girth at least 10), z(20,37;2,2) = 137 and R(C4,K_{1,101}) = 112. Nine of them are new in version 3:
(25,34), (26,29), (26,30), (26,36), (27,27), (29,32) at girth 8 and (27,31), (27,32), (29,30) at girth 10.

The records also prove the upper bounds of Section 3.5 of the paper: a bipartite graph of girth at least 8 has at most 112 edges on 63
vertices and 115 on 64, and one of girth at least 10 has at most 90 edges on 63 vertices and 92 on 64. The graphs with these numbers of
edges are due to N. Afzaly and B. D. McKay. These four values are not among the 118 and not in `values.csv`. An earlier copy of their
records is at https://doi.org/10.5281/zenodo.25589844.

`values.csv` has one row per value:
the witness graph, the proof record, the rule, the checker, the second run and its record, the review report, and the value it
follows from in one step, if any. Paths in it are relative to `research/campaign/`. For z(20,37;2,2) the column `sat_steps` gives the
size of the whole ledger of Zarankiewicz bounds and its rule names the method of that ledger; the value itself needs no unsatisfiability
proof (Section 3.6 of the paper). `research/campaign/FREEZE_V2.csv` is the list of the 109 values of version 2; its rows are unchanged in `values.csv`.
The script `make_freeze.py` beside it, which wrote that list, reads the girth-8 folders of version 2 and does not run in this archive.

## Layout

- `research/`: the proof records of version 2 as they stood when its list of values was fixed (23 December 2026): the case lists, encoders,
  certificates, ledgers of formula and proof hashes, review reports, and the working notes of each part of the computation.
  The working notes use their own labels; the paper is the reference for the mathematics.
  Many scripts of the records contain paths of the machines where they were written (/home/user/...). In four helper scripts
  that no check here runs, those lines were edited (research/results/sat-certification/bottomup.py and run.py, which now point
  at the results/ folder of this archive, and research/campaign/g8-m26-29/referee/rerun27.py and mutate.sh); every other file
  of research/ is byte for byte as in the commit. The scripts of the records are kept unchanged, so many of them do not refuse
  python -O; among the checks below this holds for g10-a/combo_23_32/check.py, which must be run without -O.
  The programs in replay/ and every checker run by verify_all.sh refuse it (check_cnf_hashes.py and zar-sweep/check.py use
  no assert).
- `version3/girth8/`: the records read by the final run of the master check of the girth-8 table (24 December 2026), which covers all
  61 values, those of version 2 included, and all splits of 63 vertices. `pinned/<branch>@<commit>/` holds one export per version-control commit; `pinned/commits.json`
  lists them. The files are unchanged; folders that the check does not read are left out. `research/` holds the check itself
  (`campaign/g8-chain`) and its small inputs. Each ledger the check relies on is also fixed by its SHA-256 in
  `research/campaign/g8-chain/refereed.csv`; a changed file loses the cells that rest on it. `second_runs/` holds ledgers of second runs
  that the check does not read. The file `inputs.csv` of the cell (31,31) lists 182 bounds; 160 of them fit inside the cell and are its inputs, the others are not used.
- `version3/girth10/`: the records of the girth-10 cells (26,26), (26,29), (27,28), (27,30), (27,31) and (29,30) and of the splits of 63
  vertices (`g10-theory/order63`, `g10-b/order63`), the programs that check them, the ledgers of their second runs and the review reports.
- `version3/order63_graphs/`: one graph of Afzaly and McKay for each pair of part sizes that attains 112, 115, 90 or 92.
- `replay/`: programs that run the checks from this archive (see below).
- `logs/`: the outputs of the runs made for versions 2 and 3.

## Checks (run from this folder; they need python-sat and, for girth 10, networkx and a GNU C++ compiler called `g++`)

| check | command | expected last lines | time |
|---|---|---|---|
| list of the 118 values: rows of version 2 unchanged, every lower-bound graph, every file named, every girth-8 value equal to the bound of the derivation | `python3 replay/list_values.py .` | `118 VALUES CONSISTENT` | seconds |
| girth-8 table from the star bound and deletion, all records (OUTDIR is created if needed) | `python3 replay/chain_pinned.py --out OUTDIR` | `182 of 182 table cells proved (71 of 71 marked new)`, `DEFECTS: 0` | up to 1 h |
| the same, regenerating all 42,826 formulas and comparing their hashes | `python3 replay/chain_pinned.py --hashes all --jobs 8 --out OUTDIR` | the same, without `PROVISIONAL` | about 1 h |
| girth 8, new values: every needed formula occurs in the ledgers of two computers | `python3 replay/g8_second_runs.py .` | `ALL FORMULAS HAVE A SECOND RUN` | 15 s |
| girth-10 configuration cells of version 2 and the ten auxiliary cells: lists, live sets, certificates, formula hashes (independent checker) | `python3 replay/g10_cells.py .` | `ALL GIRTH-10 CELLS PASS (33 cells)` | about 10 min |
| girth-10 cells new in version 3 and their inputs, the same checks; (27,31) by its own checker | `python3 replay/g10_version3.py . --jobs 6` | `ALL NEW GIRTH-10 CELLS PASS (6 cells)` | about 25 min |
| girth 10, the same cells: every refutation occurs in the ledgers of two computers | `python3 replay/g10_second_runs.py .` | `ALL REFUTATIONS HAVE A SECOND RUN` | seconds |
| 63 and 64 vertices: graphs, the derivation of all splits, and the girth-10 cells with their certificates and formula hashes (the girth-8 certificates are in the girth-8 table check above); `--logic` leaves out the last part | `python3 replay/order63.py . --jobs 4` | `ORDER 63 AND 64 CHECKED` | about 1 h; seconds with `--logic` |
| 63 and 64 vertices: every formula has a second run recorded in the ledgers; it prints for how many of them the script compares the hash itself (girth 10: 824 of 1847; the other 1023 rest on the statement of the program that made the second run) | `python3 replay/order63_second_runs.py .` | `ALL FORMULAS HAVE A RECORDED SECOND RUN` | seconds |
| girth-10 cell (23,32) | `cd research/campaign/g10-a/combo_23_32 && python3 check.py ../../g10-theory` | `ALL CASES COVERED` | 30 s |
| girth-10 single refutations: regenerate all 111 formulas | `cd ../bipartite-girth10-rect/certify && python3 check_cnf_hashes.py` | `111 rows, 0 failures` | 2 min |
| none of the values of version 2 needs the girth-10 bound ex(26,26) <= 71, listed among the inputs of some cell records | `python3 replay/g10_without_26_26.py .` | `NOT NEEDED: all 33 cells pass` | 5 min |
| Zarankiewicz ledger up to n = 40 (needs python-sat) | `cd research/campaign/zar-sweep && python3 check.py 40` | `PASS` | 20 s |

z(20,37;2,2) = 137 and R(C4,K_{1,101}) = 112 have their own checkers in `../zarankiewicz-rect/check_z_20_37.py` and
`../exact-c4-star-101/` (`check.py`, `check_embedding.py`, `prior_graphs_check.py`).

On macOS, `chain_pinned.py` makes the worker pools of the girth-8 check fork, as they do by default on Linux; with the macOS default
they cannot start. It changes no file.

The bound ex(26,26) <= 71 at girth 10 has a complete second run (1780 + 6 refutations, equal hashes). The values (27,31), (27,32) and
(29,30), and the input (27,28), use it.

## The Zarankiewicz ledger

`research/campaign/zar-sweep/check.py 40` rebuilds the upper bounds from `certs/` and writes them to `ledger_40.json`. In version 3 the archived
`ledger_40.json` was replaced by this output; the copy archived before came from an older run and had 13 bounds weaker by 1 or 2. The paper uses
none of these cells.

## Words in the logs of the master check

The master check of the girth-8 table (`chain.py`, kept byte for byte as in the proof records) prints labels taken from the proof records:
"refereed" and "referee report" mean that a separate AI agent, not a human reviewer, had checked the record at the stated content
(`research/campaign/g8-chain/refereed.csv`); "thread" means one working session of the AI agents that produced a record;
"coordinator-checks" names a folder of such checks. The logs are kept as the program prints them, so that a rerun reproduces them.

## Runs made for version 3 (logs/)

- `g8_chain_hashes_all_v3.log`: the master check with every formula regenerated, on a second computer (24 December 2026): 42,826 of
  42,826 formulas with their recorded hash, 182 of 182 cells, 71 of the 71 marked new, 0 defects.
- `g10_version3.log`: the girth-10 cells new in version 3 and their inputs, formula hashes included.
- `g10_27_30_second_run.csv`: second run of the two refutations of (27,30).
- `order63_full.log`: the check of the order-63 and order-64 theorems (`replay/order63.py`) in full: lists of cases, live sets,
  certificates, formula hashes and graphs.
- `order63_second_runs.log`: the comparison of the two runs of the order-63 formulas (`replay/order63_second_runs.py`).

## Runs made for version 2 (logs/)


- `g8_chain_hashes_all.log`: the master check as it stood for version 2 with every formula regenerated, on a second computer (24 December 2026): 28,805 of
  28,805 formulas with their recorded hash, 158 of 182 cells, 67 of the 71 marked new, 0 defects. The same total was obtained on
  23 December 2026 on the computer where the records were made.
- `g10_cells.log`: the independent girth-10 checker on the 23 configuration cells of the list and the ten auxiliary cells of Table 6, with formula hashes.
- `g10_ledger_cnf_hashes.log`: all 111 single refutations of girth 10 regenerated with their recorded hashes.
- `g10_without_26_26.log`: the same 33 girth-10 cells pass with ex(26,26) <= 71 removed and all 30 derived entries recomputed.
- `g10_reprove_24_28_second_run.{csv,log}`: second run of the 44 refutations of the auxiliary bound ex(24,28) <= 71 (girth 10):
  44 formulas with their recorded hash, 44 proofs accepted by cake_lpr.

Proofs were checked by cake_lpr as they were produced and are recorded by hash; they are too large to archive.
