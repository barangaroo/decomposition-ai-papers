# Proofs of the exact values new in version 2

Version 2 of the paper proves 109 exact values without the lists of Afzaly and McKay: 55 of ex(m,n;{C4,C6}) (girth at least 8),
52 of ex(m,n;{C4,C6,C8}) (girth at least 10), z(20,37;2,2) = 137 and R(C4,K_{1,101}) = 112. `values.csv` has one row per value:
the witness graph, the proof record, the rule, the checker, the second run and its record, the review report, and the value it
follows from in one step, if any. Paths in it are relative to `research/campaign/`. For z(20,37;2,2) the column `sat_steps` gives the
size of the whole ledger of Zarankiewicz bounds and its rule names the method of that ledger; the value itself needs no unsatisfiability
proof (Section 3.5 of the paper). The docstring of `make_freeze.py` still gives the totals of an earlier state (54 + 52, 30 one-line
consequences); the script asserts the final ones (55 + 52, 19 + 12 = 31). Both files are kept byte for byte as fixed on 23 December 2026.

## Layout

- `research/`: the proof records as they stood when the list of values was fixed (23 December 2026): the case lists, encoders,
  certificates, ledgers of formula and proof hashes, review reports, and the working notes of each part of the computation.
  The working notes use their own labels; the paper is the reference for the mathematics.
  Many scripts of the records contain paths of the machines where they were written (/home/user/...). In four helper scripts
  that no check here runs, those lines were edited (research/results/sat-certification/bottomup.py and run.py, which now point
  at the results/ folder of this archive, and research/campaign/g8-m26-29/referee/rerun27.py and mutate.sh); every other file
  of research/ is byte for byte as in the commit. The scripts of the records are kept unchanged, so many of them do not refuse
  python -O; among the checks below this holds for make_freeze.py and g10-a/combo_23_32/check.py, which must be run without -O.
  The programs in replay/ and every checker run by verify_all.sh refuse it (check_cnf_hashes.py and zar-sweep/check.py use
  no assert).
- `pinned/<branch>@<commit>/`: the girth-8 ledgers exactly as read by the master check of the girth-8 table on 23 December 2026,
  one unchanged export per version-control commit. Each file the check relies on is also fixed by its SHA-256 in
  `research/campaign/g8-chain/refereed.csv`; a changed file loses the cells that rest on it.
- `replay/`: two programs that run the checks from this archive (see below).
- `logs/`: the outputs of the runs made for version 2.

## Checks (run from this folder; they need python-sat and, for girth 10, networkx and a GNU C++ compiler called `g++`)

| check | command | expected last lines | time |
|---|---|---|---|
| list of the 109 values, every witness graph, every file named, every girth-8 derivation well founded | `cd research/campaign && python3 make_freeze.py && cmp FREEZE_V2.csv ../../values.csv` | `total 109` | seconds |
| girth-8 table from the star bound and deletion, all records (OUTDIR is created if needed) | `python3 replay/chain_pinned.py --out OUTDIR` | `158 of 182 table cells proved (67 of 71 marked new)`, `DEFECTS: 0` | about 5 min |
| the same, regenerating all 28,805 formulas and comparing their hashes | `python3 replay/chain_pinned.py --hashes all --jobs 8 --out OUTDIR` | the same, without `PROVISIONAL` | about 1 h |
| girth-10 configuration cells of the list and the ten auxiliary cells of Table 6: lists, live sets, certificates, formula hashes (independent checker) | `python3 replay/g10_cells.py .` | `ALL GIRTH-10 CELLS PASS (33 cells)` | about 10 min |
| girth-10 cell (23,32) | `cd research/campaign/g10-a/combo_23_32 && python3 check.py ../../g10-theory` | `ALL CASES COVERED` | 30 s |
| girth-10 single refutations: regenerate all 111 formulas | `cd ../bipartite-girth10-rect/certify && python3 check_cnf_hashes.py` | `111 rows, 0 failures` | 2 min |
| no value needs the girth-10 bound ex(26,26) <= 71, listed among the inputs of some cell records (the derived entries (26,27) <= 73 and (27,27) <= 75 rest on it) | `python3 replay/g10_without_26_26.py .` | `NOT NEEDED: all 33 cells pass` | 5 min |
| Zarankiewicz ledger up to n = 40 (needs python-sat) | `cd research/campaign/zar-sweep && python3 check.py 40` | `PASS` | 20 s |

z(20,37;2,2) = 137 and R(C4,K_{1,101}) = 112 have their own checkers in `../zarankiewicz-rect/check_z_20_37.py` and
`../exact-c4-star-101/` (`check.py`, `check_embedding.py`, `prior_graphs_check.py`).

On macOS, `chain_pinned.py` makes the worker pools of the girth-8 check fork, as they do by default on Linux; with the macOS default
they cannot start. It changes no file.

## Runs made for version 2 (logs/)

- `g8_chain_hashes_all.log`: the master check with every formula regenerated, on a second computer (24 December 2026): 28,805 of
  28,805 formulas with their recorded hash, 158 of 182 cells, 67 of the 71 marked new, 0 defects. The same total was obtained on
  23 December 2026 on the computer where the records were made.
- `g10_cells.log`: the independent girth-10 checker on the 23 configuration cells of the list and the ten auxiliary cells of Table 6, with formula hashes.
- `g10_ledger_cnf_hashes.log`: all 111 single refutations of girth 10 regenerated with their recorded hashes.
- `g10_without_26_26.log`: the same 33 girth-10 cells pass with ex(26,26) <= 71 removed and all 30 derived entries recomputed.
- `g10_reprove_24_28_second_run.{csv,log}`: second run of the 44 refutations of the auxiliary bound ex(24,28) <= 71 (girth 10):
  44 formulas with their recorded hash, 44 proofs accepted by cake_lpr.

Proofs were checked by cake_lpr as they were produced and are recorded by hash; they are too large to archive.
