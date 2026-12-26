# The list for version 2: FROZEN at 109 values (23 Dec 2026)

`FREEZE_V2.csv` has one row per value counted as new and unconditional in `../RESULTS.md`: value, witness, proof file, checker, second run and its record, referee report, one-line consequence, status.
`make_freeze.py` writes it and checks every witness graph, every file named, and that no girth-8 derivation uses an unproved or larger cell.

**109 values:** 55 girth 8, 52 girth 10, 1 Zarankiewicz, 1 Ramsey. 31 are one-line consequences of a neighbouring value; 78 needed a proof of their own.

**Frozen** with the owner's agreement on 23 Dec 2026. Values proved later, and the block designs, go into the next version. Build from the commit that contains this line, not from a later state of the branch.

**Before any upload**
- The girth-8 chain is rebuilt from nothing (`g8-chain/chain.py --hashes all`, without `--cache`) at 158 of 182 cells with 0 defects. So far that total comes from a run with cached hashes, which the program itself calls provisional.
- The owner approves the final text and the upload. The freeze is not that approval.

**Second runs.** All 111 rows of the old girth-10 ledger, on which the girth-10 values rest, have now been proved on two computers with equal hashes (104 in `regen_2026-12-23.csv`, 7 in `coordinator-checks/g10_ledger_second_run.csv`).

**R(C4,K_{1,101}) = 112.** The search for earlier sources was repeated and found none. Credit Parsons 1975 for the upper bound and Waddle (Aug 2026) for the method of deleting vertices from ER_11. Call it a new value by a known method.

**Directories needed** (under `research/`)
- `results/`: bipartite-girth8-rect, bipartite-girth10-rect, sat-certification, elementary-bounds, exact-c4-star-101.
- `campaign/`: g8-chain, g8-a, g8-b, g8-c, g8-d, g8-d-hard, g8-e, g8-m14, g8-theory, g8-hard, g8-row24, g10-theory, g10-d, g10-a, g10-c, zar-sweep (without pbd and pbd2), audit, coordinator-checks (without pbd_referee).
- The rest of `campaign/` is working notes.

**Traps**
- `g8-hard/referee_check.py` exits 0 even when it prints `REFEREE FAIL`, and `cake_lpr` exits 0 on failure: read the output (`REFEREE PASS`, `s VERIFIED UNSAT`).
- `.jsonl.gz` certificates must be unpacked first.
- `g8-chain/chain.py` fetches the campaign branches, so it needs the repository, not only an archive.

**Wording.** The girth-8 and girth-10 values can also be read off the published Afzaly-McKay lists if those lists are complete (unrefereed). New are the table by sides and a proof that does not need the lists.
The audit thread's own list program for (18,25), (19,25), (19,27), (20,29) at girth 10 passed 31 controls on known extremal graphs. Two more, for (18,25) and (19,28), were stopped and restarted: write 31, not 33.
Not in the list: f(123) <= 135 (a bound), the block designs, and the values with short hand proofs.
