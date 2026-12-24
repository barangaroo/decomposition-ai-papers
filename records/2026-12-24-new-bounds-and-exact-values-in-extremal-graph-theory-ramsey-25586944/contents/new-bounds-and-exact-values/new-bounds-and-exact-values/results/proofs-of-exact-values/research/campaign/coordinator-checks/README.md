# Coordinator checks (23 Dec 2026)

Re-runs made on a separate machine from the threads, before a result was counted in `RESULTS.md`.

- `g8_theory_replay.py` (run in `research/campaign`: `python3 -I coordinator-checks/g8_theory_replay.py g8-theory/implications.jsonl`): own replay of the girth-8
  implication chain from the star bound and minimum-degree deletion only. 122 of the 182 table cells follow, no bound falls below a known graph.
- `g8_theory_reprove.py` (run in `research/campaign/g8-theory`, reads the first 48 lines there were at the time): recomputes every profile list and row split using ONLY
  the recorded assumptions, rebuilds every CNF, and proves it again with CaDiCaL and cake_lpr. Result in `g8_theory_reprove.log`: 48 lines, 280 proofs, all
  `s VERIFIED UNSAT`, all CNF and proof hashes equal, all covers complete.
- `g8_pairs_recheck.py` (paths point to the scratch copy it was run on): recomputes the degree-pair lists of the 11 cells (20,21) to (22,25) from proved bounds and re-proves all 63 pairs. All verified
  with equal hashes. This is a second method for (22,24)=74 and (22,25)=76.
- `g10_theory_replay.py` (run in `research/campaign/g10-theory`): replays the order in which the 45 girth-10 cells depend on each other, from the certified ledger only.
- `g10_theory_reprove.py` (run in the same folder: `python3 ../coordinator-checks/g10_theory_reprove.py 22_22 21_25`): rebuilds every CNF of a cell from the stored elimination
  order, compares the hash, proves it again and has cake_lpr check the proof. Result in `g10_theory_reprove.log`. The thread's `referee_check.py` was also run
  on all 45 cells: every enumeration and every final Farkas certificate agrees. The 44 SAT steps of (24,28), which none of the ten new values uses, were not re-proved here; the cells missing from the log have none.
- `g8_rooted_reprove.py` and `.log` (run in a folder of the degree-pair method, `g8-hard` or `g8-d-hard`): rebuilds the SAT steps with only the minimised inputs, proves them again and compares CNF and
  proof hashes. (23,26): 593 of 593; (23,25): 71 of 71; (25,25): 7 of 7; (22,26): 6 of 6, and all 58 pairs of its older proof. No failure.
- `g8_rooted_reprove_2.log`: the same for (23,27), (23,28), (23,32) and the implications (24,29), (24,30), (25,30). `r23_28_own_model.py`: own model (lines as triples, cubes up to isomorphism, no ordering
  clauses) for the one root type of (23,28) that g8-e refuted with its joins encoding: 3,469 of 3,469 cubes verified by cake_lpr. It has absolute paths of the machine it ran on.
- `zar_hand_proofs.md`: hand proofs that took five Zarankiewicz values out of the count. A second reader confirmed all five, two after one-line repairs: in (26,33) blocks of size 1 must be
  excluded (one of them forces u < 0), and in (29,34), step (4), the four other points may also split 4+1, where the point x is unique.
- `zar_hand_proofs_2.md`, `hand_checks/`: hand proofs of (26,32) and (20,32) with the second reader's repairs and programs.
- `pbd22_33_own_encoding.py` and `.log` (reads `../zar-sweep/pbd2/configurations_11_3.json`): own encoding of the 31 completions behind "no pairwise balanced design on 22 points with 33 blocks of size 4
  and the rest of size 3". 31 of 31 verified by cake_lpr; a control instance that must be satisfiable is. The completeness of the list of 31 configurations was checked with the thread's `check_list.py` only.
- `g8_unlock_ranking.py`: planning aid only, ranks open girth-8 refutations by how many table values they would settle. Not a proof.

The generators (`prof.py`, `penc.py`, `pairs.py`, `encode_loc.py`) are the threads' own; they were attacked separately by reviewers (see `../g8-d/theory-referee/`,
`../g8-theory/referee/`). The lemmas are paper proofs, not formalised.
- `split_review.md`: outside review of `g10-theory/split.py` (case split of one root). Sound for graphs; three defects in the stored record must be fixed before a split root counts.
- `col4_review.md`: outside review of g8-e's `enc4.py` and `enc42.py` (pass; all 9 refutations of the (24,27) pair solved again).
- `g10_theory_reprove_2.log`: all refutations of (23,30), (24,30) (both proofs), (24,32) and (25,30) at girth 10 proved again here; no difference.
- `g10_ledger_reprove.py`: second run of all 111 rows of the old girth-10 ledger, on which every later girth-10 proof rests. 104 rows were repeated on another computer on 23 Dec (`results/bipartite-girth10-rect/certify/regen_2026-12-23.csv`, all hashes equal); the other 7 were repeated by the c4star thread on its own computer (`g10_ledger_second_run.csv`, hashes equal). All 111 rows have two runs.
- `pbd_referee/v25_s46/`: second, separate decision that a PBD(25,{3,4}) with 46 quadruples does not exist.
