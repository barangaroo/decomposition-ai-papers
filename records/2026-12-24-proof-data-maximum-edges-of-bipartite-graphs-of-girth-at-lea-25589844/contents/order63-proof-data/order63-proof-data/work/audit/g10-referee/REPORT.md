# Configuration-LP cells of girth 10: own check of enumeration and certificate (`cfg.py`)

**(23,30) at 73 edges (g10-theory f09e3b9) and (24,30) at 75 edges (g10-d b4eb5f0): PASS.** Own bound table, own lists, own live sets, certificate in Python integers. g10-theory's `local.py` is imported only to translate its
configuration numbers. **Not checked here:** the 342 + 71 SAT refutations, the encoder `enc.cpp`, and the values of the smaller cells named in `prior`.

| cell | own configurations | theirs | live after all refutations (both) | certificate total |
|---|---|---|---|---|
| (23,30), one-sided | 11505 | 11505, equal | 28 | 102 > 0 |
| (24,30), two-sided | 3812 and 12372 | 3320 and 11961, all of them on my lists | 698 and 1512 | 4782 > 0 |

- My lists for (24,30) are longer because my filters are weaker; the closure removes the difference.
- Every `after` is at most the position of its entry, and at 58 and 12 sampled values my live set lies inside the one the CNF assumed. So no refutation assumes something that is proved only later.
- Altered files: a changed multiplier is rejected in both cells; without the last refutation of (23,30) or a middle one of (24,30) the certificate fails. Without one middle refutation of (23,30) it still holds, correctly: that one is not needed.
- `cfgtest.py`: configurations of known extremal graphs must be on my lists and stay live in the one-sided and two-sided closure. 22 graphs up to (14,17), 0 configurations lost (`cfgtest_log.txt`); stopped there, since the lists of the next graphs take long.

**Earlier cells of g10-theory with a certificate** (f09e3b9, `log_earlier_cells.txt`): all 18 PASS in the same check: (18,23), (19,24), (19,28), (20,20), (20,22), (21,25), (21,27), (22,22), (22,27), (22,29), (22,31), (22,33), (23,24),
(23,26), (23,29), (23,31), (24,28), (25,25). For (22,22) my first run failed because my program lacked the rule for square cells: the transposed graph satisfies the same hypotheses, so a refuted configuration is impossible on both
sides. The README states that rule; with it the cell passes. As above, the SAT refutations themselves were not re-run here.

# Case splits (`split.py` at 4ccf42e): PASS

- **Lemma, by reading `enc.cpp`.** A choice variable y of a distance-3 column occurs positively only in the clause "at least one choice"; all other occurrences (column contents, forbidden pairs) are negative, and the order clauses do not
  contain it. So in a model all but one true y per column can be set to false, and the cases over all choices of a column cover every model.
- `case` puts the extra unit clauses after the existing forbidden pairs and corrects their number; `covers` accepts only complete case trees (it refuses a leaf above another leaf, a repeated leaf, a missing choice); `check` rebuilds
  the base hash and every leaf hash and asks for solver code, `cake_lpr` line and proof hash of each leaf.
- **Test** (`splittest.py`): 53 roots of 5 small cells at e = ex, 19 of them satisfiable. For a fixed solution, 68 branchings on a column: always at least one case left satisfiable. 17 honest case trees accepted, 85 forged ones refused.
  No branching with overlapping choices came up in this sample, so overlap is covered by the lemma only.
- I also read the rest of `enc.cpp` (counters, C6 and C8 clauses, row and column types, order clauses) and found no gap. `local.spec`, which writes its input, I have not reviewed line by line.
- No proved cell uses a split so far.

# (24,32) at 78 edges (g10-theory 4ccf42e): PASS

`cfg.py`: 6418 configurations on my list, equal to theirs; 14 live after all refutations; certificate total 316 > 0; at 20 sampled values of `after` nothing is assumed too early (`log_24_32.txt`). The 93 refutations were not re-run here.
By deletion of a vertex of least degree: (24,31) <= 76 from (24,30) <= 74, and (24,33) <= 79 from (24,32) <= 77.

# (23,32) at 76 edges, combined proof of g10-a (`combo_23_32`, 3f81211): coverage PASS

`combo.py`, own lists and certificates (`log_combo_23_32.txt`):
- 13459 configurations, equal to theirs; 840 refuted roots; 701 live. The `after` field takes 5 values, and at each my live set is inside theirs.
- Every live configuration has columns of size 2 and 3 only and p = 4, 5 or 6. So 12 columns of size 3 and 20 of size 2, sum of p = 112, which gives 11 cases.
- 6 cases are closed by their certificates or have no live configuration left. In the other 5 there are 1377 distributions of the 8 live row types; the 15 type certificates are valid and exclude 1258. The 119 left are exactly `list119.csv`.
- All 119 have a verified run recorded; cubes 9 and 12 also have a complete set of subcubes with a refuted cover.
- **Encoder `henc.py`, by reading:** exact row types and column sizes, C4, C6, C8 on the row graph, ball bound sum over neighbours u of (1 + p(u)) <= m - 1 + sum over columns of (k-1)^2, and the order clauses: no gap found.
- (23,33) <= 77 follows by one deletion.
- **Not checked here:** the 840 refutations, the 119 cube refutations, and the values of the smaller cells taken as input. The appendix (127 coarse cases) is not needed and was not checked.

# (25,32) at 80, (26,32) at 82, (26,30) at 79 edges (g10-theory 45f8c63): PASS

| cell | own configurations | theirs | live at the end (both) | certificate total |
|---|---|---|---|---|
| (25,32), two-sided, 13 refutations | 63 and 21434 | 63 and 21429, all on my lists | 18 and 222 | 3 > 0 |
| (26,32), two-sided, 23 refutations | 159 and 21593 | 159 and 21589, all on my lists | 3 and 3 | 10 > 0 |
| (26,30), one-sided, no SAT | 56 | 56, equal | 29 | 33 > 0 |

- **What they rest on** (`priors.py`): all cells reached through the `prior` lists are complete and none is assumed; every cell marked "by bounds" (31 below (25,32), 33 below the other two) was recomputed and follows; no cell cites one that comes later.
- **(26,26) is in the `prior` lists but is not needed** (`usesprior.py`). For (25,32), and for (25,30) and (25,31), the bound table does not change without it. For (26,30) and (26,32) only the entry U(26,26) changes, from 71 to 72, and with
  72 the lists, the live sets and the certificates are the same and pass. So none of these cells waits for the repetition of the 1786 refutations of (26,26). (26,31) is a deletion from (26,30) and also not affected.
- Further cells checked for this: (25,30), the 64-refutation version of (24,30) in this commit, and (20,28), (20,30), (21,21), (21,31), (21,32), where no live configuration is left: all PASS. `cfg.py` could not read that last kind of
  ending before; now it can.
- **Not checked here:** the SAT refutations themselves.

# (26,26) at 72 edges (g10-theory 45f8c63): enumeration and certificate PASS

119221 configurations on my list, equal to theirs, on both sides (square cell); 1786 refutations recorded; live at the end 70 and 70 in both; certificate total 4 > 0. At 43 sampled values of `after` my live set lies inside the one the CNF
assumed. The 1786 SAT refutations were not re-run here.

# (27,30) at 81 edges (g10-theory 08b42db): PASS

Two-sided: 73 and 1203 configurations, equal to theirs; 2 refutations; live at the end 2 and 2; certificate total 6 > 0. Priors walked down with `priors.py`: complete, none assumed, all "by bounds" cells follow. (26,26) is listed as a prior
cell; without it one table entry changes (71 to 72) and one list grows from 1203 to 1381 configurations, but the closure removes the additional ones: the live set at the start is the same (6 and 3), so the 2 CNFs assumed nothing more,
and the certificate still applies (`samelive.py`). So (27,30) does not wait for (26,26). The same comparison was made for (26,32): equal live sets at all 7 values of `after`. The 2 refutations were not re-run here.
Lower bounds: the graphs in `certs/` for (23,30) 72, (24,30) 74, (23,32) 75, (23,33) 77, (24,32) 77, (25,32) 79, (26,30) 78, (26,32) 81, (26,26) 71, (27,30) 80 were tested with the audit's own checker: right number of edges, no C4, C6 or C8.

# Column and row profiles (g10-plan `hybrid.py`, `pairs.py`; g10-e's (27,31) at 82): what is checked so far

- **Reading** (`pairs.py`, `hybrid.py`, `pair_enc.cpp`, `plan.py`, `complete.py`, `oneprof.py`): no gap found. One remark: the copy of `th_local.py` in g10-plan lacks the guard against vertices of degree 0 that g10-theory's later version has; no usable stored record is affected.
  My own profile lists equal theirs in the 13 orientations tried.
- **Records** (`cfgpair.py`: own type and configuration lists, own live sets at every step, order, final certificate in exact integers; the CNFs are not checked by it):

| file | records | result |
|---|---|---|
| g10-e `ledger2731/pairs_g10a.jsonl` | 4 | PASS |
| g10-e `hybrid_g10e.jsonl` | 19 | PASS |
| g10-e `ledger2731/pairs.jsonl` | 256 | PASS |
| g8-a `pair27_g10_e/pairs_g8a.jsonl` (e4b737b) | 1 | PASS, and all 46 refutations repeated |
| g8-a `pair27_g10_e/pairs_g8a.jsonl`, line 2 (5b33a88) and line 3 (0704486) | 2 | PASS; their 98 and 70 refutations are being repeated |
| g10-e `ledger2731/pairs.jsonl` at 3034c1b, lines 257 to 259 (rows 2^1 3^24 4^2; 2^2 3^22 4^3; 2^3 3^20 4^4) | 3 | PASS, 183 refutations not repeated here |
| g10-plan `pairs.jsonl` ((25,25) at 69: 6; (26,29) at 77: 486) | 492 | PASS |
| g10-plan `hybrid.jsonl` ((22,33), (23,29), (24,28), (24,32), (25,25), (26,29) and transposes) | 175 | 174 PASS, 5373707 configurations, all lists equal to theirs (`cfgpair_hybrid_log.txt`). Line 1, (24,32) at 78, stores no bounds and cannot be checked; line 134 is a later record of the same profile, 2^18 3^14, and passes, so line 1 is not needed. The 118 refutations are not repeated by this check |

- **g8-a's pair, columns 2^11 3^20, rows 2^7 3^12 4^8, of (27,31) at 82 (e4b737b).** 1342 configurations, my list equal to theirs; order not circular; certificate valid on my final live set. `pairrerun.py` made the 46 CNFs again (all hashes equal) and refuted them
  again, all `s VERIFIED UNSAT` (`pairrerun_27_31_g8a_log.txt`); 23 proofs are byte-equal, 23 differ because g8-a runs CaDiCaL with `--unsat` and this audit does not, so they are different proofs of the same CNFs.
  *Why so fast:* all 46 refuted roots have row type 2,2,3,3. The row profiles with 4 to 7 rows of degree 2 have the same number of configurations, 1342, but the final certificate gains 6 per additional row of degree 4: its value is
  -20, -14, -8, -2, +4 for 4, 5, 6, 7, 8 such rows. It must be positive, so this certificate works for 8 and for none of the others; those need more refutations.
  *Inputs:* measured against g10-e's list of proved cells (`inputs2731.json`, taken as given here), the only recorded bounds that do not follow by deletion are (26,29) <= 76, open, and (27,29) <= 78, which follows from it by one deletion.
  (25,27) <= 72 and (27,28) <= 77 follow by deletion from cells on that list.

# (26,29) at 77 edges (g10-theory 011a6af): PASS

- Two-sided: 66265 and 254127 configurations, equal to theirs; at all 72 values of `after` my live set lies inside theirs; live at the end 19 and 6. Certificate exact: 3 per row, -1 per edge, total 3*26 - 77 = 1 > 0. In words: after the 465 refutations every row
  that can still occur has degree at least 3, which needs 78 edges. Log: `log_26_29.txt`.
- **What it rests on** (`priors.py`): 54 cells, all complete, none assumed; the 29 marked "by bounds" recomputed. The other 25 certificate cells are byte-equal to files that passed here before. (26,26) changes only its own entry of the bound table, 71 to 72.
- **Lower bound:** the 76-edge graph passes my checker.
- By deletion then (27,29) <= 78. With (26,29) <= 76 the pair records of (27,31) at 82 above have no open input left, measured against g10-e's list; that cell still needs its missing profile pairs.
- **Not checked here:** the 465 refutations themselves.

# (29,30) at 84 edges (g10-a 79ecf1d): PASS **as an implication from (27,28) <= 76**

- (27,28) <= 76 is not proved; it was entered in my check as a hypothesis, by a stub. Everything else it rests on is complete: 62 cells reached, 31 "by bounds" recomputed; the values of (24,30) and (25,30) from g10-b equal those of g10-theory's cells used here.
- Two-sided: 61966 and 150669 configurations, equal to theirs; my live set inside theirs at all 44 values of `after`; live at the end 9 and 4; certificate exact, total 3*29 - 84 = 3 > 0: every row left has degree at least 3. Log: `log_29_30.txt`.
- **Not checked here:** the 277 refutations.

# (27,31) at 82 edges, the whole cell (g10-e 81d38de): records and coverage PASS

- **Records:** 286, all PASS with `cfgpair.py` (own type and configuration lists, own live sets, order, certificate): 19 one-sided of `hybrid_g10e.jsonl`, 4 of `pairs_g10a.jsonl`, 259 of `pairs.jsonl`, 3 of `pairs_g8a.jsonl`, 1 of `pairs_g10theory.jsonl` (78 refutations). Files checked earlier are byte-equal.
- **Coverage** (`complete2731.py`, own enumeration, with the weakest stored value of every bound): 627 column profiles after deletion, 24 after the ball inequality; 23 have a one-sided record, the last, 2^11 3^20, has a pair record with every one of the 179 row profiles that survive on my list.
- **Bounds:** 171 stored, none stronger than what follows by deletion from `inputs2731.json`; that list is taken as given, its last open entry (26,29) <= 76 passed above.
- **Lower bound:** the 81-edge graph passes my checker.
- **Refutations:** repeated here: 46 of 46 of g8-a's first pair; 51 of 98 of its second, all equal and verified, then stopped because another thread repeats it. The others are for other threads.

**Second runs of (27,31) at 82, complete.** The 286 records hold 1311 refutations with 1311 different CNF hashes. Compared by hash with the three ledgers of g8-theory (bdea36bf), g10-e (655a634) and zar-sweep (b431a80): every one of the 1311 has a second row `s VERIFIED UNSAT`, with the same proof hash. No record is left out.

**Counted by the coordinator, 23 Dec: ex(27,31) = 81, and ex(27,32) = 83 by deletion** (84 edges on 27x32 give a column of degree at most 2, so 82 edges on 27x31). The last condition, a review of the CNF encoders by readers outside these threads, found no error (`coordinator-checks/review_27_31/` at 3caf83b; not repeated here).
**One sentence of that review is not right:** it says that some input bounds are published values E(N) of Afzaly and McKay. `g10-e/scan/inputs_used2731.csv` has 173 bounds: 53 star bounds (A006856) and 120 proved cells (69 of g10-theory fbaaeb5, 29 of `certified_upper.csv`, 22 of `certify/aux_certified.csv`), none from E(N). One level down, `g10-theory/chain.py` takes its bounds only from those two ledgers, the star bound for m <= 24, deletion and its own cells, and both READMEs say that nothing rests on Afzaly-McKay. So the value does not depend on them.

**Controls at the true value (`ownctl.py`): state.** (18,25) passed. (19,28) gave no result: stopped by its time limit of 20000 s, part of which it was suspended, still listing configurations and with no output. (19,27) and (19,25) were not run. A missing control is not evidence for or against any value.
