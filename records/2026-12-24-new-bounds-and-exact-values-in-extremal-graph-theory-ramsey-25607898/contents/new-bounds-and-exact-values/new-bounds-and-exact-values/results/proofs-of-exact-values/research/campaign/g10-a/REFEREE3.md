# Third referee report: combo_23_32, the claim ex(23,32) <= 75 (girth >= 10)

Refereed 2026-12-23, 10:55 to 11:30 UTC. I wrote none of the material. Scripts and logs: `referee3/`.

## Verdict
**The combination is sound: PASS, conditional. The claim is NOT yet proved**, because the last step is unfinished. I tried to break it and found no error in the argument, the
certificates or the case lists. If all of the following hold, no bipartite graph with sides 23 and 32, girth >= 10 and 76 edges exists.

1. **The 119 cubes** of `list119.csv` are all `s VERIFIED UNSAT`. At 11:28 UTC 20 were (the 5 from the ledger are among them); 99 were open.
2. **Outside inputs, not checked by me:**
   - the older ledgers `certified_upper.csv` and `certify/aux_certified.csv`, and the star bound with A006856 for sides <= 24;
   - the g10-theory cells named in `roots_840.json` key[1], with the values in `imp_23_32/`. The ones that affect a bound used here are (18,23) 53, (19,24) 56, (19,28) 62, (20,20) 52,
     (20,22) 55, (20,28) 64, (20,30) 67, (21,21) 55, (21,25) 61, (21,27) 64, (21,31) 71, (21,32) 72, (22,22) 58, (22,27) 66, (22,29) 69, (22,31) 72, (23,24) 63, (23,26) 66, (23,29) 71 (found by
     removing one cell at a time; `m_inputs.py` confirms that these and (23,31) alone give the same bounds on every subcell);
   - **(23,31) <= 74**, which is only *assumed* in `imp_23_32/23_31.json`. Its proof is `chain23/` (REFEREE2: PASS, conditional on (22,27), (22,29), (22,31)).
3. **The 840 refutations.** I regenerated all 840 CNFs but re-solved only 52. The other 788 verdicts are taken from the file.

**Main finding: the coarse cubes are not needed** (finding 1). The proof can be made shorter, and then 107 ledger lines and all coarse covers leave the trusted base.

## Findings
1. **Step 1 is redundant.** After the 840 refutations every live configuration has only columns of size 2 and 3 and p-value 4, 5 or 6. So G has twelve columns of size 3 and twenty of size 2, and with
   a rows of p = 4 the counts are forced to be (a, 26-2a, a-3), a = 3..13. These 11 cases are all among the 20 open ones: 6 have a case certificate (a = 8..13), 5 go to the type vectors (a = 3..7).
   Hence the 107 coarse cubes, the profile and p-covers, Lemma 6 and the other 9 certificates can all be dropped. (I1) then contributes nothing beyond (I2). `i_nocoarse.py`.
   The coarse part is correct, so keeping it as a second route does no harm.
2. **`check.py` does not test everything PROOF.md rests on (GAP in the checker, not in the facts).** It takes the open cases from the ledger lines that exist. A missing coarse line or a missing cover would go
   unnoticed. It also matches finished cubes by name and never compares `cnf_sha`. I checked both by other means. With finding 1 the first problem disappears.
3. **The inputs are described loosely.** PROOF.md should say that (23,31) <= 74 is assumed in I2 as well, that (22,32) <= 74 and (23,30) <= 73 are used and follow by one deletion step from (22,31) and (23,29), and
   that I2 includes the old ledgers and the star bound. "Smaller cells" means smaller m+n: (24,24) to (24,28), (25,25) and (25,26) are not inside 23 x 32. They have no effect: removing them changes no bound used.
   The folder also holds `22_33.json` (same m+n), which is not in key[1]. It has no effect either: my table without it is equal on every subcell.
4. `combo_23_32/README.md` is out of date (it says a checker for `typecerts.json` is missing).

## 1. PROOF.md line by line: PASS
- **Step 1.** Degrees >= 76-74 = 2, total excess 12, 77 profiles. Correct, though redundant.
- **p(v) and S(v)** have the same definition, sum of (degree-1) over the columns of v. On 648 rows of real graphs I also checked that it equals the number of rows at distance 2.
- **Step 2, order.** Every `after` is at most the entry's own index, and every refuted configuration was live at its `after`. So the order is not circular.
- **Step 3, circularity.** None. Key[1] holds neither (23,32), (23,30) nor (22,33). No cell file in `imp_23_32/` names (23,30), (23,31), (23,32) or (22,33) in its own `prior`. (23,31) comes from
  `chain23`, whose stated inputs do not include (23,32).
- **Step 4, deleting and closing again.** Valid. In a graph of the case the deleted configurations do not occur, so they may be added to D, and Lemma 3 holds for any set D of non-occurring configurations.
- **Equations.** (a) and (b) count rows and columns. Both sides of (c) count incidences between columns of type q and rows of type t. If a size with c_k > 0 has no live column type, (b) reads 0 = c_k, which is
  a correct contradiction; the certificates of the 4/3/... profiles may use it.
- **Signs.** With y, x >= 0 and both expressions <= 0 the sum V is <= 0, against V > 0. The multipliers may have any sign because (a), (b), (c) are equations.
- **Reuse of a type certificate.** Valid. The inequalities depend only on the live set for sizes {2,3}. That set contains every configuration of G in all five cases, and n enters only through V.
- **"Every row type that occurs has a live configuration."** True: each row of G has a configuration, and it is live.
- **Totals 40 and 36** are right, and the p-counts are then consistent (sum of p = 112).
- **Step 6 and the (23,33) corollary.** Correct, once the cubes are done.

## 2. Own recomputation: PASS (`ref_u.py`, `enum3.cpp`, `a_cell.py`, `b_combo.py`)
- **Configuration list.** My own C++ enumeration (own bounds table, own Lemma 1 and 2 filters) gives 22 row types, 888 column types and **13459 configurations, equal as a set** to `local.Cell`.
  The proof therefore does not depend on `local.py` for this list.
- **Cases:** 77 profiles, 127 cases equal to the ledger's as sets, 107 refuted, 20 open.
- **Live set:** 701 after the 840 roots (2573 with none; 713, 710, 707, 704 at `after` = 828, 831, 834, 837).
- **Case certificates:** 15 of 15 valid in exact integers (14 with V from 1 to 271, one with no live configuration).
- **Type certificates:** 15 of 15 valid. Control: raising any single a_t by 1 is rejected in 120 of 120 trials.
- **Type vectors:** 4986 with the right totals; 1377 in the five cases (43, 120, 237, 392, 585); 1258 excluded, 119 left, **equal to `list119.csv` as sets**. The other 3609 lie in the six certified cases.
- The author's `check.py` was also run and prints the same numbers.

## 3. Coarse part: PASS (`c_coarse.py`)
- All 107 cases have a line `s VERIFIED UNSAT`. The profile cover, all 77 p-covers and the 5 type covers are present and verified.
- **CNF hashes regenerated:** 215 of 215 ledger lines match (127 coarse, 83 covers, 5 cubes). This uses the author's encoder, as it must.
- **Rerun:** all 83 covers and 24 coarse cubes, 107 of 107 `s VERIFIED UNSAT` with the same proof hash. The other 83 coarse cubes were not re-solved.

## 4. The 840 roots: PASS on what was run (`d_roots.py`, `j_hashall.py`, `g_own.py`)
- **CNF hashes regenerated: 840 of 840 match**, including the 12 with `after` > 0, with my live sets and a freshly compiled `enc.cpp`. The spec text comes from `local.Cell.spec`.
- **Re-solved: 52** (all 12 late ones and 40 random), 52 of 52 `s VERIFIED UNSAT` with the same proof hash.
- **Own completion encoder** (no `spec`, no `enc.cpp`, no type constraints), plain solver verdicts without checked proofs. The 15 fastest of 300 random roots: 14 UNSAT, 1 timeout at 90 s.
  A first version without column ordering, on random roots, gave only timeouts at 60 s in the few it tried, and I stopped it. No SAT.
- **`referee_check.py plant`** (read first; seed 77, loose, 200 s): 246 real-graph CNFs satisfiable, 55 of 55 controls UNSAT.

## 5. Real graphs: PASS (`e_real.py`)
- 37 graph orientations on cells from (8,10) to (24,27), extremal graphs or extremal graphs minus one edge, 648 rows. Every configuration is on the list and stays in the closure restricted to the graph's own case.
- (a), (a'), (b) and all 2652 equations (c) hold exactly. So (y, x) of the graph is a feasible point of its own case, and the equations do not over-constrain. I did not need an LP solver for this.
- **Limit.** Cells near (23,32) at their extremal value, (23,32) with 75 edges included, were too big for `local.Cell` or timed out. The nearest tested are (21,29), (22,26), (24,27) and (23,23).
  Row and column types were compared with each graph's own cell; the 76-edge list for (23,32) itself has no known graph to test it.

## 6. The 119 cubes: construction PASS, result NOT DONE (`f_119.py`, `h_cubes.py`)
- `run119.py` calls `henc.build(23,32,(3,)*12,types)`, where a type is (number of 2s).(number of 3s), as in the list. The 119 CNFs are distinct.
- The hashes of the 5 cubes in `runs_23_32.csv` match, and so do those of the 11 lines in the running output when I compared (nine more have finished since; not compared).
- Four of the easy cubes are also UNSAT with the second referee's own encoder (no checked proof).
- **To do when the runs finish:** (a) copy the output to `combo_23_32/runs119_*.csv`; (b) check that all 119 indices have a line `s VERIFIED UNSAT`; (c) regenerate each CNF and compare `cnf_sha`, which `check.py` does
  not do; (d) re-solve a sample, including some of the slowest; (e) run `check.py` to its last line.

## Not checked
- The outside inputs of the verdict, including g10-theory's proofs of its cells.
- 788 of the 840 root verdicts and 83 of the 107 coarse verdicts beyond their CNF hashes.
- `enc.cpp` and `spec` line by line against README section 5. I read them and relied on the earlier reviews, on the plant test and on the 14 own refutations.
- `henc.py` and `penc.py` again (REFEREE.md, REFEREE2.md), and the correctness of `cadical` and `cake_lpr`.
