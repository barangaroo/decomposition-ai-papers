# Outside review of the three C tables of (26,30)@96 (y = 6, rows with degree 5)

Two readers outside g8-e and a critic. **Verdict of all three: no error found; no false-UNSAT risk.**

The one "repairable" point (that P1-P3 are the only pairs left rests on the LP files) is covered by the audit thread's LP check of (26,30): 4,235 pairs, 74 root types, exactly 3 pairs left (audit, 2f76cb37 and its own assembly). lp_26_30/README.md still has an old sentence "ex(26,30) <= 95 is not proved yet"; the folder is frozen for the pin, so the sentence is noted here instead.

## cases: no error found

Risks named:
- (repairable) lp_26_30 (LP pair list / Farkas certificates): That P1-P3 are the only pairs left rests on files I read but did not verify: the Farkas certificates for n5=5..9 in pairfar and for n5=3,4 in farkas_26_30_96.jsonl (pair 1 has an empty steps list and is said to be closed by rootkill/cert.py), and the completeness of the 4,235-pair list. Its rows all have minimum degree 3. Example: If the pair-1 (5^3 4^12 3^11) closure or a pairfar certificate were wrong, a pair outside P1-P3 would be open. My lens does not cover this.
- (cosmetic) col4/coord_C_26_30.csv vs run_26_30_C.csv: Locally I see only 1,805 VERIFIED rows for P1 (in coord_C_26_30.csv), against 5,335 arrangements. P2 (1,242) and P3 (172) are complete in run_26_30_C.csv. The rest of P1 may be on the other machine. I did not look for it. Example: If P1's run is in fact incomplete, P1 is not refuted until all 5,335 are verified.

Checked:
- Own enumeration from the PROOF4 text (labelled include/exclude backtracking over meeting structures, orbit marking, Aut(H) orbit marking of completions, global min over 720 renamings) against conf6.configs. P1 5335=5335, P2 1242=1242, P3 172=172; 0 missing, 0 extra, 0 duplicates.
- Meeting structures: labelled 14789/14789/14753, classes 78/78/76, equal to conf6.meets class by class.
- Labelled totals agree three ways (my orbit sums, conf6 sum of 720/|stab|, Burnside identity term by DP): 2,725,432 / 546,206 / 53,854.
- Burnside class counts (DP, 11 cycle types): 5335 / 1242 / 172. P3 was also counted by a second Burnside code.
- All 6,749 conf6 arrangements pass my direct checker of every C2 condition.
- Sweep of conf6 against my enumeration on small analogues: 560 cases with M=20..26 and y=2..5 (313 non-empty, 232 with degree 5), and 74 cases with y=6 and M=22..25 (40 non-empty, up to 13,866 classes). 0 mismatches.
- Proofs of the C2 conditions and of Lemma C1 for degree 5 and y=6: C4, C6, at most 4 per line, |s|<=d, ball 20+score<=26, full lines cover, multiplicities.
- 205 real girth-8 structures cut from W(4) (60 with a degree-5 point on two or more size-4 lines): all satisfy C2. On 180 the C1 ball size was checked directly (one full line, covering held). 45 were found in both conf6 and my list.
- Lemma 2 consistency: the lowest highest-score in the lists is 5/5/6, which meets smin 5/5/6.
- encC.root/place on all 6,749 arrangements: root has the highest score, root type consistent, f<=d-1, line partition correct, ball lines are exactly the lines meeting the root, ball fits, twin labels are exactly the swaps that fix (D,S) and are adjacent.
- Degree-sum arithmetic: n4+2n5=18 gives 10 sequences (n5=0..9). pairfar has certificates for n5=5..9 only, and pairs_26_30_96.txt lists n5=0..4; n5=3,4 have entries in farkas_26_30_96.jsonl.

Not checked:
- encC/enc4 clauses, symmetry breaking and twin ordering clauses, full-line cover clauses (only the root/place/label sanity above)
- SAT runs, LRAT proofs, cake_lpr
- Farkas certificates of the LP, the closure of pairs 0 and 1, and completeness of the 4,235-pair list (including why every row degree is >= 3)
- y=7: only 6 trivial (empty) cases finished
- Some y=6 sweep cases at M=25..26 (time limit)
- Whether P1 has all 5,335 VERIFIED rows elsewhere (locally 1,805)
- referee/ folder (not opened)

## clauses: no error found

Risks named:
- (cosmetic) campaign.py control 'R:5+3->4+4' (encC.build/enc4.build with an R contradicting the root type): When R has fewer points of degree 5 than the root type needs, the ge5 count bound is -1 and pysat raises ValueError('Wrong bound: -1'). No CNF is produced, so this cannot give a false UNSAT. It cannot happen for arrangements that conf6.configs lists, since configs respects the multiplicities of R. Example: A29 graph with both 5-rows on the root line (ty [[5,0],[5,0],[3,0],[3,0]]), R' = 5 4^4 3^24: 22 occurrences
- (cosmetic) my harness (campaign.py wrong-D control): 11 records with R = 3^26 crashed in my control (there was no second degree to change to), and 4 A29 records crashed in the 5+3->4+4 control before I fixed it. All 15 graphs were rerun: main CNF SAT, all controls UNSAT, other roots SAT. This is a bug in my harness, not in the proof code. Example: rerun.jsonl, 15 records

Checked:
- conf6.configs reproduces the claimed counts: 5x2,4x14,3x10@6 -> 5335, 5x1,4x16,3x9@6 -> 1242, 4x18,3x8@6 -> 172
- Read every clause family of enc4.build (T, X, S, big, P->T, two-witness rule, fixed joins, ge/dup, weight-2 join count 2*hi+NL+bv, degree counts, SB with skip rule) and of encC.hook (line degrees, meetings with deg_is, triples, cover of full lines, keep, place, twins), checking that each holds for degree 5, hi=5 and y=6. Notes in REPORT.md section 1
- Read conf6.meets/configs for completeness: pruning is inherited by supersets, twin sorting only inside transposition-automorphism classes, canonical form is a minimum over automorphisms of S
- Generated 160 real girth-8 graphs with my own code (C annealer, then an independent exact girth/degree check): 142 with y=6, 106 with degree-5 rows (94 with two), 84 with y=6 and two 5-rows, 96 with y=6 and at least one 5-row; M from 20 to 29
- Every one of the 160 arrangements was found in conf6.configs(R,y) for that graph's own R and y (search over all y! renamings). 0 missing
- Planted every P, ge and X as units into encC.build(R,y,c) with symmetry breaking on, root encC.root, numbering per place/Ball (asserted), hill-climbed under the kept generators, twins sorted: 160/160 SAT
- Every other size-4 line as root in 72 graphs: 331/331 SAT
- Cover clauses for full lines exercised through other roots: 24 CNFs with a full ball line and 92 with a full outside line, all SAT. 90 of them are y=6 graphs with two 5-rows (M=29, full line with degrees (5,5,3,3), f=1)
- Controls, all UNSAT as expected: extra join 160/160, removed join 160/160, real girth-8 supergraph with one more edge 18/18, R 3->4 160/160, R 5+3->4+4 84/84, wrong D 134/134, dropped meeting 144/144, numbering not climbed but improvable 118/118, twins in the wrong order 36/36 (the same 36 with sorted twins: SAT). Total 1014 UNSAT controls

Not checked:
- No graph has the claim's own (R,y) or 96 edges, because by the claim none exists. All planted graphs are sparser or have more rows
- Graphs with many 4-rows (for example 4^14) at M=26-27 could not be generated, so the clauses never ran with a large number of 4s
- Full lines with a 5-point at M=26-28 could not be generated. Cover clauses with 5-rows and y=6 were tested only at M=29
- A 5-point on three size-4 lines (|s|=3, d=5) never came out of the generator. Triple meetings were tested with degree-3 points only
- cake_lpr proofs, CSV/hash bookkeeping, g8-b assembly (that exactly these three pairs remain), and the 6,749 claim CNFs themselves
- No independent full enumeration of arrangements for P1-P3. conf6 completeness was checked by reading and by membership of 160 real graphs
- referee/ was not opened

## critic: no error found

Risks named:
- (repairable) lp_26_30 (g8-b's pair list, Farkas certificates, closure of pairs 0 and 1, and the exclusion of row degree < 3): That P1-P3 are the only pairs left for columns 3^24 4^6 rests on LP files that neither referee nor I checked. The cases referee's arithmetic (n4 + 2 n5 = 18, so n5 = 0..9) is right. Also, lp_26_30/README.md still says: 'Pair 2 (rows 5x2,4x14,3x10): in progress at g8-b. ex(26,30) <= 95 is not proved yet.' Example: If the certificate for n5 = 3 or 4 (or one of the pairfar certificates for n5 = 5..9) were wrong, a pair outside P1-P3 would be open. The C tables would not be wrong, but ex(26,30) <= 95 would not follow. I can neither confirm nor refute this.
- (cosmetic) col4/coord_C_26_30.csv (P1 ledger): CONFIRMED: this machine holds only 1,805 of the 5,335 P1 rows marked VERIFIED, so P1 was not complete here. I closed the gap: I ran the other 3,530 P1 arrangements through run4.certify (cadical LRAT into cake_lpr, CNF from encC.build) in my own folder. All 3,530 came back 's VERIFIED UNSAT'. My rows and the local rows together are exactly the 5,335 names of conf6.configs, with no overlap. Example: My rerun uses the same certify code and the same cadical and cake_lpr binaries. It checks that the work was done, not the tool chain, which I did not audit.
- (cosmetic) encC cover clause for a full line that contains a degree-5 point at M = 26 (gap listed by the clauses referee): No real graph planted by anyone has a full line containing a degree-5 point at M = 26. The clauses referee tested this only at M = 29. My own direct incidence SAT model (no encC code) shows why such graphs could not be generated for the sparse profiles. For rows 5x1,4x4,3x21 and 5x2,4x2,3x22 it finds every root type of a full 5-line UNSAT: (5,0)(4,0)(3,0)(3,0), (5,2)(3,0)^3, (5,1)(3,1)(3,0)(3,0), (5,0)(3,1)(3,1)(3,0) and (5,0)(3,2)(3,0)(3,0). For P1/P2 densities I did not show that such graphs are impossible. Example: The cover clause has the same code for any line degrees. At M = 26 it was planted on full lines of degree (4,4,4,3) and similar: 665 + 1,120 CNFs in dense graphs, all SAT. It was also planted at M = 29 with (5,5,3,3). A defect that shows only for 5-lines at M = 26 is very unlikely.
- (cosmetic) triple-meeting clause with d = 5 (gap listed by the clauses referee): REFUTED as a risk for P1-P3. At M = 26 a degree-5 point on three size-4 lines cannot exist, so no arrangement with such a point can belong to a real graph. Proof: each such line has score >= 4 + 2 = 6 = M - 20, so it is full with type (5,2)(3,0)^3. Each of the 10 branch points of p needs at least 2 more lines, and each of those lines has at least 2 points in the other 12 branch points. That gives at least 40 collinear pairs. Each of the 12 branch points w gives at most deg(w) - 1 such pairs. With P1's multiplicities that is at most 4 + 11*3 = 37 < 40 (P2: 36; P3 has no degree 5). The direct model agrees: UNSAT for this type at M = 26, 27, 28 and 29 for every profile I tried. Example: For these pairs, the CNF returning UNSAT on such an arrangement is the correct answer.

Checked:
- CSV hashes, by regenerating each CNF in memory with encC.build and taking sha256: P3 172/172, P2 1,242/1,242 (run_26_30_C.csv) and P1 1,805/1,805 (coord_C_26_30.csv). All equal. No duplicate names, and every name is in conf6.configs.
- P1 locally: 3,530 arrangements had no VERIFIED row. I ran all 3,530 through run4.certify (cadical LRAT into cake_lpr, timeout 300 s): 3,530/3,530 's VERIFIED UNSAT', longest 59 s, 7.0 GB of proofs streamed. My 3,530 and the local 1,805 together are exactly the 5,335 conf6 names. An earlier random sample of 60 also gave 60/60 VERIFIED.
- conf6 counts re-run: 5335 / 1242 / 172.
- Completeness of conf6, by my own method (different from both referees'). I listed labelled meeting structures as all 2^15 graphs on the 6 lines whose maximal cliques pairwise share at most one line, with at most 4 per line and |s| <= dmax. This is a bijection with the meeting structures of C2. Result: 14,789 / 14,789 / 14,753. I counted labelled arrangements by a DP over lines with remaining multiplicities: 2,725,432 / 546,206 / 53,854. Every conf6 entry passed my validity check, the entries are pairwise inequivalent (canonical form over 720 renamings), and the orbit sizes sum to the labelled count. MATCH for P1, P2 and P3, so no class is missing. The numbers agree with the cases referee's.
- I checked the cases referee's Burnside arithmetic for P1 by hand: the sum of class size times fixed count, divided by 720, is 5,335.
- I re-ran the clauses referee's planting with my own harness on their 160 graphs. My girth check, my naming search over y! renamings, my numbering per place, my hill-climb under the kept generators and my twin sort found all 160 in conf6 and gave 923 CNFs (every size-4 line as root): 923/923 SAT.
- Dense graphs at M = 26, y = 6, cut from published girth-8 witnesses (b46_m26_n28_e92 and b46_m26_n29_e93; I checked girth myself): 101 distinct graphs with rows up to 4^12 3^14 (90 edges), 2,850 planted CNFs (all roots), all SAT. Full lines present: 1,785 CNFs with a non-root full line. Controls: 475 extra-join UNSAT and 60 wrong-twin-order UNSAT. This covers the clauses referee's gaps 'many 4-rows at M = 26' and 'full lines at M = 26' (lines without a 5).
- Dense degree-5 graphs at M = 26, y = 3, cut from b46_m26_n34_e104: 76 distinct graphs with rows up to 5^4 4^16 3^6 (102 edges), 1,041 CNFs, all SAT. Controls: 347 extra-join UNSAT, 232 wrong-twin-order UNSAT.
- Graphs found by encC itself for R = 5x2,4x2,3x22 and 5x1,4x4,3x21 at M = 26, y = 6, then decoded and checked independently (cliques match the joins, girth, degrees, six size-4 columns): 23 graphs, all in conf6, 138 CNFs over all roots SAT, 23 flip controls UNSAT. These include triple meetings and 4 full lines.
- Independent direct incidence SAT model (my code, no encC): it found full 5-lines at M = 26 and 5-points on three size-4 lines at M = 26..29 UNSAT for the profiles tested. For tri5 I give a counting proof that it is impossible for P1-P3. This agrees with encC: 321 and 500 random full5/tri5 arrangements, all UNSAT.
- I read every clause family of enc4.build and encC.hook, plus conf6.meets/configs, and checked each for degree 5, hi = 5, y = 6 and cap = 6. This includes the weight-2 join count, the root/ball fixed joins, the two-witness rule, meeting and triple clauses, cover clauses, keep generators, the lex-leader skip rule and twin classes. I found no clause that a real graph can violate.
- Both referees' risk items, each confirmed or refuted above. The 'Wrong bound: -1' note is harmless: every one of the 6,749 arrangements built without an exception, during the hash checks and my P1 reruns.
- referee/ folder, read after my own work: it covers enc4/enc42 (PROOF.md) only, not encC/PROOF4. It does not change anything here.

Not checked:
- The LP side: g8-b's pair list, the Farkas certificates and the closure of pairs 0 and 1 (n5 = 4, 3). Also not checked: why rows of degree < 3 and other column sequences are excluded.
- The cake_lpr and cadical binaries themselves, and the fifo/hash pipeline of run4.certify beyond using it. My P1 re-certification used the same code and binaries.
- The 'second machine' runs. I did not see them; the local ledger plus my reruns now cover all 6,749.
- No real graph with the claim's own (R, y, 96 edges) can be planted, since by the claim none exists. The densest y = 6 graphs I planted have 90 edges and no degree 5. My y = 6 graphs with degree 5 have 84 edges.
- A full line containing a 5-point at M = 26 was never planted. I showed this impossible only for sparse profiles, not for the P1/P2 densities.
- My 'noclimb' control was mis-instrumented: the step count is 0 whenever climbing is off, so I cannot tell which numberings were improvable. I discard it. It is not counted above.
- My W(4) subset generator produced 0 usable graphs at M = 26 (min degree 3 together with six size-4 lines was not reached). The first genw4.py run timed out with no output. Neither run contributes to the counts.
- y = 7 and any pair outside P1-P3.
