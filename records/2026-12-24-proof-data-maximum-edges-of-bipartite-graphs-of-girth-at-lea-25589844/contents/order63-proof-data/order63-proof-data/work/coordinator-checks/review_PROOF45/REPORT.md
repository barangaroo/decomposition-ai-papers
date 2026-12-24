# Outside review of g8-e PROOF4 / PROOF5 (encoders and case lists behind (26,29)@94 and (26,30)@96)

Four readers who did not write the code, plus a critic who reran their checks. None read g8-e's referee/ folder. Code at g8-e: enc4.py fdf9a62c, encU.py 218c92bb, confU.py bce35337, run4.py 1da8d8c5 (sha256 prefixes).

**Verdict of every reader and of the critic: no error found. No false-UNSAT risk.** Lemmas D6 and D7 came later and are not part of this review (read by the audit thread and by g8-b).

## lemmas: no error found

Notes:
- (cosmetic) PROOF4.md, Lemma C2 (text only; conf6.meets): The text says the condition on three pairwise meeting lines is tested at the end; the code tests it at every growth step. Harmless: a triangle stays when members are added, and the pattern list was confirmed by an independent count. Example: None. No graph is lost: 280 patterns, labelled count 490,956 = 490,956.

Checked:
- Lemmas C1-C4 and D1-D5 and the averaging bound with smin: proved independently, all true
- Every clause family of enc4.build (lab, hook, keep, counts=False and counts=True), the encC.build hook and the encU.build hook: one-line reason each in the report, no counterexample
- Named degree pairs in PROOF5 and the C7 pair: 26 rows, right edge totals and column counts; they are the only pairs with the stated limits on degree 5; n3 <= 10 and smin = 5 valid for U6
- pysat seqcounter equals/atmost for n <= 8, all bounds and inputs: 8192 evaluations, 0 wrong
- confU.meets(6,5,5): 78 patterns, labelled count 14,789 = 14,789; confU.meets(8,5,6): 1448 patterns, 25,926,107 = 25,926,107; conf6.meets(7,4): 280 patterns, 490,956 = 490,956; no isomorphic duplicates in any list
- U8 cases: 21,897, all 28,524 admissible (S,r,rd) assignments covered, 0 missing; U6 cases: 965, all 1918 assignments covered, 0 missing
- C7 arrangements: 2272, orbit sum 6038 equals an independent DP count, 0 mismatching patterns
- encU.place ball-line names and twin classes for all U8 and U6 cases; 3924 kept generators over all 154 root types (U8, U6, C7) are involutions preserving ball, types and size-4 ball lines
- Exact-model test on real graphs built without the authors' encoder: encU y=8 with marks 130/130 accepted (28 with M=26, 8 with a marked point of G-degree 5), encU y=6 23/23 (6 with M=26), encC 583/583 (1 with M=26, 16 with an active cover clause)
- Controls that must be rejected were: edges+1 11/11, top5-1 10/10, wrong marks 11/11, numbering not climbed 11/11

Not checked:
- Any UNSAT result, LRAT proof, cake_lpr run, run_*.csv entry or CNF hash; the runners were read but not run
- Planted graphs at the claimed edge numbers: none is known. With M=26 the planted H had at most 83 edges (y=8) and 84 (y=6); other tests used M=28..34. Only one M=26 graph was tested for encC. At the exact parameters the result rests on the clause-by-clause argument
- Building every CNF of the 21,897 + 965 + 2272 cases; the exact-model test is a random sample
- Whether the named degree pairs are all that cells (26,29) and (26,30) need (rows of degree >= 6, other column sizes, the LP)
- enc42.py, encA.py, PROOF2, PROOF3, ../PROOF.md; referee/ was not read

## cases: no error found

Notes:
- (cosmetic) PROOF5.md, Lemma D3 / Result: Documentation only: PROOF5 does not say that 55 of the 1448 eight-line patterns have no case in confU.cases(26,8). I checked that all 55 are rightly empty, so there is no false-UNSAT risk. 20 of them rest on the +1 for the marked partner in Lemma D2, which I re-derived and tested. Example: A pattern whose largest-fan line has members of sizes 2,2,2,4: fan 6, the size-4 member needs degree 4 (+2), one point of H-degree 2 gives -2, so score = 6 and score+1 = 7 > M-20 = 6.

Checked:
- Patterns for y=2..8 (members of at most 5 lines, at most 4 members on a line): all labelled graphs tested, 2^28 for y=8. Legal labelled patterns 2, 8, 58, 719, 14789, 492468, 25926107; their classes 2, 4, 10, 25, 78, 288, 1448. 0 missing, 0 surplus, no isomorphic repeats
- Direct enumeration of labelled set families from the wording of C2 for y=2..6, without the clique translation: same totals, 0 differences
- confU.cases(26,8), 21897 cases: brute-force automorphism groups over 8! for all 1448 patterns; 28524 degree choices at the fixed root, 0 missing, all 21897 cases hit
- The 55 patterns without a case are all impossible at the chosen root (least score plus number of degree-2 points is at least 7, bound 6); the other 1393 patterns each have one root, of largest fan
- confU.cases(26,6,mark=False,smin=5), 965 cases: all 396228 labelled (pattern, root, degrees) with score 5 or 6, 0 missing, 0 surplus
- conf6.configs for rows 4x16,3x10 and 7 lines, 2272 arrangements: all 6832003 labelled arrangements, 0 missing, 0 surplus
- confU.canon: 3268 exhaustive relabellings for y<=5 and 26256 random ones for y=6,7,8 (every pattern), 0 failures
- confU.perms: 852 image-set comparisons for y=4..7, 0 failures
- confU.auts equals the brute-force group on the used lines: all 1448 patterns for y=8 and 802 tests for y<=7, 0 failures
- encU.place (21897+965 cases) and encC.place (2272): degrees go to the right members, all lines are placed, equal labels are true twins; 0 failures
- Lemmas D1, D2 and the count behind C1 on 6000 random parts of the quadrangle W(3), 47186 size-4 lines: 0 violations, equality 1009 times, 163 of them with a marked point
- Lemma 2 by hand; edge totals, row and column counts, n3 and smin of all named degree pairs: correct, and the named pairs are all pairs allowed by the assumptions
- Control: 5 cases deleted from each of the three lists and one y=7 pattern deleted; the checker reported every deletion

Not checked:
- The clauses and the symmetry breaking of enc4.py, encC.py and encU.py
- No SAT run was made, and the running proof, its CSV files and certificates were not looked at
- confU.perms image sets for y=8 were not compared directly (canon and auts were tested for y=8)
- Case lists for any other parameters (other M, y, hi, or other degree pairs)
- conf.py, encA.py, enc42.py
- referee/ was not read

## planted: no error found

Notes:
- (cosmetic) encU.build, line computing `fixed` and card('equals', ge.values(), edges - lo*M - fixed): Raises ValueError (pysat, negative bound) when the root degrees need more edges than given, instead of writing an UNSAT formula. It is a crash, never a false UNSAT. It cannot occur in U8 (surplus 40) or U6 (surplus 18). Example: Reached in my comparison run at M=22, y=3, x=18, top5=0, mark=0: the edge surplus over 3M is 0, but some listed root has a point of degree 4.

Checked:
- Read Lemmas 1, 2, C1-C4, D1-D5 and every clause of enc4.build, encU.build, encC.build, plus confU and conf6. Found no clause that can fail in a real graph.
- PROOF5's Result: the four U8 pairs and three U6 pairs are exactly the solutions of the edge equation. Edge totals 94/92, 96 and 94 are right. n3 = 8, 9, 10 gives smin 6, 5, 5, so 5 is valid for all.
- Case counts 21897, 965 and 2272 reproduced.
- Lists complete by an independent labelled count: y=8 patterns 25,926,107 = 25,926,107; y=6 patterns 14,789 = 14,789; C7 arrangements 6,832,003 = 6,832,003. All 28,524 (U8) and 1,051 (U6) admissible labelled root-degree choices are represented.
- Random abstract patterns: 829 (U8) and 1085 (U6) all found in the lists.
- encU on planted real graphs with everything fixed: 1653 graph checks (1038 marked, 615 plain; 173 marked at M=26, y=8), some graphs repeated between runs. All SAT and all have a listed case.
- U6 list itself: 157 plain graphs with M=26, y=6; all 372 lines of score >= 5 found and SAT. A further 995 smin roots at other sizes SAT.
- Densest planted graphs: 26 rows, 29 columns, 93 edges, one edge below the claims (y=6, plain).
- Special situations covered: H-degree-2 points on and off the root line, marks of H-degree 4 with top5 exactly tight (60 graphs, 18 with that mark on a size-4 line), twins, points on 3 and 4 size-4 lines.
- encC on planted graphs: 364 with their own arrangement, 1630 (graph, root) checks with every line as root, and 177 + 190 with the arrangement taken from conf6.configs (each of the 190 matched exactly one). All SAT, with up to 6 full lines.
- Free solving with nothing fixed: encU 44 SAT, 3 timeouts, 0 UNSAT; encC 26 SAT, 1 timeout, 0 UNSAT.
- Case-by-case comparison with my own incidence CNF (M=20..23, y=1..4, 139 parameter sets, 698 cases): 393 SAT/SAT, 264 UNSAT/UNSAT, 0 mismatches, 41 with a timeout on at least one side. 395 of the comparisons had graphs.
- Whole claim without pinning a case: 86 parameter sets with a graph in both programs, 41 without in both, 12 with a timeout on at least one side, 0 mismatches.
- Controls: top5 lowered by one gives 97/97 UNSAT. Deliberately wrong symmetry breaking is caught (36/60 and 33/60 false UNSAT).

Not checked:
- No independent CNF comparison at the real parameters or for M >= 24. There I have only planted graphs, all with fewer edges than the claims.
- Three small cases where encU says UNSAT stay undecided by my program after 90 s. Eight more cases timed out in both programs.
- encC was tested only with planted graphs, not case by case against an independent CNF.
- No planted graph has an arrangement of the C7 list itself with rows 4^16 3^10. My searches for one timed out.
- The random abstract-pattern test for C7 hit my time limit and is not counted. The exact labelled count covers that list.
- Rare root types, such as members of size 4 or 5 on a marked root, were hit seldom or not at all by graphs.
- Origin of the list of degree pairs (zar's LP; rows of degree below 3 or above 5).
- The proof runs, ledgers and cake_lpr. run4.certify, runU.py and runC.py were only read, not tested.
- passC.py and coarse_run.py, which appeared in the folder during my review, were only glanced at.
- PROOF2, PROOF3 and encA.

## critic: no error found

Notes:
- (cosmetic) PROOF4.md, Lemma C2 (text only; conf6.meets): Real but only a wording slip. The text says the condition on three pairwise meeting lines is tested at the end; the code tests it at every step. The list is complete. Example: No graph is lost. On rerun, all 6,832,003 labelled C7 arrangements are in the list, 0 missing.
- (cosmetic) PROOF5.md, Lemma D3 / Result: Real and harmless. 55 of the 1448 patterns have no case in confU.cases(26,8) and the text does not say so. All 55 are rightly empty. Example: At the chosen root the least value of score + (number of points of H-degree 2) is exactly 7 for 20 patterns and larger for 35; the bound is 6.
- (cosmetic) encU.build, edge cardinality: Reproduced. ValueError when the root degrees need more edges than are given. It is a crash, not a false UNSAT, and it cannot occur in U8 or U6. Example: encU.build(22,3,66,0,((),0,(3,3,3,4)),mark=False) gives 'Wrong bound: -1'. Over all listed cases the bound is at least 33 (U8) and 15 (U6).

Checked:
- Hook clauses of encU at the real parameters for all 21,897 U8 cases and all 965 U6 cases: every clause tested in every local state a real graph allows, every cardinality bound recomputed, 0 failures
- Hook clauses of encC for all 2272 C7 arrangements, including the cover clauses of 7,696 full lines: 0 failures
- enc4.build for all 997 combinations of root type, parameters and label pattern that occur: every clause matched to a rule true at girth >= 8; 25,570 ball ordering chains and 1,855 X-ordering chains parsed and found exact
- For 4 root types, all 419,591 tested clauses of enc4.build follow by SAT from 'two lines share at most one point, no triangle'
- Kept generators, twin classes, root placement and ball-line names in the same runs: 0 failures
- Cardinality encoder at the 54 sizes really used (up to 66 literals): 43,911 sampled inputs, 0 wrong
- 13 deliberately wrong encoders are all reported by my checkers; the unchanged encoders give 0 reports
- Independent CNF at M=26 without any ordering clauses, on random listed cases: C7 34 both UNSAT, 2 undecided by mine; U8 6 both UNSAT, 6 undecided by mine; U6 1 both UNSAT, 2 undecided by mine. With fewer edges (77..84): 37 both UNSAT, 21 both SAT, 7 undecided by mine, 4 undecided by both. 0 mismatches
- Their CNF without ball symmetry breaking, 12 random cases each: C7 12 UNSAT, U8 12 UNSAT, U6 8 UNSAT and 4 timeouts
- Reruns from the referees' folders: b's whole case checker (lists byte-identical, 0 missing), a's card.py, lab.c and cas.py, c's lab.cpp for C7, recount of c's comp.csv. All numbers in the reports are right
- Named degree pairs, edge totals, n3 and smin; Lemmas C1, D1, D2, D3 and the averaging bound re-derived
- C7 ledger: 2272 rows verified, names match the list, 15 of 15 sampled CNF hashes equal. Local U8 ledger: 15 of 15 sampled hashes equal, no unknown case names

Not checked:
- No UNSAT proof was rerun and cake_lpr was not used; ledgers of other machines and any U6 ledger were not read
- The U8 proof run is not finished: the local ledger had 4023 verified and 8 timeouts when I read it
- Whether the named degree pairs are all that the cells (26,29) and (26,30) need (LP, rows of degree >= 6)
- The SAT check of the clause rules was done for 4 root types only; the other types are covered by rule matching
- The cardinality encoder at sizes above 8 literals was sampled, not checked exhaustively
- My independent CNF timed out on 6 of 12 U8, 2 of 3 U6 and 2 of 36 C7 cases at the real parameters; one more U8 batch was cut off before it printed and is not counted
- c's planted-graph runs and a's exact-model runs were not rerun
- passC.py, coarse_run.py and coord.py were only read; PROOF2, PROOF3, encA, enc42 and referee/ were not read
