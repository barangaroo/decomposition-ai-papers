# Outside review of the case method for (26,29)@94 at girth 8 (g8-c maxcase.py / cnfQ, g10-c livegen.py live(), audit maxsat.py cnf/cnf2)

Three readers from outside the threads that wrote the code, plus a critic. **Verdict: no error for the intended run (class col2, pairs 0 to 3).**

**Latent false PASS (not reached):** maxcase.py accepts a repeated class (e.g. `col2,col2`); the class vertex is then subtracted twice and every case closes by step P. Shown on the real 74-edge graph of (20,26). g8-c's check_pair.py fixes the class to `col2` and checks the printed line, so the pushed pair-3 result is not affected. Fix asked for: assert no repetition after parsing; print R, C, classes and the sha256 of the bounds file in the PASS line.

## Reader 1: no error found

Fatal / notes:

Verified:
- COUNTERS (count_bits / merge), by argument and exhaustively. All n <= 7, all intervals [lo,hi], all assignments (9214 checks): the CNF is satisfiable exactly when lo <= count <= hi. Inside the interval every output literal is forced to its true value and every constant from ge(k) (True for k <= lo, False for k > hi) is correct. So a truncated output is never a wrong count for a graph that meets the bounds. Outside the interval the CNF is unsatisfiable, so there is no wrong exact use. With repeated literals, as in the ball counts: 10368 checks right.
- lines_total: 1170 small matrices (3x3, 4x3, 3x4) with the tightest valid interval for every node were all accepted, with exact leaf outputs. The interval [E-U(m-k,n), U(k,n)] holds for any k lines, so the order of the rows does not matter.
- lex_ge: exhaustive for length <= 5 (1364 cases), equal to lexicographic >=.
- cycles(), by argument: the c[a,b] variables are only forced upward, and the C4 and C6 clauses hold for girth >= 8. local_bounds is really switched off, because encode looks the name up in the aenc module. sym=False adds no order clause.
- cnf(), side 0 and side 1, by argument. r and c are exchanged and u(a,b)=U(b,a) is used; U is symmetric (checked). All children columns of the inner rows are distinct and differ from the root columns by girth >= 8. The number of columns of degree >= k is exact, with True constants counted separately and False constants dropped.
- ONE RELABELLING FOR ALL ORDER CLAUSES. Take all labellings with the same fixed part (root, root columns sorted by (k,q), inner rows by degree, outer rows by degree) and choose one with the largest outer part, read row by row. Four exchanges keep the fixed part: (1) adjacent outer rows of equal degree, (2) adjacent children of one inner row, or adjacent far columns, (3) adjacent equal-degree inner rows on one root column with their equally long, adjacent children blocks, (4) adjacent root columns with equal (k,q) and everything below them. For (3) and (4) the first outer row where the two blocks differ decides, and there A||B is compared with B||A, so block A >= block B row-major. Each lex clause group is exactly the statement that one of these exchanges does not enlarge the matrix, so the maximal labelling satisfies all of them. No step uses that the root is the largest vertex.
- cnf2 (a), (b), (c), by argument. (a) deg a + sum(deg b - 1) <= N, because those opposite vertices are distinct. The column version counts own degree >= k (constants moved into k0) plus auxiliary literals that are only forced upward. (b) With cap = max w over K on the root's side, every row of the CNF has w <= cap because its type is in K. This is the only clause group that depended on the largest root; w0 is used nowhere else.
- Conversion of F.cols[j].ge(d) and ge(d+1) into 'degree = d' in cnfQ: all combinations of True, False and literal are correct, and the comparisons use 'is', so an integer variable 1 is not confused with True. In the real CNFs for pairs 0, 2 and 3 the counters have intervals [3,29] (rows) and [2,26] (columns), so constants do occur. All clause entries there are nonzero integers <= nv, so no bool slipped in as literal 1 (12 CNFs, about 0.8 to 0.96 million clauses each).
- live(), by argument. The counters are exact in both directions; the caps min(kc, number of rows of degree d) and deg[i] cannot be exceeded by a real vertex. small() returns False only for impossible counts. Categories of a degree outside the lists are handled as False. The selector for the real type t can be true, since cnt[c] >= t(c) holds. For side = 1 the lists LO and LX and the degree sets are exchanged correctly.
- WHOLE CNF ON REAL GRAPHS WITH THE GRAPH COMPLETELY FIXED (the text of cnfQ, my own labelling program and own type computation). In total 3359 of 3359 rootings were accepted, with no loss. 460 graphs with up to 11 rows in the source file: 2360 of 2360. 40 graphs from sources with 13 to 20 rows: 160 of 160. 45 graphs with 23 to 26 rows and 25 to 29 columns, 0 to 3 edges below the campaign bound, with the campaign's own 55-bound table: 199 of 199, 180 of them with a root that is not the largest. 160 random greedy graphs with degrees 2 to 5: 640 of 640. Both sides, roots of degree 2 to 5. Two thirds or so of all roots were not the largest. The table was either the campaign's or the tightest the graph allows; K was the exact list or the list plus near misses, also with larger w.
- CONTROLS: with one occurring type removed from K the fixed graph was rejected in every one of the 3160 small and medium tests (some by the early empty clause).
- SENSITIVITY OF THIS TEST, errors planted on purpose, lost out of 100 rootings: cap = w(root) instead of the largest w in K 66; exchange clause for inner rows reversed 54; exchange clause for root columns reversed 33; that clause read column-major instead of row-major 2; column ball limit one too small 90; lex order between outer rows of different degree 67; unchanged code 0. So the replacement of w(root) by the largest w in K is necessary, and it is really in effect.
- The exec glue for the clauses: maxcase.py run in its own full namespace (mode 'lib') and cnfQ in a clean namespace give the same CNF text for 12 random (K, v) on pairs 0, 2 and 3, and W is restored afterwards. For the names used by cnfQ, cnf2, cnf and live I found no overwritten name that matters.
- Campaign table U against 134 known graphs with sizes inside (26,29): no bound below a graph, equality in 133.
- livegen.py self-test, repeated with another seed: 60 matrices, 240 of 240 answers right.

Only read:
- The logic of steps P and Q in maxcase.py and CASE.md: K = H[k] plus the case types contains every vertex type of a graph in that case, so a refuted root type of any w may be removed in any order. I read it and found it correct, but did not test the step replay.
- drive.py solve(): UNSAT is reported only on 's VERIFIED UNSAT' from cake_lpr for the same CNF text.
- table(), ntypes and subtree_ok (the lists of types and the LP rows).

Not checked:
- Validity of the 55 input bounds beyond the comparison with known graphs. The CNF is only as good as these bounds, because U is inside the counters.
- Completeness of the type list and validity of the LP rows, the integer certificates, the completeness of the four degree pairs, the solver and proof files, and the running ledgers.
- Pair 1 was not loaded separately in the namespace comparison (pairs 0, 2 and 3 were).
- Large graphs (23 to 26 rows) with a root of degree 5: none occurred. Degree-5 roots were tested only on small and medium graphs, about 33 rootings, plus one in the 13 to 20 row set.
- No real graph for (26,29,94) exists to test on. The nearest test graphs of that size had at most 93 edges, and the 93-edge graph itself has a column of degree 1, so it was used only after deletions that left minimum degree 2, or it was skipped.

Remarks:
- The docstring of maxsat.py still says of (b) 'because the root has the largest type'. For cnfQ this is not the reason; the correct one (all types are in K) is in CASE.md. The code is right.
- The replacement of W inside cnfQ changes a global name for a short time. This is safe in the present single-threaded program. If cnfQ were ever called from several threads, a second call could compute its own cap with the constant function of the first. Passing the cap as an argument would be safer.
- casetest.py calls the solver without fixing the graph and accepts 'undecided'. A test with the graph fixed is stronger and takes under a second for small graphs and about 2 s for large ones. My scripts for this are t2.py, t6.py and t7.py in /tmp/claude-0/s/621433997555/scratchpad/revQ/a, with the planted errors in t5.py.
- Two planted changes were not caught. One only makes the CNF weaker (harmless). The other exchanges root columns of unequal type with the same number of children and has no effect unless such a pair of root columns occurs, so it says nothing about the code as it is.
- The copied folder lacks research/results and f42-work, so the programs do not start there without help. I replaced the module cells by an empty stub in my tests; it is used only by drive.py for witnesses, not for the CNF.

## Reader 2: no error found

Fatal / notes:

Verified:
- Setup: the real maxcase.py was executed in its own namespace (mode 'lib', 26 29 94, classes col2). cnfQ, cnf2, cnf, livegen.live and W are therefore the authors' functions with the real name overwriting, not extracted copies. I only replaced the data R, C, deg_n, m, n, e and U per graph. W is correctly restored after each cnfQ call, and the temporary W reaches cnf2 because both share one global namespace.
- My own code (gl.py) does the g6 reading, bipartition, girth test, types and w (by BFS, from the definition), and a relabelling into the root layout. The girth test agreed with a separate BFS girth on 3000 random matrices. w from BFS equalled the type formula on 50 graphs.
- Main result: 3322 of 3322 real (graph, root, K, U) instances were satisfiable, 0 UNSAT, over 401 graphs. In 2996 of these the graph was fixed by unit clauses in a relabelling I computed. In the other 326 the graph was not fixed.
- SAT instances per kind of root (smallest w / largest w of that side and degree). Rows: degree 2 340/325, degree 3 341/361, degree 4 117/116, degree 5 19/22. Columns: degree 2 341/359, degree 3 353/329, degree 4 143/129, degree 5 13/14.
- Per graph family (graphs / SAT instances). Own random greedy graphs, starting from 8 to 20 rows: 213 / 1687 (seeds 1 and 62). Same with exactly one column of degree 2: 53 / 451. Tiny graphs, not fixed: 40 / 326. Certificate graphs with random edge and vertex deletions: 29 / 227. Certificate graphs with exactly one column of degree 2: 30 / 206. Graphs with degree-5 vertices (23 to 31 rows or columns), partly transposed: 21 / 205. Near-pair 26x29 graphs: 15 / 220.
- Near-pair family: 15 graphs of size 26x29 and girth 8, with exactly one column of degree 2 and sorted degrees bounded by one of the four pairs. Pair 3: 5 graphs with 93 edges. Pair 2: 4 with 93. Pair 1: 4 with 93. Pair 0: 2 with 92. So 13 of them are one edge short of an open pair. All root kinds were tried: 220 of 220 SAT.
- Unfixed runs: 326 of 326 SAT. Every decoded model was itself a girth-8 graph with the right number of edges, the right root type, and all types in K.
- K was used both as exactly the occurring types and as a longer list (near misses plus random types, also with degrees that do not occur). Both were always SAT.
- Three bound tables U were used: trivial a*b, the authors' real U built from minimal_26_29.csv, and a tightest one valid only for the given graph. The authors' real U is at least e for every certificate graph in the folder.
- Negative controls: 2513 of 2513 instances with one occurring type (not the root's) removed from K were UNSAT with the graph fixed. This includes 1032 where every occurring type was removed in turn.
- Constant branches of F.cols[j].ge(d): 'a True' (z = -b), 'b False' (z = a), 'a True and b False' (z = True) and 'both literals' were each used hundreds to thousands of times. In sampled real CNFs for the four pairs at e=94, only 'a True' and 'both literals' occur, for row and column roots, and both were covered on 26x29 graphs.
- Sensitivity of the test: 9 changes planted in cnfQ or live were all detected on 28 instances (unchanged code 28 of 28 SAT). They were: cap = w(v), cap one smaller, wrong sign in each constant branch, True to False, row and column lists swapped, counter cap one smaller, last counter instead of the right one, category key without the vertex's own degree. 'cap = w(v)' gives UNSAT in 21 of 28, so replacing the cap in (b) by the largest w in K is necessary for non-largest roots, and it is done correctly.
- F.text(): the header counts match the clauses for 12 real CNFs of the four pairs. The text plus units for 6 near-pair graphs was SAT with the real cadical binary.
- Extra: for 127 real graphs with maximum degree at most 4, the authors' initial type list (table() with their own U and that graph's e) contains all 2918 occurring types (counted per graph).

Only read:
- CASE.md step Q proof, cnf2 (ball counts, exchange clauses) and cnf (layout, order clauses). The argument that single admissible swaps strictly increase the row-major string, so a maximal labelling satisfies all order clauses at once, looks right. My climb by single swaps always ended in a labelling the CNF accepted.
- Step P (cert2, exact2), start(), check, checkall and the run loop of maxcase.py.
- drive.solve, casetest.py, MAXLIVE.md, SOUNDNESS.md.

Not checked:
- Validity of the 47 input bounds in minimal_26_29.csv. They are only consistent with the known graphs.
- The linear system (rows cnt, lab, two, three) and the integer certificates.
- Completeness of the case list, and of the initial type list at e=94 or for degree 5 (41 graphs of degree 5 or more were skipped in the type-list test).
- Solver and cake_lpr proofs, ledger rows, and the hashes of the running campaign.
- No graph with exactly e=94 and one of the four degree pairs can be tested, since none is known. Pair 0 was reached only with 92 edges, the others with 93.
- 'a False' and 'b True' never occurred. They need an occurring degree that lies outside a counter's proved range, which does not happen for valid bounds and occurring degrees.

Remarks:
- The authors' maxcase.py could not be loaded from the read-only copy, because audit/cells.py opens ../../results/bipartite-girth10-rect/certified_upper.csv. I used an identical copy of the campaign folder (checked with diff) in my own folder, with links to results and f42-work.
- CASE.md speaks of 55 input bounds. The file minimal_26_29.csv here has 47 data lines. This is only a documentation mismatch unless bounds were lost. Fewer bounds are weaker and therefore harmless.
- casetest.py calls a CNF undecided when the solver times out. Fixing the graph, as done here, avoids that weakness. I suggest adding a fixed-graph test to the package.
- All code and logs are in /tmp/claude-0/s/621433997555/scratchpad/revQ/b: loadreal.py, gl.py, run.py, run01.py, near.py, near.json, extra.py, mut.py, log1.txt to log6.txt, extra.txt. The first two runs (small seed 1, onesmall seed 2) were printed to the terminal only; repeat them with 'run.py small 1 30 4 bud=200' and 'run.py onesmall 2 30 20 bud=200'.

## Reader 3: no error found

Fatal / notes:
- No fatal error for the intended run (CLASSES = col2, pairs 0 to 3). No real graph is excluded and no case is missing in anything I tested.
- Latent false PASS, NOT reached with 'col2': maxcase.py accepts a repeated class. With CLASSES = 'col2,col2' the class vertex is subtracted twice from the right-hand side, so every case is 'impossible' by step P. Demonstrated on the real 74-edge girth-8 graph of (20,26), run with its own degree pair at e=74 and the proved bounds. All 25 cases CLOSED with one LP step each, and checkall printed '20_26_74 pair 0 classes col2,col2 cases 25 closed 25 PASS', although the graph exists. The same command with 'col2' and no ledger correctly gives OPEN. Fix: assert len(set(CL_)) == len(CL_), compared after int(), because 'col2,col02' is the same class twice. A reader of a PASS line must check that the printed class list has no repetition.

Verified:
- (1) Type lists. My own enumerator (/tmp/claude-0/s/621433997555/scratchpad/revQ/c/own.py) works from the definition. It uses its own upper-bound recursion, supply of degrees, distinctness at distance 2 and 3, and deletion of every star or tree of cheapest vertices. It gives exactly the program's lists for all four pairs: 1330, 1177, 822 and 332 types, difference 0 in both directions. My recursion equals the program's U(a,b) for all a<=26, b<=29.
- (1) Each exclusion rule proved by hand. Vertices at distance 2 are distinct, so sum(k-1) <= M-1. Vertices at distance 3 are distinct from each other and from the neighbours, so d + sum(x-1) <= Q; otherwise there is a C4 or C6. The deleted sets are connected subtrees inside a ball of radius 2, whose induced subgraph is a tree, so they meet sum(deg)-(size-1) edges, which must be >= e - U(rest). Row/column orientation of req() is right for both sides.
- (1) Bounds against real graphs. All 182 certificate graphs respect the bounds implied by minimal_26_29.csv (0 violations, 139 tight). On 134 real graphs with m<=26, n<=29 at their true edge number and with these strong bounds (54 of them equal to a csv entry), the deletion test subtree_ok loses no occurring type. The 55 inputs are all strictly smaller cells, so (26,29) itself is not used.
- (2) CASES equals my own list of degree-2 column types for all four pairs: 45, 45, 30 and 10 cases. The degree sums (94 = 94) and the single degree-2 column were checked.
- (3) table(): every row kind proved. cnt is an equality. lab is an equality, because edges between a row class and a column class are counted from both sides. two is <=, because a pair with a common neighbour has exactly one (no C4). three is <=, because a (row, column) pair is either adjacent or joined by at most one 3-path (no C4/C6), and each 3-path is counted once, at its middle row. Signs and right-hand sides are correct.
- (3) A second matrix, built from an explicit tree per type, agrees with table() in all 1330+1177+822+332 columns and in all right-hand sides of the four pairs.
- (3) Numerical test on 300 real girth-8 graphs with degrees 2 to 5 and my own type counts: 1495 cnt, 6377 lab, 2326 two and 1841 three rows, 0 violations. The LHS of each 'two' and 'three' row equals the true number of pairs with a common neighbour / at distance 1 or 3, counted directly in the graph. For these the list was restricted to the occurring types. On 200 further small graphs (mostly degrees 2 to 3 or 2 to 4) the full unrestricted table() was used with trivial bounds: 0 violations and no occurring type missing.
- (4) Step P: the direction is right. With x' = numbers of the remaining vertices, minus one vertex of type v if v is given, A x' = g on cnt/lab and <= g on two/three. y >= 0 on the inequality rows, y.A_t >= 0 on M and y.g < 0 contradict each other. exact2 checks exactly this in Python integers. It includes v itself in M, excludes the class types, refuses duplicate keys and negative multipliers, and does not trust farkas()/far().
- (4) My own checker accepted all 1455 'P' certificates and the 1 closing certificate that cert2 produced for the 10 cases of pair 3.
- (4) End-to-end planted test: the text of maxcase.py on 23 real graphs, among them (26,27) with 89, (25,29) with 91, (25,27) with 87 and (23,26) with 80 edges, each at its own degree pair, true e and proved bounds. The true case is listed 23 of 23 times. Step P removed 2795 types, none of them an occurring type, and never closed the true case. cnfQ rooted at occurring types with the reduced list K: 31 satisfiable, 0 unsatisfiable, 15 undecided within 15 s.
- (5) Step Q with an old state k is sound. H[k] contains the current M and is a valid list for every graph in the case, so removing v later is allowed. The code checks 0 <= k < len(H), v in M or in the case, and regenerates the CNF from H[k] plus the case.
- (5) check() ends with PASS only if the last step is a P step without type or a Q step on a type of the case. Nothing may follow, and an exhausted list without that gives OPEN.
- (5) Tamper test on a real mixed ledger that I made with the drive code, a small (12,16) pair at 40 edges with 4 P and 4 Q steps. Of 31 altered versions, 28 were refused or OPEN: dropped steps, dropped csv row, changed verdict or hash, k in the future or negative or different, negated certificate, duplicate key, other case, other R, steps after the end. 3 PASSed, and each is a logically valid variant: a Q step with k=0 moved behind a P step, and two certificates that really are valid at their new place.
- (5) drive.solve runs cadical and cake_lpr on the same file, and the stored hash is that of the same text. UNSAT needs return code 20 and output exactly 's VERIFIED UNSAT'. With the real binaries: missing last proof line, half proof, empty proof, proof of another formula and missing CNF file all give other messages. An empty clause in the CNF is handled and verified. A timeout or crash gives 'UNKNOWN'. The checker's exit code is 0 even on failure, but the driver does not use it. A CNF file cut by a full disk cannot help: any subset of the clauses that is UNSAT makes the full CNF UNSAT.
- Namespace: A (argv, then the LP matrix), HERE, W (replaced in cnfQ and restored in finally), tp, far, U, e, C and names were followed through all exec() calls. No harmful overwriting. The two readings of lpcheck.py give the same functions and inputs.

Only read:
- cnf(), cnf2(), aenc.encode, the counters, lex constraints and livegen.live: read, and exercised only through the planted CNFs above. No gap seen, but this was not my part.
- MAXROOT.md, MAXLIVE.md, SOUNDNESS.md, CASE.md: read as claims. The proofs of steps P and Q in CASE.md are correct as written, given the correctness of cnf2 and livegen.
- The g8-b assembly folder on its remote branch (read only) reports 8547 degree pairs, equal to the number the deletion test gives here, and all four pairs of gaps_26_29_94.json are among them. Its README is dated 15:36 UTC and says five pairs were still open then, one of them with all 2272 cases verified.

Not checked:
- The premise that only these four degree pairs are left. The pair lists I found name eight that need SAT: these four and the same four row sequences with columns 3x22,4x7. For the latter four, iterated LP steps alone do NOT finish (166, 214, 299 and 319 types remain), so they depend on the SAT ledgers and case split of g8-b and g8-e, which I did not verify. A complete proof of (26,29) <= 93 must cite those.
- The LP certificates of the other 8539 pairs, and the proofs of the 55 input bounds.
- The ledger of the target run itself: no case_26_29_94_* file was available to me. My verdict is about the method and the checker, not about a finished proof.
- No CNF of the target pairs was solved again. The 15 undecided planted CNFs say nothing. Full table() lists were not enumerated for large graphs with trivial bounds; there only the restricted list was tested.
- cake_lpr itself (binary, hash) was taken as trusted.

Remarks:
- check() believes the verdict column of the csv. A csv edited by hand, or written by another program with the right hash, passes. The hash is tied to the regenerated CNF, but the proof is not stored. An independent second run of all Q CNFs is needed before the result is final.
- The 'CLOSED' printed by 'run' is not a check: a resumed run replays the old json steps without verifying them. Only check/checkall counts.
- checkall returns exit code 0 for OPEN as well, so scripts must look at the word PASS. For a damaged ledger it stops with an exception and prints no PASS.
- check/checkall do not print or pin the inputs. gaps_*.json is read from the current directory, the bounds from DIR, and a missing minimal_*.csv is silently treated as 'no bounds' (safe direction). Suggestion: print R, C and the sha256 of the bounds file in the PASS line. A bounds file with too small numbers would give a PASS that is only conditional on it.
- A degree-1 neighbour makes pt() crash (ValueError). That is fail-safe and irrelevant here, since no degree is 1.
- If a class has no possible type, CASES is empty and checkall says PASS with 'cases 0'. That is logically right but should be noticed; it does not occur here (45, 45, 30 and 10 cases).
- Test scripts, all in /tmp/claude-0/s/621433997555/scratchpad/revQ/c : own.py, work/cmp.py, work/lptest.py, work/owntab.py, work/plant.py, work/tam.py, work/last.py, work/oth.py.

## Critic: no error found

- No fatal error for the planned run (class col2, pairs 0 to 3). I found no real graph that is wrongly excluded and no missing case.
- Referee C's latent false PASS is REAL but NOT REACHED by the planned run. maxcase.py accepts a repeated class. I ran pair 3 with CLASSES = 'col2,col2': 100 cases are listed and all 100 are closed by the first LP step, because the one column of degree 2 is subtracted twice. With 'col2' there are 10 cases and the first LP step closes 1. Fix: assert that the parsed list CL_ has no repetition. Until then, accept a PASS line only if its printed class list is exactly 'col2'.

Remarks:
- The 7 undecided comparisons are cases where cnfQ says UNSAT and my encoding timed out. They are not evidence of an error, and they do not count as agreement.
- Before the result is final: (1) add the assertion against repeated classes; (2) print R, C, the class list and the sha256 of the bounds file in the PASS line; (3) solve all Q CNFs a second time independently, because check() trusts the verdict column of the csv and the proofs are not stored; (4) cite the certificates of the other 8542 pairs and the 2272-case split of the fifth pair.
- The docstring of maxsat.py still gives 'the root has the largest type' as the reason for addition (b). For cnfQ the reason is that all types are in K. The code is right, only the text is out of date.
- My first version of the test stopped on an assertion. That was my own error (for a column root the matrix X is transposed), not an error in the reviewed code.
- The ledger hashes of the 10 root types did not match the CNFs I built. I used a different CNF text from the one in the ledger, so this says nothing against the ledger.
- Code: /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/load.py, /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/diff.py (run with 'SEED COUNT SECONDS', for example '2 900 20'; it stops by itself after 440 s), /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/mut.py, /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/sym.py, /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/dup.py, /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/ten2.py. Log of the pair check: /tmp/claude-0/s/621433997555/scratchpad/revQ/critic/d/lpcheck2.log.