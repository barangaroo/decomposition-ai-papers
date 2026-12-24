# Outside review of order63/PROFILES.md and novelty search (final)

Readers outside g8-theory plus a critic. **Verdict of all: no error found.** No problem can make a false bound. Since 21:38 UTC the four counting cells are also proved by LP certificates alone (audit, g8-theory 36c15136), so THEOREM.md no longer depends on PROFILES.md; this review is an extra check.

## proofs: no error found

I found no mistake in the proofs, and no real graph was rejected in any test.

**Hand cells.** Both are correct as implications. The minimum degrees 3 and 4 follow from the stated bounds. The count 4 + 12*2 = 28 > 27 is valid, because every vertex within distance 3 is distinct at girth >= 8.

**Lemmas.** Lemmas 1 to 4 all follow, including 3a, 3b, the ranges over which J is minimised, the ceiling, the replacement of J, and the claims about rows outside the tree. The balanced-completion statement is true. If B is the unknown part and B* its balanced version, then B_k <= B*_k for every prefix length k. So min over i of (A_i + B_{j-i}) <= min over i of (A_i + B*_{j-i}).

**Numerical tests.** About 18,600 true graphs of girth >= 8, in both orientations, gave 0 rejections. The Lemma 3 bounds were attained with slack 0 thousands of times, so the tests were not empty.

**Independent enumeration (beyond my part).** I wrote my own program from the text alone. It reproduces every entry of the table in PROFILES.md:
- a, b, dmax, dmax', R_j and C_j for the four cells;
- 0, 0, 5 and 258 row-degree multisets;
- Lemma 3 bounds 24 to 25 for (28,34) and from 29 up for (28,35);
- profiles left 0, 0, 0 and 1, the last being D = 5 with ten tree rows of degree 4.

**Bounds in "assumes".** All 67 cells that are in the campaign table agree with it. None of the 223 values is below a lower bound I could derive. Apart from the chained outputs (27,35) and (28,34), only four values are stronger than table plus deletion: (22,26)<=78, (23,25)<=78, (25,34)<=102 and (26,36)<=109. These need their own proofs.

The claims stay conditional on those inputs and on the table. The weakest point is ex(26,34) <= 104: with 105 instead, profiles survive in both (28,34) and (28,35).

Problems raised:
- PROFILES.md, Lemma 4 (iii): The last inequality rem <= (D+F)Q is implied by rem <= DQ, so it does nothing. Harmless. (could make a false bound: False)
- implications63.jsonl, line for (28,34), versus the PROFILES.md statement that 'assumes' is the exact list used: A full run of test (v) as written also looks up the cell (27,30), which is not in the list. With (27,30) set to infinity the result is still 0 profiles, and the value 98 is in the table. This is only an incomplete description. (could make a false bound: False)
- PROFILES.md and README.md, inputs of (28,34) and (28,35): The text does not say how critical ex(26,34) <= 104 is. With 105 instead, 1 profile survives in (28,34) and 45 survive in (28,35). README.md names (27,35), (28,34) and (25,34) for the split (28,35), but raising (25,34) by 1 does not change the surviving profile list. The dependence on (26,34), a table value that the table README calls conditional on Afzaly-McKay completeness, should be stated explicitly. The implications themselves are not affected. (could make a false bound: False)

Checked:
- Hand cell (27,35), K=111: 111-108=3 and 111-107=4 give the minimum degrees. A large-side vertex of degree >= 4 forces 4 small-side vertices, >= 12 large-side vertices and >= 24 further small-side vertices, all distinct, so 28 > 27. Hence the large side is 3-regular and has 105 edges. Hand cell (27,36), K=113: 113-110=3 and 113-109=4, same count, 108 edges.
- Lemma 1: the deletion bound. The balanced-completion claim is proved by the prefix-minimum argument and also confirmed exhaustively on 43,344 small cases.
- Lemma 2: both inequalities and both dmax values, recomputed for all four cells.
- Lemma 3a: n2 = (degree sum of the root's columns) - D, its lower bound s, its upper bound M-1, and why values > N may be dropped (the true n2 always gives a value <= w <= N).
- Lemma 3b: the identity for d(r')-1, the three parts of the sum, the correction by s_h, 'at most once' for the third part, and the ceiling of the average. The ranges of d_c and L_c contain the true values because dmax-t >= 1, so the minimum is a valid lower bound. The replacement (t-1)hs+q is valid because the sum of L_c(d_c-1) equals the sum of n2(r) >= hs. My dynamic program for J was compared with brute force on 150 small instances.
- Lemma 4 (i) to (v), including: a distance-3 column has exactly one edge to T; an F column has none; an outside row meets no root column and at most one distance-3 column per root column. These structural claims were also asserted on about 1.4 million (root, outside row) pairs in real graphs, without failure.
- The remaining (28,35) profile: |T|=11, w=35, F=0, tree degree sum 45, rem=68, Q=17, outside degrees 3 to 5, and equal numbers of degree 3 and degree 5 rows, so exactly the 9 cases x=0..8. The row lists in the jsonl file match these 9 cases.
- Tests on true graphs, root = maximum-degree row with largest w, both orientations: all 182 campaign certificate graphs (extremal), W(2), W(3), 87 random and 88 near-extremal subgraphs of W(3), 87 subgraphs of W(2), 87 random greedy graphs up to 40+40, and about 18,100 small graphs. Three choices of U were used: the exact degree prefix sums of the graph (the sharpest possible R and C), the exact per-graph U for all sub-cells (small graphs only), and table plus deletion. 0 rejections.
- Own enumeration of all four cells from the text alone: same multiset counts, same bound ranges, same surviving profiles. It gives the same result when every cell not listed in 'assumes' is set to infinity, so the lists are sufficient.
- Field 'assumes': 223 distinct cells, consistent across the four lines; compared with the table, with the deletion closure (started from the trivial bound n + floor(m^2/4)), and with lower bounds obtained from the table, from W(3) and by vertex deletion or addition.
- Sensitivity: raising (22,26), (23,25), (25,34) or (26,35) by 1 leaves the surviving profile list of (28,35) unchanged. Raising (26,34) by 1 leaves 45 profiles in (28,35) and 1 in (28,34). Raising (26,35) by 1 breaks the hand proof of (27,35), and raising (26,36) by 1 breaks that of (27,36).

Not checked:
- The 9 CNF files of (28,35), their encoding (Lemma 5, penc.py) and their proofs: I did not rebuild or rerun any SAT or cake_lpr step.
- The truth of the inputs: the campaign table itself, and ex(22,26)<=78, ex(23,25)<=78, ex(25,34)<=102, ex(26,36)<=109. The table README says 71 of its values rest on completeness of the Afzaly-McKay lists; (26,34):104, which matters most here, is one of them.
- The other splits of the order-63 claim: (29,34), (30,33), (31,32) and the deletion splits.
- The author's own enumeration program; I compared only with the numbers printed in PROFILES.md and the jsonl file.
- For graphs with more than about 10 rows, test (v) was run only with table-type U and not with the exact per-graph U, so it is weak there except near extremal graphs. Few test graphs had a, b >= 3 from the table (28 orientation cases); most tests used the graph's own degree sums or a, b of 1 or 2.
- The sensitivity run with (27,35) raised by 1 in cell (28,35) timed out at 40 s.

## own_enumeration: no error found

I found no error. My own program, written from the text alone, reproduces every number in the table "What the enumeration must give".

**Surviving profiles per cell**
- (27,35) at 111 edges: 0 (no row degree multiset exists).
- (27,36) at 113 edges: 0 (no row degree multiset exists).
- (28,34) at 111 edges, root side 34: 0. There are 5 degree multisets, with Lemma 3 bounds 24 to 25.
- (28,35) at 113 edges, root side 28: exactly 1. It has D = 5, all five root columns with two further rows, all ten of degree 4, and w = 35. There are 258 degree multisets, with bounds from 29 up.

**The lists.** R_j, C_j, a, b, dmax and dmax' all agree with the text.

**Lemma 3 is not needed for the last column.** If I drop Lemma 3 and the degree-multiset test completely, the counts stay 0 and 1. The result needs only the tree conditions (i), the column prefix test (iv) and the deletion lemma (v). In (28,35) even (iv) can be dropped, one test at a time.

**No true profile was wrongly excluded.** I tested this on extremal graphs, on W(3) subgraphs including the 112-edge graph on 31+32, and on about 80,000 small random graphs.

**The remaining profile, beyond my assigned part.** I refuted it independently, using a hand count plus my own SAT encoding.

**What the result depends on.** Four uses of three assumed bounds are critical: ex(26,34) <= 104 in both cells, ex(27,31) <= 100 for (28,34), and ex(26,30) <= 95 for (28,35). Raising any one of these by 1 leaves extra profiles; raising any other single bound by 1 changes nothing. I took these bounds as given and did not re-prove them. They equal the values in the exact table.

Problems raised:

Checked:
- Read PROFILES.md and re-derived Lemmas 1 to 4 and the two hand arguments for (27,35) and (27,36). I found them valid. The condition L_c <= (dmax - t) d_c in Lemma 3b is only a relaxation of L_c <= d_c; using L_c <= d_c instead gives the same results.
- Compared the bounds in implications63.jsonl with exact_table.csv: no assumed bound differs from the table where the table has the cell. For each of the four cells, 46 to 104 of the assumed bounds are for cells not in the table.
- Recomputed R_j and C_j for j = 1..8 in (28,34) and (28,35): identical to the text. a, b, dmax and dmax' are also identical in all four cells.
- Enumerated the row degree multisets: 0, 0, 5 and 258, with Lemma 3 bounds 24 to 25 for (28,34) and 29 to 35 for (28,35). The multiset recursion was checked against brute force on five small cases. My first version had a break/continue bug, which I found and fixed.
- Enumerated all profiles satisfying (i) for every D. For (28,34): 16, 123 and 12 for D = 3, 4, 5. For (28,35): 10, 667, 964, 63 and 1 for D = 3 to 7. After all tests, 0 and 1 profiles survive. Only listed bounds were used; for the 32 and 5 unlisted cells the test was skipped.
- Dropped tests one or several at a time. (v) is essential in both cells. (iv) is not needed on its own. (ii), (iii) and Lemma 3 can be dropped together without changing the 0 and the 1.
- Compared test (v) with brute force over all subsets of the tree on 70 sampled profiles: no disagreement.
- Raised each assumed bound by 1 in turn. Only U(26,34)=104 (1 profile) and U(27,31)=100 (2 profiles) matter for (28,34). Only U(26,30)=95 (2 profiles) and U(26,34)=104 (45 profiles) matter for (28,35).
- Tested for wrong exclusion on 182 extremal graphs from the table's certs folder, in both orientations where a, b >= 2: 262 tests and 1658 roots, 0 failures. This includes cells close to the target with a = b = 3: (28,31) at 103, (28,33) at 108, (29,30) at 103 and (30,31) at 108. There the true profile was found in the full enumeration and survived. The Lemma 3 bound was met with equality 32 times.
- Tested for wrong exclusion on annealed subgraphs of W(3) and its dual, including 112 edges on 31+32 (also found: 112 on 29+34 and 30+33): 0 failures.
- Tested for wrong exclusion on 79,704 random small graphs of girth >= 8, using the sharpest valid bounds (the maxima of the graph itself): 70,814 single-orientation tests with a, b >= 2, 0 failures. The full graph set has maximum degrees 2 to 9.
- Refuted the remaining (28,35) profile independently. With x rows of degree 5 outside the tree, x = 0, 1, 2 is excluded by hand: a column outside the root has sum of (d-1) <= 8 over its outside rows, so 3x >= 8. x = 3 and x = 4 were each refuted in 56 cubes by CaDiCaL without proof files. x = 5 to 8 were refuted by CaDiCaL and verified by cake_lpr. Satisfiable controls of the encoding decoded to graphs of girth >= 8.

Not checked:
- The assumed bounds U(p,q) themselves were taken as given, including the three critical ones (26,34) <= 104, (27,31) <= 100 and (26,30) <= 95. Whether the bounds for cells outside the exact table are proved elsewhere was not examined.
- None of the thread's programs, CNF files, proofs or the README were opened, as instructed. My refutation of the remaining profile does not check their 9 CNFs.
- My x = 3 and x = 4 refutations have no verified proof files. My plain encoding without the extra constraints did not finish x = 0 in 500 s, and a control with 62 outside edges did not finish in 200 s.
- The overall argument that a 63-vertex graph has at most 112 edges (the other size splits) was not checked.
- For the 112-edge graph on 31+32 (a = b = 2) the full profile list is over 300,000. There I checked only that the true profile passes every test, not that it appears in the full enumeration. The same holds for 21 of the extremal-graph cases.
- The W(3) subgraphs I found in the target cells have only 109 edges for (28,34) and 110 for (28,35). In those two cells a or b is below 2, so they were skipped as controls.
- One of my temporary proof files grew to about 1.3 GB, over the 200 MB limit. I stopped that run and deleted the file; my folder is now 168 KB.

## last_profile: no error found

The one remaining profile of (28,35) at 113 edges is impossible. I refuted it with my own encoder, written without opening penc.py. This covers all 9 degree-list cases x = 0..8 at once. It is conditional on the bounds used for minimum degree 3 on both sides: U(27,35)=110 and U(28,34)=110.

**Hand check of the text**
- The tree has 1+10 = 11 rows. Its edges number 5 + 10*4 = 45, so rem = 113-45 = 68.
- Reach is w = 5+10*3 = 35 = N, so F = 0. That leaves 17 outer rows and 30 distance-3 columns in 5 groups of 6.
- Two columns of one group on the same outer row would close a C4 (same tree row) or a C6 (two tree rows under the same root column). So every outer row has degree at most 5. This follows from girth alone; "D = maximum degree" is not needed.
- The lower bound 3 comes from Lemma 1: a = 113-U(27,35) = 3 and b = 113-U(28,34) = 3.
- The mean outer degree is 68/17 = 4, so (number of 5s) = (number of 3s) = x with 2x <= 17. Hence x = 0..8, and the 9 cases are complete.
- I recomputed R_j and C_j for j = 1..8 from the "assumes" list, and both match the text.

**My proof, with no split on the degree list**
- Assumptions used: girth >= 8, each outer row has degree >= 3, each of the 30 columns has >= 2 outer rows, and at least 68 outer edges. I did not use the maximal column degree, any longer C_j/R_j prefix test, the maximality of w(r), or any deletion inequality.
- An outer column of outer degree k forces at least 4(k-2) misses among its k rows, and each row can miss at most 2 groups. So k <= 4.
- The total number of misses is at most 85-68 = 17, so some group has at most 3 misses. I take it as group 0. Its six column degrees give 21 configurations up to symmetry.
- The rows on its fullest column are fixed up to an explicitly enumerated symmetry. The hardest configurations are split further by which groups the next rows miss.

**Result**
- There are 417 leaf CNFs. All 417 are UNSAT in CaDiCaL and all 417 give "s VERIFIED UNSAT" in cake_lpr. No SAT answer occurred.
- A separate audit script regenerated the 21 configurations and confirmed that no node of the case tree is missing. It reuses my encoder's own list of row-pattern representatives.
- Solver time was about 2720 s on the leaves, with a longest leaf of 41 s, plus about 1030 s on nodes stopped at a 190 MB proof limit and then split. Checking took about 1130 s.

**Controls: all passed**
- The encoder agreed with a separate BFS girth test on 600 random small instances (394 valid, 206 invalid).
- A planted 105-edge graph cut from the generalized quadrangle GQ(2,4), with the same tree, was accepted. A free search with its degree list also found a valid graph.
- 120 randomly relabelled real graphs, put into my canonical form, were all accepted, so the symmetry breaking did not lose them.
- Relaxed totals of 60 to 66 outer edges are SAT with valid graphs. The largest is a 28 x 35 graph with 111 edges and girth >= 8, only two edges below the refuted total.

Problems raised:

Checked:
- By hand: 11 tree rows, 45 tree edges, 68 remaining edges, F = 0, at most one edge from an outer row to each group of 6, outer degrees 3 to 5, and completeness of the 9 cases x = 0..8
- R_j and C_j (j = 1..8) for (28,35) at K = 113, recomputed from the 'assumes' field; they match PROFILES.md
- Minimum degrees a = b = 3 depend only on U(27,35)=110 and U(28,34)=110. My refutation needs no other degree information
- Own CNF encoder and symmetry breaking, written without looking at penc.py. I read Lemma 5 in the g8-theory README only after my encoder and split were finished
- All 9 degree-list cases refuted together: 21 configurations, 417 leaf CNFs, 417 UNSAT, 417 'VERIFIED UNSAT' by cake_lpr
- Coverage audit of the case tree: 21 configurations regenerated from scratch, 0 missing nodes, 0 unverified leaves
- A first, weaker version of the split also refuted 18 of the 21 configurations with verified proofs; the other 3 were finished only by the final version
- Controls: 600 random instances against a BFS girth test, the planted GQ(2,4) graph, 120 relabelled real graphs in canonical form, and SAT with valid graphs at 60 to 66 outer edges (up to 111 edges in total)
- The thread's own record lists exactly the 9 degree lists x = 0..8, each marked 's VERIFIED UNSAT', with 4.9 to 31.2 s each

Not checked:
- That this is the only profile left for (28,35), i.e. the enumeration with Lemmas 3 and 4. My part starts from this profile
- The bounds U(p,q) themselves, including U(27,35)=110 and U(28,34)=110, and the claims for (27,35), (28,34) and (27,36)
- The 9 exact-degree-list CNFs one by one. I tried x = 4 with weak symmetry breaking and stopped it after about 8 minutes at a 1.6 GB proof. The 9 cases are covered by the combined proof instead
- penc.py, its CNFs and its proofs: not opened or rerun
- The case split and symmetry breaking are proved by hand and tested by controls, not formally verified. cake_lpr verifies only each single CNF
- Proof files were deleted after checking because of the disk rule. The scripts and the log with CNF hashes are in /tmp/claude-0/s/621433997555/scratchpad/revR/c (enc.py, split.py, canon.py, audit.py, controls.py, ctl2.py, ctl3.py, canon.out)
- Whether 112 edges (67 outer edges) is attainable in this profile

## novelty: no error found

NOVELTY ONLY; I did not check the proof in PROFILES.md. I found no source that proves the exact values for girth >= 8 on 63 (112) or 64 (115) vertices, or for girth >= 10 on 63 (90) or 64 (92). I also found no table of ex(m,n;{C4,C6}) covering m+n = 63 or 64, or the cells (25,34) = 102 and (26,36) = 109. "Not found" is not proof of absence, since web search and Zenodo search are weak for this kind of table.

1. Afzaly-McKay page, https://users.cecs.anu.edu.au/~bdm/data/extremal.html (server date of last change: 9 Oct 2026).
- Bipartite girth >= 8 is exact up to n = 62: 57:98, 58:100, 59:103, 60:105, 61:108, 62:110. n = 63 is ">=112" (93 graphs) and n = 64 is ">=115" (5 graphs), both in "maybe" files.
- Bipartite girth >= 10 is exact up to n = 62: 60:85, 61:87, 62:89. n = 63 is ">=90" (13407 graphs) and n = 64 is ">=92" (2412 graphs), both "maybe".
- The page defines "maybe" as "we didn't prove that more edges are impossible". So the four VALUES are already published as best known, and only the upper bounds would be new.
- The page also says that in all cases where they did not prove that all extremal graphs are present, "we are confident that we have them all". That is a published belief that these values are right and should be credited.

2. The rectangular cells.
- The page has no table by side sizes, but its files give information. I decoded four of them and computed the sides.
- n=59, 103 edges ("some" file, 2 graphs): only (28,31) and (29,30).
- n=62, 110 edges ("some", 9 graphs): (25,37), (29,33), (30,32), (31,31).
- n=63, 112 edges ("maybe", 93 graphs): (25,38), (28,35), (29,34), (30,33), (31,32).
- n=64, 115 edges ("maybe", 5 graphs): (30,34), (31,33), (32,32).
- So IF the "some" lists are complete, which the authors believe but do not claim to have proved, then ex(25,34) <= 102 and ex(26,36) <= 109 follow at once. A paper should say this and present these two bounds as first proofs, not as unexpected values.
- The listed (28,35) graph with 112 edges fits the claimed ex(28,35) <= 112, which is then sharp. I saw no conflict between the page and any of the four claimed bounds.

3. Afzaly's thesis (ANU 2016, "Generation of Graph Classes with Efficient Isomorph Rejection"; copy read: https://typeset.io/pdf/generation-of-graph-classes-with-efficient-isomorph-4r3tr84muj.pdf).
- Table 3.17 (bipartite, no C4, C6) ends at n = 61 with 108. Table 3.18 (bipartite, no C4, C6, C8) ends at n = 62 with 89. Neither has 63 or 64.
- Table 3.15 (all graphs of girth >= 8) ends at n = 60 with 105.
- Table 3.9 has rectangular values, but only for C4-free graphs. The abstract's "n <= 64" is the range of the program, not a claim of values.
- arXiv has one paper under the author name Afzaly, on subfactors. I found no published version of the papers the page calls "in preparation".

4. Papers on ex(m,n;{C4,C6}).
- Neuwirth, https://arxiv.org/abs/math/0102210: general bounds; the exact value it is cited for covers very unbalanced sides (n >= floor(m^2/4)). No table for this range.
- Garcia-Vazquez, Balbuena et al., "On extremal bipartite graphs with high girth" (https://www.sciencedirect.com/science/article/abs/pii/S1571065306001065): for {C4,...,C2t}, exact only for m=n=2t and 2t+1, so 6 and 7 here (abstract only).
- Abajo-Dianez, "Exact values of ex(v;{C3,...,Cn})": small orders, not bipartite (seen in search extracts only).
- Lazebnik-Wang survey, https://arxiv.org/abs/2503.07915: constructions and asymptotics; I searched its text only in part.
- Pemmasani, https://arxiv.org/abs/2612.06440 (3 Dec 2026), with OEIS A397315: names the same rectangular problem but gives values only for very small grids and the wide range covered by Neuwirth.

5. OEIS: no sequence for either problem. I searched the terms 94,96,98,100,103,105,108,110 (no result) and 105,108,110,112,115 and 78,...,89 and 85,87,89,90,92 (only unrelated hits on the first page), plus several text queries.

6. LDPC, Zenodo and 2026 computer-made papers: no table of the most ones in a girth-8 matrix. The nearest are https://zenodo.org/records/25223350 (girth 5, radius 3), https://zenodo.org/records/25211521 (z(12,13;3,4)), and arXiv 2608.08154, 2609.18429 and 2605.01120 (other Zarankiewicz variants).

Safe wording for a paper: "The lower bounds are due to Afzaly and McKay, who list these values as best known; to our knowledge the matching upper bounds have not been proved before."

Problems raised:
- Any novelty statement about (25,34) = 102 and (26,36) = 109: Not an error, but a credit point. The page's lists for n = 59 (103 edges, 2 graphs) and n = 62 (110 edges, 9 graphs) contain no graph with sides (25,34) or (26,36), and the authors say they are confident the lists are complete. So ex(25,34) <= 102 and ex(26,36) <= 109 already follow from a published but unproved belief. A paper should say so and claim only the first proof. (could make a false bound: False)
- Any novelty statement about 112, 115, 90 and 92: The numbers themselves are already on the Afzaly-McKay page as best known values with graphs attaining them. Only the upper bounds can be claimed as new; the lower bounds must be credited to Afzaly and McKay. (could make a false bound: False)

Checked:
- Raw HTML of the live Afzaly-McKay page: legend and all rows for bipartite girth >= 8 and >= 10 from n = 57 to 64
- The page's sparse6 files for girth >= 8 with n = 59, 62, 63, 64: decoded with my own script; vertex count, edge count, connectedness, bipartiteness and side sizes computed (I did not test the girth)
- Afzaly's 2016 thesis from the typeset.io copy: abstract, sections 3.3.9 and 3.3.10, and result tables 3.8 to 3.18
- 26 different web searches: Afzaly/McKay, thesis, OEIS, ex(n;{C4,C6}), ex(m,n;{C4,C6}), girth 10, Balbuena et al., Abajo-Dianez, triangle-free configurations, LDPC matrices, bi-regular cages, SAT and LRAT certificates, GitHub, Zenodo, and 2026 computer-generated papers
- Direct OEIS searches by numerical terms and by text
- 8 Zenodo API queries (top 20 titles each) and 9 arXiv API queries, one of them a retry
- arXiv 2612.06440 and OEIS A397315, the closest recent work: opening sections, table and data references read
- Keyword scan (girth, C6) of arXiv 2608.08154, 2609.18429, 2605.01120, 2605.29658, 2604.04111, 2610.05442; no girth-8 table seen
- The thread's four claims against the page's graph lists: no contradiction found

Not checked:
- The mathematics of PROFILES.md, the enumeration, the CNFs and the certificates (outside this part); no solver was run
- Whether the page's lists for n = 59 and n = 62 are really complete; the authors do not claim a proof
- The girth of the graphs in the downloaded files
- core.ac.uk refused access (HTTP 403) to its thesis copy. The typeset.io copy, a separate public search hit, was already in the same download batch and is what I read; I did not compare it with the ANU repository version
- Full texts of the Garcia-Vazquez/Balbuena papers (including the Ars Combinatoria one) and of Abajo-Dianez: abstracts or search extracts only
- Zenodo record 24743151 (data for arXiv 2612.06440): its API answer could not be read, so its contents were not inspected
- GitHub repositories were not searched directly, only through web search
- MathSciNet, zbMATH, Google Scholar, theses in other languages, older archived versions of the McKay page, and unpublished work by Afzaly, McKay or others; asking McKay directly would be the best remaining check
- Zenodo results beyond the first 20 per query; its search matches loosely and returns very many hits
- arXiv papers whose abstract does not mention girth, C4/C6 or similar words

## critic: no error found

The counting part can be accepted as a set of implications. If the listed bounds on smaller cells are true, then ex(27,35) <= 110, ex(28,34) <= 110, ex(27,36) <= 112 and ex(28,35) <= 112. I found no false bound. This does not yet prove "at most 112 edges on 63 vertices"; see REMAINS.

**Reported problems.** All five are real but harmless, and none can make a false bound.
- The extra inequality in Lemma 4 (iii) does nothing.
- The (27,30) lookup is missing from the (28,34) list. It is not needed: my program used only listed bounds and still got 0.
- The dependence on (26,34) <= 104 should be stated. It is larger than reviewer 1 said, because (27,31) and (26,30) matter too.
- The two novelty remarks concern credit only.

**Own enumeration.** I wrote a very small program that uses only Lemma 1 on subsets of the root tree, the column prefix test and the edge counts. It uses no Lemma 3 and no row-degree multisets.
- It leaves 0, 0, 0 and 1 profiles. The one left is D = 5, with ten tree rows of degree 4 and w = 35.
- So Lemma 3, the most delicate text, is not needed for the result.

**Which inputs matter.** Of the 65 and 169 listed bounds for the two larger cells, four each are enough, with all others dropped together:
- (28,34) needs (26,34) <= 104, (27,31) <= 100, (27,34) <= 108 and (28,33) <= 108.
- (28,35) needs (26,34) <= 104, (26,30) <= 95, (27,35) <= 110 and (28,34) <= 110.
- The hand cells need (27,34) <= 108 and (26,35) <= 107 for (27,35), and (27,35) <= 110 and (26,36) <= 109 for (27,36).

**Weak point nobody stated.** ex(26,30) <= 95 is one of the cells the thread's README lists as not strictly proved. With the proved value 96, one more profile survives in (28,35): tree-row degrees 3,5 on one root column and 4,4 on the other four. I refuted that profile too, by SAT with verified proofs. With this addition (28,35) needs only (26,30) <= 96, and none of the four cells depends on the cells marked open in the campaign's status file. This addition is my own work and needs a second look before it is used.

**Last profile.** I refuted it with my own encoder: 9 degree lists, 159 CNFs, all UNSAT and all accepted by cake_lpr. This agrees with the thread's 9 cases and with reviewers 2 and 3.

**The 63-vertex argument.** The four cells are what it needs. With the table plus (22,26), (23,25), (25,34) and (26,36), deletion gives at most 110 for m <= 24 and exactly 112 for (25,38) and (26,37). It gives only 113 for (27,36) and 114 for (28,35). (27,36) at 113 needs (27,35), and (28,35) at 113 needs (27,35) and (28,34). There is no circularity, because every assumed cell has a smaller m+n.

**REMAINS**
1. The splits (29,34), (30,33) and (31,32) at 113 edges, which use another method. Deletion gives only 113 there. The reviewed README has (30,33) and (31,32) open. A later commit of the thread claims (30,33) is done and one pair of (31,32) is left. I did not check any of these.
2. Proofs of the inputs. For the four cells these are (26,34) <= 104, (27,31) <= 100, (28,33) <= 108, (26,36) <= 109, and (26,30) <= 95, or 96 with my addition. The bounds (27,34) <= 108 and (26,35) <= 107 follow from (26,34) by deletion. The other splits need further cells that are still open.

Problems raised:
- PROFILES.md and order63/README.md, inputs of (28,35): (28,35) <= 112 depends critically on ex(26,30) <= 95, which README section 4 lists as not strictly proved. This is not stated at that cell. With 96, the profile with tree-row degrees (3,5),(4,4),(4,4),(4,4),(4,4), D = 5, w = 35 also survives. My SAT run refutes it with verified proofs, so adding it would remove the dependence. The implication as written is correct. (could make a false bound: False)
- order63/README.md, row (28,35): The row names (25,34) <= 102 as an input, but it is not needed. The bounds that matter are (26,34) <= 104, (26,30) <= 95, (27,35) <= 110 and (28,34) <= 110. For (28,34) they are (26,34) <= 104, (27,31) <= 100, (27,34) <= 108 and (28,33) <= 108. These short lists should replace the long ones in the text. (could make a false bound: False)
- PROFILES.md, Lemma 4 (iii): The inequality rem <= (D+F)Q does nothing, because rem <= DQ is stronger. Harmless. (could make a false bound: False)
- implications63.jsonl, line (28,34): A full run of test (v) also looks up (27,30), which is not listed. It is not needed: with it skipped the result is still 0 profiles. (could make a false bound: False)
- order63/README.md, Claim A as a whole: Claim A is not proved yet, as the README itself says. In the reviewed version (30,33) and (31,32) are open, and several input cells are only conditional. The four counting cells must not be quoted as unconditional theorems. (could make a false bound: False)
- Any novelty statement: The credit points of reviewer 4 look reasonable, and the thread's README itself says the lower bounds 112 and 115 come from the Afzaly-McKay page. I did not check the web sources again. (could make a false bound: False)

Checked:
- Read PROFILES.md, the order63 README, and Lemmas 1-5 in the g8-theory README. Re-derived the two hand cells and Lemmas 1 to 4, and found no gap.
- Recomputed the deletion closure from exact_table.csv plus the four extra values. All 'assumes' entries for all four cells equal my values. No table value is contradicted. Every assumed cell has m+n <= 61, or <= 62 for (27,36) and (28,35).
- All splits m = 1..31 of 63 by deletion. With the four cells added, only (29,34), (30,33) and (31,32) stay at 113.
- Own enumeration program (prof.cpp), both root sides, using only bounds listed in 'assumes'. (28,34) with root side 34 gives 0 profiles. (28,35) with root side 28 gives exactly the one stated profile. (27,35) and (27,36) with the large side as root give 0.
- Control of that program: 264 tests on the table's certificate graphs, both orientations where a, b >= 2. The true root profile was in the printed list in all 264. A first run showed 2 missing and 1 timeout. The 2 missing were caused by running out of memory in the control, not by a wrong rejection, and all pass after the fix.
- Sensitivity: each assumed bound raised by 1, and a joint reduction to four bounds per cell. Critical by +1, apart from the bounds that give a and b, are (26,34) and (27,31) for (28,34), and (26,30) and (26,34) for (28,35). Dropping (22,26), (23,25) or (25,34) changes nothing in the four cells, so the README's mention of (25,34) for (28,35) is not needed.
- All open cells set to their strictly proved bounds at the same time (g8-d status.csv): (28,34) stays at 0 profiles; (28,35) gets exactly one extra profile, caused by (26,30) = 96.
- Stated profile of (28,35): own encoder, degree lists x = 0..8, 159 leaf CNFs, all UNSAT and all 's VERIFIED UNSAT'. Splits are complete by construction, since each cube step lists every position of one row in one group, or none.
- Extra profile (3,5 on one root column, 4,4 on the other four): same encoder, x = 0..8, 321 leaf CNFs, all UNSAT and all 's VERIFIED UNSAT'.
- Encoder controls: 150 small random cases gave the same SAT/UNSAT answer with and without symmetry breaking and the extra counting clauses, and every model had girth >= 8 by BFS. Models near the target were found with 107 and 109 edges on 28+35, girth >= 8.
- Reviewer 2's hand argument that x = 0, 1, 2 is impossible: re-derived and correct. The sum of (d-1) over the outside rows on a column is at most 8, because the 8 tree rows in the other groups are each reached at most once. This gives 3x >= 8.
- Claim B: 116 edges on 64 vertices force a vertex of degree <= 3, which leaves at least 113 edges on 63 vertices. Correct.

Not checked:
- The truth of the input bounds: (26,34) <= 104, (27,31) <= 100, (28,33) <= 108, (26,36) <= 109, (25,34) <= 102, (26,30) <= 95, (22,26) <= 78, (23,25) <= 78 and the rest of the table. I relied on the campaign's status file for which cells count as strictly proved.
- The LP certificates and claims for (29,34), (30,33) and (31,32).
- The thread's own programs and its 9 CNFs and proofs were not rerun. My refutation and those of reviewers 2 and 3 replace them.
- Reviewer 3's case split was not re-run or checked line by line.
- The novelty statements of reviewer 4. I did no literature search.
- My symmetry breaking (largest matrix under row, column, tree-row and group swaps) rests on a standard hand argument and small tests; it is not formally verified.
- Two near-target controls gave no answer in 240 s. One, with 59 outside edges, is impossible because 30 columns need at least 60. The other, with 66 edges, stayed undecided. The control run then hit its time limit, so 64 is the largest satisfiable outside total I confirmed, and the satisfiable controls planned for the extra profile were never run.
