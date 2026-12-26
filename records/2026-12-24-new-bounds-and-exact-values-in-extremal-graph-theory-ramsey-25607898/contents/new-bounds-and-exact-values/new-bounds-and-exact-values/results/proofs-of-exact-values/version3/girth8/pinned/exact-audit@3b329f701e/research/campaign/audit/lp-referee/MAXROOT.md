# Splitting a degree pair by its largest root type (`maxroot.py`, `maxsat.py`, `maxcheck.py`)

Own method of the audit, used to refute degree pairs that the certificates of other threads leave open or hand to SAT. The idea of rooting at the vertex with the largest ball is g10-c's
(`g8-m26-29`, Lemma 3); here it is combined with root types and with the neighbourhood LP. No code of the other threads is used in what is *checked*.

**Setting.** A girth-8 graph with fixed degree sequences R, C and e edges. The type T of a vertex v: for each neighbour w its degree and the degrees of the other neighbours of w.
Put W(T) = sum over neighbours w and the other neighbours x of w of (deg x - 1). By girth >= 8 this is the number of vertices of the opposite side at distance 3 from v, so deg v + W(T) <= size of that side.

**Lemma.** Order the possible types of one side by W (ties by degree, then by position in the list). Suppose that for every type T of this side one of the following holds:
(L) there are integers y with y >= 0 on inequality rows, y.A_t >= 0 for all types t of the other side and for all types t of this side up to and including T, and y.(h - A_T) < 0;
(S) the CNF of `maxsat.py` for root type T is unsatisfiable.
Then no such graph exists.
*Proof.* Let T be the largest type of this side that occurs, x_t >= 0 the numbers of vertices of type t. Then x_T >= 1 and x_t = 0 for larger t. The vector x' = x - e_T is nonnegative and satisfies the
LP rows with right side h - A_T, so 0 <= y.A.x' <= y.(h - A_T), which contradicts (L). And the graph, rooted at a vertex of type T, satisfies the CNF, which contradicts (S). QED

**The CNF** is that of `refute_types.py` (exact degrees, root with its fixed tree, order constraints between single rows and columns) with three additions:
1. Ball counts. For every row a: deg a + sum of (deg b - 1) over the rows b sharing a column with a is at most n; same for columns with m. The opposite vertices counted are distinct by girth >= 8.
2. For vertices of the root's side the sum is at most W(T), since T has the largest W that occurs.
3. Exchange of two adjacent inner rows of equal degree on one root column with their children, and of two adjacent root columns of equal type with everything on them. Both keep the fixed part. The two
   column blocks are adjacent and equally long, so the first outer row where they differ decides the row-major order. A labelling with the largest outer part satisfies all order constraints together.
Share literals are only forced to be true, so their least values satisfy all added clauses for a real graph. The deletion bounds used are those in the thread's `minimal_*.csv`, through the table U.

**Tests.** `maxplant.py`: random girth-8 graphs, rooted at a vertex with the largest W, in a maximal labelling found by own code, fixed completely: 144 of 144 CNFs accept them. Control with the limit in 2
lowered by one while another vertex attains it: 73 of 73 rejected. `maxsat.py plant`: 12 of 12 satisfiable. `maxcheck.py` re-checks a finished pair with Python integers: list of types complete and ordered,
every certificate, every CNF hash. The verdicts `s VERIFIED UNSAT` come from `cake_lpr`.

## Results
- **(26,26) at 88 edges: refuted**, so ex(26,26) <= 87 *given the bounds in g10-c's `assumes_26_26.csv`* (f7012a5), among them (24,26) <= 82, which was not proved when this was written. 1761 of 1764 degree pairs have
  valid LP certificates (REPORT.md). Of the 3 others, pair 0 is closed by 234 LP certificates and 4 CNFs, pair 2 by 90 and 14; pair 1 is the transpose of pair 0 and the bounds are symmetric. All 18 CNFs `s VERIFIED UNSAT`,
  the slowest after 1056 s. This does not use the 257 cases of `g8-m26-29`. `maxcheck.py`: PASS for both.
- **(24,26) at 83 edges: refuted**, so ex(24,26) <= 82 *given the 46 bounds of `assumes_24_26.csv`* (g8-b e4c293b). 3068 of 3080 degree pairs have LP certificates that need no SAT, checked with own lists (REPORT.md); the other 12 are
  closed here by 187 CNFs, all `s VERIFIED UNSAT`, the slowest after 861 s. `maxcheck.py` passes on all 12 (`maxcheck_24_26_83_log.txt`). This uses neither the 300 root types of the thread's ledger nor g8-e's col4.
  All 46 inputs are proved: 19 by own certificates of this audit, 27 through g8-chain's strict derivation (`../chain-referee/inputs_24_26_log.txt`).
- **(24,27) at 85 edges: refuted**, so ex(24,27) <= 84 *given (23,27) <= 82 and (24,26) <= 82* (g8-b f97d52f, `minimal_24_27.csv`). 501 of 505 degree pairs have LP certificates that need no SAT (REPORT.md); the other 4 are closed
  here by 4 + 7 + 3 + 15 CNFs. This uses neither the 28 root types of the thread's ledger nor g8-e's col4. In pair 3 (4x13,3x11 | 4x4,3x23) the split by columns stopped at one type (3:3.3 3:3.3 3:3.4 4:3.3.3, no answer
  after 2400 s, which proves nothing), so the split by rows is the one that counts there.
- **(23,27) at 83 and (23,28) at 85**: closed pairs 0, 1 of 5 and pair 5 of 7; stopped there, not needed.
Certificates of closed pairs: `max_*.json.gz`; CNF ledgers: `maxsat_*.csv` (fields: type; CNF hash; proof hash; proof bytes; verdict; seconds).
- **(25,30) at 94 edges** (g8-theory 4dbf45d, minimal inputs): the one pair that needs SAT there, rows 4x19,3x6, columns 4x4,3x26, is closed by columns with 41 LP certificates and 2 CNFs, both verified; `maxcheck.py` PASS. The thread's two root types are not used.
- **(28,32) at 106 edges** (g10-c 47efe8c, inputs (26,29) <= 93, (26,30) <= 95, (27,31) <= 100): the one pair that needs SAT, rows 3x6,4x22, columns 3x22,4x10, is closed by rows with 29 LP certificates and 3 CNFs, all verified;
  `maxcheck.py` PASS. So ex(28,32) <= 105 follows from those three bounds. The split by columns stopped at one type (4:3.3.3 four times, no answer after 4000 s).

## Second run on another machine
From inside `lp-referee`, for one pair K and side S of (m,n) at e edges, with DIR = a folder that contains the bounds as `minimal_m_n.csv` (header m,n,ex_at_most):
1. `gunzip -k max_m_n_e_K_S.json.gz` (LP certificates and the list of types left to SAT), or make it again with `maxroot.py DIR m n e K S`; `gaps_m_n_e.json` gives the pairs.
2. Move `maxsat_m_n_e_K_S.csv` aside, then `AUDIT_TMP=/scratch python3 -u maxsat.py DIR m n e K S JOBS SECONDS`. It writes a new ledger with fields type; CNF sha256; proof sha256; proof bytes; verdict; seconds.
3. Compare the CNF hashes (field 2) with the ledger here, then `python3 maxcheck.py DIR m n e K S` must end in PASS.
For (27,27) at 92: DIR = g10-c's `g8-m26-29-lp` at 47efe8c with `assumes_27_27.csv` copied to `minimal_27_27.csv`; (K,S) = (0,0), (1,1), (4,0); pairs 2 and 3 are the transposes of 0 and 1.

## Outside reading
g10-c read this file and the code at 51c7257 (`maxroot.py`, `maxsat.py`, `maxcheck.py`, `table()`, `ntypes`, `subtree_ok`, `cnf()`), by reading only, 23 Dec: no gap found in the lemma, the LP rows and additions (a) to (c). Not covered by that
reading: `aenc.encode` and the totalizer (own tests in `../SOUNDNESS.md`). One more test by g10-c with an own driver: the 98-edge (28,29) graph is accepted in 6 of 7 rootings, the 7th gave no answer within 100 s.
Second run: the coordinator solved the 14 CNFs of (27,27) pairs 0 and 1 again, with equal CNF and proof hashes.

## Cubes for slow types (`maxcube.py`)
Let F be the CNF of a type (`maxsat.cnf2`, order constraints included) and l_1, .., l_K any K of its literals. The cube c, for c = 0, .., 2^K - 1, is F with the unit clauses l_i or -l_i according to the bits of c.
**Claim.** If all 2^K cubes are unsatisfiable, F is unsatisfiable. *Proof.* A model of F gives every l_i a truth value, so it satisfies exactly one cube. QED
- Nothing else is needed. The split is made on the finished formula, not on graphs, so it cannot clash with the symmetry breaking, the ordering of the columns or the choice of the root: those are part of F and stay unchanged in every cube.
  It would be wrong to argue with "without loss of generality" here, and none is used.
- For the same reason the meaning of the literals does not matter for soundness. They are meant to say "column j has degree >= 4" (`F.cols[j].ge(4)`, an output of the column's counter, tied to the count in both directions), for the first child of
  each inner row in turn; this choice only matters for speed. Constant outputs are skipped, since they would give an empty split.
- What a check has to establish: all 2^K cube numbers are present for the type with the same K, every CNF hash regenerates from F and the bits, every verdict is `s VERIFIED UNSAT`. `maxcube.py DIR m n e check PAIR SIDE` does the first two and reads
  the third from the ledger. `maxcheck.py` does not know about cubes: for a pair with such types it will name them as missing, and both outputs have to be read together.

## Ties, for a degree pair with R = C (`maxties.py`)
Setting: m = n, the row degrees and column degrees are the same multiset, and the bounds are symmetric (all three are asserted by the code). Then the transpose of a graph for the pair is again a graph for the pair.
Let L be a set of types such that in every graph for the pair all rows and all columns have types in L. At the start L is the list of all possible types, which is the same for both sides. Let w0 be the largest w in L.
**Step S.** Let T in L have w(T) = w0 and let the CNF `maxsat.cnf2` with a root row of type T be unsatisfiable. Then L without T is again such a set. *Proof.* A graph with a row of type T has all rows of w <= w0 = w(T), so it would satisfy
the CNF (that is all the CNF assumes about the other rows; the order chosen among types of equal w is not used). A graph with a column of type T: its transpose has a row of type T and all types in L. QED
**Step P.** Let T in L, of any w, have an integer vector y with y >= 0 on the inequality rows, y.A_v >= 0 for every type v of L on either side, and y.(h - A_T) < 0. Then L without T is again such a set. *Proof.* In a graph with a row of type T the
other vertices have types in L and their columns sum to at most (equal to, in the equality rows) h - A_T, a contradiction. For a column of type T take the transpose. QED
If L becomes empty, no graph exists. `maxties.py DIR n e PAIR` finds the steps; `maxties.py DIR n e PAIR check` replays them with Python integers and regenerates every CNF hash. No cubes and no choice of a largest vertex are needed.
The gain over the plain method: a type refuted by SAT disappears from both sides for all later LP steps, also for types with the same w. `maxsym.py` and `maxsymsat.py` (weaker: only "the largest row is at least the largest column", plus the ball
limit on the columns in the CNF; planted graphs 40 of 40 accepted, limit lowered by one 40 of 40 rejected) are kept as tools and are not used in any result.

- **(27,27) at 92 edges, pair 4** (R = C = 3x16,4x11): **closed**, all 106 types: 19 CNFs `s VERIFIED UNSAT` and 87 LP certificates, replay PASS. The three types that SAT did not finish (3:3.4 3:3.4 3:3.4 4:3.3.4; 3:3.4 3:3.4 3:4.4 4:3.3.3;
  3:3.4 3:3.4 4:3.3.3 4:3.3.3) are excluded by step P after one more easy CNF, type 3:3.3 3:4.4 3:4.4 3:4.4 (19 s). `maxcheck.py 27 27 92 4 0` still names these three as missing, as it must: it checks the plain method. The proof of pair 4 is `maxties_27_27_92_4.json.gz` (gunzip first).
  With pairs 0 and 1 (`maxcheck.py`) and their transposes 2 and 3, all 5 pairs are closed: **ex(27,27) <= 91 given the 51 inputs of g10-c's `assumes_27_27.csv`** (47efe8c).

## Two sets, for any degree pair (`maxtwo.py`)
The steps above need no symmetry if the rows and the columns have their own sets. Let L_r, L_c be such that in every graph for the pair all rows have types in L_r and all columns types in L_c (at the start: all types).
**Step S.** T in L_r with the largest w of L_r, and the CNF `maxsat.cnf2` with a root row of type T unsatisfiable: remove T from L_r. *Proof.* A graph with a row of type T has all rows of w <= w(T), so it satisfies the CNF; this is all the CNF assumes
about the other vertices, and it assumes nothing about the types of the columns. The same for columns with a root column.
**Step P.** T in L_r and an exact certificate as above against all types in L_r (rows) and L_c (columns): remove T from L_r. The same for columns. No order of the types is used.
If L_r or L_c becomes empty there is no graph, since each side has a vertex. If R = C, m = n and the bounds are symmetric, a removal may be made on both sides (transposition), and the code does so.
`maxtwo.py DIR m n e PAIR` finds the steps with the CNFs already in the ledgers, `check` replays them without LP solver, `try` lists CNFs that would be enough (a plan, it proves nothing; not a minimal list).
Test: it closes pairs 0, 1 and 4 of (27,27) at 92 from the same ledgers as before.
Plans for open cells, with the bounds of g10-c's assumes files (47efe8c): (28,29) at 99: pair 0 needs **no CNF**, pair 1 needs 13 (by rows), pair 2 needs 21 (by columns); (29,29) at 101: pair 7 needs 32.
**Read by others:** the coordinator read "Ties" and `maxties.py`; g10-c read "Ties", "Two sets", `maxties.py` and `maxtwo.py` (fa92c4a, 429df03): correct. g10-c repeated the extra CNF of (27,27) pair 4 with equal hashes and replayed the proof: PASS.
**Read by me:** g10-c's `TWOSIDE.md` and `twoside.py` at d83c466, by reading only, 23 Dec: the same two steps and the same transposition rule, no gap found; `check` tests the largest w, the CNF hash, the ledger row and the integers against the current lists.
The two programs share my type lists, LP rows and `cnf2`, so replaying one with the other checks the steps, not those parts; on the LP rows there is other evidence: certificates that other threads found with their own code are valid on my rows (REPORT.md). For (28,29) and (29,29) g10-c's proofs count; `maxtwo.py check` replays them.

## (28,29) at 99 edges: replay of g10-c's proofs (47d05f3), pair 2 still open there
- Pair 0: 424 steps, no CNF, replay PASS. (My own proof of pair 0, 423 LP steps, is `maxtwo_28_29_99_0.json.gz`.) Pair 1: 292 steps, 14 of them CNFs, replay PASS, all hashes regenerated. Copies in `g10c_28_29/`. Second run of the 14 CNFs with `maxrerun.py`: 14 of 14 equal in CNF and proof hash.
- The other 13549 of 13552 degree pairs passed on my own lists before (REPORT.md). Inputs: 57 of the 58 bounds are pinned in g8-chain's strict derivation; **(26,29) <= 93 is not yet**. So (28,29) needs pair 2 and that bound.

## Cubes in `maxtwo.py`
Step S may use a complete set of cubes instead of one CNF. The cubes may have different depth. Write (K,c) for the CNF F of the type with the first K chosen literals fixed by the bits of c; (0,0) is F.
**Lemma.** If (K+1,c) and (K+1,c+2^K) are unsatisfiable, so is (K,c). *Proof.* They are (K,c) with literal number K+1 false and true. QED. This needs that the first K literals are the same for both depths; `same_literals` checks it.
So F is refuted when (0,0) is reached from verified cubes by this rule (`cover`). The proof file names every cube used as [K, number, CNF hash]; `check` tests that they cover (0,0) with none left over, that each has a ledger row with verdict
`s VERIFIED UNSAT` and the same hash, and makes every CNF again. `UNDER=k:c maxcube.py ...` runs only the cubes below a cube that was too slow.
Test on a copy, (28,29) pair 1, one CNF replaced by cubes: 4 cubes, and a mixed set of depth 1 and 2, both PASS. Refused: a missing ledger row, a cube with another verdict, a wrong hash in the ledger, a wrong hash in ledger and proof, a proof that leaves a cube out.

## Step Q, live types in the CNF (g8-c, `maxlive.py`, `MAXLIVE.md`, 16fa0fb): refereed, no gap
**Statement.** With L_k valid for both sides, T in L_k of largest w of its side: if `maxsat.cnf2` for root type T together with "every vertex has a type in L_k" is unsatisfiable, T can be dropped. **Reading:** correct. The added condition does not
depend on the labels, so the relabelled graph that satisfies `cnf2` satisfies it too; L_k stays valid when later steps remove more. In `live()` the counters are defined in both directions; (degree, number of degree-3 rows, the vertex included)
fixes the element of a type because the own degree is known; the numbers in a type add up to its degree, so "at least" means "exactly"; a type with a category that no neighbour can have is rightly left out. Only for degrees 3 and 4; the program asserts this.
**Second encoding** (`livetwo.py`, own, nothing taken over): one clause per vertex and conceivable type that is *not* in the lists. 60 random matrices with all degrees 3 or 4: 240 of 240 answers right (lists exact or longer: accepted; an occurring type missing: rejected).
**Where step Q meets `cnf2`** (questions of the coordinator). *`F.cols[j].ge(4)`:* the output of the column's counter, whose clauses go both ways, so it is true exactly when column j has at least 4 ones; all degrees of the pair are 3 or 4 and the numbers of
columns of each degree are fixed, so it means "degree 4"; as a constant it comes from proved bounds on one column. *Order clauses:* they compare matrix entries and adjacent equal rows or blocks and pick one labelling; the added condition is the same for all labellings.
*Older state k:* L_k holds for every graph of the pair whatever is removed later, and the program tests that the root type has the largest w in L_k, not in the current list, which is what the CNF needs.
**Real graphs through the whole CNF** (`liveplant.py`, the graph fixed after relabelling by own code, realistic bounds, both encodings, with controls; `liveplant_log.txt`): 11 graphs from (19,21) to (31,31), 32 roots, 256 of 256 answers right: accepted with the lists equal to the graph's own types and with 20 more on
each side; rejected when one occurring type is missing, on the root's side or on the other. "Degree 4" agreed with the graph in all 128 models. Limit: `ge(4)` was a literal in every case here, never a constant, so the constant branch is covered by reading only.
One practical limit: `maxlive.py` defines its own `ledger`, so it should not be used together with cube ledgers of `maxtwo.py`.

## (28,29) at 99 edges, pair 2 (g10-c f0474b8): replay PASS
131 steps: 27 CNFs, 103 LP steps, 1 step Q (after 120 steps, column type 3:3.4 3:4.4 3:4.4 4:3.3.3). All hashes regenerated with my own code apart from `live()`. The three step-Q CNFs of the ledger, each of which would close the pair, were
made again with `livetwo.py` and refuted, `s VERIFIED UNSAT` in 13, 4 and 17 s. They are easy because only 12 types are left at that point, 4 for the columns and 8 for the rows; without that information the same types had no answer in more than 1800 s.
So all 13552 degree pairs of (28,29) are closed and ex(28,29) <= 98 follows from the 58 inputs, of which (26,29) <= 93 is not yet proved in the strict chain. Second runs of the plain CNFs (`maxrerun.py`, `maxrerun_28_29_99_2_log.txt`): 27 of 27 equal in CNF and proof hash and `s VERIFIED UNSAT` (row type 3:3.4 3:3.4 4:3.3.4 4:3.3.4 in a second attempt, 803 s; the first time `cake_lpr` had been killed for lack of memory).

## (28,30) at 101 edges, pair 5 (g8-c 43208db): replay PASS
184 steps: 32 CNFs, 131 LP steps, 21 steps Q; all hashes regenerated with my own code apart from `live()`; the program differs from the version refereed above only by a guard against `python -O`. The step-Q CNFs were made again with
`livetwo.py` and solved: 23 of 23 rows of the ledger `s VERIFIED UNSAT`, the slowest 491 s (`livetwo_28_30_101_5_log.txt`). Inputs: 62 bounds, not yet in the strict chain: (26,29) <= 93, (26,30) <= 95 and (28,29) <= 98 (the last follows from (26,29) <= 93, see above).

## Case split with live types for any degrees (g8-c, `g8-26-29-case/`: `CASE.md`, `livegen.py`, `maxcase.py`, fe819b1): refereed, sound
- **Any root.** In `cnf2` the size of the root enters only through `w0` in addition (b), the limit on the ball sum of every vertex of the root's side. `cnf`, the ball counts (a), the exchanges (c), the order clauses and `encode` use the root's type, the
  degrees, girth >= 8 and the choice of labels, so they hold for any root. With `w0` replaced by the largest w of that side in K, and all types in K, (b) holds as well. `cnfQ` changes only the function `W` during the call and restores it.
- **Cases.** All multisets of types of the chosen small classes, taken from the full list. Types of the case are subtracted from the right-hand side of every LP row, inequalities included. Step P: right. Step Q with a root in the case: the case is impossible; with
  another root: the type leaves M. An older state k is allowed for the same reason as before. `check` tests all of this in integers and makes every CNF again; `checkall` needs a closed file for every case.
- **`livegen.live`.** Category (degree of the neighbour, degrees of all its neighbours) is one to one with the element of the type because the own degree is known. Counters and categories are defined in both directions. The numbers add up to the degree, so "at least" is "exactly".
- **Second encoding** (`livethree.py`, own): the chosen type allows AT MOST t(c) neighbours of each kind, and a neighbour of an unlisted kind is forbidden. Fixed random matrices with degrees 2 to 5: 25 matrices, 200 of 200 answers right over both encodings.
- **Real graphs through the whole CNF with an arbitrary root** (`livethree_real_log.txt`): 60 graphs made from known ones by removing up to 3 edges, 56 with a vertex of degree 2, 14 with one of degree 5, 38 roots not of largest w. Both encodings: 598 of 598 answers right
  (own types and longer lists accepted; an occurring type missing on either side, or the limit one below the true maximum: rejected).
- **Missed here, found by the coordinator's outside review:** `maxcase.py` accepts a class named twice, e.g. `col2,col2`; the case then subtracts these vertices twice from the right-hand side and step P closes everything: a false PASS would be possible for such a call. No run used it: all case files of pair 3 have the single class `col2`, and `caseown.py`
  asserts that the classes are different and stops with `col2,col2` (tried). Other programs: `maxsub.py` fixes `col2`; in `maxlive.py` (SIDES), `livegen.py` and `liverun.py` (CLASS) a list only says what the search tries first and is not used by any check; `maxtwo.py`, `liveown.py`, `joinproof.py` take no list.
- **Limits.** The branch where a degree literal is a constant never occurred in these tests; it is covered by reading. fe819b1 holds no case files, so no case of (26,29) at 94 has been replayed yet.

## (26,29) at 94, pair 3 (rows 3x10,4x16; columns 2x1,3x20,4x8) by g8-c's case split: cases 0, 3, 5, 8, 9 of 10 (6012ab6)
Replayed twice: with g8-c's `maxcase.py check`, and with `caseown.py`, which lists the cases itself (10, the same) and checks every LP step in Python integers without g8-c's code. All five close: 265, 255, 184, 243 and 1 steps with 30, 7, 36, 1 and 0 CNFs.
`caseown.py` does not look the CNFs up but solves them again with the second encoding (`livethree.py`): under way. Cases 1, 2, 4, 6, 7 are not finished at g8-c, so the pair is open.

## g10-c's live types for any degrees and any root (`livegen.py`, `LIVEGEN.md`, 1ece5611): refereed, sound; (29,29) at 101, pair 0: PASS
- **Step R** is the step Q of g8-c's case split with the whole pair as the only case; same reading as above. The ball limit W0 is the largest w over the list L_k on the root's side (`topw(K, side)`), and the CNF is my `cnf2` with only that number replaced.
- **Transposition.** L_k holds for EVERY graph of the pair and no largest root is chosen, so step R excludes the type from every graph of the pair, hence from its transpose, which is a graph of the same pair when m = n, R = C and the bounds are symmetric (`SYM`, tested by the code). So a removal on both sides is right,
  also for the plain step S (section "Ties"), where the root's w is the largest in the list.
- **Step C** (cubes on the types of two neighbours of the root): `near` lists the live types that fit; "none of them" is among the cubes, so the cubes cover the formula. `check` wants every cube with its hash.
- **`live`:** correct; counters in both directions, categories one to one with type elements. **End:** a degree that occurs has no type left: right.
- **A flaw that cannot give a false proof:** in `lp()` the loop runs over a copy of the list. In a symmetric pair a type that has just been removed by transposition can still come up and be written as a step; `check` then stops at `assert v in L`. A line `if v not in L: continue` repairs it. It matters for pairs 3 and 7.
- **Pair 0** (rows 3x17,4x10,5x2; columns 3x16,4x12,5x1), which with its transpose closes pair 2 as well: replay with `livegen.py check` and with `liveown.py` (own, no code of `livegen.py`): 1480 LP steps in integers and 2 steps R. The two CNFs were not looked up but solved again with my second encoding: `s VERIFIED UNSAT`,
  1.9 s and 4.3 s. Either of them alone finishes the pair. Inputs: `minimal_29_29.csv`, with (26,29) <= 93 and (28,29) <= 98 open.

## Sub-cases of g8-c's case split (`maxsub.py`, `CASE.md` "Sub-cases", 45710a58): read, sound
With one column c of degree 2 and type T, the rows with a neighbour of degree 2 are exactly the two rows on c. Their types are in the parent's list M_k, hold exactly one element of degree 2 (asserted), and their other column degrees are what the two elements of T say. All unordered pairs that fit are sub-cases; that the elements
for c itself also have to match is not used, which only gives more sub-cases. In a sub-case T and both row types are subtracted from the right-hand side, the other rows have a type of M_k without degree 2, the other columns a type of M_k: the setting of a case. The parent's steps are checked in full by the unchanged `check`.
No pair that fits: the case is impossible, and `check` says PASS then, rightly. No sub-case files were in the repository yet.
**Missed in this reading, found by g8-c (de88823):** the mode `check PARENT` never ran, because `maxcase.py`, loaded first, answers the word `check` itself, for the parent only, and exits with OPEN. It could not give a false PASS. The mode is now `verify`; nothing else changed.
State of pair 3 (de88823, completed at 27b4644: all 10 cases closed, 234 CNFs in the ledgers, all recorded as verified), replays with own programs (`caseown.py`, `subown.py`: own lists of cases and sub-cases, LP steps in integers, none of g8-c's code):

| case | steps | CNFs | replay | CNFs solved again with the second encoding |
|---|---|---|---|---|
| 0, 3, 5, 8, 9 | 265, 255, 184, 243, 1 | 30, 7, 36, 1, 0 | PASS | 74 of 74 `s VERIFIED UNSAT` (`caseown_26_29_94_3_log.txt`) |
| 6, 7 | 264, 250 | 14, 9 | PASS | 23 of 23 `s VERIFIED UNSAT` |
| 1 (2 sub-cases) | 180 + 26 + 23 | 34 + 4 + 5 | PASS | 43 of 43 `s VERIFIED UNSAT` |
| 2 (3 sub-cases) | 196 + 41 + 8 + 35 | 31 + 1 + 1 + 3 | PASS | 36 of 36 `s VERIFIED UNSAT` |
| 4 (3 sub-cases, 27b4644) | 213 + 17 + 3 + 34 | 53 + 1 + 1 + 3 | PASS | 58 of 58 `s VERIFIED UNSAT` |

**All 234 CNFs of pair 3 are now solved here with the own second encoding, longest 132 s** (logs `caseown_26_29_94_3_log.txt`, `caseown_26_29_94_3b_log.txt`, `subown_26_29_94_3_{1,2,4}_log.txt`). So pair 3 has a second proof that shares with g8-c's only the type lists, the LP rows and the base CNF `cnf2`.

**Pair 2 (dede168), class col2: all 30 cases replay PASS with the same own programs.** 23 cases close whole; 4, 5, 12, 13, 19, 20, 25 are split by `maxsub.py` into 7, 2, 10, 2, 20, 12, 6 sub-cases (59 in all, the full list each time). g8-c's ledgers hold 118 CNFs, all recorded as `s VERIFIED UNSAT`. Second machine: zar (181500d, `second_pair2.csv`), 118 of 118 verified, CNF and proof hashes equal to g8-c's (compared here); built with g8-c's encoder. The 23 whole cases need no CNF; all 118 belong to the split ones. With the own second encoding: 118 of 118 `s VERIFIED UNSAT` (`own_26_29_94_2_log.txt`). `livegen.py` and `maxsub.py` are the versions read above; `maxcase.py` differs only by the assert that the classes are different and occur.

**Pair 1 (06c5822), class col2: all 45 cases replay PASS with the same own programs.** 37 close whole without a CNF; 4, 5, 12, 13, 19, 25, 30, 31 are split into 22, 3, 70, 12, 90, 16, 21, 20 sub-cases (254, the full list each time) with 180 CNFs, all recorded as verified. New here: cases 30 and 31, where both rows on the size-2 column have degree 5. In case 30 the two elements of the column's type are equal; the 21 sub-cases are the unordered pairs, repetition allowed, of 6 row types, as they must be. With the own second encoding: 180 of 180 `s VERIFIED UNSAT`, longest 137 s (`own_26_29_94_1_log.txt`).

**Pair 0 (c8c6d8f), class col2: all 45 cases replay PASS with the same own programs.** 38 close whole; 4, 5, 12, 13, 19, 30, 31 have 12, 3, 88, 10, 110, 55, 35 sub-cases (313, the full list each time) with 124 CNFs. With the own second encoding: 124 of 124 `s VERIFIED UNSAT` (`own_26_29_94_0_log.txt`).
**The four pairs with a column of degree 2 are complete: 124 + 180 + 118 + 234 = 656 CNFs, all solved again here with a second encoding.**

## (30,33) at 113 edges, the last degree pair (rows 3x7,4x23; columns 3x19,4x14): closed here (`liverun.py`, `live_30_33/`)
`liverun.py` is an own driver for steps P and R (root of any type, all vertices with types in the current list, second encoding `livethree.py`). With g8-theory's bounds (83831fe9, `inputs.csv`) 6 LP steps leave 50 types, g8-theory's number. Two CNFs, column types 4:3.3.3 4:3.3.3 4:3.3.4 4:3.3.4 (2.7 s) and
3:4.4 4:3.3.3 4:3.3.4 4:3.3.4 (41.2 s), both `s VERIFIED UNSAT`; then LP steps remove every row type of degree 4. 39 steps in all, replayed by `liveown.py`. An implication from those bounds; the certificates of the other 169424 pairs are not checked here yet.

**Update.** g8-theory closed the same pair by its own route (6eeac38e, `order63/lp3033`): the same two types, refuted with zar's encoder without live types (0.9 s and 157 s), and a certificate. So the pair has two proofs with different encoders.

## (29,29) at 101 edges, pair 1 (rows 3x17,4x10,5x2; columns 3x15,4x14), g10-c: replay PASS
629 steps, 620 LP and 9 steps R, replayed with `liveown.py`; the 9 ledger rows are `s VERIFIED UNSAT`, the longest 250 s. The CNFs were not solved again here. With its transpose, pair 5, and pairs 0 and 2, 4 of the 8 pairs are closed.

## (29,29) at 101 edges, pair 3 (rows = columns 3x16,4x12,5x1), g10-c ae72c84b: replay PASS
407 steps, 404 LP and 3 steps R, with the removal on both sides for the symmetric pair, replayed with `liveown.py`. The 3 CNFs are recorded as verified (30 s each); the coordinator reports a second run with equal hashes (ac99b50). Closed so far: pairs 0, 1, 2, 3, 5. Open: 4, its transpose 6, and 7.

## (29,29) at 101 edges, pair 4 (rows 3x16,4x12,5x1; columns 3x15,4x14), g10-a dcf0d191: replay PASS
450 steps, 385 LP and 65 steps R, replayed with `liveown.py` on the audit's list of pairs: no row type of degree 5 is left, no step after the end. The ledger has 66 rows, all `s VERIFIED UNSAT`; the CNFs were not solved again here (g8-b is second machine). Pair 6 is the transpose. The bounds are those of the other pairs of this cell and include (26,29) <= 93 and (28,29) <= 98, so this is an implication. Replayed so far: pairs 0, 1, 3, 4; with transposes only pair 7 is open.

## (29,29) at 101 edges, pair 7 (rows = columns 3x15,4x14), g10-a 8158b949 (`subv/pair7`): replay PASS
- **Own program `subvown.py`** (none of `subv.py`, `final7.py`): base of 52 steps (9 LP, 43 R); types 3:3.4 3:4.4 3:4.4 4:3.3.4 and 3:4.4 3:4.4 3:4.4 4:3.3.3 refuted from the state after 51 steps by the type of the one neighbour of degree 4; 44 last LP steps; no type of degree 4 is left on either side.
- **Case lists:** 10 and 6 cases on my lists, 13 and 13 on g10-a's, mine contained in theirs. `near()` asks only for the right degrees, not that the root's own element occurs in the neighbour's type; the extra cases are impossible anyway, so their list is longer, not wrong.
- **Reading of `SUBV.md`, `subv.py`: sound.** In a case r and the chosen neighbour are taken out of the right-hand side once each; the ball limit is the largest w of the rows in the case's list, so r need not be a largest root; two types refuted from the same earlier state may both be removed; removal on both sides is allowed (R = C, symmetric bounds).
- **The two later changes in `final7.py`: sound.** (1) `k1` >= `k0`: a type refuted from the state after k0 steps stays refuted in every later, smaller state, and `check` replays all k1 steps and asserts that the state after k0 is the one `subv.py` uses. (2) `make` sets the global list `L` for `lp()`: `make` only; `check` does not use it. Harmless slip there: the `print` after the comment sign in that line is part of the comment, so `make` no longer prints the state.
- **LP side of the cell again**, with the bounds of this folder: 18225 pairs on my list, 18217 valid certificates (18213 star, 4 neighbourhood), none off my list, exactly the 8 known pairs left.
- With pairs 0, 1, 3, 4 above and the transposes 2, 5, 6 **the cell is complete as an implication** from its bounds, among them (26,29) <= 93 and (28,29) <= 98. The 59 CNFs needed (43 + 10 + 6) are solved again with the own second encoding: 59 of 59 `s VERIFIED UNSAT` (`subvown_29_29_101_7_log.txt`).
- **Whole-cell command** (g10-c e6f77fa9, `live_29_29/check.py`): read, sound; run here with the audit folder of 89c5fd8f: PASS (`cell_29_29_101_log.txt`). Its proof files for pairs 0, 1, 3, 4, 7, the bounds and the list of 8 pairs are the ones replayed above with own programs (compared by hash). It reads the verdicts from the ledgers and needs the folder `g8-m26-29/` of the same branch.
- **Test of the new option** (`livethree.py`, `only`: a neighbour of the root with a prescribed type; `livethree_real_log.txt`): 60 real graphs, root any vertex. The graph is accepted with the neighbour's own type 51 of 51 times and rejected with a wrong type 48 of 48; all older tests still right, 60 of 60 each.
- **Second runs, compared here by CNF and proof hash:** pair 7: 69 of 69 CNFs of the proof (g10-a 549f6736, c4star 25271bd2, g8-theory `second_runs/pair7_29_29/second_base_g8theory.csv`; **corrected:** the first two files alone do not give two machines for the base CNF k=45, 3:3.3 4:3.3.3 4:3.3.3 4:3.3.4, which g10-a both solved and repeated; I had compared hashes, not machines. g8-theory saw this; its run, equal in both hashes, is the second machine); pair 4: 65 of 65 (g8-b, `second_runs/second_29_29_101_4.csv` at ec8175f0). All `s VERIFIED UNSAT`, made with the encoders of the proofs.
- Pair 1: 9 of 9 equal to g8-c's second run (`second_29_29/second_29_29_101_1.csv`). Pairs 0 and 3: no second run found on the branches g8-c, g10-c, c4star, so their 2 + 3 CNFs were solved here with the own second encoding, all `s VERIFIED UNSAT` (`liveown_29_29_101_0and3_log.txt`). **So every CNF of the cell (2 + 9 + 3 + 65 + 69) is refuted on two machines.**
- Inputs: all 59 bounds of `minimal_29_29.csv` are proved in g8-d's chain at 9712ac4e, (26,29) <= 93 and (28,29) <= 98 included (`chain-referee/inputs_check.py`: nothing missing or weaker).
