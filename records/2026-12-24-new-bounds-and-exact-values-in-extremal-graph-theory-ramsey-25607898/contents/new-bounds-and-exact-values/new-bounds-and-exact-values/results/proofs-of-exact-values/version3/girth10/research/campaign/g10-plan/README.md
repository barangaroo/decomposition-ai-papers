# g10-plan: girth-10 planner and cells with m >= 24

ex(m,n) is the largest number of edges of a bipartite graph with sides m, n and girth >= 10. STATUS is at the end.

## What a result here means
`plan.py` turns each table cell into an **implication**: *if the bounds named under `assumes` hold, then
ex(m,n) <= table value.* The assumed bounds are the table values of smaller cells (or one-step deletions from them). A
`?` in `plan.csv` marks one that was not certified in the shared ledgers when the plan was made. An implication
whose cases are all `s VERIFIED UNSAT` is proved, but **the value is unconditional only when the whole
chain below it is**. All implications can be run in parallel.

## Reduction
Suppose G has girth >= 10 and >= E = ex+1 edges. Delete edges until exactly E remain. Rows are the side called `rows`.

**P1 (multi-vertex deletion).** Deleting any k columns leaves at most ex(m,n-k) edges. So the k smallest column
sizes sum to at least E - ex(m,n-k), for every k; k = 1 gives `colmin`. Likewise every row has degree >= `rowmin` = E - ex(m-1,n).
If n*colmin > E or m*rowmin > E there is no graph: the route "deletion".

**P2 (ball counting).** Lemma 2 of g10-c (`claude/exact-g10-c`, research/campaign/g10-c/README.md): with w_a = sum over
columns c containing a of (|c|-1), W = sum w_a and Q = sum_c |c|(|c|-1)^2, one has m + W + sum w_a^2 - Q + sum u_a = m^2 with u_a >= 0.
So a profile (multiset of column sizes) survives only if m + W + S - Q <= m^2, where S is any lower bound for
sum w_a^2. We take S as the least sum of squares of integers with sum W that dominate the vector `lows`:
- Every row has w_a >= rowmin*(colmin-1).
- A row on a column of size s lies on at least rowmin-1 further columns, so w_a >= s-1 + (rowmin-1)(colmin-1).
- The j largest columns cover at least s_1+...+s_j - j(j-1)/2 rows, since two columns share at most one row. So at least
  that many rows have w_a >= s_j - 1 + (rowmin-1)(colmin-1).

Hence the nonincreasing sequence of the w_a dominates `lows` termwise. The least sum of squares above given lower bounds
with a given sum is found by always raising a smallest entry (convexity).

**P3 (cases).** For each surviving profile the cases (w0,t0,thru) are those of Lemma 4' in g10-c's `MULTI.md`
(`encode_multi.cases`). It needs all column sizes >= 2.

## Encoder `enc10.py`
It uses the collinearity graph of the rows (a ~ b if they share a column), as `encode_multi.py` does, with
Lemmas 3' and 4' of `MULTI.md`. The big columns L_i are those of size > 3; t3 is the number of columns of size 3. Differences:
1. *Triangles.* z(a,b) must be true if a ~ b lie in a triangle and in no common L_i. By Lemma 3' these are exactly the pairs
   inside size-3 columns, so a real graph satisfies the CNF with that z, and sum z = 3*t3. We demand only sum z <= 3*t3. Likewise
   we demand only >= W/2 edges. Weaker constraints are sound for refutation.
2. *Row degrees.* Row a is on deg(a) = w_a - (number of size-3 columns on a) - sum over L_i on a of (|L_i|-2) columns. So if a lies on the
   L_i with i in I and on >= t columns of size 3, that is, sum_b z(a,b) >= 2t-1, then w_a >= rowmin + t + sum_{i in I}(|L_i|-2). We use |I| <= 2.
3. *Labelling.* On top of Lemma 4' (row 0 the root; its neighbours by blocks; the other rows by nondecreasing parent, orphans last):
   - (S1) inside each block, rows are ordered by nonincreasing w;
   - (S2) the size-3 blocks are ordered by nonincreasing w of their first row, and the size-2 blocks (single rows) by nonincreasing w;
   - (S3) the children of neighbour 1 are ordered by nonincreasing w. For two consecutive children v, v+1 of the same i >= 2: if v+1 is
     adjacent to the child c of 1, then v is adjacent to a child c' <= c of 1.

   *All hold together.* w does not depend on labels. Choose S1 and S2 first. They permute only rows inside a block, or whole blocks
   of equal size through row 0 that are not big columns, so Lemma 4' is kept. Parents are then fixed. Order the children of 1 by w. Each row v that is not a child of 1 is
   adjacent to at most one child of 1: two of them, c and c', would give the 4-cycle 1,c,v,c', which lies inside one
   column (Lemma 3'), so v ~ 1 and v would be a child of 1. So order the children of each i >= 2 by the label of that child, those without one last. This
   permutes only children of i and changes neither parents nor the order of the children of 1.
4. *Budget.* The Lemma 2 budget as in `encode_multi.py`, with a capped counter.

## Hybrid (`hybrid.py`): one profile at a time
`th_local.py` and `th_enc.cpp` are unchanged copies from g10-theory (`claude/exact-g10-theory`, commit 8ae0498); its README proves the
local-type enumeration (sections 1-2), the configuration LP (section 3), the elimination step (section 4) and the SAT encoding (section 5). Those
proofs apply here with the assumed bounds U of `plan.py` in the place of proved ones; the bounds actually read are stored under `assumes`.

By P1 and P2, G has one of the listed profiles {size k: count_k}. Refute them one at a time. For a fixed profile:
- *Sizes.* Only sizes k in the profile occur, so the list `ks` of column sizes is intersected with them. The other tests of
  `th_local.Cell` are then applied to a graph whose column sizes all lie in the smaller list, so its true row types, column types and
  configurations are still all enumerated.
- *Balls.* The columns at distance 1 and 3 from a row are distinct (balls of radius 4 are trees). So a configuration that
  uses more than count_k columns of size k there does not occur (`fits`).
- *LP.* With y_f rows of configuration f and x_q columns of type q: sum y = m; for each k, the sum of x_q over types q of size k is count_k
  (this replaces the two equations for n and e, which are its consequences); and the incidence equations of section 3 are unchanged.
  Infeasibility certificate: integers z with z.column <= 0 for every live f and every q used by a live f, and z.rhs > 0,
  checked in exact integer arithmetic before a profile is recorded.
- *SAT.* As in section 4: configurations in the support are refuted by `cake_lpr`-checked CNFs under the hypothesis that all types are live. The
  live set is fixed at the start of each round.

## Profile pairs (`pairs.py`, `pair_enc.cpp`)
Let A be the column profiles and B the row profiles (the column profiles of the transpose) that the steps above leave. If G exists, its
column profile is in A and its row profile is in B. So it is enough to refute every pair in A x B. For m = n the
transpose turns the pair (a,b) into (b,a), so one of the two is enough. With both profiles fixed, the hybrid method also uses:
- only the row degrees of the row profile occur, and the rows at distance 0 and 2 from a row are distinct, so none may use a degree too often (`fits`);
- the LP has, instead of sum y = m, one equation per row degree d: the rows of degree d number exactly count_d;
- in the CNF, the exact number of columns of each size and of rows of each degree (each row and column has exactly one type variable true);
- in the CNF, the type condition for *all* columns, not only the free ones: every column of G has a live type;
- in the CNF, for a column c at distance 3, reached through the row u of type t on the root's column of type q0: the configuration of u is live and
  contains q0 and the type of c in different places. So the type of c is among those that occur beside q0 in live
  configurations of type t. As before this is written as forbidden multisets of at most 3 row types, a relaxation.

These conditions are the same for sibling subtrees that `th_local.spec` allows to be swapped (same row type under the same column type), so the symmetry
breaking stays sound. SAT jobs run continuously: each CNF uses the configurations live when it was submitted, which
rests only on refutations finished before; `after` stores how many entries of `refuted` that was.

## Completion rule
`complete.py` enforces it and writes `implications.csv`. In one orientation every profile is in `hybrid.jsonl` or has all its cases verified in `cases.jsonl`; or every pair
of leftover profiles is in `pairs.jsonl`. Records without stored assumptions, or whose assumptions differ from the current goals, do not count.

## Tools
- `plan.py` writes `plan.csv`. `run.py WORK JOBS TIMEOUT m,n ...` runs a cell; the results are in `cases.jsonl`.
- `hybrid.py cells WORK JOBS TL MAXSEC m,n ...` runs whole cells; the results are in `hybrid.jsonl` (needs highspy, scipy, and
  `g++ -O2 -std=c++17 -o enc th_enc.cpp`).
- `validate10.py` tests the encoder. `encode_col.py`, `encode_multi.py`, `profiles.py` and the two `validate_*_g10c.py` files are copies from g10-c.

## STATUS
- Everything here is an **implication from the listed bounds of smaller cells**. No cell is claimed as unconditional.
- `plan_summary.txt`, 86 cells not in the shared ledgers when the plan was made: 50 follow by deletion alone, 2 by deletion plus the ball count
  ((21,31), (21,32), "deletion+count"), and 34 leave profiles. (The first commit wrongly said 85, 52 and 33.)
- Referee round 1 (`referee_report_1.md`): no soundness error in P1-P3, `enc10.py`, `hybrid.py`, `th_local.py`, `th_enc.cpp`. (24,28) and (24,32)
  hold as implications. Its bookkeeping gaps are fixed by `complete.py` and the new route label. 
- Referee round 2 (`referee_report_2.md`): `pairs.py` and `pair_enc.cpp` sound; (23,29), (24,28), (25,25) hold and all their inputs are reached from proved cells
  (g10-theory's cells taken as given); (24,32) holds given its open inputs. It found that `complete.py` accepted records without assumptions (fixed) and
  an error in `MISSING.md` (corrected). Newer than that review: the one-sided mode of `pairs.py` (empty row profile) and `G10_WEAKER`.
