# g8-hard2: (23,32) <= 93 and (26,34) <= 104, girth >= 8, as implications

**Status.** (23,32) <= 93: complete as an implication (1828 leaves, cover and hashes checked), a second proof next to that of thread zar. (25,34) <= 102: complete as an implication (18 leaves). (26,33) <= 102: NOT proved, stopped on request with part of its 4155 cubes refuted and none satisfiable. (26,34) <= 104: NOT proved here, not started; closed by other threads. A separate referee could not break the two complete implications; see REFEREE.md, also for the limits of that review.

ex(m,n) = maximum number of edges of a bipartite graph with m points (rows), n blocks (columns) and no C4, C6. A result here has the form
"IF the listed table values of smaller cells are correct upper bounds, THEN ex(m,n) <= e-1". The inputs are in the `assumes` column of
`implications.csv`. They are taken from `exact_table.csv`, whose upper bounds partly rest on Afzaly-McKay, so nothing here is unconditional until
each input is certified.

## Notation and bounds
u(a,b) (`bounds.py`) is the assumed bound for a smaller cell: the least of the table value, the star bound b + floor(a^2/4), and what follows by
deleting a vertex of minimum degree. The target cell is never used. Suppose a graph G with exactly e edges exists on (m,n).
d(p) = degree of point p, |b| = size of block b, coll(p) = number of points collinear with p = sum over b on p of (|b|-1) (no C4).

**Lemma A (block sizes).** Any j blocks carry >= e - u(m,n-j) ones; delete them. So the size sequence D is one of `Cell.block_seqs`.

**Lemma B.** Every point has degree >= e - u(m-1,n) =: low[0]. A point p on a block b has d(p) + |b| - 1 >= e - u(m-1,n-1) (delete both), so
d(p) >= low[|b|].

**Root.** If D has a block of size 2, the root is a block {q_1,q_2} of size 2 with the largest W = d(q_1)+d(q_2). Otherwise it is a block of maximum size.
Let k be its size.

**Lemma C (root type).** The type of q_i is the list of sizes of its other blocks. The points on these blocks are pairwise distinct, not on the root,
and distinct for different i, since otherwise there is a C4 or C6. So the sum of (size-1) over all types is <= m-k. Deleting q_i and its blocks gives
sum of their sizes >= e - u(m-1, n-d(q_i)). Deleting the root and q_1..q_k gives sum d(q_i) >= e - u(m-k,n-1). `Cell.types` lists all possibilities,
types sorted.

**Normal form.** Rows: q_1..q_k; the level-2 points, grouped by q_i and block; the other points Z. Columns: root; blocks of q_1, q_2, ...; free blocks F.
S1-S3 order points in a block, equal-size blocks of one q_i, and equal types, by degree. These sort by degree vectors: points in a block
non-increasing, then blocks of one q_i by lexicographically non-increasing degree vector, then the q_i of equal type by their list of vectors; the CNF only uses
the consequences for first entries. S4/S5 are lexicographic orders of F (within one size) and of Z. They hold together by the usual argument: swapping two
violating columns or rows strictly increases the matrix read row by row, and does not change degrees or the tree. If all Z degrees are given, Z is first sorted
by degree and lexicographic order is used only inside a degree class.
S6 is added when all degrees are given, all q_i have the same type with blocks of one size, and all level-2 degrees are equal. Then swapping two points of a
level-2 block, two blocks of one q_i, or two q_i (with everything attached) preserves the tree, all prescribed degrees and S1-S3. Take, among all matrices
obtained by these swaps, by permutations of F inside a size class and of Z inside a degree class, the one whose rows (level 2, then Z) on F, read row by row, are
lexicographically largest. Each single swap cannot increase it, and this gives S4, S5 and S6 together. (For a swap of two groups of rows, the first change is
at the first difference of the concatenated rows.)

**Lemma E (budget).** For a block b of size s the points of the s blocks-neighbourhoods are distinct: s + sum over p on b of (coll(p)-(s-1)) <= m.
So deficit(b) := m - 2s + s^2 - sum over p on b of coll(p) >= 0. Sum over all blocks of size != 2. Let s'(p) be the number of size-2 blocks on p, N2 their total
number. Then coll(p) = 2d(p) - s'(p) + (sum of |b|-3 over blocks b on p with |b| > 3), hence
  sum over p of (d-s')(2d-s') + sum over blocks |b|>3 of |b|(|b|-3) <= sum over p of (d-s') coll(p) = sum over |b| != 2 of (m-2|b|+|b|^2 - deficit(b)).
Also sum of d s' = sum over pairs of the two degrees <= N2 W and sum of s'^2 >= sum of s' = 2 N2. With phi(d) = (d-3)(d-4)/2 and
sum d = e, sum d^2 = 7e - 12m + 2 sum phi. This gives
  4 sum over p of phi(d(p)) + sum over |b| != 2 of deficit(b) <= `budget(m,D,root,types)`.
(Needs all blocks of size >= 2, true here.)

**Lemma F (pruning of cubes).** A cube gives the exact degrees of the first level-2 points. It is dropped if the left side of Lemma E already exceeds
the budget: the unknown degrees contribute at least the balanced value (phi is convex on the integers), and a tree block whose points all have known degree has
deficit >= m-2s+s^2 - coll(q_i) - sum (2d(p) + extra), where extra bounds the excess of big blocks. It is also dropped if the least possible
sum of coll exceeds m-2s+s^2.

**Lemma G (local deletion).** Delete a set X of points and all blocks meeting X: if these are y blocks, they carry >= e - u(m-|X|,n-y) ones.
Two uses. (1) In the cube enumeration X consists of level-2 points of one q_i and possibly q_i and (k = 2) the other q_h. The number y is then known: two level-2 points
of the same q_i share a block only if they lie on the same tree block, otherwise there is a C6, and no level-2 point of q_i is collinear with q_h. Blocks outside
the tree carry <= 3 ones each, plus the total excess of the big blocks. (2) In the CNF, constraint C5: for collinear points p,q, y = d(p)+d(q)-1. If no block
of size > 3 meets p or q, the blocks carry <= 3y ones, and <= 3y-1 if p lies on a pair. `Cell.pair_cuts` lists the maximal (i,j) such that no (d(p),d(q)) with
d(p) <= i, d(q) <= j is possible.

**Lemma P (position of the other pair).** For a symmetric full cube with exactly one free block {u,v} of size 2, a hard case is split on (u,v). In the normal
form S4-S6 the string is then read with this block as the first column of F; the argument is the same. Two level-2 points of one q_i are never the two points of
a further block (C4 or C6), both degrees are >= low[2], and their sum is <= W by the choice of the root. `Cell.pcubes` lists all other positions.

## Additions used for the cells other than (23,32) (`Cell.extra`)
**Steps.** Two cells without a table value, (26,33) and (25,34), are first bounded here: ex(26,33) <= 102 and ex(25,34) <= 102, each as an implication of its own
(`STEPS` in `bounds.py`). They are then inputs for (26,34). A step is never used for a cell that is not strictly larger.

**Root.** If a block of size > 3 exists, the root is a block of maximum size with the largest degree sum. A tree block of the same size then has degree sum at most that
of the root. If size-2 blocks exist, Lemma E uses W <= 2 dmax for them.

**Lemma G, more sets.** (a) X = any set of root points: all sizes are known (`subsets_ok`). (b) X = q_i, any other root points, and the j level-2 points of q_i
of smallest degree. The blocks met are the root, the tree blocks of the chosen q's, and d(p)-1 further blocks for each chosen level-2 point p. These further blocks
are free blocks: a tree block under q_h contains only q_h and level-2 points of q_h. Two level-2 points of q_i share no free block (C4 or C6). So the number of blocks
is exact and the free ones carry at most 3 each plus the total excess of the free big blocks. (c) CNF cuts (i,j,l,c) for p ~ q ~ r on y = d(p)+d(q)+d(r)-2
blocks (p,q,r on one block or on two; p,r not otherwise collinear, or there is a C6). (d) CNF cuts (i,c) for one point.

**Lemma M.** For a known set of x points and the y smallest blocks, the degree sum plus the size sum is at least e - u(m-x,n-y).

**Lemma N (reach of a point).** d(p) + sum over q ~ p of (d(q)-1) <= n: the blocks on p and the other blocks on the points q ~ p are distinct (C4, C6).
`dmax` is the largest d for which the least possible left side is <= n. A triple on p contributes at least 2(low[3]-1), and one more if two collinear points of minimum
degree are excluded by Lemma G. That exclusion needs both points to avoid big blocks. A big block not on p contains at most one q ~ p, so at most one triple per big block escapes.

**Lemma R (reach with excluded pairs; only if all blocks have size >= 3).** Let t3 be the least d(u)+d(v)-2 over degree pairs that Lemma G allows for collinear u,v off all
big blocks. Take a point p that is not on the root block. A triple {p,u,v} then has (d(u)-1)+(d(v)-1) >= t3 unless u or v lies on a big block b'. A root point is collinear
with p only through the tree block of p. Every big block b' other than the root and the tree block of p either contains p, and then contributes at
least (|b'|-1)(low[0]-1), or has at most one point collinear with p, and then lowers one triple to at least 2(low[0]-1). So each b' lowers the total over the d(p)-1
(Z point: d(p)) other blocks by at most `red`. With Lemma N this bounds the sum of d-1 over the other points of the tree block of p (`room`), and it bounds the
degree of a Z point (`zmax`). In the CNF this is C7, for tree blocks of size 3 and for Z points.

**Lemma H (constraint C6).** With all degrees known, Lemma N reads: sum over q ~ p of (d(q)-1) <= n - d(p). For a block b of size s, deficit(b) >= 0 and coll(p) >= 2d(p) - s'(p)
give sum over p on b of 2 d(p) <= m - 2s + s^2 + (number of incidences of points of b with pairs). Any other pair meets b in at most one point; b itself counts 2 if s = 2.

**S7.** If all degrees are given, S6 is imposed on every exchangeable part separately: two points of one level-2 block with equal degree, two blocks of one q_i with
equal degree vectors, two q_i with equal types and equal vectors. Each swap preserves the tree, all prescribed degrees and S1-S3, so the largest-string argument applies.

**Lemma W (counting certificates; `lpcut.py`, `wcases.py`; cells (26,33) and (26,34)).** Give each point its class (d,b): degree d, and b = 1 iff it lies on a block of
size > 3. For a graph of the cell let N[x] be the number of points of class x and B[s,T] the number of blocks of size s whose points have the multiset T of
classes. These nonnegative integers satisfy the linear rows listed in the docstring of `lpcut.py`: numbers of points, ones and blocks; incidences per class; Lemma N
summed over a class; every b = 1 point is on a big block; the three-point cut (i,j,i) of Lemma G summed over a class; the degree multiset R; no block of maximum size has a larger
degree sum than the root; and, for a node of the case tree, one row per pattern saying that at least as many blocks match the pattern as the tree already contains. Block types excluded by Lemma G or by a
negative deficit do not occur. An integer combination y of the rows whose guaranteed lower value exceeds its largest value over 0 <= v <= U proves that no graph
belongs to the node. An LP solver only proposes y; acceptance is an exact integer comparison. `check_w.py` rebuilds all rows with separate code and verifies each y again.
For every root type and every R the tree is then walked block by block down to full degree cubes, and the Z degrees are what R leaves over. A full
cube that survives is a leaf and gets its CNF and proof.

## Computation
`run_cell.py` tries each root type; if CaDiCaL does not finish within the cap it splits on the degrees of the next level-2 block, and at the end on the Z degrees.
For the cells with Lemma W, `run_w.py` solves every surviving full cube and `check_w.py` takes the place of `check_cover.py`. Only the leaves count: each has its own CNF, LRAT proof and `cake_lpr` verdict in `leaves/`. `check_cover.py` rebuilds the tree from `cases.py`, checks that
the leaves cover it (branches dropped by Lemma F or G excepted), and regenerates every CNF hash.

## Validation
`validate.py A`: every table cell with 5 <= m <= 9: at e = ex some root type is SAT and the model is re-checked; at e = ex+1 all are UNSAT.
`validate.py C`: known graphs (extremal, and with 1 or 2 edges removed) on cells up to (22,30) in the logged runs (the list in the code goes on to (26,34)): for admissible roots, the type is listed, the full degree
cube survives Lemmas E-G, and (m <= 24) the CNF with that cube is SAT. Graphs with a block of size < 2 are skipped; the log has the counts per cell.
`validate.py G`: S7 and C6 on random small full cubes: the answers with and without them agree.
`validate.py S`: S6 and Lemma P on random small symmetric cubes: the answers without S6, with S6, and as a union over pair positions agree.
