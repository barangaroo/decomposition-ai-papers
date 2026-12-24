# g8-a: girth-8 cells (14,18)=46, (14,19)=48 and auxiliary rows with m <= 14

ex(m,n) is the largest number of edges of a bipartite graph with sides m, n and no C4 or C6.
`cells.jsonl` holds the SAT-certified cells, `cubes.jsonl` every solver run (failures too),
`certified.csv` and `deps.csv` the ledgers made by `export.py`, and `lb.json` a graph
attaining each lower bound. STATUS is at the end.

## Rooted encoding (`encode_root.py`)

Claim to refute: some m x n graph G of girth >= 8 has e(G) >= k. Here either side may play the
rows. For a row r let D2(r) be the set of rows at distance 2 from r.

**1. Tree layers.** Two rows share at most one column (no C4). So the sets N(c) - r, c in N(r),
are disjoint, and |D2(r)| = sum over c in N(r) of (deg c - 1). A row r' in D2(r) has exactly one
column in common with r. Hence, with d = deg r, s = |D2(r)| and p_c = deg c - 1: after relabelling,
r is row 0, N(r) is columns 0..d-1 with p_0 >= p_1 >= ..., and D2(r) is rows 1..s in consecutive blocks
B_0, B_1, ..., where B_j = N(column j) - r. Every entry of row 0 and of columns 0..d-1 is then known.
The tuple P = (p_0..p_{d-1}) is the *cube*.

**2. Choice of root.** Sum over rows r of |D2(r)| = sum over columns c of deg c (deg c - 1).
The right side is convex, and nondecreasing in each integer degree, so it is at least its value T
for k edges spread as evenly as possible over n columns. Take as root a row maximising |D2|. Then
s >= ceil(T/m) (`lower_root`), and every row r' has |D2(r')| <= s (the `atmost` constraints).

**3. The cubes.** So G lies in some cube with ceil(T/m) <= s <= m-1, P a nonincreasing tuple with sum s
and at most n parts. `cubes()` lists all of them except those excluded by:
- *Degrees.* If ex(m-1,n) <= U then every row has degree >= k-U (delete it), so d >= rowmin; if
  ex(m,n-1) <= U' then every column has degree >= k-U' = colmin, so p_j >= colmin - 1. Always p_j >= 0.
- *Counting lemma.* Let R4 be the r4 = m-1-s rows outside {r} + D2(r). A column outside N(r) meets
  at most one row of D2(r): if it met two, they would have a common parent in N(r) (a C4) or two
  different parents (a C6 through r). So the rows of D2(r) have at most n-d edges outside N(r).
  Rows of R4 have no edges to N(r). So e(G) <= d + s + (n-d) + ex(r4,n-d) = n + s + ex(r4,n-d).
  A cube where this is < k is empty.
- *Pendant lemma.* z zero parts of P are z columns of degree 1. Deleting them leaves k-z edges, so
  k - z <= ex(m,n-z).
- *Degree-sum lemma.* First delete edges until e(G) = k exactly; this comes before choosing the root, and all
  degree bounds above were derived for any graph with >= k edges. The columns of N(r) then have total degree
  s + d and every other column has degree >= colmin, so s + d + (n-d)*colmin <= k. (Added late: earlier
  cells also ran cubes that this lemma would have removed.)

**4. Cycles.** c(a,b,j) <-> x(a,j) & x(b,j), and p(a,b) <-> OR_j c(a,b,j). No C4: for each a,b at
most one c(a,b,j). No C6: for rows a,b,e, c(a,b,j) & p(a,e) & p(b,e) -> x(e,j). *Necessary:* suppose
b,e share j' and a,e share j''. If j,j',j'' are distinct they give a 6-cycle. If two are equal, that
column contains all three rows. Then a and b share it, so it is j by the C4 rule, and x(e,j) holds.
*Sufficient:* a C6 on rows a,b,e and distinct columns j,j',j'' makes all premises true, so x(e,j), and then
a,e share both j and j'', which the C4 clauses forbid.

**5. Symmetry breaking.** All of these hold at once, by choosing in this order:
1. Inside each block B_j, order the rows by nonincreasing degree.
2. Among blocks of equal size (equal p_j), order the blocks, with their columns, by nonincreasing degree of
   their first row. Step 1 is kept, since blocks move as a whole.
3. Now fix rows 0..s and columns 0..d-1. Among all permutations of the rows s+1.. and of the columns d..,
   take the matrix whose row-major reading is lexicographically largest. If two of these columns were out of
   order (restricted to rows 1..m-1; row 0 is zero there), or two of these rows were out of order (restricted
   to columns d..; the others are zero there), swapping them would make the reading larger. So
   both orders are nonincreasing. Degrees of rows 1..s do not change, so 1 and 2 survive.
Degrees of rows 1..s are compared through unary counters over columns d.., capped at 7: comparing min(degree,7)
is a weaker condition than comparing degrees. The degree outside N(r) is deg - 1 for each such row, so the order is the same.
The constraint |D2(r')| <= s, the minimum degrees and e >= k do not depend on labels.

**6. Edges.** sum x >= k (totalizer).

**7. Neighbourhood bounds** (options `--edgesum`, `--rcr`, `--ball`, used in some cells). A tree T in G with at most 7
vertices has no further edge among its vertices, since that would close a cycle of length <= 7, hence a C4 or C6. So
deleting T with a rows and b columns removes exactly (sum of degrees in T) - (|T|-1) edges, and at most
ex(m-a,n-b) remain. Hence:
- `--edgesum`: adjacent row i and column j: deg i + deg j >= k + 1 - ex(m-1,n-1).
- `--rcr`: rows a,b and their common column j: deg a + deg b + deg j >= k + 2 - ex(m-2,n-1).
- `--ball t:v`: for a row r of degree t, deleting r and N(r) removes exactly the edges at N(r), which are
  t + |D2(r)| many. So |D2(r)| >= v = k - t - ex(m-1,n-t).

They use two-sided unary counters, and do not depend on labels. A smaller value than the bound is also sound.

If every cube is `s VERIFIED UNSAT`, no G exists and ex(m,n) <= k-1.

`--sub q1,q2,..` splits a cube further by the values min(q_i,7) of the counters of rows 1, 2, ...

## Derived bounds
Delete a vertex of minimum degree from the side of size n: ex(m,n) <= max{e : e - floor(e/n) <= ex(m,n-1)}, and
the same for rows. Every derived bound is its own row in `certified.csv`, one step from the row it cites
(`deps.csv`). Trivial bounds used: ex(1,n) = n, and ex(2,n) <= n+1 since two rows share at most one column.

## Tools
- `driver.py`: `auto` sweeps cells smallest first and top-down, streaming each LRAT proof through sha256 into `cake_lpr`.
- `lb.py`: lower-bound graphs from `../../results/bipartite-girth8-rect/certs`, with an exact girth test.
- `validate.py`, `validate_extra.py`: encoder tests. `crosscheck.py`: second proofs from the other side. `audit.py`: re-checks the ledger. `export.py`: writes the CSV files.
- In `certified.csv` a SAT row has one CNF per cube. Its `cnf_sha` (`proof_sha`) is the sha256 of the lines
  `P cnf_sha\n` (`P proof_sha\n`) over its cubes in sorted order. The per-cube hashes are in `cubes.jsonl`.

## STATUS
- **ex(14,18) = 46 and ex(14,19) = 48, unconditional.** ex(14,17) <= 44 is certified (21 cubes, 8.5 s; the old
  encoder timed out after 20 minutes even on the weaker k=46), and one-step deletion gives <= 46 and then <= 48.
  Second proofs in `crosscheck.jsonl`: (14,17), (13,16) and (12,17) rooted on the other side, and direct
  runs of (14,18) at k=47. At k=49 for (14,19) no cube survives the lemmas.
- **Every ex(m,n) with 3 <= m <= 14, m <= n <= 28 is exact.** The values that were not in the older ledgers are the
  217 rows of `certified.csv`: SAT-certified cells and one-step deletions. Nothing is open in that range.
- Older bounds (9,15), (10,14) and (11,13) have second, rooted proofs in `crosscheck.jsonl`.
- `cubes.jsonl` also holds the failed runs: SAT cubes (the graph is then in `lb.json`), stopped and killed runs.
- `audit.py cnf` regenerated the CNFs of all certified cells; every sha256 matched.
- Some rows with small m follow from classical bounds too (e.g. the star bound); no novelty is claimed for aux rows.
- Separate-agent referee, two rounds (`referee_report.md`): all needed cubes of all 30 SAT cells rerun end to end with
  matching hashes, own closure and cube enumeration, and soundness tests on real graphs. No error affecting a bound.
- `ncubes` in `cells.jsonl` counts the cubes run; `certified.csv` counts the cubes needed after the degree-sum lemma.
