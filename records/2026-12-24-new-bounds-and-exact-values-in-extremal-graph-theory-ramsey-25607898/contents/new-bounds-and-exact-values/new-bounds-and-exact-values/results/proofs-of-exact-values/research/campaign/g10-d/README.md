# Thread g10-d: ex(21,n; {C4,C6,C8}) for n = 24..28

**Status**

| cell | verdict here | basis |
|---|---|---|
| (21,24) = 60 | **certified**, refereed | 703 cubes, all `s VERIFIED UNSAT` |
| (21,25) = 61 | **certified** | 6,818 cubes, all `s VERIFIED UNSAT`; uses ex(18,23) and ex(19,24) from g10-a |
| (21,23) = 59, (21,26) = 63 | certified values plus one deletion | see "Consequences" |
| (21,27) = 64 | **not certified here** | 1,039 of 4,610 cubes verified, none failed; stopped at the coordinator's request because g10-theory has this cell |
| (21,28) = 66 and n = 29..32 | **not certified here** | follow from (21,27) <= 64, see "Consequences" |

The referee's report covers the method, the lists for bound set A and all of (21,24). For set B (used for (21,25)) the referee's enumerator was run by the author of this thread: its 6,818 trees are all in the
verified list. All 8,006 stored (21,25) CNF hashes were regenerated without a mismatch (`recheck_log.txt`). Lower bounds are the graphs in `../../results/bipartite-girth10-rect/certs/`.
`implications/` holds conditional results for (24,30), (24,32), (24,33); see the end.

Rows are the side of size m, columns the side of size n. `U(a,b)` is a proved upper bound on ex(a,b) (see "Bounds").
To prove ex(m,n) <= ex, suppose there is a graph with >= E = ex+1 edges and girth >= 10. Delete edges until exactly E
are left. Call the result G. All lemmas are about this G. Every cube below is refuted by CaDiCaL with an LRAT proof that
`cake_lpr` accepts. The list of cubes is exhaustive by the written proof below plus a finite enumeration (`enum.cpp`).

## Method: cube on the depth-4 tree around the best row
For a row v let D1(v), D2(v), D3(v), D4(v) be the vertices at distance 1..4 (D1, D3 columns; D2, D4 rows), and
- R(v) = 1+|D2(v)|, C(v) = |D1(v)|+|D3(v)|, A(v) = |D4(v)|; for a column j, C(j) = 1+|columns at distance 2|, R(j) = |rows at distance <= 3|.

**Tree fact.** G has girth >= 10, so for every vertex v the vertices at distance <= 4 induce a tree: two different paths of length <= 4 from
v to the same vertex, or an edge between two vertices of the same or adjacent levels that is not a tree edge, would give a cycle of
length <= 8 (the graph is bipartite). So R(v) = 1+sum_{j~v}(deg j - 1), C(v) = deg v + sum_{a in D2}(deg a - 1), A(v) = sum_{j in D3}(deg j - 1),
and every row outside D0 u D2 has at most one neighbour in D1 u D3.

**Root.** Let row 0 be a row that maximises (C(v), deg v) lexicographically. A *cube* is the isomorphism type of the rooted tree of depth 4
at row 0: the degree of row 0, of each D1 column, each D2 row and each D3 column.

## Lemmas
- **D (deletion).** If S has s rows and t columns, at least E - U(m-s,n-t) edges meet S. (The other edges form a girth >= 10 graph on (m-s,n-t).)
  The number of edges meeting S is sum_{S} deg - e(S). With one or two vertices this gives the minimum degrees
  `rowmin = E-U(m-1,n)`, `colmin = E-U(m,n-1)` and `deg a + deg j >= E+1-U(m-1,n-1)` for an edge aj.
- **B (ball).** E <= (m-1) + C(v) + U(m-R(v), n-C(v)) for every row v, and E <= (n-1) + R(j) + U(m-R(j), n-C(j)) for every column j.
  *Proof.* The ball D0..D3 of v is a tree with R+C-1 edges. The rows D0 u D2 have no other edges. Each of the m-R other rows has at most one
  neighbour in D1 u D3. The edges between the other rows and other columns number at most U(m-R,n-C). Same for columns.
- **D2.** C(v) >= E+1-R(v)-U(m-R(v), n-deg v); same for columns. *Proof.* D with S = D0 u D1 u D2: the edges meeting S are the edges
  at the rows of S, which number deg v + sum_{D2} deg a = C(v)+R(v)-1.
- **DE.** For an edge vj: R(v)+C(j) >= E+1-U(m-deg j, n-deg v). *Proof.* D with S = N(v) u N(j). S induces a tree with
  deg v + deg j - 1 edges. The rows of S have degree sum C(j)-1+deg j and the columns R(v)-1+deg v. So R(v)+C(j)-1 edges meet S.
- **D4.** R(v)-1+C(v)+A(v) >= E-U(m-R(v), n-C(v)). *Proof.* D with S = D0 u..u D3: R+C-1 tree edges and A edges to D4.
- **M (monotone).** `enum.cpp` checks that U(a,b) >= U(a,b-1)+1 and U(a,b) >= U(a-1,b)+1 for 1<=a<=m, 1<=b<=n, and that E > m+n-1.
  Then the right side of B (row and column form) does not increase when C or R grows, except when m-R = 0 or n-C = 0, where it is at most m+n-1 < E.
  So if B fails for (R0,C0) it fails for every (R,C) >= (R0,C0). In the same way the lower bounds in D2 and DE do not decrease when the degrees
  or R grow. This is why the clauses may be written with thresholds ("deg >= d and R >= r imply C >= L(d,r)").

## The cube list is exhaustive (`enum.cpp`)
Every tree type is generated with children in a fixed (non-decreasing index) order, all degrees between the minimum degrees and 12. A partial tree is dropped only if one of these holds.
1. **Subset test (`ok`)**: for some S among the vertices of D0..D3 placed so far, sum deg(S) - e(S) < E-U(m-s,n-t). This contradicts D. S lies in the ball, so
   its induced edges are tree edges. The minimum over S for every (s,t) is computed by tree dynamic programming. Placed vertices already have their final degree.
2. **Ball test (`ball`)**: B fails for lower bounds on (R,C) (use M). The lower bounds count what is placed and the least completion: a root of degree >= rowmin,
   every column still to come with >= colmin-1 rows, each such row with >= rowmin-1 further columns.
3. **Size test**: R + A > m for lower bounds of the same kind.
4. **D4** fails for the finished tree.
5. **Root choice**: some row a in D2 has (C(a), deg a) lexicographically larger than (C(0), deg 0). C(a) is known up to the degrees of the D4 rows below a. These are >= rowmin,
   which gives the lower bound that the code uses. If that bound equals C(0) and deg a > deg 0, then either C(a) > C(0) or there is a tie with larger degree.

**Degree cap.** No vertex has degree >= 13: `enum` checks that B fails for the smallest possible ball around such a row and such a column.

## The CNF of a cube (`treeenc.py`)
Variables x[a][j] for the entries not fixed by the tree. Labelling: row 0; the D1 columns; the D2 rows block by block; the D3 columns block by block; the D4 rows block by
block; then the other rows and columns. All entries in the rows D0 u D2 and columns D1 u D3 are therefore constants. (Not fixed: rows outside the ball x columns outside the ball.)
- Girth: the C4/C6/C8 clauses of `../../results/bipartite-girth10-rect/certify/encode.py`, on the rows and again on the columns (constants folded).
- Exact unary counters (totalizers) for all degrees, and two totalizers for "number of edges = E", one by rows and one by columns.
- Minimum degrees, degree cap, edge sum (D), and B for every row and column. R, C are counted through p (rows at distance 2), q (columns at distance 2) and
  t3[v][j] <-> x[v][j] or OR_a (p[v][a] & x[a][j]) (distance <= 3).
- D2 and DE for all vertices and edges (dropped by the option `nolow`).
- Option `att`: if w has two neighbours within distance 3 of v then w is at distance 2 from v (tree fact). Option `d4`: D4 for all rows. All options only drop or add implied constraints.
- Root maximality: C(v) <= C(0), and C(v) = C(0) implies deg v <= deg 0.
- Symmetry breaking: rows outside the ball that hang on the same D3 column (or on none) are ordered lexicographically, and so are the columns outside the ball.
  *Sound:* the permutations that keep the tree labelling and permute only those rows inside their classes and those columns form a group, and every other constraint
  is invariant under it. Take the labelling whose row-major matrix is lexicographically largest. Swapping two rows of a class (or two of the columns) that violate the
  order would make it larger.

## Bounds (`bounds.py`, every one used is in `deps.csv` with its provenance)
- V: `cake_lpr`-verified values from the published ledgers and from `small_certified.csv` / `certified.csv` here.
- F: a <= 4: a cycle of length >= 10 needs 5 rows, so the graph is a forest and has <= a+b-1 edges.
- D: one min-degree deletion from V or S: ex(a,b) <= max{e : e - floor(e/b) <= ex(a,b-1)}, and the same on the other side.
- S: if ex(a,b0) <= u with u <= 2 b0 - 1 then ex(a,b) <= u+b-b0 for b >= b0. *Induction:* suppose ex(a,b) <= u' = u+b-b0 <= 2b-1 and an (a,b+1) graph
  has u'+2 <= 2b+1 < 2(b+1) edges. A column of degree <= 1 exists. Deleting it leaves >= u'+1 edges, a contradiction.
- P: ex(a,b)+1 <= ex(a,b+1) and ex(a,b)+1 <= ex(a+1,b) for a,b >= 1 (add a pendant vertex). It is used downwards.
- X: ex(21,22) <= 58. With 59 edges some row has degree <= 2 (59 < 63). Delete it: (20,22) with >= 57 edges, again a row of degree <= 2 (57 < 60; if there are more edges, delete some first).
  Delete it: (19,22) with >= 55 edges. But ex(19,22) <= 54 is verified.
- Cited (`cited.csv`): ex(18,23) <= 53 and ex(19,24) <= 56 from `claude/exact-g10-a` commit 2b208f2. All 1,524 of its CNF hashes were regenerated here and match. They give ex(20,24) <= 58 by one deletion.

**Two bound sets.** The runs for (21,25) and (21,27) started with set A (without `cited.csv`) and were continued with set B (with it). B gives a shorter cube list. The certified list is the one for B.
A cube refuted under A keeps its row: A's bounds are weaker but proved, so its CNF is satisfied by every graph of that tree type. The column `bounds` records the set. (21,24) uses A only.

S, P and X are short written proofs, not `cake_lpr` runs.

## Validation
`validate.py` enumerates **all** models of all cubes for a cell with exactly E = ex edges and compares the isomorphism classes with a complete list made by a separate generator (`gen.cpp`:
vertex extension + nauty, no SAT, none of the lemmas B, D2, DE, D4).

| cell, E | cubes | models | classes found | complete list |
|---|---|---|---|---|
| (11,14), 29, options `nolow` | 1584 | 2222 | 146 | 146, equal |
| (14,11), 29, options `att,d4` | 6433 | 922 | 146 | 146, equal |
| (12,15), 32, options `att,d4` | 2422 | 3172 | 128 | 128, equal |
| (15,12), 32, options `nolow` | 9265 | 1114 | 128 | 128, equal |

Log: `validation_log.txt`.
`witness.py` (log `witness_log.txt`): for 7 certificate graphs with exactly ex edges, up to (20,25), the tree at the best row is in the list and the graph satisfies
the cube's CNF under all three option sets. The cases (21,23) and (21,24) were stopped unfinished to free a core.
The referee (`referee/REPORT.md`) repeated the all-models test with its own generator on 8 further small cells and reproduced the cube lists with its own enumerator.

## Consequences by one min-degree deletion
An (m,n) graph with e edges has a column of degree <= floor(e/n) and a row of degree <= floor(e/m). Delete it.
- (21,23), 60 edges: a row of degree <= 2, leaving 58 > 57 = ex(20,23).
- (21,26), 64 edges: a column of degree <= 2, leaving 62 > 61 = ex(21,25).
- (21,28), 67 edges: a column of degree <= 2, leaving 65 > 64 = ex(21,27).
- (21,29), 69 edges: a column of degree <= 2, leaving 67 > 66. (21,30), 71 edges: a column of degree <= 2, leaving 69 > 68.
- (21,31), 72 edges: a column of degree <= 1 would leave 71 > 70, so all columns have degree >= 2. Then g10-c's Lemma 2 (ball counting) excludes every column-size profile
  (`python3 g10c/profiles.py 21 31 72` prints nothing).
- (21,32), 73 edges (owned by g10-theory): a column of degree <= 1 would leave 72 > 71, and `g10c/profiles.py 21 32 73` prints nothing.
The last two are written proofs that rest on Lemma 2 of `claude/exact-g10-c`.

## Second proof (`multi.py`, `multi.csv`)
The same cells are also attacked with g10-c's profile encoder (`g10c/`, pinned to commit 6148486). It shares no lemma, encoder or cube list with the proof above, only the solver, the checker and
the fact that all columns have degree >= 2. It is pending the referee verdict on that encoder, and nothing above depends on it, except (21,31) and (21,32), which use its Lemma 2 only.
Stopped unfinished, so it certifies nothing: 116 cases verified ((21,24): 42 of 45, (21,25): 74 of 116), 14 hit the 60 s limit. No case was satisfiable.

## Files
`bounds.py` bounds with provenance; `enum.cpp` cube lists; `treeenc.py` encoder; `pipe.py` solver -> hash -> `cake_lpr`; `cell.py` driver; `small.py` base cells and the reproduction of (19,26);
`cubes_21_n.csv` one line per cube (options, CNF sha256, proof sha256, bytes, verdict, seconds); `certified.csv`, `deps.csv`; `finish.py` rebuilds them; `recheck.py` regenerates cube CNFs and compares hashes.

## Conditional results (`implications.py`, `implications/`)
Method and code of `claude/exact-g10-theory` commit 729ac59. `assumes` in each JSON lists every bound U(a,b) the proof read. Values are table values or follow from them, so **nothing here is unconditional until those are proved**.
- (24,30) <= 74 (since made unconditional, see below): 71 SAT steps, all `s VERIFIED UNSAT`, then an infeasible LP with an integer certificate.
- (24,32) <= 77: 16 SAT steps, same form. It assumes ex(24,30) <= 74 among others.
- (24,33) <= 79: one deletion from ex(24,32) <= 77.
The (24,32) and (24,33) runs have not been checked by a separate agent.

**(24,30) = 74 is now unconditional** (`cells/24_30.json`, format of g10-theory's `cells/`). All 194 bounds it read equal values proved in the ledger or in the 45+ cell files of `claude/exact-g10-theory`
commit f09e3b9, which include (23,30) = 72. That thread's independent `referee_check.py` passes on it (`cell`: own enumeration, replay and LP certificate; `sha`: all 71 CNF hashes reproduced). The proofs were
accepted by `cake_lpr` when they were made and were not stored or re-run.

`implications/24_32_78.partial`: 29 refutations towards (24,32) <= 77 from proved inputs only (U(23,32) = 76), in the partial format of g10-theory chain.py. Handed over to g10-theory; it proves nothing by itself.
