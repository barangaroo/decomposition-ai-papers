# g8-c: ex(15,22)=55, ex(15,23)=57, ex(16,22)=57, ex(16,23)=59 (girth >= 8)

ex(m,n) is the maximum number of edges of a bipartite graph with sides m (rows) and n (columns) and no C4 or C6.
Lower bounds: explicit graphs in `../../results/bipartite-girth8-rect/certs`. Upper bounds for the four
target cells: the proof below, whose computer part is a list of small CNFs, each refuted by CaDiCaL with an LRAT proof accepted by
`cake_lpr`. The three aux cells (16,19..21) rest on bounds of thread g8-b, and through them on the ledger row ex(13,15) <= 39.
No upper bound uses Afzaly-McKay or `exact_table.csv`. Some lower-bound graphs come from the Afzaly-McKay lists; they are checked directly.

| cell | value | upper bound |
|---|---|---|
| **(15,22)** | **55** | 21346 CNFs, all `s VERIFIED UNSAT` |
| **(16,22)** | **57** | 23202 CNFs (the same 21346 plus 1856), all `s VERIFIED UNSAT` |
| **(15,23)** | **57** | column deletion from (15,22) |
| **(16,23)** | **59** | column deletion from (16,22) |
| (16,19), (16,20), (16,21) | 53, 55, 56 | row deletion from g8-b's (15,19), (15,20), (15,21) |

## Method

View the graph as an m x n 0/1 matrix. Write d(a), d_c for row and column degrees. Let S(a) be the number of rows at distance 2
from row a. There is no C4, so S(a) = sum over columns c on a of (d_c - 1).

**Level** L(m,n,k): "there is a girth >= 8 matrix with exactly k ones and all row sums >= 3."

**Peeling lemma.** Assume k - 2(m-1) > n. If ex(m,n) >= k, then L(m-i, n, k-2i) is non-empty for some i >= 0 with m-i >= 1.
*Proof.* Delete ones until exactly k remain. If all rows have degree >= 3, we are done with i = 0. Otherwise delete a row of
degree <= 2. An (m-1) x n matrix with >= k-2 ones remains, so ex(m-1,n) >= k-2. Repeat. If one row is left, it has at most n
ones, against k-2(m-1) > n. So the process stops earlier. ∎ The hypothesis holds for all our cells: 56-28 > 22 for (15,22) and 58-30 > 22 for (16,22).

**Star bound.** ex(m,n) <= n + floor(m^2/4) (Neuwirth 2001).
*Proof.* Replace each column of degree t >= 1 by a star with t-1 edges on its t rows. Two stars sharing an edge give a C4. A
triangle with edges from three stars gives a C6. A triangle with two edges from one star and one from another gives two columns
sharing two rows, a C4. One star has no triangle. So the union is a simple triangle-free graph on m vertices with at least
k - n edges, and Mantel's theorem applies. ∎

So L(9,22,44) is empty, since 44 > 22+20. The same bound empties every lower level of
the n=22 chain: going down one row lowers k by 2 and the bound by floor(m/2) >= 2 as long as m >= 4, and for m <= 3 the bound is
at most n+2, while k stays >= 28.

**What is refuted** (all levels with minimum row degree 3):
- (15,22), (16,22): the full chain (16,58), (15,56), (14,54), (13,52), (12,50), (11,48), (10,46) at n=22; ex(15,22) uses it from m=15
  down. No outside bound is used.
- (15,23): 58 ones on 23 columns give a column of degree <= 2. Deleting it leaves >= 56 > 55 >= ex(15,22) ones. No outside bound.
- (16,23): 60 ones on 23 columns give a column of degree <= 2. Deleting it leaves >= 58 > 57 >= ex(16,22) ones. No outside bound.
- Aux (16,19), (16,20), (16,21): 54, 56, 57 ones on 16 rows give a row of degree <= 3. Deleting it leaves >= 51, 53, 54 ones on
  (15,n), against ex(15,19) <= 50, ex(15,20) <= 52, ex(15,21) <= 53. These three bounds are **cited** from thread g8-b
  (`claude/exact-g8-b`, 9b0ab4d). Its `audit.py` was re-run here: all types listed and verified, all CNF hashes regenerated.

The deletion steps for (16,23) and the aux cells were pointed out by thread g8-b.

g8-b's (15,21) <= 53 also gives (15,22) <= 55 and (15,23) <= 57 by column deletion. So those two cells have two independent proofs.
The level (15,23,58) was refuted as well, but no cell needs it. A run of level (16,23,60) was stopped when it became unnecessary
before it finished; it is not used and not recorded.

### One level: root at a row that sees the most rows

Fix a matrix in L(m,n,k), R = 3. Let S = max S(a). Among the rows with S(a) = S take one of maximum degree d as **root**, row 0.

**Lemma 1.** S >= ceil(T/m), where T is the minimum of sum d_c(d_c-1) over n integers with sum k (attained by balanced degrees).
*Proof.* sum_a S(a) = sum_c d_c(d_c-1) >= T. ∎ The same identity gives the constraint sum_{a != root} S(a) >= T - S.

**Layers.** Let the root's columns have t_1+1,...,t_d+1 ones, with sum t_i = S. The S rows at distance 2 (L2) each meet exactly one
root column (no C4). The other q = m-1-S rows (L4) miss all root columns. A non-root column meets at most one L2 row: two L2
rows under the same root column would give a C4, and under different ones a C6. For a in L2 let g_a = d(a)-1 be its number of
ones in the n-d non-root columns. These sets are pairwise disjoint, so sum g_a <= n-d.

**Lemma 2.** The L4 rows have at most (n-d) + floor(q^2/4) ones (star bound on L4 x non-root columns), and at least 3q.
Hence k <= S + d + (n-d) + (n-d) + floor(q^2/4). They have exactly k - d - S - sum g_a ones.

**Normal form (Lemma 3).** We may permute rows and columns so that:
1. root columns are 0..d-1 with t_1 >= ... >= t_d;
2. L2 is rows 1..S, grouped by root column; in a group the g-values are non-increasing; groups of equal size are ordered by
   non-increasing g-tuple (swap the two root columns with their groups);
3. columns d..n-1 are lexicographically non-increasing (row 1 most significant);
4. L4 rows S+1..m-1 are lexicographically non-increasing on columns d..n-1 (column d most significant).

*Proof.* Do 1 and 2 first. They depend only on degrees and on the tree, which swaps of non-root columns or of L4 rows do not
change. Now read rows 1..m-1, restricted to columns d..n-1, row by row as one binary string. Swapping two non-root columns that
violate 3, or two L4 rows that violate 4, strictly increases this string (first change is 0 -> 1). There are finitely many
strings, so the process ends with 3 and 4 both true. ∎

By 3 and disjointness, the ones of L2 row a in columns d.. are a block of g_a consecutive columns, the blocks following each
other from column d. So the type (S; t; g) fixes rows 0..S and columns 0..d-1 completely. Only the L4 x non-root part is unknown.

`encode_root.py subcases()` lists every type (S; t; g) with ceil(T/m) <= S <= m-1, d >= 3, t non-increasing with sum S, g_a >= 2,
sum g_a <= n-d, the order in 2, and the inequalities of Lemma 2. **If the CNF of every listed type is UNSAT, the level is empty.**

### The CNF of a type
Variables: x[a][j] (all cells, the known ones fixed by units); c[a,b,j] <-> x[a][j] & x[b][j]; p[a,b] <-> OR_j c[a,b,j]; unary counters.
- C4: at most one j with c[a,b,j]. C6: c[a,b,j] & p[a,e] & p[b,e] -> x[e][j]. (If rows a,b,e pairwise meet, not all in one column,
  then with no C4 the three meeting columns are distinct, which is a C6. Conversely a C6 violates the clause.)
- L4 row sums >= 3; exact total number of ones in L4.
- Root choice: every row has S(a) <= S, and S(a) = S implies d(a) <= d. Lemma 1: sum of S(a) over rows 1..m-1 is >= T - S.
- The two lex orders (3, 4).

`simplify()` then applies unit propagation, drops satisfied clauses and false literals, and renumbers the variables. This keeps
satisfiability. The emitted DIMACS text is what is hashed, solved and checked.

For some types (5329 of the 23202 used) unit propagation alone gives the contradiction, and the emitted CNF is just `1 0 / -1 0`. The verdict
in `levels/` then says nothing about the type. `run_raw.py` therefore proves each of those types again from the full CNF, without
`simplify()`, by CaDiCaL and `cake_lpr`; results are in `raw/` and `raw_log.txt`, and `make_certified.py` requires them.

## Validation (`validate.py`, output in `validation_log.txt`)
- **A.** For all m x n with 2 <= m,n <= 6 and mn <= 20, every R in 0..3 and every k up to above the star bound, the union of the subcases is
  SAT exactly when a brute-force scan finds such a matrix. Every SAT model is decoded and re-checked.
- **B.** Known extremal graphs of the table with 6 <= m <= 16, n <= 23, their transposes when n <= 17, and random subgraphs with 1 or 3 edges removed:
  each graph's root types, computed from the definitions, are all in the list, and a random one of them has a SAT CNF.

## Files
- `encode_root.py`: encoder and list of types. `run_level.py`: driver (4 workers; a proof is a temporary file in /dev/shm, checked, hashed, deleted).
- `levels/<m>_<n>_<k>_<R>.tsv.gz`: one line per type: S, t, g, CNF sha256, proof sha256, proof bytes, verdict, seconds.
- `levels.csv`: one line per level. `cnf_manifest_sha` is the sha256 of the lines "S t g cnf_sha\n" in list order.
- `certified.csv`: one line per cell. A cell rests on many CNFs, so `cnf_sha` and `proof_sha` are sha256 of the concatenated per-type hashes
  of its levels (see `make_certified.py`).
- `deps.csv`: which levels each cell uses.
- `check_hashes.py`: regenerates all type lists and CNFs and compares the hashes (`hash_check_log.txt`).
- `REFEREE.md`: summary of the separate referee agent's report.

Reproduce one type: `python3 encode_root.py 15 22 56 3 7 2,2,2,1 3,3,3,2,2,2,2 -o f.cnf`, then `cadical -q --unsat --lrat --binary=false f.cnf f.lrat`,
then `cake_lpr f.cnf f.lrat`.

## Note for the owners of the smaller m
The levels with m <= 14 are steps of the peeling argument, not runs of other threads' cells. As a by-product, a chain from (m,k) down shows
ex(m,n) < k: for example ex(14,22) <= 53. The method needs no neighbour bounds.
