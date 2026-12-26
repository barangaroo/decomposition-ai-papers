# encode_multi.py: any number of columns of size > 3

This generalises `encode_col.py` (see README.md for Lemmas 1 and 2, which already allow all column sizes).
It is a tool only: **no cell is certified with it here**, and this note has not been reviewed by a separate agent.
The 34 certified CNFs of this directory still come from `encode_col.py`, which is unchanged.

Setting: H is a bipartite graph of girth >= 10 with exactly E edges, all columns of degree >= 2. L_0, L_1, ... are its columns of
size > 3 in non-increasing size order, t3 is the number of columns of size 3, and G is the collinearity graph on the rows.

**Lemma 3'.**
1. deg_G(a) = w_a, G has W/2 edges, each L_i is a clique, and two columns share at most one row.
2. Every triangle and every 4-cycle of G lies inside a single column.
3. If a,b are in L_i and c is adjacent to both, then c is in L_i.
4. G has exactly t3 + sum_i C(|L_i|,3) triangles.

*Proof.* 1 is the absence of C4. For 2, the proof of Lemma 3(2) applies up to "contains all four", and it uses no bound on sizes. For 3, the
triangle a,b,c lies in one column by 2. That column shares a and b with L_i, so it is L_i. For 4, by 2 each triangle lies in a column, which is
unique since columns share at most one row, and a column of size s contains C(s,3) triangles. QED

**4-cycle clauses.** For a 4-cycle a,c,b,d the CNF only says "a,b lie in a common L_i". This is sound: by 2 all four rows lie in one
column, which has size >= 4. It is also enough: then 3, applied to a,b with c and with d, puts c and d in the same L_i.

**Lemma 4' (labelling, case cover).** Row 0 has maximum degree w0 in G among the rows of L_0, or among all rows if there is no big column.
Let `thru` be the set of i >= 1 with row 0 in L_i. Big columns of equal size with index >= 1 may be renumbered, so within each size the columns through
row 0 can be taken first. Row 0's neighbours split into disjoint blocks, one per column through row 0. By 2 there is no
edge of G between two blocks: it would close a triangle with row 0, and that triangle would lie in one column. Number the neighbours 1..w0 by blocks: L_0, then L_i for i in
`thru`, then the t0 columns of size 3, then the columns of size 2. The membership of row 0 and of these blocks in the columns through row 0 is
then fixed. Big columns not through row 0 stay free (variables y), except that they avoid row 0. A row v outside {0,..,w0} has at most one neighbour in 1..w0: two of
them, i and j, would give the 4-cycle 0,i,v,j in one column, making v adjacent to 0. So the remaining rows can be sorted by parent, those without one last.
The cases needed have (w0-q)(w0-q-1) <= slack (Lemma 2), w0 >= sum of (|L_i|-1) over the big columns through row 0 (or w0 >= ceil(W/m)
if there is none at all), and 0 <= t0 <= min(t3, remaining neighbours / 2). `cases` lists these for every admissible `thru`. QED

So if H exists, one CNF of `encode_multi.py --cases m n E` is satisfiable. To refute E edges, check that every column has degree >= 2
at E edges (Lemma 1) and refute all listed cases. `profiles.py` supplies the size profiles.

## Usage
    python3 encode_multi.py --cases m n E
    python3 encode_multi.py m n E 5,4 out.cnf --w0=8 --t0=0 --thru=1

## Tests (`validate_multi.py`, output in `validation_multi_log.txt`)
- `complete`: 240 random graphs with 0 to 4 big columns, all accepted. For each, flipping one pair of G was rejected.
- `certs`: the 10 near-extremal certificates without a degree-1 column, all accepted.
- `brute`: for M = 7..11, sizes (4,4), (5,4), (4,4,4), (5,4,4) and t3 = 0,1,2, a SAT-free search finds the largest number of size-2 columns.
  The cases are SAT there (model checked for girth and sizes) and UNSAT one above, in all 60 settings.
- `small`: agrees with the old encoder for M = 5, 6. M = 7 and 8 hit the 58 s limit and gave no result.
- `regress`: all five profiles of the certified g10-c cells are UNSAT again (bare solver, no proof check).

Not tested: speed on larger profiles with several big columns, and near-extremal graphs with two or more big columns.
