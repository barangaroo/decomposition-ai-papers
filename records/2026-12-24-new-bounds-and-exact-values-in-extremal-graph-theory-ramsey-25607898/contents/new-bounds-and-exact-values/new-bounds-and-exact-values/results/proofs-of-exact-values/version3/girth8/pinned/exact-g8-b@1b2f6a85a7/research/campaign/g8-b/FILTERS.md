# Degree-sequence pairs: proof of the filters F1, F2, F3 (`pairs.py`)

**Status:** the coordinator read the proofs, and g8-d refereed the pair method at bfa9970: PASS (report on claude/exact-g8-d, `research/campaign/g8-d/pair-referee/REPORT.md`). The ball split (`ball.py`) is newer and is covered by `REFEREE2.md`.

Setting: G is bipartite with m rows and n columns, girth >= 8, exactly e edges. Row i has degree r_i, column j has degree c_j; all are >= 0. Write
i ~ k if the rows i != k share a column. U(a,b) is an (assumed) upper bound for ex(a,b;{C4,C6}).

**Reduction.** A graph with >= e edges contains one with exactly e. It has c_j >= colmin = e-U(m,n-1) and r_i >= rowmin = e-U(m-1,n). So its sorted degree
sequences (D,R) are among the finitely many pairs of sequences with those minima and sum e. `pairs.py` lists all of these and drops
a pair only by F1, F2 or F3. Each surviving pair gets one CNF (`encode_loc.py --rows`), refuted with cake_lpr.

**Lemma (distance 3).** For every row i: sum_{k ~ i} (r_k - 1) <= n - r_i. Dually, for every column w: sum over columns j meeting w of (c_j - 1) <= m - c_w.
*Proof.* If k ~ i, they share exactly one column j(k) (no C4). Consider the r_k - 1 other columns of k. None lies in N(i), or i and k would share two
columns. For k != k' both ~ i, no column l is among the other columns of both. If j(k) = j(k'), then k and k' share j(k) and l, a C4. If
j(k) != j(k'), then i, j(k), k, l, k', j(k') is a C6. So the sets are disjoint and lie outside N(i), which leaves n - r_i columns. The dual is the same with sides swapped.

The rows k ~ i are counted once each, and they number sum_{j in N(i)} (c_j - 1), since a row meeting i does so in one column only.

**Degree 0.** The filters stay valid. In F1 with min R = 0 the left side is -s. Here s sums c_j - 1 over r columns, so
-s is at most the number z of columns of degree 0. A row of degree r meets r columns of degree >= 1, so z <= n - r and no real graph is excluded.
With min R >= 1, columns of degree 0 only lower s below the true count, which weakens F1. In F2 each vertex is listed once per
incident edge, so vertices of degree 0 do not appear. In the lemma, k ~ i forces r_k >= 1. F3 does not use a minimum. All cells in `conditional/` have minima >= 2.

**F1.** For row i with r = r_i there are at least s = (sum of the r smallest values c_j - 1) rows k ~ i, each with r_k - 1 >= min R - 1.
So s (min R - 1) <= n - r. Dually for columns.

**F2.** Sum the lemma over all rows: sum_i sum_{k~i} (r_k-1) = sum_k (r_k-1) sum_{j in N(k)} (c_j-1) = sum over edges kj of (r_k-1)(c_j-1), and this is
<= sum_i (n - r_i) = mn - e. List the edges: the values r_k - 1 form the multiset with r_k copies of each r_k - 1, and likewise c_j - 1 for the columns.
By the rearrangement inequality the sum of products is at least that of the oppositely sorted lists. So if that minimum exceeds mn - e, no such G exists.

**F3 (multi-deletion).** Delete the s rows and t columns of smallest degree. The number of deleted edges is (sum of their degrees) minus (edges between
the deleted rows and the deleted columns), hence **at most** the degree sum. What is left has >= e - (degree sum) edges and lies on (m-s, n-t), so
e - (degree sum) <= U(m-s,n-t), i.e. degree sum >= e - U(m-s,n-t). Edges between deleted vertices can only make the true inequality stronger; F3 ignores them.
Used for 0 <= s,t <= 4. **Every U(m-s,n-t) used is an input** and must be in the `assumes` column.

**Redundant constraints in the CNF.** `encode_loc.py` adds consequences of the lemma as clauses. They follow from girth >= 8, so they remove no graph; its docstring has the details.

**Counting-only cells.** `python3 counting_only.py` prints, for the cells with no surviving pair, every candidate pair and the inequality that kills it. No SAT is involved.
