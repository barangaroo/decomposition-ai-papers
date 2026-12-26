# Thread g10-a: ex(18,23) = 53 and ex(19,24) = 56 (girth >= 10)

Both upper bounds are proved by a written reduction (Lemmas 1-5 below) plus `cake_lpr`-verified UNSAT proofs.
The lower bounds are the witness graphs `b468_m18_n23_e53.g6` and `b468_m19_n24_e56.g6` in
`../../results/bipartite-girth10-rect/certs/`. 

| cell | ruled out | profiles | cubes | covers | proof bytes | solve seconds | verdict |
|---|---|---|---|---|---|---|---|
| (18,23) = 53 | 54 edges | 22 (3 non-empty) | 56 | 1 + 22 | 61,583,541 | 8 | all `s VERIFIED UNSAT` |
| (19,24) = 56 | 57 edges | 30 (4 non-empty) | 1414 | 1 + 30 | 1,683,721,758 | 301 | all `s VERIFIED UNSAT` |

(19,24) uses ex(18,23) <= 53 from the first row.

**What kind of proof this is.** The SAT part is formally checked. Unlike the older rows, the CNFs do not encode
"m x n bipartite graph with E edges" directly: the step from the graph to the CNFs is the written proof below. So the
trusted base is Lemmas 1-5, the code in `rowtypes.py`, `henc.py` and `cover.py`, the older certified ledger rows cited in
`deps.csv` (and the rows those rest on), and `cake_lpr`. `REFEREE.md` holds the separate referee's report.

## Notation
Fix (m,n) and E = ex+1. Suppose a bipartite graph with sides m (rows) and n (columns), girth >= 10 and >= E edges exists.
Delete edges until exactly E remain; call it G. View every column as the set of rows it is joined to, and write |j| for
its size. `U(a,b)` is a proved upper bound on ex(a,b): a cell verified by `cake_lpr`, or one minimum-degree deletion from
one (the rule of the older ledgers). Every bound used is in `deps.csv`.

**Lemma 1 (columns).** U(m,n-1) = E-2 in both cells, so every column has size >= 2: deleting a column of size d leaves
E-d <= U(m,n-1) edges. Hence the *big* columns (size >= 3) satisfy sum (|j|-2) = E-2n, which is 8 for (18,23) and 9 for
(19,24), and there are finitely many *profiles* (multisets of big sizes): the partitions of 8 (22) or of 9 (30). All other
columns have size exactly 2. Two columns share at most one row (no C4), so the size-2 columns are distinct pairs: they
form a simple graph g on the rows.

**Lemma 2 (row types).** The *type* of a row is (s; b_1, b_2, ...): it lies on s columns of size 2 and on b_i columns of
the i-th distinct big size. Let the row have degree D, and let c_1 <= c_2 <= ... be its column sizes. For every t <= D,
D + c_1 + ... + c_t >= E + t - U(m-1,n-t). Proof: delete the row and those t columns. The t edges between them are counted
twice and there are no other edges among these vertices, so D + c_1 + ... + c_t - t edges disappear and the rest is an
(m-1, n-t) graph.

**Lemma 3 (ball count).** Let p(v) = sum_{j containing v} (|j|-1), the number of rows at distance 2 from v (these are distinct:
no C4), and sq(v) = sum_{j containing v} (|j|-1)^2. Then for every row v

    1 + sum_{u at distance 2 from v} (1 + p(u)) - sq(v) <= m,            (local)
    sum_v [ 1 + p(v) + p(v)^2 - sq(v) ] <= m^2.                          (global)

Proof. For u in a column j through v, the rows reached from u through its other columns number p(u) - (|j|-1). The row v, the
p(v) rows u and all these rows are pairwise distinct: two different paths of length <= 4 from v to the same row, or such
a path back to v, would give a cycle of length <= 8. Their number is
1 + p(v) + sum_{j containing v} sum_{u in j, u != v} (p(u) - (|j|-1)), which is the left side of (local). Summing over v, each p(u)
occurs once for each of the p(u) rows at distance 2 from u, which gives (global).

**Lemma 4 (pruning types).** Let A be a set of types containing every type that occurs in G, and let pmin(d) be the
least p over types in A that lie on a column of size d. By (local), a row of an occurring type t satisfies
1 + p(t) + sum_{j} (|j|-1)(pmin(|j|) - (|j|-1)) <= m, the sum running over the columns of the type. So types violating this
can be removed from A, repeatedly.

**Lemma 5 (cubes and symmetry).** A *distribution* says how many rows have each type. It must give m rows in total,
sum s = 2(n - #big), sum b_i = (size)(number of columns of that size), and satisfy (global). Number the rows type by type
and the big columns by size. G then gives a model of the cube CNF of its own (profile, distribution). The CNF
(`henc.py`) has variables B[a][i] (row a on big column i), g[a][b] and p[a][b] (common column), with:
exact row types and column sizes; at most one common column (C4); three pairwise p-adjacent rows lie on one big column
(C6); a 4-cycle a-b-c-d in p has p[a][c] and p[b][d] (C8); sum_b p[v][b] = p(v); and (local), a linear constraint because
all p(u) are constants of the cube. The C6 and C8 conditions are those of the older `encode.py`: in a girth >= 10 graph
such rows lie on a single column.
*Symmetry breaking.* The constraints are invariant under permuting rows of equal type and big columns of equal size. Take
the relabelling that makes the vector (B row by row, then the full symmetric matrix g row by row) lexicographically
largest. Swapping two equal-size columns changes only B, so adjacent equal-size columns are lex non-increasing. Swapping
rows a, a+1 of equal type gives B[a] >=lex B[a+1]. If B[a] = B[a+1], B is unchanged and the first changed entry of g is at
(c,a) or (a,c), where c is the first index outside {a,a+1} with g[a][c] != g[a+1][c]; so g[a][c] = 1. Hence g[a] >=lex g[a+1]
outside {a,a+1}. These are exactly the lex clauses in the CNF.

## Covers
`cover.py` turns completeness of the case lists into CNFs, also refuted with `cake_lpr`:
- *profile cover*: n columns of size >= 2 with total E, sorted, equal to none of the listed profiles;
- *distribution cover*, one for each profile: m rows with types from the list left by Lemmas 2 and 4, with the totals of
  Lemma 5 and (global), equal to none of the listed distributions. Profiles with no distribution have an empty list.
The type lists themselves (Lemmas 2 and 4) are computed by `rowtypes.py` and are not part of a CNF; the referee recomputed them.

## Files
- `rowtypes.py`: ledger reader, profiles, types, distributions (`python3 rowtypes.py m n E` prints them).
- `henc.py`: cube encoder. `cover.py`: cover encoder. `certify.py`: runs one cell end to end.
- `cubes_18_23.csv`, `cubes_19_24.csv`: every run with CNF sha256, proof sha256, proof size and verdict.
- `certified.csv`: one row per cell. `cnf_sha` is the sha256 of the lines `kind,profile,dist,cnf_sha` of the cubes file, and
  `proof_sha` that of its proof hashes, one per line. `deps.csv`: every bound used.
- `validate.py`, `validation_small.txt`: SAT/UNSAT agreement with the older encoder on small cells, with no deletion bounds.
- `positive.py`, `validation_positive.txt`: known extremal graphs pushed through the same pipeline at full size.

Reproduce: `python3 certify.py 18 23 53 CADICAL CAKE_LPR WORKDIR`, then `19 24 56` (it cites the first row).
Proofs are written to WORKDIR, hashed, checked and deleted. CaDiCaL options: `-q --unsat --lrat --binary=false`.
