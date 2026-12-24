# g10-theory: a local-structure proof of ex(m,n;{C4,C6,C8}) upper bounds

**Status (24 Dec 2026).** `cells/` holds the proved cells; each file is one cell. Of the 15 cells owned by this thread, (21,32)=72, (22,31)=72, (22,33)=75 and (23,30)=72, (23,31)=74, (24,30)=74, (24,32)=77, (24,33)=79, (25,32)=79 and (26,32)=81 are proved here.
(23,32)=75, (23,33)=77, (27,31)=81 and (27,32)=83 were closed together with other threads (files on their branches) and are counted by the coordinator; so is (29,30)=83, which rests on (27,28)=76 (thread g10-b). All 15 cells are settled.
The method was refereed by a separate agent here (`referee_report.md`: no false bound, one missing guard, since fixed) and by two outside reviews arranged by the coordinator at commit 729ac59
(both: sound). Later changes to `certify()` and `chain.py` (process handling, partial saves) do not affect CNFs, lists or certificates; `shard.py` is not reviewed.

(26,26)=71 (joint work with thread g10-b, file taken from there) is an input of (26,32); its 1786 SAT refutations: 1780 were repeated here on a second machine (`reproofs/26_26.csv`, all accepted, all hashes equal); the other six, solved here first, are for g10-b to repeat.

Other proved cells of use elsewhere: (26,29)=76 (465 refutations, 6 of them by thread g8-a) and (27,30)=80. For (26,29) two ideas mattered: since 77 < 3*26 some row has degree 2, so only degree-2 roots must be
refuted (thread g10-a's shortcut); and refuting all live roots of degree >= 4 first leaves exactly one row of degree 2 and all others of degree 3, which made the last hard roots easy.

**What the results rest on.** The certified ledgers in `results/bipartite-girth10-rect`, the star bound with A006856 for m <= 24, and the cells named in `prior`. Nothing rests on Afzaly-McKay.
The SAT steps were accepted by `cake_lpr`, but the proofs are not stored: checking them again means solving again. The matching lower bounds are the witness graphs in `results/bipartite-girth10-rect/certs`.

**Fields of a cell file.** `ex`, `e`=ex+1; `prior`: the cells proved outside the old ledgers that were available as bounds (smaller m+n; for `"by":"bounds"` files also equal m+n), not all of them necessarily needed;
`mode`, `side`, `configs`, `sat` (section 4), `farkas` (sections 3 and 6), `final_live`. `"by":"bounds"` means that deletion or the star bound suffices.

Notation. G is bipartite with rows R (|R|=m), columns C (|C|=n), girth >= 10 and exactly e edges. d(x) is the degree. For a row v,
S(v) = sum over columns c at v of (d(c)-1), the number of rows at distance 2. U(a,b) is a proved upper bound for ex(a,b); U(0,b)=U(a,0)=0.
To prove ex(m,n) <= e-1 it is enough to exclude exactly e edges, because edges can be deleted without creating cycles.
**Every bound U used in a proof for (m,n) is on a cell (a,b) with a<=m, b<=n, (a,b) != (m,n).** (`nd` rejects the empty set, and `chain.bounds` takes only smaller cells into account.)

## 1. Lemmas

**Lemma 1 (deletion of any set).** Let X be a non-empty set of r rows and c columns. The number t(X) of edges meeting X satisfies
t(X) >= e - U(m-r, n-c), and t(X) = sum_{x in X} d(x) - e(G[X]).
*Proof.* G-X has e - t(X) edges, girth >= 10 and sides m-r, n-c. In sum d(x), the edges inside X are counted twice and all others once. QED

If X lies in the ball of radius 3 round a vertex, G[X] has only the edges of the breadth-first tree: another edge would close a cycle
of length at most 3+3+1 = 7. So t(X) depends only on the degrees and the tree.

**Lemma 2 (balls are trees).** The vertices reached from a vertex by non-backtracking walks of length 0,...,4 are pairwise distinct.
*Proof.* Two different non-backtracking walks from x of lengths i,j <= 4 with the same end give a cycle of length <= i+j <= 8. QED
Hence for a row v
  (2a) 1 + S(v) + sum_{c at v} sum_{u at c, u != v} (S(u) - (d(c)-1)) <= m.
The left side counts v and the rows at distance 2 and 4: a row u reached through c continues into its other columns, which hold
S(u)-(d(c)-1) further rows. Also: the columns at distance 1 and 3 from v are distinct, so d(v) + sum_{c at v} sum_{u at c, u!=v}(d(u)-1) <= n;
the same statements hold with rows and columns exchanged; and any degree or S in them may be replaced by a proved lower bound.

**Corollary (ball inequality, no tables needed).** Summing (2a) over all rows,
m + sum_c d(c)(d(c)-1) + sum_v S(v)^2 - sum_c d(c)(d(c)-1)^2 <= m^2. *Proof.* sum_v S(v) = sum_c d(c)(d(c)-1); the triple sum counts, for each
middle row u, ordered pairs of distinct columns (c,c') at u with weight (d(c)-1)(d(c')-1). QED
The same identity was found independently by thread g10-c, which uses it to list column-size profiles. It gave smaller values than Hoory's bound (2002) on several rows when evaluated at balanced degrees; we have not compared the two in general,
and a quick literature and Zenodo search found no earlier statement, which is not proof that there is none.

## 2. Local types and configurations

- *Row type* of v: the multiset of degrees of its columns. It determines d(v) and S(v).
- *Column type* of c: its degree k and the multiset of the row types of its k rows.
- *Configuration* of v: its row type with the multiset of the column types of its columns.

`local.py` (class `Cell`) lists every row type, column type and configuration that satisfies Lemma 1 for **all** subsets X of the radius-2 ball
of a column (`okcol`) or the radius-3 ball of a row (`configs`), and (2a) and its variants. The ball inequality (2a) is checked exactly for each configuration, where all S(u) are known; for row types and column types,
where part of the ball is unknown, it is checked with proved lower bounds in place of the unknown terms. The subset minimum is a min-plus convolution over the
tree: for each branch it keeps, for every (rows, columns) chosen, the least number of touched edges. Degrees are not capped by assumption:
the ranges `ks`, `ds` are the degrees allowed by Lemma 2 with the minimum degrees dr = e-U(m-1,n), dc = e-U(m,n-1).
Both must be at least 1, so that there are no isolated vertices; otherwise the program stops (this guard was added after the referee found it missing; `referee_check.py` checks it for every cell).
So the configuration of every row of G is on the list. The *slack* of a configuration is m minus the left side of (2a): the number of rows at
distance more than 4.

## 3. Lemma 3 (configuration LP)

Let D be a set of configurations known not to occur in G. Delete D from the list; then repeatedly delete each configuration that uses a
column type q for which some member row type t of q has no remaining configuration (t, ...q...). What remains is the *live* set, and every
configuration in G is live (if q occurs at a row of G, then all rows of q have configurations containing q).
Let y_f be the number of rows with configuration f, x_q the number of columns with type q. Then y,x >= 0 and
  sum y_f = m,  sum x_q = n,  sum k_q x_q = e,  and for each q and each row type t in q:  sum_f y_f * mult_f(q) [type f = t] = mult_q(t) * x_q.
(The last line counts incidences between columns of type q and rows of type t.)
So G does not exist if this system has no solution. The certificate is a set of integers alpha, beta, gamma, delta(t,q) with
  alpha + sum_{q in f} delta(t_f,q) <= 0 for all live f;   beta + gamma k_q - sum_{t in q} mult_q(t) delta(t,q) <= 0 for all live q;
  alpha m + beta n + gamma e > 0.

## 4. Eliminating configurations

If the LP is feasible, take the configurations in the support of a solution (and a few cheap others) and show one by one that they do not
occur. By Lemma 2 the rows within distance 4 of the root and all incidences between them and the columns within distance 3 are determined.
What is unknown is the block (rows at distance 4 or more) x (columns at distance 5 or more). Each CNF (`enc.cpp`) says: complete the block to a graph of girth
>= 10 with >= e edges in which all degrees lie in the allowed ranges and all rows and columns have live types. CaDiCaL writes an LRAT proof
and the verified checker `cake_lpr` must answer `s VERIFIED UNSAT`. Refuted configurations go into D and the LP is solved again. The
refutations are ordered. Entry i of `sat` has a field `after` = k <= i-1: its CNF assumes only that all configurations in G lie in the live set left by the first k
entries. That is already proved at that point, so the argument is not circular.

*Order.* `chain.py --order=greedy` (default) refutes all roots of one row type before the next, choosing the type whose removal kills most live roots per solve by support pruning.
This only selects which roots are tried next. Every refutation still records the live set it assumed (`after`), and what is accepted (`cake_lpr`, then the LP certificate) is unchanged,
so soundness does not depend on the order. The idea of clearing a whole class of roots first (by degree) came from thread g10-b.

*Splitting (`split.py`).* A hard root can be closed by cases. The CNF has, for each distance-3 column, choice variables y_0,...,y_{q-1} ('the column has at least the row types of choice i')
and the clause y_0 or ... or y_{q-1}. A case sets all but one y of a column to false. The choices may overlap in a model, so the cases need not be disjoint, but they cover everything: from a model
keep one true y per column and set the others to false. All clauses still hold, because `enc.cpp` uses y positively only in that one clause. The cases form a tree in which each inner node
branches over all choices of one column. The symmetry-breaking clauses are part of the base CNF and stay as they are: a model of the base CNF, ordering included, gives a model of a case.
A root closed this way has the verdict `all leaves verified` and a list `leaves`; each leaf stores its choices, CNF hash, proof hash and `cake_lpr` verdict. `referee_check.py cell` runs `split.check`,
which requires all of these, rebuilds the hashes and checks that the tree is complete. `split.py reprove FILE` solves all leaves again.

## 5. Soundness of the encoding

- Girth: for rows a,b, c[a][b][j] = x[a][j] & x[b][j], p[a][b] = OR_j c[a][b][j]; at most one c per pair (no C4); c[a][b][j] & p[a][d] & p[b][d] -> x[d][j]
  (no C6); p on a 4-cycle of rows forces a diagonal (no C8). This is the validated encoding of `bipartite-girth10-rect/certify`.
- Types: every free row has one live row type. The forbidden multisets (size <= 3 of row types that lie in no live column type of that degree) are applied to **all** columns, free and known.
  This is a relaxation of 'the column type is live', and a relaxation can only add models.
- Distance-3 columns: such a column c hangs from a distance-2 row u whose row type and whose column towards the root have known types. So c must have one of the
  column types that occur in a live configuration of u's type containing that known column type, and two distance-3 columns at u must occur together in such a configuration.
  The lists contain all orderings, so they are symmetric under the sibling swaps below.
- Symmetry: let H be the group generated by: swapping two rows of one distance-4 sibling block or two far rows; permuting the free columns; swapping two sibling subtrees that
  are identical (same column degree under one parent, same row type under one column, same column type at the root). H fixes the known part up to
  renaming known columns and distance-2 rows and preserves all constraints. Take the model whose free block, read row by row, is lexicographically largest in its H-orbit. For two
  adjacent rows, for two adjacent contiguous blocks of rows of equal shape, and for two adjacent free columns, an exchange that violated the
  ordering would give a larger model. So all the added orderings hold at once in this model.
- `val.py` checks that for known extremal graphs every row's configuration is generated and stays live, and that its CNF is satisfiable.

## 6. Two-sided version (`joint.py`)

Apply sections 2-4 to G and to its transpose at once (A: rows as roots, B: columns as roots). Let v be a row with configuration f in A. For each column c at v, f gives the
degree of c and the row types, hence the degrees, of all rows of c. That is the B-type of c. So f determines pr(f) = the *column type* of v in B (its degree and the
multiset of B-types of its columns). The same holds with A and B exchanged.
- *Pruning.* f can occur only if pr(f) is on the list of B, and only if each member type of pr(f) still has a live configuration in B containing pr(f). A column type q of A can occur
  only if some live B-configuration projects to q.
- *LP.* With y_f (A) and y'_g (B) counting roots, x_q of section 3 equals the sum of y'_g over pr(g)=q, and the same with A and B exchanged. The system is
  sum y = m, sum d_f y_f = e, sum y' = n, sum k_g y'_g = e, plus the incidence equations of both sides after this substitution. An infeasibility certificate is again
  one integer vector z with z.column <= 0 for every live configuration and z.rhs > 0.
- For m=n the two lists are equal. A configuration refuted as a root of A is refuted as a root of B, because the transpose of G satisfies the same hypotheses.

## 7. Implication runs: recording assumed inputs

To prove a cell before all smaller cells are done, put one file `OUTDIR/a_b.json` = `{"m":a,"n":b,"ex":v,"e":null,"by":"assumed"}` per assumed bound ex(a,b) <= v next to the
proved files, then run `chain.py OUTDIR --cells=m,n`. The result file lists every non-ledger cell with a+b < m+n (a+b <= m+n for cells that follow by bounds alone) that was available to it,
assumed or proved, in `prior`; the old ledgers are always inputs as well. So the result is an implication from all cells in `prior` whose file says `"by":"assumed"`, and it becomes
unconditional when each of these is proved **with the same value v**. No rerun is needed then, but the assumed files must be replaced by the proved ones and `referee_check.py cell` run again,
because the bounds table U, and with it the configuration indices, depends on `prior`: adding or removing entries of `prior` may invalidate the indices, the CNF hashes and the certificate.
