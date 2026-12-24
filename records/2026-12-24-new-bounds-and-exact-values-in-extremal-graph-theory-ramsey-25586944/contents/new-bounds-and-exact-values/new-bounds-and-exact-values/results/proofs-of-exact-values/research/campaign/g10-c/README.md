# g10-c: ex(19,28)=62, ex(20,28)=64, ex(20,30)=67 (bipartite, girth >= 10)

Rows are the m-side and columns the n-side. The lower bounds are the certificates in
`../../results/bipartite-girth10-rect/certs/`. This directory proves the upper bounds.

Each upper bound is a **written reduction (Lemmas 1-4) plus 34 small CNFs**, all `s VERIFIED UNSAT` by
`cake_lpr` (`certified.csv`, one line per CNF). A cell is proved only if all of its CNFs are verified:
17 for (19,28), 14 for (20,28), 3 for (20,30). The reduction and the case cover are proved by hand and are
**not** machine-checked. `REFEREE.md` is the report of a separate agent on them.

The original encoding timed out at 45 minutes. Here every CNF takes seconds, because Lemma 2 leaves almost
no room.

## Proof
Fix a cell (m,n) with ex as above, put E = ex+1, and suppose a bipartite graph of girth >= 10 with >= E edges
exists. Delete edges until exactly E remain. Call the result H.

**Lemma 1. Every column of H has degree >= 2.** Deleting a column of degree r leaves E-r edges on (m,n-1), so
r >= E - ex(m,n-1). This is 63-61, 65-63 and 68-66, i.e. 2 each time. The three values used are already
certified (`deps.csv`).

Notation: |c| is the degree of column c. For a row a, w_a = sum over columns c containing a of (|c|-1).
W = sum_a w_a = sum_c |c|(|c|-1) and Q = sum_c |c|(|c|-1)^2.

**Lemma 2 (ball counting).** Let u_a be the number of rows at distance > 4 from a (or not connected to it).
For every integer q,

    sum_a (w_a - q)(w_a - q - 1) + sum_a u_a = slack := m^2 - m - W + Q - (2q+1)W + q(q+1)m.

*Proof.* Two different paths of length <= 4 from a to the same vertex would give a cycle of length <= 8, so the
ball of radius 4 around a is a tree. It contains w_a rows at distance 2. If b is one of them, reached through
column c, then b leads to w_b - (|c|-1) rows at distance 4, and all of these are distinct. Therefore
1 + w_a + sum_{b at distance 2} (w_b - (|c_ab|-1)) = m - u_a. Sum over a. Each b is at distance 2 from w_b rows,
so sum_a sum_b w_b = sum_b w_b^2. The subtracted part is sum_a sum_{c containing a} (|c|-1)^2 = Q.
So m + W + sum w^2 - Q + sum u = m^2. Now expand the product on the left of the claim. QED

Every term on the left is >= 0, since the product of two consecutive integers is >= 0. `profiles.py` lists all
multisets of n column sizes >= 2 with sum E and keeps those with m + W + min(sum w^2) - Q <= m^2. The minimum is
over integer vectors with sum W whose first s entries are >= s-1, where s is the largest column size: a row on
a column of size s has w >= s-1. The survivors, with q = floor(W/m), are:

| cell | column sizes | W | slack |
|---|---|---|---|
| (19,28), E=63 | 21 of size 2, 7 of size 3 | 84 | 8 |
| (19,28), E=63 | 22 of size 2, 5 of size 3, 1 of size 4 | 86 | 2 |
| (20,28), E=65 | 19 of size 2, 9 of size 3 | 92 | 6 |
| (20,28), E=65 | 20 of size 2, 7 of size 3, 1 of size 4 | 94 | 0 |
| (20,30), E=68 | 22 of size 2, 8 of size 3 | 92 | 0 |

**Lemma 3 (collinearity graph).** Assume, as in all five profiles, that at most one column has size > 3 and that it
has size 4. Let G be the graph on the rows with a ~ b if they share a column. Let L be the
column of size 4 if there is one, else L is empty. Then
1. deg_G(a) = w_a, and G has W/2 edges;
2. every triangle and every 4-cycle of G lies inside a single column, so every 4-cycle lies inside L;
3. the triangles not inside L are exactly the columns of size 3;
4. a, b are at distance > 2 in G iff they are at distance > 4 in H.

*Proof.* Two rows share at most one column (no C4). This gives 1, and 4 is clear. For 2, take a triangle a,b,c. If two of
its three columns coincide, that column contains a,b,c. Otherwise the three are distinct and form a C6. Take a 4-cycle a,b,c,d with
columns c_ab, c_bc, c_cd, c_da. If all are distinct they form a C8. If two opposite ones coincide, that column
contains all four rows. If two consecutive ones coincide, say c_ab = c_bc, then a ~ c, so a,c,d is a triangle and
lies in one column. That column shares a and c with c_ab, so it is c_ab, which then contains all four. A column
with four rows is L. For 3, a triangle lies in one column, which is L or has size 3. A column of size 3
is not inside L, since they would share two rows. QED

**Lemma 4 (labelling, case cover).** Let row 0 be a row of maximum degree w0 in G, taken among all rows if L is
empty and among the rows of L otherwise. Let t0 be the number of size-3 columns through row 0. Label the neighbours of row 0 by 1..w0: first
the rows of L (if any), then the t0 pairs that share a size-3 column with row 0, then the others. By Lemma 3
the only edges among the neighbours are those inside L and those t0 pairs. A row v outside {0,..,w0} is adjacent to at most one neighbour
of row 0: two of them, i and j, would give the 4-cycle 0,i,v,j inside L, and then v ~ 0. Call that neighbour the parent of v.
Label the remaining rows so that parents are non-decreasing, rows without a parent last. No other labelling choice is made.
The cases (w0,t0) needed satisfy (w0-q)(w0-q-1) <= slack (Lemma 2), w0 >= ceil(W/m) if L is empty and
w0 >= 3 otherwise, and 0 <= t0 <= min(number of size-3 columns, number of possible pairs). `encode_col.cases` lists exactly these.

**CNF (`encode_col.py`).** The variables are the edges of G. The clauses state only facts proved above: L is a clique; every
4-cycle is inside L; there are W/2 edges and t3 triangles outside L; sum_a (w_a-q)(w_a-q-1)/2 +
#{pairs at distance > 2} <= slack/2; and the labelling of Lemma 4. The cost (w-q)(w-q-1)/2 is written as a sum of
increments i for each true "w >= q+1+i" and each true "w <= q-i", i >= 1. So a graph H would satisfy one of the CNFs, and all are refuted.

## Files
- `profiles.py`, `encode_col.py`, `certify.py` (runs everything in under a minute on 3 cores: `python3 certify.py WORKDIR`).
- `certified.csv` has one line per CNF. Regenerate one with `python3 encode_col.py <m n E big> out.cnf <--w0 --t0>`, using `encode_args`.
- `deps.csv` lists the certified values used by Lemma 1.
- `validate.py` holds the tests and `validation_log.txt` their output.
- `REFEREE.md` is the independent review.

## Validation
- `complete`: 240 random girth>=10 graphs, labelled as in Lemma 4, all satisfy their CNF.
- `certs`: the 10 certificate graphs without a degree-1 column, among them (20,29) and (20,30), satisfy their CNF at E = ex.
- `free`: at E = ex the solver finds graphs for (18,26), (18,27), (19,26), (20,26), (20,29) and (20,30). Each was checked to have girth >= 10. Seeds 3 and 4, (20,25) and (19,25), hit the 60 s limit and gave no answer.
- `small`: for m = 4..6, SAT/UNSAT agrees with the old encoder with column sizes fixed, on every profile tried (117), and so does the version without labelling. Our m = 7 run was stopped unfinished; the referee's separate brute force covers m = 7 (`referee/small_brute.txt`).
- Not done: solving the three slack <= 2 profiles without the labelling of Lemma 4. All three were unsolved after 80 s (ad hoc runs, no log kept), so they do rest on Lemma 4.
