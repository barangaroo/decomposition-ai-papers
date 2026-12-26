# Soundness of `enc2.py`

Claim. Let U(a,b) be true upper bounds on ex(a,b) = ex(a,b;{C4,C6,C8}) for all pairs the encoder asks for.
If some bipartite graph with sides m (rows), n (columns), girth >= 10 has at least E >= 1 edges,
then the CNF `build(m,n,E,U)` is satisfiable. So UNSAT proves ex(m,n) <= E-1.

Delete edges until exactly E remain; call the result G. It still has girth >= 10.

## 1. Constraints that do not depend on the labelling
They hold for G under every numbering of its rows and columns.

- **C4, C6, C8**: `encode.side_constraints`, unchanged from the refereed round-1 encoder.
- **Deletion principle.** For a vertex set S with s rows and t columns, G-S has girth >= 10 and
  E - sum_{v in S} deg v + e(S) edges, where e(S) is the number of edges inside S. So
  **sum deg >= E + e(S) - U(m-s, n-t)**. If S spans a tree with at most 9 vertices, e(S) = |S|-1.
  - minimum degrees `rlo`, `clo`: |S| = 1.
  - `rowpair`/`colpair`: two vertices on one side, e(S) = 0. `edgesum`: an edge, e(S) = 1.
  - **stars**: a centre v and k of its neighbours, e(S) = k exactly (neighbours are on one side).
    The star rule with k = 2 is `sum_rule`. The "light leaves" rule: if v has at least k neighbours of
    degree <= t, then deg v >= E + k - U - k*t.
  - **low-degree count**: q+1 vertices on one side, all of degree <= t, leave at least E-(q+1)t edges.
    If that exceeds U, at most q vertices on that side have degree <= t.
- **Maximum degrees**: the other m-1 rows have degree >= rlo, so a row has degree at most E - rlo(m-1). Same for columns.
- **Edge count**: sum over rows of (deg - rlo) = E - rlo*m and the same for columns, by unary totalizers (`merge`).
  A totalizer output `O[k-1]` means "sum >= k". Outputs above the cap are not created, and the last
  output means "sum >= cap", so no clause states anything false about larger sums.
- **Distance-2 counts** (rule `w` only; they hold for every row a). Row a has at least rlo columns, w(a)*max(0,rlo-1) columns at distance 3 and
  w(a)*max(0,rlo-1)*max(0,clo-1) rows at distance 4. All these vertices are distinct, because two paths of length <= 4 from a to the same vertex give a cycle of
  length <= 8. This bounds w by `whi`. Moreover sum_a w(a) = sum_j c_j(c_j-1)
  for the column degrees c_j. With sum c_j = E this is least when the c_j differ by at most 1, which gives the lower bound P.
- If rlo*m > E (or clo*n > E) the CNF holds only degree counters, "every degree >= floor(E/m)+1" (which is
  at most rlo) and "sum <= E".

- **Thresholds beyond a counter.** `sum_rule` asks for counters up to its bound k. Here counters stop at one more than the larger of the two maximum degrees (or at
  the side length). A literal "deg >= t" beyond that is left out of the clause as false. That is right: by the maximum-degree bound no vertex has such a degree.

## 2. The labelling
Relabel G as follows. This does not change section 1.

1. Row 0 is the root r, of degree D >= 1, chosen by one of two rules (the encoder prints which: `M.root`).
   - `deg`: r has maximum degree.
   - `w`, used only when E > m, so that some row has degree >= 2: for a row a let w(a) = sum over its columns j of (deg j - 1). As G has no C4 this is the number of rows at
     distance 2, i.e. sum_b p[a][b]. Among the rows of degree >= 2 take r with w(r) maximum and, among those,
     deg r maximum. So D >= 2.

   Its neighbours are columns 0..D-1, in non-increasing degree order.
2. Let B_j be the neighbours of column j other than r, for j < D, in non-increasing degree order. By
   C4-freeness the B_j are disjoint. Rows 1..s are B_0, B_1, ..., B_{D-1} concatenated.
   B_j may be empty, but then all later ones are empty too.
3. Among all orders of the remaining rows s+1..m-1 and the columns D..n-1, take one whose row-major 0/1 vector is
   lexicographically largest.

Call the matrix X. The labelling satisfies all clauses of the `root` group directly by 1 and 2:
deg row 0 >= deg row a (rule `deg`), or deg row 0 >= 2, w(0) >= w(a) for all a of degree >= 2, and deg row 0 >= deg row a
whenever deg a >= 2 and w(a) >= w(0) >= 1 (rule `w`); deg col j >= deg col j+1 when both are in N(row 0); deg row a >= deg row a+1 for a >= 1 when both
lie on a common column of N(row 0), since they are then adjacent members of one B_j.

It remains to show that consecutive rows and consecutive columns are lexicographically non-increasing.

**Extras of rows 1..s.** For row a in B_j let P(a) be its columns other than j. All are >= D (a second neighbour
in N(r) gives a C4). For a != a' in 1..s, P(a) and P(a') are disjoint: a common column closes a C4 when both are in
the same B_j and a C6 when they are in different ones. Step 3 maximizes the vector, whose first s+1 rows depend only on the order of
columns D..n-1. Hence P(1), P(2), ..., P(s) are consecutive intervals starting at column D, in this order.

**Rows.**
- Rows 0, 1: row 0 is 1^D 0^(n-D). If D = 1, the root rule is `deg` (rule `w` has D >= 2), every row has degree <= 1, and row 0 = 10...0 is the largest possible row.
  If D >= 2, row 1 has at most one 1 in the first D positions, so row 0 is larger.
- Rows a, a+1 with 1 <= a < s: in different blocks B_j, B_j' with j < j', the first difference is at column j, where row a has the 1.
  In the same block they agree on columns 0..D-1. If P(a+1) is empty, fine. Otherwise deg a >= deg a+1 makes P(a) non-empty,
  and it lies left of P(a+1), so row a is larger.
- Rows s, s+1 (s >= 1): row s has a 1 in the first D columns and row s+1 has none.
- Rows a, a+1 with a > s: if row a < row a+1, swapping them gives a larger vector, contradicting step 3.

**Columns.**
- j, j+1 < D: both have a 1 in row 0. If B_j is non-empty, the first difference is at the first row of B_j, where column j has the 1.
  If B_j is empty, so is B_{j+1}, and the columns are equal.
- j = D-1: row 0 decides.
- j >= D: if column j < column j+1, let i be the first row where they differ. Swapping them changes the vector first at (i,j), from 0 to 1. This contradicts step 3. ∎

The auxiliary variables (common neighbour, distance 2, prefix-equal, counters, light neighbours) are defined by G
and X, and every clause holds under those definitions.

## 3. Cubes
A cube is a set of unit clauses on degree literals and, for rule `w`, on the count w(0). The set of cubes for a cell comes from a split tree. Each inner node
splits on "deg v = lo, lo+1, ..., >= hi", which is exhaustive. In addition the cover CNF (base plus the negation of every
cube) is refuted and checked by `cake_lpr`.

## 4. Which bounds may be used
`ledger.py` returns the least of: a trivial bound (at most two rows, or complete bipartite); a row whose UNSAT proof was accepted
by `cake_lpr`; ONE step from such a row, by deleting a minimum-degree vertex or adding an isolated vertex. No step starts from a
derived value, and nothing is read from `exact_table.csv`. A cell is always proved from rows that were already in the ledger, so the
dependencies have no cycle.

## 5. Column profiles and ball counting (`profile=`)
The identity below is Lemma 2 of thread g10-c (branch `claude/exact-g10-c`). It is proved again here so that this file stands alone.

Let G be as above, with column degrees c_1..c_n (zero allowed). Put w(a) = sum over columns j containing a of (c_j - 1),
W = sum_j c_j(c_j-1) and Q = sum_j c_j(c_j-1)^2. Let u(a) be the number of rows b != a that are at distance > 4 from a or not connected to a.

**Identity.** For every integer q:
sum_a (w(a)-q)(w(a)-q-1) + sum_a u(a) = slack(q) := m^2 - m - W + Q - (2q+1)W + q(q+1)m.

*Proof.* Two different paths of length <= 4 between a and b would give a cycle of length <= 8. So the ball of radius 4 around a is a tree. It has w(a)
rows at distance 2. A row b at distance 2, reached through column j, leads to w(b) - (c_j-1) rows at distance 4, and these are distinct for different b. So
m = 1 + w(a) + sum_{b at distance 2} (w(b) - (c_{j(a,b)}-1)) + u(a). Sum over a:
- each b is at distance 2 from w(b) rows, so sum_a sum_b w(b) = sum_b w(b)^2;
- sum_a sum_{j containing a} (c_j-1)^2 = sum_j c_j(c_j-1)^2 = Q;
- sum_a w(a) = W.

So sum_a w(a)^2 + sum_a u(a) = m^2 - m - W + Q. Add -(2q+1)W + q(q+1)m to both sides. ∎

All terms on the left are >= 0, because a product of two consecutive integers is >= 0. The encoder uses q = floor(W/m).
sum_a u(a) counts ordered pairs, so it is even, and so is each product. Dividing by 2:
sum_a (w(a)-q)(w(a)-q-1)/2 + #{unordered pairs at distance > 4} = slack/2.

**Case split.** A profile is the multiset of column degrees. All column degrees are >= clo (section 1), so G has a profile with n sizes >= clo and
sum E. `enc2.profiles` lists all of these except those with (a) a size > m, (b) slack < 0, or (c) m + W + S - Q > m^2, where S is the least
value of sum w_a^2 over integer vectors with sum W whose first s entries are >= s-1, with s the largest size (a row on a column of
size s has w >= s-1; if even these lower bounds sum to more than W the profile is impossible). Greedy filling of the smallest entry gives S by convexity.
The excluded profiles contradict the identity. One CNF is built per remaining profile, and ex(m,n) <= UB is claimed only if all of them are refuted.

**Clauses added for a profile.** All hold for the labelled G of section 2, since they do not depend on the labelling:
- exactly the given number of columns has degree >= t, for each t;
- sum_a w(a) = W;
- the variable far[a,b] is forced true when a, b share no column and have no common row at distance 2 from both; then a and b are at distance > 4;
- the budget: (w-q)(w-q-1)/2 is the sum of i over the true statements "w >= q+1+i" and "w <= q-i" (i >= 1), as
  1+2+...+k = k(k+1)/2 with k = w-q-1 or k = q-w. The weighted sum of these literals plus the far variables is <= slack/2.
  A literal of weight i enters the totalizer i times.

The root rule must be `w` (E > m). The encoder also requires E > n, so W >= 1. If the profile list is empty the written argument alone excludes the graph,
but no CNF was checked, so `cube2.py` records nothing.

**Order of proof.** `deps.csv` is append-only and shared by all ledgers. The citations of a row are written before the row itself, so every cited
bound of this thread has its own block earlier in `deps.csv`. `audit.py` checks this, rebuilds U from the citations alone, and regenerates every CNF hash.

## 6. Order of equal columns at the root (`blocks=True`, off by default)
In step 1 of section 2 the order of columns of row 0 with equal degree is free. Order them by the largest degree in B_j,
non-increasing (0 for an empty B_j). Nothing else in section 2 uses the order among equal columns, so all of it still holds.

Clauses: for j, j+1 in N(row 0) and a row b >= 1 on column j+1 with deg b >= t, either deg col j > deg col j+1 (some `diff` variable
may be true), or some row a >= 1 on column j has deg a >= t. Each auxiliary variable is used only in one direction, and giving it its
intended meaning satisfies every clause.
