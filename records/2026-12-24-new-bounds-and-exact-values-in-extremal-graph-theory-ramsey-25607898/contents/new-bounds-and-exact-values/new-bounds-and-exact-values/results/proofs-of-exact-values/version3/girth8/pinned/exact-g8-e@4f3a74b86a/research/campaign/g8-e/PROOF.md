# Written proof: what the SAT cases prove, and why that settles the cells

All graphs are bipartite with m rows ("points") and n columns ("lines"), girth >= 8. ex(m,n) is the
maximum number of edges. Two columns share at most one row, and three columns never form a triangle.

**Definition.** An *(L,W)-system on m points* is a set of L' >= L subsets ("lines") of an m-set, each of
size >= 2, with sum(|l|-2) >= W, such that
(i) two lines share at most one point, and
(ii) there are no three distinct lines pairwise meeting in three distinct points.
Conditions (i) and (ii) say exactly that the incidence graph has no 4-cycle and no 6-cycle.
Write S_m(L,W) for "an (L,W)-system on m points exists".

## Lemma 1 (columns of degree 0 or 1 can be removed)
*If n >= 1, W >= 0 and ex(m,n) >= 2n+W, then S_m(n,W).*

Proof. Take a graph with n columns and e >= 2n+W edges and, among all such graphs, one with the fewest
columns of degree <= 1. If there is none, then the columns are the system: they are distinct because two
columns share at most one row, and sum(|l|-2) = e-2n >= W.
Otherwise let c be a column of degree <= 1. Since e >= 2n, some column c' has |c'| >= 3. Choose distinct x,y in c'.
Replace c by {x,y} and c' by c'\{y}. The number of columns is the same. The number of edges changes by
2-|c|-1 >= 0. The number of columns of degree <= 1 falls by one, as |c'\{y}| >= 2.
- (i) still holds. {x,y} and c'\{y} share only x. Any other column meets c' in at most one point, so it
  meets each of the two subsets in at most one point.
- (ii) still holds. Suppose three columns pairwise meet in three distinct points. If at most one of them is
  {x,y} or c'\{y}, then replacing that one by its superset c' gives a triangle in the old graph. If both are
  used, they meet in x, and the third column contains some z in c'\{y} and w in {x,y} with x,z,w distinct.
  So it shares two points with c', a contradiction.

This contradicts minimality. ∎

So **not S_m(n,W) implies ex(m,n) <= 2n+W-1**. This needs no smaller ex value.

## Lemma 2 (few edges force a column of degree <= 2)
*If k >= 0, n > k+1 and ex(m,n-1) <= 2(n-1)+k, then ex(m,n) <= 2n+k.*
Proof. Suppose a graph has exactly 2n+k+1 edges. Since k+1 < n this is < 3n, so some column has degree <= 2.
Deleting it leaves at least 2(n-1)+k+1 edges on n-1 columns, a contradiction. ∎

## Lemma 3 (the CNF)
The *collinearity graph* C of a system joins two points that lie on a common line. By (i), a joined pair
lies on exactly one line. By (ii), three mutually joined points lie on one common line. (If the three pairs
lay on three distinct lines, that would be a triangle. If two pairs have the same line, it contains all three points.)

Variables of `encode_pts.py`: P[i,j] (i,j joined), T[i,j,k] <-> P[i,j] & P[i,k] & P[j,k],
F[i,j] <-> P[i,j] and no c<j, c != i, with T[i,j,c], and G[i,j,k] <-> F[i,j] & T[i,j,k].
- *Clauses T[i,j,k] & T[i,j,l] -> P[k,l].* Valid: both triples lie on the unique line through i,j.
- *F.* For i<j, F[i,j] holds exactly when i,j are the two smallest points of a line. So there is one true F
  per line, and `sum F >= L` is valid.
- *G.* There is one true G for each line and each of its points other than its two smallest ones. So sum G = sum(|l|-2), and
  `sum G >= W` is valid.
- `--gamma`: |E(C)| >= L+2W. A line of size s = t+2 gives (t+2)(t+1)/2 >= 1+2t joined pairs, because
  t^2 >= t. Distinct lines give disjoint sets of pairs. Summing gives the bound.

Hence every system gives a satisfying assignment of these clauses, for every numbering of the points.

## Lemma 4 (pivot cover)
Let w(p) be the degree of p in C, i.e. the sum of (|l|-1) over lines l through p. Then
sum_p w(p) = sum_l |l|(|l|-1) >= sum_l (2+4(|l|-2)) >= 2L+4W.
So D = max w satisfies ceil((2L+4W)/m) <= D <= m-1. Let p0 be a point with w(p0) = D. The numbers |l|-1 over
the lines through p0 form a partition of D. Number p0 as 0, then the neighbours of 0 as 1..D line by line,
in order of non-increasing line size, then the other points. Then
- P[0,v] is true exactly for v <= D;
- for 1 <= u < v <= D, P[u,v] is true exactly when u,v are on the same line through 0 (Lemma 3);
- every point has at most D neighbours.

These are the clauses for the case (D, parts). `run_cert.cover` lists all pairs (D, partition of D) with D in that
range, so a system exists only if one of the listed CNFs is satisfiable. Partitions omitted by a rule A:B are dealt with in Lemma 6.

## Lemma 5 (symmetry breaking)
Fix a case (D, parts). Let H be the group of permutations of the points that fix 0 and permute the blocks
(the lines through 0, with 0 removed) among themselves. The clauses of Lemmas 3, 4 and 6 hold for a numbered system exactly when
they hold after renumbering by an element of H, because they express numbering-free facts plus the
block structure. (F, G and the counters are functions of P, or are auxiliary variables of counters
that can be chosen to fit.) Order the pairs (i,j), i<j, row by row and read P as a 0/1 string.
Among the finitely many H-renumberings take the one with the largest string. For each h in H the string is
>= its image under h. The encoder states this for a fixed list of *involutions* h in H:
transpositions inside a block, transpositions of two points > D, and swaps of two blocks of equal size
(point q of one with point q+r mod s of the other). All constraints hold for the same maximal numbering, so they are jointly sound.

Encoding of "string >= image". Positions fixed by h are dropped. For an involution, positions a and h(a)
compare (P[a],P[h(a)]) and (P[h(a)],P[a]). At the later one, either an earlier position differs, or
P[a] = P[h(a)] and the later comparison is an equality, so it is dropped too. For the remaining positions with entries
(x_t,y_t) and variables e_t (e_0 = true), the clauses are
(not e_{t-1} or x_t or not y_t), (not e_{t-1} or x_t or e_t) and (not e_{t-1} or not y_t or e_t).
Setting e_t = "the first t positions agree" satisfies all of them when the string is >= its image: if the
prefix agrees and x_t >= y_t, then x_t=0 or y_t=1 forces x_t = y_t. ∎

## Lemma 6 (deletion rules `--amin A:B`)
For a point p let a(p) be the number of lines of size >= 3 through p, and b(p) the number of lines of size 2.
Take a system with exactly n lines and W' = sum(|l|-2) >= W (drop lines only in the way described below). Remove p from every line and discard the b(p)
lines that become single points. This gives n-b(p) lines of size >= 2 on m-1 points with total excess
W'-a(p). So ex(m-1, n-b(p)) >= 2(n-b(p)) + W - a(p).
The rule A:B says "a(p) >= A or b(p) >= B for every p". It is valid when
ex(m-1,n') <= 2n' + W - A for all n' with n-B+1 <= n' <= n.
In that case a(p) <= A-1 and b(p) <= B-1 would contradict the bound.
A system with more than n lines: in all uses here the system comes from Lemma 1, so it has exactly n lines.
A pivot whose partition breaks a rule cannot occur, so `cover` omits it.

Encoding: r[v,u] -> "u is the smallest point other than v on a line of size >= 3 through v" and q[v,u] -> "{v,u} is a line of size 2",
one-sided counters o_k -> (at least k+1 of them), and the clause (a-counter >= A) or (b-counter >= B). A real system that obeys the rule satisfies these clauses with
the exact values.

## The root statements and the cells

**Status:** S_17(25,16) and S_19(22,21) are fully run. S_18(23,18) was stopped at 1,110 of 1,116 cases and S_19(25,20) was not started, so the
rows of the table and the consequences below that rest on those two are proved elsewhere (g8-theory), not here.

| root (no system with exactly n = L lines and excess >= W; with no rule, also none with more lines) | proves | rules, and what they need |
|---|---|---|
| S_17(25,16) | ex(17,25) <= 65 | none |
| S_19(22,21) | ex(19,22) <= 64 | 3:5, needs ex(18,n') <= 2n'+18 for 18<=n'<=22 |
| S_18(23,18) | ex(18,23) <= 63 | 2:6, needs ex(17,n') <= 2n'+16 for 18<=n'<=23 |
| S_19(25,20) | ex(19,25) <= 69 | 3:3, needs ex(18,n') <= 2n'+17 for 23<=n'<=25 ; 2:8, needs ex(18,n') <= 2n'+18 for 18<=n'<=25 |

By Lemma 2, with no further computation:
- ex(18,23) <= 63 = 2*23+17 gives ex(18,24) <= 65, ex(18,25) <= 67, ex(18,26) <= 69, ex(18,27) <= 71.
- ex(19,25) <= 69 = 2*25+19 gives ex(19,26) <= 71.
- ex(19,22) <= 64 = 2*22+20 gives ex(19,23) <= 66, ex(19,24) <= 68.
- ex(17,18) <= 52 = 2*18+16 (thread g8-d) gives ex(17,n') <= 2n'+16 for all n' >= 18, so the aux rows (17,21) to (17,24).
- ex(18,18) <= 54, ex(18,19) <= 56, ex(18,20) <= 58 (thread g8-d) give ex(18,n') <= 2n'+18 for all n' >= 18, so (18,21), (18,22).
- ex(19,20) <= 60 (g8-d) gives ex(19,21) <= 63: 64 edges on 21 columns force a column of degree <= 3, and deleting it leaves
  >= 61 edges on 20 columns.

Lower bounds: the graphs in `research/results/bipartite-girth8-rect/certs/`, re-checked by `check.py`.
