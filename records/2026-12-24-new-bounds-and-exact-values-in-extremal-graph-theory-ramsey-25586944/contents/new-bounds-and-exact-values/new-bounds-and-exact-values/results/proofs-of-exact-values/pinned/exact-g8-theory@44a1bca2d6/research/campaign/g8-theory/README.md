# g8-theory: exact values of ex(m,n;{C4,C6}) by neighbourhood profiles

## Status, 23 Dec 2026, 14:20 UTC
Of the 25 target cells, the coordinator's master table (claude/stoic-pasteur-l7fg7w, b8bc16f) counts **20 as unconditional**.
- **This directory alone, no input from other threads:** (22,24)=74, (21,26)=76, (22,25)=76, (21,28)=80, (21,29)=82, (21,30)=84. `certified.csv`, `deps.csv`.
- **Implications proved here, discharged with other threads' cells:** (24,29), (25,28), (24,30) (counting only), (26,27) (`implications.jsonl`), (25,28), (25,29), (25,30) (`lp/`), and six
  of the 12 hard degree pairs of (24,26) (`lp_24_26/`; g8-b's merge uses pairs 6 to 10 from here).
- **Proved by other threads:** (23,26), (23,32) zar; (23,27), (23,28), (24,26), (24,27) g8-b with others; (23,33), (23,34) by deletion.
- **Still conditional, owned by other threads:** (26,29), (26,34), (29,32) zar; (26,30) g8-e; (27,27) g10-c.
- Outside the 25: (28,30)@101 has one open degree pair (line 5, thread g8-c); see `lp_28_30/`.

The prover (`prof.py`, `penc.py`, `climb.py`, `tenc.py`) is frozen: no CNF has changed since commit 29b493e. Reproduce: `python3 discharge.py EMPTYFILE implications.jsonl`
and `TMP2=dir python3 referee/audit.py implications.jsonl --recert 40` (must end in RESULT CLEAN).

## Was there a theorem that lowers the general bound by 1?
No. What was found instead is a uniform method, not a closed formula.
- Pure counting (Lemmas 1 to 3, no SAT) settles 33 of the 64 implication lines, among them (24,29), (24,30) and (25,28), but only once the neighbouring cells are tight.
- 3-path counting alone cannot do it. At (22,24) with 75 edges there are 453 row-column pairs not joined by an edge, and the degrees force at least 396 paths of length 3 (Lemma 3, part 1), so counting leaves room.
- The strong extra input is deletion of small connected sets (Lemma 1 with S a tree): near the extremal number the low-degree vertices can hardly touch each other.

## What failed
- A column-degree prefix in the symmetry breaking: one profile of (22,25) went from 3.5 s to over 80 s. Not used.
- Splitting by the full column-degree vector: too many vectors to list. Not used.
- (24,26)@83 by profiles alone: 85 split cases left after about 50 minutes; replaced by zar's LP plus root types.
- Root type "degree-5 row, 3:3.4 five times" of (28,30)@101: cake_lpr stopped twice after about an hour, probably out of heap (not confirmed). Both pairs were closed by other types.
- `certified.csv` covers only what this directory proves by itself. The LP cells were re-proved by the coordinator and others; the LRAT proofs were not kept here.

## Notation
G is a bipartite graph of girth >= 8 with M "rows", N "columns" and K edges; d(v) is a degree. "Row" is just the side that
holds the root, so M x N may be the transpose of the table's m x n. U(m,n) is a *proved* upper bound for ex(m,n)
(U symmetric, U = 0 if a side is empty). Rows r, r' are *collinear* if they have a common column. For a row r let
**w(r) = number of columns at distance 1 or 3 from r**.

Because G has no C4 and no C6, w(r) = d(r) + sum over columns c ~ r, rows r' ~ c, r' != r, of (d(r') - 1): all rows r' in that
sum are different, and all columns counted are different. Trivially w(r) <= N.

Fix K with K > U(M-1,N) and K > U(M,N-1), and put a = K - U(M-1,N), b = K - U(M,N-1), so a, b >= 1. (`climb.covers` asserts this; do not run it with `python -O`.)

## Lemma 1 (deletion)
If S is a set of p rows and q columns and inc(S) is the number of edges meeting S, then inc(S) >= K - U(M-p, N-q).
*Proof.* G - S has girth >= 8 and K - inc(S) edges. []

Special cases: every row has degree >= a and every column degree >= b. Any j rows have total degree >= R_j := K - U(M-j,N); any j
columns have total degree >= C_j := K - U(M,N-j). For a multiset of degrees it is enough to test the j smallest, for every j. Among
all integer sequences with a given sum and length the balanced one maximises every j-smallest-sum, so if the balanced one fails
the test then all fail.

## Lemma 2 (tree)
A row of degree d satisfies 1 + d(b-1) <= M and d + d(b-1)(a-1) <= N; similarly for columns. dmax(M,N,a,b) is the largest such d.
*Proof.* Count rows at distance 0, 2 and columns at distance 1, 3. []

## Lemma 3 (a row with large w)
Let d_1,...,d_M be the row degrees. max_r w(r) is at least each of the following.
1. ceil((K + T)/M), T = (b-1)(sum d_i^2 - K) + (a-1)(Q - K) - (a-1)(b-1)K, Q = least sum of N squares of integers with sum K
   (and T may be replaced by 0).
2. For each occurring degree d: min over s(d) <= n2 <= M-1 of d + max(n2(a-1), R_{n2} - n2), keeping only values <= N (w <= N always;
   if none is left, no row has degree d), where s(d) := max(d(b-1), C_d - d).
3. For an integer t with a <= t < max d_i, mu_i = max(d_i - t, 0), S = sum mu_i, s = sum mu_i d_i, and q(s) = least sum of N squares
   of integers with sum s:
   ceil( [ s + (t-1) sum_i mu_i s(d_i) + q(s) - sum_i mu_i^2 d_i - S sum_i max(t - d_i, 0) ] / S ).

*Proof.* (1) sum_r w(r) = K + sum over edges rc of (d(r)-1)(d(c)-1). With x >= a-1, y >= b-1 we have (x-a+1)(y-b+1) >= 0, so
xy >= (b-1)x + (a-1)y - (a-1)(b-1). Sum over edges, using sum over edges of d(r) = sum d(r)^2. The terms xy are >= 0, so T may be
replaced by 0. The maximum is at least the average.
(2) Let d(r) = d. The number n2 of rows collinear with r is sum_{c~r}(d(c)-1), which is >= d(b-1), and >= C_d - d by Lemma 1. The
degrees of these n2 different rows sum to >= max(a n2, R_{n2}). So w(r) = d + (sum - n2) is at least the stated value.
(3) sum_r mu_r w(r) = s + sum_c sum_{r != r' ~ c} mu_r (d(r')-1). Write d(r')-1 = (t-1) + mu_{r'} - max(t-d(r'),0).
First part: (t-1) sum_r mu_r sum_{c~r}(d(c)-1) >= (t-1) sum mu_r s(d(r)). Second part: with L_c = sum_{r~c} mu_r it equals
sum_c L_c^2 - sum_r mu_r^2 d(r), and sum_c L_c = s, so it is >= q(s) - sum mu_r^2 d(r). Third part: a row r' is collinear with each
r at most once, so it costs at most S max(t-d(r'),0) for each r'. Divide by S > 0. []

*Joint form of (3).* The first two parts together equal sum_c [(t-1) L_c (d(c)-1) + L_c^2] - sum_r mu_r^2 d(r). The integers L_c, d(c)
satisfy sum L_c = s, sum d(c) = K, b <= d(c) <= dmax(N,M,b,a) and 0 <= L_c <= (D-t) d(c), D = dmax(M,N,a,b), since at most d(c) rows
lie on c and each mu_r <= D-t. `prof.joint` minimises the sum exactly over all such integers by dynamic programming over the columns; the
larger of the two lower bounds is used. If no such integers exist, the degree multiset is impossible.

`prof.degseqs` lists every multiset of row degrees with values in [a, dmax], sum K, and the j-smallest test of Lemma 1, together with
the best bound W from Lemma 3. Multisets with W > N are impossible. If no multiset is left, no graph exists ("0 profiles", a pure
counting refutation).

**Two root rules.** Mode `w`: r is a row with w(r) maximum. Mode `d`: r is a row of maximum degree D and, among those, with w(r)
maximum. For mode `d` the bound for w(r) uses only maximum-degree rows: part 2 with d = max d_i, and part 3 with t = max d_i - 1
(then mu_i > 0 only for rows of maximum degree, so the weighted average is over those rows). If max d_i = a, only part 2 is used.

## Lemma 4 (profile cover)
Let r be the root chosen by either rule. Its *profile* is the multiset, over its columns c, of the multiset of degrees of the other rows on
c. Then the profile passes all tests in `prof.profiles`:
- sizes: the tree has at most M rows and w <= N columns; all degrees lie in [a,dmax] resp. [b,dmax'];
- some multiset of `degseqs` contains the degrees of the tree rows and has W <= w; in mode `d` its maximum is d(r), so all
  row degrees are <= d(r), and dmax may be replaced by d(r) for rows below;
- with rem = K - (edges meeting the tree rows), R = rows outside the tree, F = N - w: rem >= aR, rem >= (w-d(r))(b-1) + Fb, and
  rem <= dmax R, rem <= (d(r)+F) R (an outside row meets at most one level-3 column per branch, see Lemma 5);
- the column degrees pass the j-smallest test when the unknown ones are balanced;
- Lemma 1 for every subset S of {r, its columns, the collinear rows}. For fixed numbers of chosen rows in each branch the
  lowest-degree rows give the smallest inc(S), so only these are tested.

*Proof.* Each item is Lemma 1, 2 or 3, or counts edges between the outside rows and the columns not adjacent to r. []

So: **if for every listed profile there is no graph with a row of that profile, then ex(M,N) <= K-1** (a graph with more than K
edges has a subgraph with exactly K edges).

## Lemma 5 (residual CNF)
Fix a profile. The tree (r; its columns; the collinear rows; their further columns = *level-3 columns*) is determined up to
labelling, and its rows and level-1 columns have no further edges. The rest is a bipartite graph H between the R outside rows and
the N - d(r) columns not adjacent to r (level-3 first, then F far columns). The *branch* of a level-3 column is the column of r it
hangs from; its *parent* is the row it hangs from. `penc.build` states these facts about H, all of which hold in G:
- C4- and C6-freeness, with s(i,i') implied by a common column of H and t(j,j') by a common row. If i, i' meet in j, and h is
  collinear with i and with i', then h is on j (else C4 or C6). Same for columns.
- Two columns of the same branch have no common outside row (else a C4 or a C6 through the tree).
- Two columns j, h with the same parent have no c with t(j,c) and t(h,c) (else the 6-cycle parent-j-x-c-y-h, or a shorter one).
- Outside rows have degree in [a,dmax], and in mode `d` at most d(r); columns have *total* degree in [b,dmax'], where a level-3 column gets 1 from its parent.
- **Deletion of small connected sets.** For a set P of tree rows collinear with r, let need(P,s,c) be the maximum, over all sets S0 of
  tree vertices {r, its columns, collinear rows} containing P, of K - U(M-p-s, N-q-c) - inc(S0), where S0 has p rows and q columns.
  By Lemma 1, any s outside rows and c outside columns together meet at least need(P,s,c) edges that do not meet S0. Every edge with
  both ends in the new set, or from it to P, is counted once in inc, so with total degrees:
  - a level-3 column j with parent p: d(j) - 1 >= need({p},0,1);
  - a column j with z of its outside rows i_1..i_z (z <= 3): d(j) + sum(d(i) - 1) >= K - U(M-z,N-1), and if j has parent p,
    (d(j)-1) + sum(d(i)-1) >= need({p},z,1);
  - an outside row i with z of its columns (z = 2,3): d(i) + sum(d(j)-1) >= K - U(M-1,N-z), and for every nonempty set Q of
    level-3 columns among them (their branches differ) with parent set P(Q): d(i) + sum(d(j)-1) - |Q| >= need(P(Q),1,z).
    (The rows of P(Q) lie in different branches, so inc(S0) depends only on the types (branch, degree) of its members; that is the cache key.)
  (If another of the z columns has its parent in S0 as well, the true count is smaller still, so the inequality remains true.)
  The CNF has flags "d(x) <= v" (exact for rows, for columns only forced true when d(x) <= v) and one clause for each maximal violating degree vector.
- At most `lights` rows have degree exactly a: any j of them carry ja >= R_j edges. Same for columns and b.
- H has exactly K - (tree edges) edges.
- Mode `w`: w(x) <= w := w(r) for every other row x. Mode `d`: the same for every row x of degree d(r) (for an outside row i a
  variable G is forced true when deg i >= d(r), and the bound is conditional on G). For an outside row i, w(i) = (number of residual columns
  that are on i, or on an outside row collinear with i, or have the same parent as a level-3 column of i) + (number of level-3
  columns on i; each gives one level-1 column, and these differ because the branches differ). For a tree row p on column c with
  siblings p', w(p) = 1 + (D-1) + (d(p)-1) + sum(d(p')-1) + (number of residual columns c' outside the branch with t(j,c') for a child j of p).
  Hence that last number is at most w - D - sum over all rows q != r on c of (d(q)-1). The CNF only has the implications "reached => y" and
  "at most ... of the y", so y = "reached" satisfies it.
- Symmetry breaking. Let Gamma be the group generated by: permutations of outside rows; of far columns; of columns with one parent; of
  equal-degree parents in one branch together with their columns; of equal branches. Every constraint above is Gamma-invariant. Compare
  matrices of H first by the vector of outside-row degrees, then row by row, and take the largest one in a Gamma-orbit. It satisfies A >= A o g for every g in Gamma
  at the same time. The CNF demands this for a list of involutions g in Gamma. For an involution the comparison may skip the later
  of the two positions p, g(p), because both give the same pair.

So if G exists with this profile, the CNF is satisfiable. If it is UNSAT, the profile is impossible. []

**Splitting.** If a residual CNF takes too long it is split by the exact degrees of the outside rows (`prof.row_splits`: every multiset of
`degseqs` that Lemma 4 allows, minus the tree rows). The symmetry order above already sorts outside rows by degree, so fixing the
sorted degree list is a complete case split.

## Induction
`climb.Bounds`: U is the least of the star bound min(n + floor(m^2/4), m + floor(n^2/4)) (Neuwirth 2001, arXiv:math/0102210, Thm 1(ii);
proof sketch in `../../results/elementary-bounds/README.md`), the trivial bound mn, minimum-degree deletion (K edges on m x n leave at least K - floor(K/m)
after deleting a lightest row, same for columns), and earlier ledger lines. No Afzaly-McKay value and no table value enters U.
`exact_table.csv` only tells the driver when to stop trying.

Cells with equal m+n may be run in parallel: U(m,n) is computed from smaller m+n only, so they never use each other.

**Implication runs** (`implied.py`). For a cell (m,n) the same proof is run with U = the bounds that follow from the table values of all cells
with smaller m+n. Two bounds outside the table, (22,26)<=78 and (23,25)<=78, are assumed
in the same way (`EXTRA`). Every value of U that is read is stored in `assumes`. The proof only needs each used U(m',n') to be a valid upper bound, so
the line proves: *if* ex(m',n') <= v for every stored (m',n',v), *then* ex(m,n) <= ub. `discharge.py` starts from the elementary bounds,
fires a line only when all its assumptions are already proved, and repeats. Assumptions always have smaller m+n, so nothing is circular.
Table values are never counted as proved.

## Prior art
No table of ex(m,n;{C4,C6}) was found in brief web and Zenodo searches. The ingredients are standard: deletion bounds, Moore-type tree
counting, Neuwirth's and Hoory's path-counting inequalities, lex-leader symmetry breaking. We do not claim any lemma as new; only the
combination and the resulting values are ours.

## Referee
`referee/REPORT.md`: an independent agent checked the mathematics and prof.py/penc.py at 29b493e (the frozen version) and found them sound; implied.py and
discharge.py are outside that report.
