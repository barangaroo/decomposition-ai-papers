# The four counting cells, written to be checked from the text alone

Claims, each an implication from bounds U(p,q) >= ex(p,q) on smaller cells (the exact list used is in `../outer/implications63.jsonl`, field `assumes`):
**ex(27,35) <= 110, ex(28,34) <= 110, ex(27,36) <= 112, ex(28,35) <= 112.**
G is bipartite with no C4 and no C6. "Rows" are the side of the root, M of them, "columns" the other side, N of them, K edges; so M x N may be the cell or its transpose. d(v) is a degree.
U(p,q) = U(q,p), and U = 0 if p or q is 0. Put R_j = K - U(M-j,N) and C_j = K - U(M,N-j), a = R_1, b = C_1; in all four cells a, b >= 3.

## Two cells by hand
**(27,35), K = 111.** U(27,34) = 108 and U(26,35) = 107, so every one of the 35 vertices of the large side has degree >= 3 and every one of the 27 has degree >= 4.
Suppose a vertex c of the large side has degree >= 4. Four of its neighbours have each >= 3 further neighbours, and these >= 12 vertices of the large side have each >= 2 further neighbours. By girth >= 8 all vertices reached are distinct, so the small side has
>= 4 + 12*2 = 28 > 27 vertices. Contradiction. So the large side is 3-regular and K = 105, not 111.
**(27,36), K = 113.** U(27,35) = 110 and U(26,36) = 109 give the same minimum degrees 3 and 4, the same argument gives K = 3*36 = 108, not 113.

## Lemmas
**1 (deletion).** A set S of p rows and q columns meets inc(S) >= K - U(M-p,N-q) edges, because G - S has no C4, C6. So any j rows have degree sum >= R_j, any j columns >= C_j; every row has degree >= a, every column >= b.
For a list of degrees it is enough to test its j smallest members for every j ("prefix test"). Among integer lists with given length and sum the balanced one (values differing by at most 1) has the largest j-smallest-sum for every j.
If only part of a list is known and the rest has a known sum, the test may therefore be made with the rest balanced: if that fails, every completion fails.

**2 (tree).** A row of degree d has d columns, each with >= b-1 further rows, each of these with >= a-1 further columns; by girth >= 8 all are distinct. So 1 + d(b-1) <= M and d + d(b-1)(a-1) <= N. Let dmax be the largest such d, dmax' the same for columns.

**3 (reach).** w(r) = number of columns at distance 1 or 3 from row r = d(r) + sum of (d(r')-1) over all rows r' having a common column with r. (No C4: r' shares one column with r. No C6 and no C4: the columns counted are distinct.) So w(r) <= N.
Let the row degrees be given as a multiset with largest value D, and let the root r be a row of degree D with the largest w among those. Then w(r) >= both of
- **3a.** min over s <= n2 <= M-1 of D + max(n2(a-1), R_{n2} - n2), where s = max(D(b-1), C_D - D), keeping only values <= N. (n2 = number of rows sharing a column with r = sum of (d(c)-1) over its columns >= s; these rows have degree sum >= max(a n2, R_{n2}).)
- **3b.** if D > a, with t = D-1, h = number of rows of degree D, s_h = hD: the ceiling of ( s_h + J - s_h - h * sum over rows of max(t - d, 0) ) / h, where J is the least value of sum over columns c of [ (t-1) L_c (d_c - 1) + L_c^2 ] over integers with
  sum d_c = K, b <= d_c <= dmax', 0 <= L_c <= (dmax - t) d_c, sum L_c = s_h; and also with J replaced by (t-1) h s + q, q = least sum of N integer squares with sum s_h. *Proof.* Add w over the h rows of degree D. In w(r) write d(r')-1 = (t-1) + [d(r')=D] - max(t-d(r'),0), and
  let L_c be the number of degree-D rows on c. Then sum over c of sum over ordered pairs (r,r') on c, r of degree D: first part (t-1) L_c (d_c-1); second part L_c^2 - L_c, whose correction sums to s_h; third part: a row r' shares a column with each of the h rows at most once. The largest w is at least the average. []

**4 (profiles).** The *profile* of r is the multiset over its columns c of the multiset of degrees of the other rows on c. With T = tree rows (r and all rows sharing a column with r), w = w(r), rem = K - (sum of degrees of T), Q = M - |T|, F = N - w, every profile that occurs satisfies:
(i) |T| <= M, w <= N, tree row degrees in [a, D], degrees of the root's columns in [b, dmax']; (ii) some multiset of row degrees (all values in [a, dmax], sum K, passing the prefix test, largest value D) contains the degrees of T and has its bound from Lemma 3 at most w;
(iii) rem >= aQ, rem >= (w-D)(b-1) + F b, rem <= DQ, rem <= (D+F) Q; (iv) the prefix test for the column degrees: the root's columns known, the other N-D balanced with sum K minus the known ones;
(v) Lemma 1 for every set S consisting of any of: r, some of its columns, some rows of T.
*Proof.* (iii) Rows outside T meet no column of r, at most one column at distance 3 through each column of r (two would close a C4 or C6), and the F other columns. A column at distance 3 has one edge to T, a column among the F others none. The rest is Lemmas 1 to 3. []

**If the list of profiles passing (i) to (v) is empty, K edges are impossible** (more than K edges would contain a subgraph with exactly K).

## What the enumeration must give
| cell | K | root side M, N | a, b | dmax, dmax' | row degree multisets left | profiles left |
|---|---|---|---|---|---|---|
| (27,35) | 111 | 35, 27 | 3, 4 | 3, 5 | 0 (K > 3 * 35) | 0 |
| (27,36) | 113 | 36, 27 | 3, 4 | 3, 5 | 0 (K > 3 * 36) | 0 |
| (28,34) | 111 | 34, 28 | 3, 3 | 5, 6 | 5; bound from Lemma 3 between 24 and 25 | 0 |
| (28,35) | 113 | 28, 35 | 3, 3 | 7, 5 | 258; bound from 29 up | 1: D = 5, each column of r has two further rows, all ten of degree 4 (w = 35) |

R_j, j = 1..8: (28,34): 3 6 8 11 13 15 17 19; (28,35): 3 6 8 11 14 16 19 21. C_j: (28,34): 3 7 9 11 14 16 19 21; (28,35): 3 5 8 10 13 15 17 19.
The numbers of multisets depend on using exactly these tests; a program with stronger tests may leave fewer, one with weaker tests more. What matters is the last column.

## (28,35): the one remaining profile
Here |T| = 11, w = 35 = N, so F = 0: all 35 columns lie in the tree, 5 at the root and 30 at distance 3. The 17 rows outside T carry rem = 113 - 45 = 68 edges to these 30 columns, at most one to each of the 5 groups of 6 columns, so their degrees are 3, 4 or 5.
They are split into 9 cases by the exact degree list: with x rows of degree 5, x = 0..8, there are x of degree 3 and 17-2x of degree 4. Each case is one CNF (`../penc.py`, proof in `../README.md`, Lemma 5), refuted by CaDiCaL and verified by cake_lpr.

## Notes from the outside review (23 Dec 2026, no error found)
Review: claude/stoic-pasteur-l7fg7w 3ecc4a4, `research/campaign/coordinator-checks/order63/PROFILES_review.md`. Text above unchanged.
- Lemma 4 (iii): rem <= (D+F)Q follows from rem <= DQ; it is true but does nothing.
- Bounds that matter, by the reviewer's own program: for (28,34): (26,34) <= 104, (27,31) <= 100, (27,34) <= 108, (28,33) <= 108; for (28,35): (26,34) <= 104, (26,30) <= 95, (27,35) <= 110, (28,34) <= 110. ex(25,34) <= 102 is not needed for these two.
- How sharp: apart from the bounds that give the minimum degrees, (26,34) <= 104 and (27,31) <= 100 are critical for (28,34), and (26,34) <= 104 and (26,30) <= 95 for (28,35): with one more, profiles survive. With ex(26,30) <= 96 exactly one more profile survives in (28,35); the reviewer refuted it by SAT.
- A run of test (v) over all cases also looks up (27,30), which is not in the list of (28,34); without it the result is still 0 profiles.
