# Coarse split by the meeting pattern; one size-2 column allowed

Setting and names as in `PROOF.md` and `PROOF4.md`. G has M points, lines of sizes 3 and 4 (y of size 4), row degrees in 3..5, at most top5 rows of degree 5, and (mark = 1) exactly one more line {u,v} of size 2.
Only the number of edges and top5 are used, not the degree sequence, so one run covers every degree pair with these columns, maximal row degree <= 5 and at most top5 rows of degree 5.

**Lemma D1 (deleting the size-2 line).** Let H = G minus the line {u,v} (H = G if mark = 0). H has girth >= 8, lines of size 3 and 4 only, 2 edges fewer, deg_H = deg_G except that u and v lose 1. So a point of H-degree 2 is u or v,
and u, v have H-degree <= 4. In H, u and v are not joined (else C4 in G), and no point is joined to both (else C6 in G). []

**Lemma D0 (no row of degree 2 in H; for (26,29) at 94 edges, mark = 1).** Let ex(25,28) <= 89. Then u and v have G-degree >= 4, so every row of H has degree >= 3.
*Proof.* Suppose deg_G(u) = 3. Delete the column {u,v} (2 edges) and the row u (its 2 other edges). This leaves a graph of girth >= 8 with 25 rows, 28 columns and 94 - 4 = 90 edges. []
So of the cases of D3 only those without a degree 2 in rd can hold: 4941 of the 21897 (`check_nodeg2.py`). The CNFs are the same; they do not use this fact.
ex(25,28) <= 89 is an input bound, in g8-d's strict tables (thread g8-theory). It is also among the bounds used for the list of pairs.

**Lemma D2 (cap).** Let c be a size-4 line of H with points of H-degree d and f further size-4 lines each. As in Lemma 1 the 20 + score(c) points within distance 2 of c in H are distinct, score(c) = sum 2(d-3)+f, so score(c) <= M-20.
If u is on c, then v is not among these points: v is not on c and not on a line through u (not joined to u); if v is on a line through another point w of c, then w is joined to both. So then score(c) <= M-21; the same with u, v exchanged.
In particular at most one point of c has H-degree 2, and if one has, score(c) + 1 <= M-20. The fan of c (sum of f) is at most M-20 if no point has H-degree 2, and otherwise at most M-20-1+2 = M-19. []

**Lemma D3 (cases).** The pattern S of H: for each point on two or more size-4 lines, the set of these lines (as in C2, without degrees). Two members share at most one line, at most 4 contain a given line, no three lines meet pairwise in different points, a member has at most 5 lines, fans as in D2.
`confU.meets` lists them, one per renaming: each pattern with i+1 members contains one with i members, and all conditions pass to subsets. `canon` takes the least image under the renamings that number the lines in the order of an invariant colouring, with lines outside all members last;
isomorphic patterns have the same set of such images.
For each S one root line r is fixed (largest fan, then least number), and all possible H-degrees rd of its four points, up to the renamings that fix S and r, subject to D2. Since r is a line of the pattern, whatever G is, one of these cases holds for H.
For 55 of the 1448 patterns with y = 8 no rd satisfies D2 at r: these patterns do not occur in any H, and they have no case.
With smin > 0 (mark = 0 only) every line is taken as root instead (one per orbit), and only rd with score >= smin are kept. This is complete if some line has score >= smin. By Lemma 2 this holds with smin = ceil(2(4y-n3)/y), n3 = number of rows of degree 3. []

**Lemma D6 (another root for slow patterns; (26,29) at 94 edges).** Let D0 hold. Then H has at most 15 rows of degree 3 and some size-4 line of H has score >= 5.
*Proof.* G has 94 = 3*26 + 16 edges and row degrees 3..5, so with t rows of degree 5 it has 16-2t of degree 4 and 10+t of degree 3; t <= 3. Rows of degree 3 in H are those of G, except u and v (which have G-degree >= 4), and possibly u and v: at most 13+2 = 15.
All degrees of H are 3..5, so Lemma 2 applies to H with y = 8: some line has score >= 2(4*8-15)/8 = 4.25, hence >= 5. []
So for a pattern S one may replace all cases of D3 with this S by: r any line (one per orbit of the renamings that fix S), rd with degrees 3..5 and 5 <= score <= 6 (`runW.py`). The CNF is `encU.build` of the case, unchanged; Lemmas D4 and D5 hold for every choice of r.
Used for the patterns in `slow_patterns.txt` only. A pattern is closed if all its cases of D3 without degree 2 are refuted, or all its cases here.

**Lemma D7 (root of largest score; label V, `encV.py`, `runV.py`; suggested by the coordinator).** Let D0 hold and choose r in D6 as a size-4 line of H of LARGEST score B; by D6, 5 <= B <= 6. The case list is that of D6: r is some line, so up to renaming it is one of the listed ones.
Then every size-4 line l has score(l) <= B. Its fan is fan(S,l), known from S, and all H-degrees are >= 3, so the excess of l, the sum of deg_H - 3 over its four points, is at most floor((B - fan(S,l))/2).
*Clauses added to the CNF of `encU.build`:* ge[v,3] for every point v off the root (D0); for each size-4 line l other than r, at most that many true statements "v is on l and deg_H(v) >= k", k = 4, 5 (a point of degree d >= 3 makes d-3 of them true);
for a size-4 ball line the points are fixed and the excess of its root point, known from rd, is subtracted from the bound.
These are statements about H, S and the names of the size-4 lines, and lines that are twins have equal fan, so Lemma D5 holds as before. []

**Lemma D8 (a lone root line, by counting; `runV.void`).** In D7 choose r among the size-4 lines of largest score B so that it meets another size-4 line, if one of these does. Suppose r meets none. Then every line that meets another one has score <= B-1, the others have score <= B.
H has 92 = 3*26 + 14 edges and all degrees are 3..5, so the sum of deg_H - 3 over all points is 14. Points on no size-4 line contribute at most 2 each; every other point is on r or on another size-4 line. So
14 <= excess(r) + sum over the other size-4 lines l of floor((b_l - fan(S,l))/2) + 2 * (number of points on no size-4 line), with b_l = B-1 or B as above. Where this fails the case is void. []
A pattern is then closed if its other cases under label V are refuted: the CNF of a case with root r does not use the preference, so it covers every r of largest score.
Used for: 02 13 24 35 46 56, root 7, rd 3444 and 3345: B = 6, no free point; two lines of fan 1 and five of fan 2, room 2*2 + 5*1 = 9, and 3 + 9 = 12 < 14.
And 01 02 13 24 35 46 56, root 7, the same rd: seven lines of fan 2, room 7, one free point, 3 + 7 + 2 = 12 < 14.
Also void: 01 02 13 24 35 45, root 6 (it and line 7 meet no other line), the same rd: six lines of fan 2, room 6*1, line 7 of fan 0, room 3, no free point, 3 + 6 + 3 = 12 < 14. (These two cases were also refuted by label V.)

**Lemma D4 (the CNF, `encU.build`).** As C3 without the degrees: `enc4.build` rooted at r, the outside lines named by S; two lines meet or not as S says; a point on two lines of a member is on its other lines.
The clauses with the numbers of points of each degree (`enc4.build(counts=True)`) are replaced by: the sum of max(deg_H(v) - lo, 0) over all v is edges(H) - lo*M, where lo = 2 (mark) or 3. The variables ge[v,k] exist only for
the points off the root line, so their sum over k > lo is edges(H) - lo*M minus the sum of d - lo over the four root points, whose degrees d are given by the case.
Points of G-degree 5, i.e. of H-degree 5, or marked with H-degree 4: at most top5.
Marks: m[0,.], m[1,.] pick one point each, the first with the smaller number (u, v are interchangeable); the marked points are different, not joined, no point is joined to both; every point of H-degree 2 is marked; a marked point has H-degree <= 4. []

**Lemma D5 (symmetry).** As C4: the kept generators fix the root points with f > 0 and map each size-4 ball line to itself. All added statements are statements about H, S and the ball lines, so they hold for each renumbering in the group. Choose first the numbering (largest string), then the names of twins
(outside lines whose exchange fixes S), then which marked point is called first. []

**Result.** All degree pairs of the described kind are impossible when all cases are UNSAT with proofs accepted by `cake_lpr`. `runU.py OUT.csv --check CELL` lists the cases again and regenerates every CNF.
- State of (26,29): `CHECK_26_29.md`. With D0 only 4941 cases are needed; 14 slow patterns may be closed by D6 or by D7 and D8 instead.
- CELL 26,8,92,3,1: (26,29) at 94 edges, columns 2x1,3x20,4x8, rows 5x3,4x10,3x13; 5x2,4x12,3x12; 5x1,4x14,3x11; 4x16,3x10: 21897 cases.
- CELL 26,6,96,2,0,5: (26,30) at 96 edges, columns 3x24,4x6, rows 5x2,4x14,3x10; 5x1,4x16,3x9; 4x18,3x8: 965 cases (n3 <= 10, so smin = ceil(28/6) = 5).

**Referees.** `referee/REPORT_U.md` (this thread's agent) and `REFEREE_U.md` of thread g8-b (claude/exact-g8-b 036fba5): no missing case and no clause that can fail; both enumerated the 21897 and 965 cases again with their own code.
They did not check the runs themselves: the result needs the complete table and `--check`.

**Tests of D7.** `testV.py SEED COUNT grow|gq`: 45 real graphs with a marked pair, rooted at a line of largest score: all SAT; 40 of them rooted at a line of smaller score that breaks a bound: all UNSAT.

**Tests.** (`testU.py` roots each planted graph at a size-4 line chosen at random, not at one of largest fan, so it also tests the CNFs of D6: 290 graphs, 220 of them with a marked pair, none refuted.) `testU.py SEED COUNT grow|gq MARK`: planted graphs must be SAT and their case must be in the list (for y <= 6); one edge more, one row of degree 5 fewer than possible, or one meeting removed must be UNSAT.
