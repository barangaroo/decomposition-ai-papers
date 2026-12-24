# Degree pairs with columns 3^x 4^y: refutation rooted at a size-4 column

G is a bipartite graph of girth >= 8 with M rows ("points"; degrees R, all >= 3) and columns ("lines") of sizes 3 (x of them) and 4 (y >= 1).
Two points are *joined* if they lie on a common line. By girth >= 8 two points share at most one line, and three pairwise joined points lie on one line.
Refuting a degree pair here uses no bound on any other cell. The *list* of degree pairs of a cell does use such bounds; it comes from zar's LP.

**Lemma 1 (types).** Let c be a size-4 line. Its *type* is the multiset, over its four points p, of (d,f): d = deg p, f = number of further size-4 lines on p.
The points within distance 2 of c, i.e. c itself and the points of the further lines on its points, are distinct, else a cycle of length <= 6 closes. A point (d,f) contributes 2(d-1)+f of them beyond c.
So 4 + sum(2(d-1)+f) <= M. Also sum f <= y-1, since a line meeting c in two points would give a C4, so the further size-4 lines counted are distinct.
`types` lists all multisets with these properties that respect the multiplicities of R. []

**Lemma 2 (some type has a large score).** Let score(c) = sum over p on c of 2(d-3)+f. Let q_v be the number of size-4 lines on v, so sum q_v = 4y. Then
sum_c score(c) = sum_v q_v (2(d_v-3) + q_v-1). If d_v >= 4 the term is >= 2 q_v. If d_v = 3 it is q_v(q_v-1) >= 2 max(q_v-1, 0).
With I = sum of q_v over points of degree >= 4 and n3 = number of points of degree 3, the points of degree 3 give >= 2 max(4y-I-n3, 0). So the sum is >= 2 max(4y-n3, 0),
and some size-4 line has score >= smin = ceil(2 max(4y-n3,0)/y). []

So G is impossible if every type of score >= smin (`roots`) is impossible as the type of a size-4 line of G.

**Lemma 3 (the CNF, `enc4.build`).** Number the root line's points 0..3, then the further points line by line (size-4 lines first), then the outer points.
- P (joined), T (three pairwise joined). For a line of the ball, a point off the line is joined to at most one of its points, so no T contains two of its points and a point off it.
- X[l,v]: v is on the l-th of the NL = y-1-sum f size-4 lines that do not meet the root line (no line meets the root line twice, so sum f counts those that do). They contain no point 0..3. Exactly 4 points each; two of them share at most one point;
  they are labelled in non-increasing lexicographic order of X, which is a choice of names only and does not affect P.
  S[l,u,v] <-> u,v both on it; then u,v are joined and every point joined to both is on it.
- A joined pair has a third point joined to both (all sizes >= 3). If two different a,b are each joined to both u and v, then the line of u,v has size >= 4: it is a ball line of size 4 or some S[l,u,v] holds.
- Joins of 0..3 are complete. Two points joined to the same root point p on different lines of p are not joined (else C6).
- ge[v,k]: deg v >= k, with the right number of points of each degree. The number of points joined to v is 2 deg v + q_v. The encoder states this as an
  exact count of true literals (`dup` copies `ge`, to give weight 2). q_v counts the X-lines on v, plus 1 if v's ball line has size 4.
All of this holds in G. A missing constraint would only make a CNF easier to satisfy, so it cannot create a false refutation.

**Lemma 4 (symmetry).** `Ball.generators` are involutions that preserve the numbered ball: swaps of two points of a further line, of two further lines of equal size on one root point, of
two root points of equal type with their lines, of two outer points. The string (ge, then P) is a function of the numbered graph. Take the renumbering by the group they generate with the largest string.
It is >= its image under each generator. Then name the X-lines in order. So all ordering clauses hold together. (Clause form and skip rule: Lemma 5 of `../PROOF.md`.) []

**Result.** A degree pair is refuted when every CNF of `roots` is UNSAT with the LRAT proof accepted by `cake_lpr` (`run_*.csv`).

**Referee.** `referee/REPORT.md`: a separate agent found no wrong constraint and no missing root type in `enc4.py`. It compared 490 small cases with an exhaustive search
without SAT (full agreement), planted 196 real graphs, and refuted 5 of the 9 types of 4x13,3x11@4 again with its own encoder. It did not review `enc42.py`.
Final counts are made with `check4.py --hash`, which regenerates every CNF.
