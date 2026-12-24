# Pair rows 4^18 3^8, columns 3^24 4^6: the last root type

Setting, names and Lemmas 1-4 as in `PROOF.md`. There n3 = 8, y = 6, so sum_c score(c) >= 2(24-8) = 32 and some size-4 line has score >= 6.
`enc4.roots` lists 13 types of score >= 6. Twelve are refuted in `run_26_30.csv`. The one left is **A = (4,0)(4,0)(4,0)(3,0)** (three points of degree 4, one of degree 3, no other
size-4 line meets it), of score 6. `run4.py` did not finish it: the checker left after a 17 GB proof. It is split here.

So let G be a graph of the pair in which every size-4 line of score >= 6 has type A.

**Lemma A1 (arrangements).** Score(c) = 2a+f, with a = number of points of degree 4 on c and f = sum over its points of the number of further size-4 lines = number of size-4 lines meeting c
(two lines meet at most once). Let k be the number of lines of type A. k >= 1, since some line has score >= 6. The lines of type A are disjoint from all other size-4 lines.
The other 6-k size-4 lines have score <= 5. Record their a-values and, for each point on two or more of them, the set of lines through it and its degree. Then
two such sets share at most one line; a point of degree d is on at most d of them; a line has at most 4 points; and at most 18 points of degree 4 and 8 of degree 3 are used by all six lines.
`conf.configs` runs through all such data for k = 1..6 and keeps one per renaming of the non-A lines: 12 arrangements, all with k >= 2.
(k >= 2 also follows by hand: 32 <= 6k + 5(6-k).) []

**Lemma A2 (cover).** For a line c of type A the points within distance 2 are distinct (Lemma 1), and there are 4 + 3*(2*3) + 2*2 = 26 of them, i.e. all points of G.
So every point off c is joined to a point of c (to exactly one, by girth). []

**Lemma A3 (the CNF, `encA.build`).** Root at a line of type A. Then NL = 5 lines X[0..4] lie outside, k-1 of type A first and then the others in the order of the arrangement. All clauses of `enc4.build` are kept,
except that names are ordered only between neighbours of equal role 'A'; the other lines get their names from the arrangement. Added:
on4[l,v] <-> X[l,v] and deg v = 4, with exactly 3 (type A) or a_l of them per line; two lines that do not meet have no common point; two that meet have one, and it has the recorded degree;
for a point on three or more lines, a point on two of them is on the others; and Lemma A2 for each of the k-1 further lines of type A (a point off it, root points included, is joined to one of its points).
All of this holds in G for the names chosen. The added statements do not depend on how the points are numbered, so Lemma 4 still applies: number the points first (largest string of (ge, P)), then name the lines,
the A-lines in non-increasing lexicographic order of X. []

**Result.** The pair is refuted if the 12 other types and the 12 arrangements are UNSAT with proofs accepted by `cake_lpr`:
`check4.py run_26_30.csv 4x18,3x8@6 --hash` (reports the one missing type A) and `runA.py run_26_30_A.csv --check`.

By hand, as a cross-check, k = 6 is impossible: a point of degree 3 on one of six disjoint lines of type A is joined to 3 points of its line and, by A2, to a point of each of the 5 others,
so to 8 points, but it is joined to only 2*3+1 = 7.
