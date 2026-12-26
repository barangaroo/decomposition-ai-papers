# Refuting a degree pair by the full arrangement of its size-4 lines

Setting and names as in `PROOF.md`: girth >= 8, M points with degrees R (all >= 3), lines of size 3 (x of them) and 4 (y >= 2). This route uses no root type refuted elsewhere, and no score average (Lemma 2).

**Lemma C1 (cap).** For a size-4 line c put score(c) = sum over its points of 2(d-3)+f, f = number of further size-4 lines on the point. By Lemma 1 the 4 + sum(2(d-1)+f) = 20 + score(c)
points within distance 2 of c are distinct, so score(c) <= M-20 for *every* size-4 line. If score(c) = M-20 (c is *full*), these are all the points, so every point off c is joined to a point of c. []

**Lemma C2 (arrangements).** Number the size-4 lines 0..y-1. The arrangement (D, S) of G: S = for each point on two or more size-4 lines, the set s of these lines and its degree d; D[l] = the four degrees on line l. Then:
two members of S share at most one line; at most 4 of them contain a given line; |s| <= d; three size-4 lines that meet pairwise go through one point (else a C6);
every score is <= M-20; and the points counted (once each) do not exceed the multiplicities of R.
`conf6.configs` lists all (D, S) with these properties, one per renaming of the lines: `meets` grows S one member at a time from the empty set, keeping one per class (each S with |S| = i+1 contains one with |S| = i,
and all conditions, the one on three lines included, pass to subsets, so they are tested while growing). For each S it runs through all degrees of its members and all degrees of the other points of each line (of two lines whose exchange fixes S with its degrees, the later one gets
other degrees that are not smaller in the order used: exchanging them gives an isomorphic arrangement);
renamings that fix S are then used to keep one per class. []

**Lemma C3 (the CNF, `encC.build`).** Let G have arrangement (D, S), and let r be any of the lines (`root` picks one; the choice does not affect correctness). Root at r. `place` sorts the root points by (degree, f, further lines), non-increasing in the first two, and puts the further
size-4 lines of each root point first among its lines, in a fixed order: so each size-4 ball line is a named line of the arrangement. The size-4 lines that miss r are the outside lines X[0..NL-1], each with its name.
The clauses of `enc4.build` hold as in Lemma 3, with the ordering clauses changed as in C4. Added, all true in G:
- for every line but r and every k: the number of its points of degree >= k (`ge`), from D; a ball line's root point is counted from the root type;
- two lines that do not meet have no common point; two that meet have one, of the degree in S (two ball lines are not mentioned: the ball fixes how they meet);
- if three lines go through one point, a point on two of them is on the third;
- every point off a full line, root points included, is joined to one of its points (C1). []

**Lemma C4 (symmetry).** The names of the size-4 lines are now used in the clauses, so a renumbering of the points must respect the names of the ball lines. Only those generators of Lemma 4 are kept that fix every root point with f > 0 and map every
size-4 ball line to itself. The group they generate keeps the numbered ball and all added statements about ball lines; statements about outside lines do not depend on the numbering. Take the renumbering in this group with the largest string (ge, P): it satisfies all ordering clauses at once.
The X-lines are then named by the arrangement, and only names of *twins* are free: outside lines whose exchange fixes (D, S). `place` puts twins side by side (being twins is an equivalence: (ac) = (ab)(bc)(ab)), and only neighbouring twins are put in non-increasing lexicographic order of X.
Sorting twins changes neither the arrangement nor P. []

**Result.** A pair is refuted when all its arrangements are UNSAT with proofs accepted by `cake_lpr`: `runC.py run_26_30_C.csv --check PAIR` lists the arrangements again and regenerates every CNF.

**Referee.** `referee/REPORT_C.md`: a separate agent found no missing arrangement and no clause that can fail, in this route and in `PROOF3.md`; it enumerated all lists again with its own code and refuted all 172 and 1242 arrangements of 4x18,3x8 and
5x1,4x16,3x9 and a random 713 of the 2272 of 4x16,3x10@7 with its own encoder (solver verdicts, no proof check).

**Tests.** `testC.py SEED COUNT grow|gq` plants real graphs (SAT expected) and changes one degree or drops one meeting (UNSAT expected). `gq` uses the quadrangle Q(4,3) minus part of an ovoid, minus random lines: there the full lines exist, so the cover clauses are tested.
