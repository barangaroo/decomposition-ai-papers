# Refuting one root type by the types of some of its neighbours (`subv.py`)
**Refereed by g8-c at e027467c: SUBV.md, subv.py and final7.py sound, no gap (2026-12-23 20:33); final7.py was changed after that (k1, see its header).** Same objects as SUB5.md (refereed by g8-c) and LIVEGEN.md. The difference: v is any row type, r need not be the only vertex of its type or degree, and only some of the neighbours may be split.
L_k = the state of `livegen.py` after its first k steps: in every graph for the pair every vertex has a type in L_k. Claim to refute: some row r has type v, v in L_k.

**Parent.** x counts all vertices other than r by type (some of them may also have type v). All have types in M = L_k. Then A x = h - A_v (<= in the inequality rows). Step P as in SUB5.md: an integer y, >= 0 on the inequality rows, with y.A_u >= 0 on M and y.(h - A_v) < 0 refutes v; with h - A_v - A_u it shows that no vertex other than r has type u, and u leaves M. M0 is the final M.

**Cases.** Group the neighbours of r by equal elements of v. Choose some groups (env GR, stored in the json; default all). For each chosen group, the types of its columns form a multiset of size (group size) out of `near` = the types in M0 with the right degree and the right row degrees. All products of such multisets are listed, so one of them holds.
In a case, r and the neighbours in the chosen groups are vertices with known types; all other vertices, also the neighbours in the groups that were not chosen, have types in M0. So step P applies with these vertices subtracted from h; it gives M.

**CNF.** K = M + v + the types of the case. The formula is `cnf2` with root type v and W0 = the largest w of the row types in K, plus `live` for K, plus for every chosen group G and every type f that the case gives z >= 1 times in G: every |G|-z+1 columns of G contain one with selector f.
It holds in a graph of the case, by the argument of SUB5.md: LIVEGEN.md gives a labelling with r as root and the selector of every vertex on its own type; the columns of G are the neighbours with that element, z of them have type f. Nothing is assumed about the order inside a group.
Every case impossible (LP or `s VERIFIED UNSAT`) => no row has type v => v may be removed from L_k and from every later state. If m = n, R = C and the bounds are symmetric, the same holds for the column type v (transposition).

**In the proof of the pair** this is a step [row, v, "V", [k, file]]: `subv.py check` with the same K0 = k and GR.
**Test.** `subvtest.py`: random girth-8 graphs, any row as root, random choice of groups; the formula of the true case must be satisfiable. The deletion bounds are switched off there.
