# The last root type of (23,28) at 85 edges is impossible

**Statement.** There is no bipartite graph of girth >= 8 with 23 rows (seven of degree 3, sixteen of degree 4) and 28 columns (one of degree 4,
the others of degree 3) in which all four rows of the degree-4 column have degree 3.
This needs no bound on any other cell. It is root type `col 4: 3:3.3 3:3.3 3:3.3 3:3.3` of the degree pair `4x16,3x7 | 4x1,3x27`.
By itself it does **not** prove ex(23,28) <= 84. That also needs the refutation of every other degree pair and root type, done by g8-b with the
method of thread zar.

Points = rows, lines = columns, c* = the size-4 line. Two points are *joined* if they lie on a common line.

**1. The ball.** Write p_0..p_3 for the points of c*. Each p_g has degree 3, so it lies on two further lines, both of size 3, with two further points each.
These 16 *second-level* points are different from each other and from the p_g: a coincidence closes a cycle of length 4 or 6.
So 23-20 = 3 *outer* points remain. The neighbourhoods of the p_g are complete.
Numbering: p_g = g; its lines are {g, 4+4g, 5+4g} and {g, 6+4g, 7+4g}; outer points 20, 21, 22. This is possible for every such graph.

**2. Joins inside a group.** Two second-level points of the same p_g on different lines of p_g are not joined, since p_g and their common line would give a 6-cycle.
Two on the same line are joined by that line only.

**3. Where the degree-3 points are.** Four of the seven are the p_g. Of the other three, some set LOW lies in the second level and k = 3-|LOW| are outer;
number the outer points so that 20..19+k are these. The group H of renumberings of the ball (swap the two points of a second-level line, swap
the two lines of a p_g, permute the p_g, permute outer points) acts on the possible sets LOW. `enc.orbits()` computes the orbits of all sets of size <= 3 by closure under
generators of H: there are **9**, with representatives {}, {4}, {4,5}, {4,6}, {4,8}, {4,5,6}, {4,5,8}, {4,6,8}, {4,8,12}. (By hand: for two points: same line, same
group, different groups. For three points: two on one line and the third in the same group, or in another group; two on different lines of one group and the
third elsewhere; three groups.) So the graph can be numbered with LOW equal to one of the nine.

**4. The CNF** (`enc.build`). P[u,v] = "u and v are joined", T[u,v,w] <-> all three pairs are joined. By girth >= 8 three pairwise joined points lie on one line.
- Lines other than c* have size 3. So for a joined pair not inside c*, the common line has exactly one third point: P[u,v] implies some T[u,v,w], and
  T[u,v,a], T[u,v,b] are not both true for a != b.
- P is fixed for all pairs with a root point (step 1) and for pairs inside a group (step 2).
- A second-level or outer point of degree d lies on d lines of size 3, which share only that point, so it is joined to exactly 2d points.
Every graph of the statement, numbered as in 1 and 3, satisfies these clauses.

**5. Symmetry breaking.** `generators()` lists involutions in H. Only those that preserve the degree of every point are used.
They map numbered graphs of a case to numbered graphs of the same case. Among all renumberings by the group they generate take the one whose string
(P[u,v])_{u<v}, read row by row, is lexicographically largest. It is >= its image under each generator at once, and the added clauses say only that. (The
encoding, including why a position whose mirror image came earlier may be skipped, is Lemma 5 of `../PROOF.md`.)

**6. Result.** `cases.csv`: all nine CNFs are UNSAT, each LRAT proof accepted by `cake_lpr`. []

**Checks.** `control.py`: same clauses with "at most 2d joined points" and exactly NL further lines. For NL = 14, 16 and 17 it is satisfiable, with and without symmetry
breaking, and every model decodes to a graph of girth >= 8 (BFS). The statement itself is NL = 19 with exact degrees. The referee's own control is also satisfiable for NL = 18 (23 x 27, 82 edges).
`certify.py OUT nosb` repeats the nine cases without symmetry breaking; no case had finished within a 110 s trial.

Reproduce: `WORK=/tmp python3 certify.py cases.csv`.

**Referee.** `referee/REPORT.md`: a separate agent found no gap and refuted the statement again with its own encoder and split (29 cases, no ordering clauses,
all accepted by `cake_lpr`). CNF hashes depend on the python-sat version (1.9.dev27 here).
