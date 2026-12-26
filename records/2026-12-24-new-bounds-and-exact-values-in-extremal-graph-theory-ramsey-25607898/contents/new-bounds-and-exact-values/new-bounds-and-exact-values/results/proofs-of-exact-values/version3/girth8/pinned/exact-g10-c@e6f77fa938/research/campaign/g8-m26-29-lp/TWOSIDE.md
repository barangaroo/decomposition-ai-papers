# Two lists of possible root types (`twoside.py`)
Built on the audit thread's `maxroot.py`, `maxsat.py` and `maxties.py` (`claude/exact-audit` fa92c4a), whose type lists, LP rows, CNF and LP solver call it imports unchanged.
The audit's "Ties" method needs R = C, because it moves a refuted type to the other side by transposing the graph. With one list per side no transposition is needed, so the same steps work for every degree pair.

Fix (m,n), e, row degrees R, column degrees C, and the deletion bounds. "Graph" means a girth-8 graph with these data; w(T) is the number of opposite vertices at distance 3 from a vertex of type T.
**State.** Sets L0, L1 of types such that in every graph all rows have types in L0 and all columns have types in L1. At the start they are the complete lists of possible types.
**Step S (side s).** Let T in Ls have the largest w in Ls and let the CNF `maxsat.cnf2(R, C, s, T)` be unsatisfiable. Then Ls without T is again valid.
*Proof.* Suppose a graph has a vertex v of type T on side s. All vertices of side s have types in Ls, so their w is at most w(T). Root the graph at v. This is all that the CNF assumes besides the exact degrees and the deletion bounds
(addition 2 in MAXROOT.md limits only vertices of the root's side), so the graph gives a model. Contradiction. Ties in w do no harm: the CNF asks for "at most w(T)", not for a strict order. QED
**Step P (side s).** Let T in Ls have an integer vector y, y >= 0 on the inequality rows, y.A_v >= 0 for all v in L0 and L1, and y.(h - A_T) < 0. Then Ls without T is again valid.
*Proof.* Suppose a graph has a vertex of type T on side s. Let x_v count the vertices of type v; x is supported on L0 and L1, and x' = x - e_T >= 0. The LP rows give (A x')_k <= (h - A_T)_k, with equality in the equality rows.
So 0 <= y.A.x' <= y.(h - A_T) < 0. Contradiction. QED
**Equal degree lists.** If m = n, R = C and the bounds are symmetric, the transpose of a graph is again a graph for the pair, so a type removed on one side is removed on the other too (audit, "Ties").
**End.** If L0 or L1 is empty, no graph exists, because both sides have vertices.

`twoside.py DIR m n e PAIR run JOBS LIMITS` alternates the steps; `check` replays the written steps with Python integers, checks that T has the largest w for every step S, and regenerates every CNF hash.
A run without an answer is only skipped, never counted.

Test: `plant` takes a real graph with its own degrees and edge count, runs step P, then drops by hand types of largest w that the graph does not have (as a correct step S would) and runs step P again. No type of the graph may be lost.
98-edge graph of (28,29): 28 own types of 705, 81 types dropped by hand, 86 by LP, all 28 kept. The CNF itself was tested by the audit (MAXROOT.md).

Reading: the audit thread wrote the same two steps on its own (`maxtwo.py`, MAXROOT.md section "Two sets", 429df03). g10-c read that section and the program on 23 Dec: both steps and the use of transposition are correct.
`export` writes a finished proof in the format of `maxtwo.py`, so that the audit's program can replay it. The order of the SAT cases (types with high-degree neighbours first) is taken from the audit's plans.
