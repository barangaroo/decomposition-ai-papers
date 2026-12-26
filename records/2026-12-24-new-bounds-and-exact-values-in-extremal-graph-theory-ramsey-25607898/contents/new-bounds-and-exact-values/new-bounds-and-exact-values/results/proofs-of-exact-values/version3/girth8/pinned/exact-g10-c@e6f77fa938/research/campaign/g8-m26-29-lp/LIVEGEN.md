# Live types in the CNF, any degrees, any root (`livegen.py`)
Not refereed. Extends "Two sets" of the audit thread's `MAXROOT.md` (claude/exact-audit 429df03, whose type lists, LP rows and CNF it imports) and step Q of g8-c's `MAXLIVE.md`. Two things are new: all degrees are allowed, and the root need not have the largest w.

Fix (m,n), e, the row degrees R, the column degrees C and the deletion bounds. w(T) is the number of opposite vertices at distance 3 from a vertex of type T.
**State.** L_k: a set of (side, type) such that in every graph for the pair every vertex has a type in L_k. L_0 is the full list; each step removes one element.
**Step P** as in "Two sets": an exact certificate y with y.A_v >= 0 for all v in the current list and y.(h - A_T) < 0 removes T.
**Step R.** Let (s,T) be in L_k, for any earlier k and any w(T). Let W0 be the largest w of the types that L_k has on side s. Let F be the audit's CNF `cnf2` for root type T, with W0 in place of w(T) in its addition 2 (the ball limit for the vertices of the root's side),
and let F' be F together with "every vertex has a type in L_k". If F' is unsatisfiable, (s,T) may be removed from the current list.
*Proof.* Suppose a graph for the pair has a vertex v of type T on side s. Every vertex of side s has a type in L_k, so its w is at most W0. The rest of `cnf2` uses only the degrees, girth, the deletion bounds and a choice of labels with v as the root
(the labelling with the largest row-major string among those that keep the fixed part); none of it uses that w(T) is the largest. So a labelling of the graph satisfies F. "Every vertex has a type in L_k" does not depend on the labels, so F' is satisfied. QED
L_k stays a valid list after later removals, so an older state may be used.
**Equal degree lists.** If m = n, R = C and the bounds are symmetric, the transpose of a graph is a graph for the same pair, so a type removed on one side is removed on the other as well (audit's MAXROOT.md, "Ties"). `livegen.py` then removes on both sides.
**End.** If some degree that occurs in R (or in C) has no type left on its side, there is no graph. So it is enough to refute all types of one degree class. If one column has degree 2 and all others more, the types of that one column are enough.

**Step C (cubes).** Same (s,T) and L_k as in step R. Let A be the live types that fit the root's first neighbour, B those that fit its second (`near`). The cubes are F' with: "neighbour 0 has none of the types in A"; for each a in A and b in B "a and b"; for each a
"a, and neighbour 1 has none of B". The conditions are unit clauses on selector literals of `live`. If all are unsatisfiable, so is F', because every truth assignment falls under one of them; this is a statement about the formula, not about graphs.

**The function `live`.** Own rows i have known degrees; eq[j][k] says that column j has degree k. The category of a neighbour is its degree together with the multiset of the degrees of all its neighbours, the vertex itself included.
The vertex's own degree is known, so the type of a vertex is the same as the multiset of the categories of its neighbours. Counters give, for each column and each degree d, the number of its rows of degree d, and for each row the number of its columns of each degree;
counters and category literals are defined in both directions. For each vertex one selector out of the live types of its degree is true, and it forces at least t(c) neighbours of category c. A graph satisfies this with the selector of the vertex's own type.
Conversely the t(c) add up to the degree, so "at least" is "exactly": no other type passes. A category that no live type uses is not defined, and nothing is said about it.

**Test.** `plant`: completely fixed random matrices with degrees 2 to 5 (girth plays no role in `live`): with every occurring type listed the clauses are satisfiable, with one occurring type missing they are not. 300 matrices, 1200 of 1200 answers right.
`check` replays a proof with Python integers and regenerates every CNF hash.

State (23 Dec): written for the four open pairs of (26,29) at 94 edges, which have one column of size 2. None is closed; see the numbers in the thread's report. Step C has been run but has not yet closed a type.
