# The one row of degree 5, split by its type and the types of its neighbours (`sub5.py`)
**Refereed by thread g8-c at 28b415e1: proof and program sound, no gap** (message of 2026-12-23 19:41; its own test runs, seeds 11 and 12: 24 of 24 graphs satisfiable; it did not check ledgers or solve again). Setting: a degree pair with exactly one row r of degree 5 (no larger degree). L_k is the state of g10-c's `livegen.py` after its first k steps: every vertex of every graph for the pair has a type in L_k. Types, LP rows, the CNF `cnf2` (ball limit W0) and `live` are those of LIVEGEN.md.

**Parent.** Let v be the type of r; v is one of the degree-5 row types of L_k. All other rows have degree 3 or 4. So all vertices other than r have a type in M = L_k without the degree-5 row types.
Step P: x counts the vertices other than r by type, and A x = h - A_v (<= in the inequality rows). An integer y, >= 0 on the inequality rows, with y.A_u >= 0 for all u in M and y.(h - A_v) < 0 is impossible, so v does not occur. With h - A_v - A_u in place of h - A_v: no vertex other than r has type u, and u leaves M. Let M0 be the final M.

**Sub-cases.** v lists for each neighbour of r its degree and the degrees of its other rows. The columns next to r have types in M0, and the type of the neighbour that belongs to an element (k,q) of v has degree k and row degrees q + {5} (`near`).
Group the five neighbours by equal elements of v. For each group the types of its columns form a multiset of size (group size) from `near`. All choices, one multiset for each group, are listed; one of them holds in the graph.

**In a sub-case** r and its five neighbours are six vertices with known types. A column that is not next to r has no row of degree 5, so its type has no element of degree 5. Therefore all other vertices have a type in M0 without the column types that have such an element. That is again the setting of step P,
with h - A_v - (the five columns) on the right.

**CNF.** Let M be the set after the LP steps, K = M + v + the five column types. The formula is `cnf2` with root type v and W0 = the largest w of the row types in K, plus `live` for K (LIVEGEN.md, step R), plus: for each group G and each type f that the sub-case gives z >= 1 times in G, every subset of G with |G|-z+1 columns has a column whose
selector is f. *It holds in a graph of the sub-case:* take r as the root. LIVEGEN.md gives a labelling and an assignment that satisfies the first two parts, with the selector of each vertex equal to its own type. In that labelling the columns of G are exactly the neighbours with this element, in some order;
z of them have type f, so every |G|-z+1 of them contain one. No order of the types inside a group is assumed, because `cnf2` already orders equal blocks.
If the formula is unsatisfiable, the sub-case is impossible. If every sub-case is impossible, by an LP step or a CNF, no graph has v as the type of r. If this holds for all v, the pair has no graph. QED

**Files.** `sub5_t_PAIR_V.json`: k, the parent's LP steps, and for every sub-case its LP steps and CNF hash. `.csv`: the CNFs with `s VERIFIED UNSAT`. `check V` / `checkall` replay all certificates in integers, list the sub-cases again and regenerate each CNF hash. The first k steps of `live_*.json` are checked by `livegen.py check` (it replays them all).
**Test.** `subtest.py`: random girth-8 graphs with one row of degree 5; the formula of the true sub-case must be satisfiable. The deletion bounds (table U) are switched off in this test.
