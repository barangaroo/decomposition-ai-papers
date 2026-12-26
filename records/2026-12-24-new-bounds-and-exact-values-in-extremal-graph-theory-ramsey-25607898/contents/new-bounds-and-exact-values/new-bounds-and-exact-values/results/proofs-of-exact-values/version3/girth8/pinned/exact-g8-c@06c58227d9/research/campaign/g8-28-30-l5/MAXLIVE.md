# Two-sided largest-root method with live types in the CNF (`maxlive.py`)

It extends "Two sets" of the audit thread's `MAXROOT.md` (claude/exact-audit, `research/campaign/audit/lp-referee`) and uses that code unchanged. Used for (28,30)@101, pair 5: rows 3x11, 4x17, columns 3x19, 4x11.
**Result: PASS, 184 steps (32 S, 131 P, 21 Q).** Inputs: the bounds of g10-c's `assumes_28_30.csv`, among them (26,29) <= 93 and (27,27) <= 91. So a PASS is an implication from these inputs.

**State.** L_r, L_c: in every graph for the pair all rows have types in L_r and all columns types in L_c. At the start these are all types of the audit's list. Steps S (CNF without live types) and P (integer LP certificate) are the audit's.

**Step Q.** Let L_k be the state after the first k steps, T in L_k with the largest w of its side s. Let F be the CNF `maxsat.cnf2` with a root of type T, and F' = F and "every row and column has a type in L_k". If F' is unsatisfiable,
T may be removed from the current list of side s (any state after k or more steps).
*Proof.* Suppose a graph for the pair has a vertex of type T on side s. All its vertices have types in L_k, so all vertices of side s have w <= w(T). By the audit's proof for `cnf2` some relabelling of the rows and columns of the graph,
with row degrees as listed in F, satisfies F. Whether every vertex has a type in L_k does not depend on labels, so the same matrix satisfies the added condition. QED
Removals after step k do not matter: L_k is still a valid pair of lists.

**The added clauses (`live`).** All degrees are 3 or 4. Then a row type is the same as the multiset, over the row's columns, of (degree k of the column, number of degree-3 rows on it): the k-1 other rows have degrees 3 and 4 only, and the row's own degree is
known. For a column type, the same with (degree of the row, number of degree-4 columns on it). The CNF has counters for these numbers, defined in both directions, one literal per vertex and category, and for each vertex a clause "one of the live types",
where a chosen type t forces at least t(c) neighbours of each category c. The numbers t(c) add up to the degree, and the degree of the vertex is that of the type (fixed for rows, forced by the selector for columns), so "at least" is "exactly".
Types of a category that cannot occur are left out only when the vertex has no such neighbour at all.

**Tests.** `maxlive.py AUDIT plant SEED COUNT`: `live` alone on fixed random matrices with degrees 3 and 4: accepted if all types are listed, rejected if one occurring type is missing (300 matrices, 1200 of 1200 answers right).
`maxlive_plant.py`: the whole CNF on parts of the incidence matrix of W(3) (girth 8, degrees 3 and 4, up to 40 x 40); log in `maxlive_plant_log.txt`.

**Files.** `maxlive_28_30_101_5.json` (steps in order; for Q: k and the CNF hash), `maxlive_28_30_101_5.csv` (verified CNFs). `maxlive.py AUDIT DIR 28 30 101 5 check` replays all steps in order without LP solver, regenerates every CNF hash and
looks up its `s VERIFIED UNSAT` row.

**What `check` does not do.** It takes the verdict `s VERIFIED UNSAT` from the CSV; proofs are not stored. A real recheck solves the CNFs again (a second machine does this). It must run without `python3 -O`; the program refuses otherwise.

**Read by others (23 Dec).**
- A separate referee (scripts in `referee_live/`): step Q sound, no gap in `live`. Own type reference: all models of 48 small free instances equal, 2400 of 2400 fixed matrices right, 72 of 72 real girth-8 graphs accepted by the text of `Q()`
  with the graph fixed, and 56 of 56 rejected when one occurring type is missing. The initial lists lack no type of 5012 real graphs. 15 planted errors in `live` all found by the `plant` test. Forged step files rejected. Defects found and repaired:
  `check` under `-O`, a wrong docstring, the missing log. Known limit: the two own tests do not call `Q()` itself; the referee's `b.py` does. `maxlive_plant.py` accepts any graph the solver finds, and timeouts say nothing.
- g10-c: read critically, no gap; own test `maxlive_realtest.py` (claude/exact-g10-c, g8-m26-29-lp): 8 of 8 real graphs with up to 103 edges satisfiable. g10-c used step Q for the last pair of (28,29)@99.
- The coordinator read it and found no gap. The audit thread's formal reading (caf61ad): correct for degrees 3 and 4, no gap; replay of pair 5 PASS; own second encoding `livetwo.py`.
