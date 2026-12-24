# Exact values of ex(m,n;{C4,C6,C8}): bipartite graphs of girth ≥ 10 with parts m and n

ex(m,n;{C4,C6,C8}) is the largest number of edges in a bipartite graph with parts of size m and n and no 4-, 6- or 8-cycle.

`exact_table.csv` lists **197 exact values** for 3 ≤ m ≤ n and 17 ≤ m+n ≤ 62:
- **124 are read off the Afzaly–McKay data** (family "b468"). A listed extremal graph on m+n vertices has sides (m,n).
- **73 are new.** For these, the complete list for N = m+n has no graph with sides (m,n), so ex(m,n) ≤ E(N) − 1. Our certificate attains E(N) − 1. Every new value uses a list for N ≤ 59, all unmarked and therefore complete.

The method is the same as in `../bipartite-girth8-rect`. The lower bounds come from `code/rectsearch10.py`, which runs the annealer `../zarankiewicz-z2/code/gf.cpp` with forbidden lengths {4,6,8} in bipartite mode, plus a pendant vertex added to exact neighbours. `code/buildtable.py` builds the table and the certificates.

**Conditional.** The upper bounds rest on Afzaly–McKay's statement that unmarked lists are complete. That statement is published as data; their papers are "in preparation".

**Prior art.** We found no published table for given part sizes. The verifier checked Hoory's girth-10 bound: no row violates it, and for 18 rows it independently rules out ex+1. It also checked the generalized hexagon GH(1,2), which gives a (14,21) graph with 42 edges, consistent with ex = 44.

**Verification.** `verification/VERIFY_independent.txt` contains the independent agent's results:
- its own decoders and girth check;
- the archive re-downloaded and found byte-identical;
- the page wording on unmarked, "some" and "maybe" re-read;
- every bipartition of every listed graph enumerated.

Result: 197/197 PASS.
