# Exact values of ex(m,n;{C4,C6}): bipartite graphs of girth ≥ 8 with parts m and n

ex(m,n;{C4,C6}) is the largest number of edges in a bipartite graph with parts of size m and n and no 4- or 6-cycle.

`exact_table.csv` lists **182 exact values** for 3 ≤ m ≤ n and 17 ≤ m+n ≤ 62:
- **111 are read off the Afzaly–McKay data.** One of their listed extremal graphs on m+n vertices has sides (m,n).
- **71 are new.** They come from the argument below, which extends the balanced n = 18, 20, 27 results in `../bipartite-girth8`.

We found no published table of these numbers. The verifier checked Neuwirth 2001: no value breaks its bound, and the paper gives no table. Brief searches turned up nothing from Balbuena / García-Vázquez et al. or Hoory.

## The argument for the 71 new values

Afzaly–McKay's family "b46" (https://users.cecs.anu.edu.au/~bdm/data/extremal.html) gives, for each total order N, the exact maximum E(N) over all bipartite {C4,C6}-free graphs. When the file is unmarked, it also lists **all** extremal graphs.

1. **Upper bound.** Suppose N = m+n, the list for N is complete, and no listed graph has a bipartition with sides (m,n). Then ex(m,n) ≤ E(N) − 1. Any (m,n) graph is a b46 graph on N vertices, so one with E(N) edges would appear in the list.
2. **Lower bound.** A certificate in `certs/` attains E(N) − 1. There are two sources:
   - **43 cells** come from our annealer (`code/rectsearch.py`, using `../zarankiewicz-z2/code/gf.cpp` in bipartite mode with forbidden lengths {4,6}). It is seeded from listed graphs of order N±1 with one vertex deleted or added.
   - **28 cells** take an exact neighbour and add a pendant vertex (+1 edge).

The new cells are:

(6,12):21 (8,11):23 (7,14):26 (8,13):26 (8,14):28 (9,13):28 (10,12):28 (9,15):31 (10,14):31 (8,17):33 (9,16):33 (10,15):33 (11,14):33 (11,15):35 (12,15):37 (12,16):39 (13,15):39 (14,18):46 (14,19):48 (15,18):48 (15,19):50 (15,20):52 (17,18):52 (17,19):54 (18,18):54 (15,22):55 (15,23):57 (16,22):57 (16,23):59 (17,23):62 (18,22):62 (20,20):62 (18,23):63 (17,25):65 (18,24):65 (18,25):67 (18,26):69 (19,25):69 (18,27):71 (19,26):71 (20,26):74 (22,24):74 (20,27):76 (21,26):76 (22,25):76 (21,28):80 (23,26):80 (21,29):82 (23,27):82 (24,26):82 (21,30):84 (23,28):84 (24,27):84 (22,31):89 (24,29):89 (25,28):89 (26,27):89 (22,32):91 (24,30):91 (25,29):91 (27,27):91 (22,33):93 (23,32):93 (25,30):93 (26,29):93 (23,33):95 (26,30):95 (23,34):97 (24,36):104 (26,34):104 (29,32):107

**Conditional.** The upper bounds rest on Afzaly–McKay's statement that the unmarked lists are complete. That statement is published as data on their page; the papers are "in preparation". None of the 71 uses a "some" or "maybe" file.

## Not settled

The verifier counted **552 other pairs** (m,n) with N ≥ 17 where the complete list has no (m,n) graph. There, only ex ≤ E(N) − 1 is known, and our search did not reach it. The true value may be lower. Another **71 pairs** at N = 58, 59, 62 can't be decided this way, because those lists are marked "some".

## Verification (`verification/`)

An independent agent wrote its own graph6/sparse6 decoders, BFS girth check and bipartition search, and re-downloaded the data. The archive was byte-identical. Results:
- all 182 certificates pass;
- all 182 case labels are confirmed against the lists;
- the page wording on "unmarked / some / maybe" was re-read;
- all values satisfy Neuwirth's bounds.

Log: `VERIFY_independent.txt`.
