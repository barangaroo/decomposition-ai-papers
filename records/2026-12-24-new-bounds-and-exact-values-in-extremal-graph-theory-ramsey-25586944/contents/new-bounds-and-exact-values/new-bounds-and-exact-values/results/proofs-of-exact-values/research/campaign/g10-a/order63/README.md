# Order 63 and 64: bipartite graphs of girth >= 10 (IN PROGRESS, NOT REFEREED)

E(N) = the largest number of edges of a bipartite graph on N vertices without cycles of length 4, 6, 8.

**Target statement.** Assuming the published values E(N), N <= 62, of Afzaly and McKay, E(63) = 90 and E(64) = 92.
It is NOT established yet: see the open pairs below.

Source: B. McKay, https://users.cecs.anu.edu.au/~bdm/data/extremal.html (joint work with N. Afzaly; page last modified 9 Oct 2026). It gives E(62) = 89
exactly, and for 63 and 64 only the bounds >= 90 and >= 92. Those published values are themselves computer results without a published proof.

## Lower bounds
`witness_63_90.s6` and `witness_64_92.s6` are the first graphs of the published files. `check_lower.py` (own sparse6 decoder and girth check) and
networkx both confirm the order, the edges, bipartite and girth 10. It also passed all 2412 graphs of the order-64 file and the first 4000 of the order-63 file.

## Upper bounds
**From 62 to 63.** 91 edges is the only open value: with 92 edges on 63 vertices some vertex has degree <= 2, and deleting it leaves >= 90 > E(62).
**From 63 to 64.** If E(63) = 90 then E(64) <= 92: with 93 edges on 64 vertices some vertex has degree <= 2, and deleting it leaves >= 91.

**The bounds U used.** `published_values.csv` holds E(N) for 17 <= N <= 62. Only these VALUES are used, never that a list of graphs is complete. For every
pair a <= b, a+b <= 62, U(a,b) is the least of ab, b (a = 1), b+1 (a = 2), E(a+b), and the bounds from one smaller pair by deleting a minimum-degree vertex.
With these, 91 edges on sides (a,63-a) is excluded by deletion except for a = 19,...,31. Those 13 pairs:

| pairs | method | input type | status |
|---|---|---|---|
| (19,44), (20,43), (21,42), (22,41), (23,40), (24,39), (25,38), (26,37), (27,36) | counting (below) | values | see `summary.csv` |
| (28,35) | g10-theory's LP over local configurations, no SAT | values | refuted, not refereed |
| (29,34), (30,33), (31,32) | the same with SAT eliminations | values | OPEN |

## Counting proof for the nine pairs
Let G have sides m (rows) and n (columns), m+n = 63, 91 edges, girth >= 10. All lemmas are in `../README.md` (1-4) and `../PLEVEL.md` (6).
1. Every column has degree >= 91 - U(m,n-1) >= 2, because U(m,n-1) <= E(62) = 89 (Lemma 1). So the column degrees are 2 plus a partition of 91 - 2n: finitely
   many *profiles*.
2. A row with columns of sizes c_1 <= c_2 <= ... and degree D satisfies D + c_1 + ... + c_t >= 91 + t - U(m-1,n-t) for all t <= D (Lemma 2). This leaves a
   finite list of row types for each profile.
3. For a row v let p(v) = sum over its columns of (|j|-1). The rows at distance 2 and 4 from v are all distinct, so
   1 + p(v) + sum_{j at v} sum_{u in j, u != v} (p(u) - (|j|-1)) <= m (Lemma 3). Replacing p(u) by the least p of a type that is still allowed and lies on a
   column of size |j| removes types; repeat until nothing changes (Lemma 4).
4. Summing step 3 over all rows: m + W + sum_v p(v)^2 - Q <= m^2, with W = sum |j|(|j|-1), Q = sum |j|(|j|-1)^2, and sum_v p(v) = W (Lemma 6).
5. For each profile of the nine pairs, no choice of p-values of allowed types satisfies step 4. So G does not exist.

**What is machine-checked.** `count63.py` writes CNFs saying "the list of profiles is complete" and "some p-distribution exists", and `cake_lpr` refutes them
(`covers_a_b.csv`). In many cases steps 2-3 leave no row type at all; then the CNF is trivially contradictory (a 10-byte proof) and the content is in
`rowtypes.py`, which is ordinary code. So this part needs a referee who recomputes the type lists independently.
