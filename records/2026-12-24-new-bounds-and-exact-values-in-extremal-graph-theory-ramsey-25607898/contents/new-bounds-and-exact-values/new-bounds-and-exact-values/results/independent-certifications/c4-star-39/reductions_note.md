# R(C4, K_{1,39}) = 46: the written reductions

Notation: f(n) = R(C4, K_{1,n}). For a graph G, N(v) is the neighbourhood and N[v] = N(v) ∪ {v}.
"C4-free" means G has no 4-cycle as a subgraph, not necessarily induced.

## 0. The translation

The complement of G contains K_{1,39} iff some vertex has complement-degree ≥ 39. On N vertices,
deg_{Ḡ}(v) = N − 1 − deg_G(v). So f(39) > N iff there is a C4-free G on N vertices with
δ(G) ≥ N − 39.

* Lower bound, f(39) ≥ 46. This needs a C4-free graph on 45 vertices with δ ≥ 6. The explicit
  witness is `lower/g45.txt`: ER_7 with 12 vertices removed, 148 edges. The exact checker
  `lower/check_lower.py` confirms 45 vertices, every pair has at most 1 common neighbour (so no C4),
  and minimum degree 6. The complement therefore has maximum degree 38 and no K_{1,39}.
* Upper bound, f(39) ≤ 46. This holds iff there is **no** C4-free graph G on 46 vertices with
  δ(G) ≥ 46 − 39 = 7. For context, the known bound f(39) ≤ 47 is Parsons' bound
  n + ⌈√(n−1)⌉ + 1 = 39 + 7 + 1 = 47, so 46 and 47 were the only candidates.

Below, G is a hypothetical C4-free graph on 46 vertices with δ(G) ≥ 7. We derive structure from it
and then refute it with SAT.

## 1. Two basic facts (C4-freeness)

Fix a vertex v.

* (i) Each u ∈ N(v) has at most one neighbour inside N(v). Two such neighbours a, b would give the
  C4 v-a-u-b-v.
* (ii) Each w ∉ N[v] has at most one neighbour in N(v). Two such neighbours a, b would give the C4
  v-a-w-b-v.

So any two vertices have at most one common neighbour. In particular, an edge lies in at most one
triangle: if ab were in triangles abc and abd, then a-c-b-d-a is a C4.

## 2. Structure lemma

**Lemma.** G is 7-regular. Every vertex lies in exactly 3 triangles and has exactly one incident
edge that lies in no triangle.

**Proof.**

(a) **7-regular.** Let d = deg(v). By (i), each u ∈ N(v) has at least deg(u) − 2 ≥ 5 neighbours
outside N[v]. By (ii) these are distinct for different u. So 5d ≤ 46 − 1 − d, which gives
6d ≤ 45 and d ≤ 7. Since δ ≥ 7, d = 7.

(b) **t_v ≥ 2.** Let t_v be the number of edges inside N(v), which is the number of triangles at v.
By (i), G[N(v)] is a matching, so t_v ≤ 3, and exactly 2t_v vertices of N(v) have a neighbour in
N(v). Count the edges from N(v) to V \ N[v]:

  2t_v·5 + (7 − 2t_v)·6 = 42 − 2t_v.

By (ii) their outer endpoints are distinct, and |V \ N[v]| = 38. So 42 − 2t_v ≤ 38, i.e.
t_v ≥ 2.

(c) **t_v = 3.** This is Boza's argument (Theorem 4 of arXiv:2409.12770, with m = 6). Suppose
t_v = 2. Write N(v) = {u1, …, u7} with edges u1u2 and u3u4. Let A_j = N(u_j) \ N[v]. Then
|A_1| = … = |A_4| = 5 and |A_5| = |A_6| = |A_7| = 6. The A_j are pairwise disjoint by (ii). Their
sizes sum to 38, so they partition V \ N[v].

G[A_1] is a matching by (i), applied to u1, and |A_1| = 5 is odd. So some w ∈ A_1 has no
neighbour in A_1. Now list where w's neighbours can be:

* w ≁ v, because w ∉ N(v).
* In N(v), w is adjacent only to u1, by (ii).
* w has no neighbour z ∈ A_2: otherwise w-u1-u2-z-w is a C4.
* w has at most one neighbour in each A_j, j = 3..7: two neighbours z, z' ∈ A_j would give the
  C4 w-z-u_j-z'-w.

So deg(w) ≤ 1 + 5 = 6 < 7, a contradiction. Hence t_v = 3.

(d) **The non-triangle edge.** Triangles are edge-disjoint (§1). The 3 triangles at v use 6 of v's
7 edges, so exactly one edge at v lies in no triangle. Every vertex has exactly one such edge, so
these edges form a perfect matching M.

(e) **Far vertices.** By (b) with t_v = 3, exactly 36 vertices are at distance 2 from v. So
46 − 1 − 7 − 36 = 2 vertices are at distance ≥ 3 from v. ∎

## 3. Normalisation of the 2-ball of a vertex (WLOG labelling)

Pick any vertex and call it 0. By the lemma, G[N(0)] is a matching with 3 edges, and one neighbour
is unmatched. Label the matched pairs (1,2), (3,4), (5,6) and the unmatched neighbour 7. Then 0-7
is 0's non-triangle edge.

For j = 1..7 let A_j = N(j) \ N[0].

* For j ≤ 6, j has exactly two neighbours in N[0], namely 0 and its partner p(j). So |A_j| = 5.
  Also |A_7| = 6.
* The A_j are pairwise disjoint by (ii) and have 36 vertices in total. The remaining 2 vertices are
  the far vertices of 0. Call them 44 and 45.
* Label A_1 = 8..12, A_2 = 13..17, A_3 = 18..22, A_4 = 23..27, A_5 = 28..32, A_6 = 33..37,
  A_7 = 38..43.

**Inside A_j, j ≤ 6.** N(j) = {0, p(j)} ∪ A_j. There are no edges between {0, p(j)} and A_j:

* A_j ∩ N(0) = ∅.
* If a ∈ A_j were adjacent to p(j), then a would have two neighbours j, p(j) in N(0),
  contradicting (ii).

The 3 edges of G[N(j)] are therefore 0-p(j) plus exactly 2 edges inside A_j, and these form a
matching by (i). Order A_j = (a, b, c, d, e) so that the edges are ab and cd and e is uncovered.
Then j-e is j's non-triangle edge.

**Inside A_7.** N(7) = {0} ∪ A_7 and 0 has no neighbour in A_7. So the 3 edges of G[N(7)] form a
perfect matching of A_7. Label it (38,39), (40,41), (42,43).

**Between partner blocks.** There are no edges between A_j and A_{p(j)}. For a ∈ A_1 and b ∈ A_2,
the edge ab would give the C4 a-1-2-b-a.

All of these are consequences of a choice of labels. So every G has a labelling with all of these
edges and non-edges fixed. This is the set of unit clauses on edge variables in both encoders.

Let H be the group of relabellings that preserve all of the above:

* For each j ≤ 6, D4_j acts on A_j. It permutes {a, b, c, d} preserving {ab, cd} (order 8), is
  transitive on {a, b, c, d}, and fixes e.
* The group of A_7 preserves its perfect matching (order 48) and is transitive on A_7.
* S2 ≀ S3 permutes the pairs {1,2}, {3,4}, {5,6} and swaps within pairs. Each block A_j moves with
  j, keeping its internal order.
* The swap 44 ↔ 45 exchanges the far vertices.

Each element of H maps a labelling satisfying §3 to another one.

## 4. Far-vertex normalisation and the 32 cubes

Write x = 44 and y = 45.

(F1) x has at most one neighbour in each A_j (C4 x-z-u_j-z'). The same holds for y.

(F2) **Coverage.** For j ≤ 6, e_j (the last vertex of A_j) is adjacent to x or to y. List e_j's
possible neighbours:

* j (exactly one vertex of N[0]: e_j ≁ 0, and e_j ≁ other u_i because the A_i are disjoint);
* nothing in A_j (e_j is uncovered);
* nothing in A_{p(j)} (C4 e_j-j-p(j)-z);
* at most one in each of the 5 blocks A_i with i ∉ {j, p(j)};
* possibly x and y.

So 7 ≤ 1 + 5 + |N(e_j) ∩ {x,y}|, which gives |N(e_j) ∩ {x,y}| ≥ 1.

**Pattern.** Define P_j ∈ {X, Y, B} as: X if e_j is adjacent to x only, Y if y only, B if both.

**Step A.** Apply an element of S2 ≀ S3 × ⟨44↔45⟩ so that (P_1, …, P_6) is the lexicographically
least element of its orbit, with order X < Y < B. The 3^6 = 729 patterns fall into 32 orbits.
`enc/patterns.py` lists the representatives and checks by enumeration that every pattern maps to a
listed one. These 32 representatives are the cubes.

**Step B.** Apply block-local relabellings. These do not change P, because each fixes every e_j,
and they commute with each other.

* For j ≤ 6, use D4_j (fixes e). If x's neighbour in A_j lies in {a, b, c, d}, move it to a. Then
  x ≁ e_j, so y ~ e_j by (F2), and y has no other neighbour in A_j by (F1). If x ~ e_j, use the
  stabiliser of e (all of D4_j) to move y's neighbour, if it lies in {a, b, c, d}, to a. If x has
  no neighbour in A_j, then y ~ e_j by (F2). In every case, **x and y are not adjacent to b, c,
  d.** These are 36 unit clauses.
* For A_7, if x has a neighbour there, move it to 38 (the group is transitive). Then x ≁ 39..43.
  * If x ~ 38: the stabiliser of 38 fixes 39 and acts as D4 transitively on {40, 41, 42, 43}, so
    move y's neighbour, if it lies there, to 40. Then y's neighbour in A_7 ∈ {38, 39, 40} or none.
  * If x has no neighbour in A_7: move y's neighbour there, if any, to 38.

  Clauses: ¬x~z for z = 39..43; ¬y~z for z = 41..43; (x~38 ∨ ¬y~39); (x~38 ∨ ¬y~40). All are
  true in both cases.

Conclusion: every G as in §2 has a labelling that satisfies the §3 units, the Step B clauses, and
the units of exactly one of the 32 cube patterns. So if each of the 32 formulas is UNSAT, no G
exists and f(39) ≤ 46.

## 5. The formulas

* **Primary, `enc2/encode2.py`.** This is a minimal encoder written independently (no pysat).
  * Variables: one per pair of vertices.
  * C4-free: for every pair {u, v} and every two other vertices a, b, the clause
    (¬ua ∨ ¬av ∨ ¬vb ∨ ¬bu).
  * deg(v) ≥ 7: a Sinz sequential counter for "at most 38 non-neighbours".
  * Units: §3, §4 Step B, and the pattern.

  Only the original hypothesis (C4-free, δ ≥ 7) and the WLOG units appear. The lemma enters only
  through the labelling in §3–4.
* **Secondary, `enc/encode.py` + `enc/cubes.py`.** This adds redundant implied constraints: exact
  degree 7, triangle variables, and "exactly one non-triangle edge per vertex". It is a cross-check
  and was the first encoder run.

Every cube is UNSAT under both encodings. CaDiCaL produced an LRAT proof for each cube, and
cake_lpr (the CakeML verified checker) verified each proof against its own CNF.

## 6. Checks performed (2026-12-22)

* **Primary encoding, all 32 cubes.** CaDiCaL 3.1.1 (git 601d873, `--lrat --binary=false`) reported
  UNSAT for every cube. The hardest cube took 59 s, and the largest proof was 142 MB.
  * cake_lpr (CakeML verified checker, built from the shipped `cake_lpr.S`) printed
    `s VERIFIED UNSAT` for all 32. Log: `enc2/proofs/log.txt`.
  * lrat-trim (Biere, `--no-trim`, with CNF) printed `s VERIFIED` for all 32. Log:
    `second_check.log`.
* **Secondary encoding, all 32 cubes.** All UNSAT, and all verified by cake_lpr. Log:
  `enc/proofs/log.txt`.
* **Sanity check of the normalisation.** The identical primary formula for cube XXXXXX, with
  deg ≥ 7 relaxed to deg ≥ 6, is SAT. The decoded model is a genuine C4-free graph (maximum
  codegree 1) with δ = 6 that satisfies all the units. So the units are not self-contradictory, and
  the refutation genuinely uses δ ≥ 7. Files: `sanity/`.
* **Analogue sanity.** The m = 4 analogue of the secondary encoding (24 vertices, 5-regular) is UNSAT
  in 0.7 s. This agrees with the known value f(19) = 24.
* **Reproduction.** `verify_all.sh` regenerates every CNF, compares it byte-for-byte with the
  stored CNF, re-runs cake_lpr on every proof, and re-checks the lower-bound witness.
