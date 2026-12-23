# Lower bounds for ex(n; {C3, ..., C_{g-1}}) at girth g = 6, 7, 8 (and z(n;2))

## The problem and why it matters

ex(n; {C3,...,C_{g-1}}) is the largest number of edges in an n-vertex graph of girth at least g. It is the finite, exact-value side of the Erdős girth problem and the even-cycle Turán problem (Füredi–Simonovits, "The history of degenerate (bipartite) extremal graph problems", 2013). The order of magnitude Θ(n^{1+1/k}) is known only when g ∈ {2k+1, 2k+2} with k ∈ {1, 2, 3, 5}, that is, for g ≤ 8 and g ∈ {11, 12}. In those cases the extremal graphs come from generalized polygons: projective planes, generalized quadrangles and hexagons.
- **Exact values:** Afzaly and McKay computed them exhaustively (girth 6: n ≤ 64; girth 7: n ≤ 52; girth 8: n ≤ 57).
- **Above that range:** the only compiled tables of lower bounds are in K. Marshall, *Extremal networks and connectivity*, PhD thesis, Newcastle 2011, Appendix B, Tables B.2–B.4. They cover n ≤ 200 and build on Abajo–Diánez (DAM 2010) and Abajo–Balbuena–Diánez (DAM 2010).
- **OEIS:** has no sequence for girth 6, 7 or 8. For n ≤ 63 the girth-6 values agree with A205805 (maximum edges in a C4-free bipartite graph).
- **Zarankiewicz number z(n;2):** the most edges in a C4-free n+n bipartite graph (OEIS A072567; A001197 = z+1). Every balanced bipartite girth-6 graph is a z(n;2) witness, so the two problems share their constructions.

Every row here is a **lower bound**, given by an explicit graph that the checker verifies. No upper bound or optimality is claimed.

## Summary

| set | rows | NEW-STRONG | NEW-WEAK | NOT-NEW |
|---|---|---|---|---|
| main sweep, n = 64–185 (classification by the central referee, updated 2026-12-22, see below) | 133 | 27 | 89 | 17 |
| addendum, girth 6, n = 186–198 (classification and prior-art check done for this package, updated 2026-12-22) | 12 | 4 | 2 | 6 |
| z(n;2) subsection | 7 | 2 | 5 | 0 |

Before the 2026-12-22 update the main sweep was 40 / 82 / 11 and the addendum 6 / 0 / 6.

How to read the labels:
- **NEW-STRONG:** beats every published value and every trivial derivation we checked: cage deletions, greedy vertex additions to published graphs, and n±1 moves from competing graphs.
- **NEW-WEAK:** beats every published table, but equals a plain vertex deletion from (or addition to) a classical cage, or a one-vertex split (M1) of a classical cage (see the update below). Nobody states the value in print, but any specialist could write it down. These are better described as table corrections than as discoveries.
- **NOT-NEW:** ties or loses to a published value, or to a trivial derivation of a published non-cage graph. These certificates are independent constructions only. They appear solely in the clearly labelled section C.

Margins are small. In the main sweep, NEW-STRONG rows beat the larger of the previous value and our cage-deletion baseline as follows:
- girth 7: by +1 in all 12 rows;
- girth 6: by +1 to +5;
- girth 8: by +1 to +6 (n = 101–103 beat Marshall by +7).

**Update 2026-12-22: synthesis branch and its referee.** The synthesis session (branch `claude/wonderful-mayer-hfb7ft`) pooled every thread's graphs. Its 62 certificates, refereed on 2026-12-22, are packaged in [`../synthesis-graphs/`](../synthesis-graphs/). They change this package as follows. Every change is also recorded in the `note` column of `results.csv`.
- **One-vertex split (M1), 9 girth-6 rows reclassified NEW-STRONG → NEW-WEAK.** The rows are n = 65, 117, 118, 149, 150, 151, 185, 186 and 187. The referee found that each **follows from the one-vertex split (M1) without search**. Replace one point of PG(2,q) by k+1 points, and join them to that point's q+1 lines by a maximum C4-free bipartite graph H. The gain is Z(k+1,q+1) − (q+1), which is 6, 6, 9, 6, 9, 12, 6, 10 and 12. The resulting values 192, 462, 465, 663, 666, 669, 916, 920 and 922 are exactly ours. The proof is one line: a cycle through the new vertices uses a path between two old neighbours of the split point, which has length ≥ g − 2. `../synthesis-graphs/check_synthesis.py` (part D) rebuilds all nine graphs from PG(2,q) with no search. The split is elementary and is probably known, so these rows are now table corrections, like the cage deletions.
- **Girth 7, n = 76–81, reclassified NEW-STRONG → NOT-NEW and superseded.** The referee added vertices greedily to House of Graphs 57798, a published 4-regular girth-7 graph on 72 vertices (Eze, Jajcay, Jajcayová and Závacká). That ties our 155, 157 and 159 at n = 76–78, and beats our 161, 163 and 165 at n = 79–81 with 162, 165 and 168. The synthesis graphs give 156, 158, 160, 163, 165 and 168. Those are NEW-WEAK in `synthesis-graphs`, because they are additions to our n = 73 certificate or equal the HoG 57798 chain. **Rows n = 69–75 have not been rechecked against the Eze et al. (4,7)-graphs and should be before anyone quotes them.**
- **Girth 6, n = 120: 471 → 472.** The referee noticed that our own z(60;2) certificate (`certs/zarankiewicz-z2/z2_n60_e472.g6`, 60+60) is a 120-vertex girth-6 graph with 472 edges. The row now cites it. It stays NEW-STRONG: Marshall has 467, and the best derivation from published graphs is 470. The M1b caveat below applies to it.
- **Superseded by better synthesis graphs:**
  - girth 6: n = 190 (933 → 935) and n = 191 (937 → 938);
  - girth 8: n = 104 (211 → 213), 105 (213 → 215), 106 (216 → 217) and 114 (238 → 239);
  - z(95;2): 933 → 935.

  These rows keep their certificates and labels here. The better values and their labels are in `synthesis-graphs`.
- **Rows equal to the point-and-line split (M1b).** These rows are flagged, but their labels are unchanged:
  - z(n;2) at n = 59, 60, 75, 76 and 93;
  - girth 6 at n = 66 (195), 120 (472), 152 (673) and 188 (926).

  Each equals the M1b corollary (q+1)(q²+q+1) + (k+1)² for PG(2,q), q = 5, 7, 8, 9, which `check_synthesis.py` part E rebuilds. The referee found M1b correct but its novelty unclear (`../../RESULTS.md`, section 9). The NEW-STRONG rows among them (girth 6 n = 66, 120, 152, 188 and z(93;2)) would become NEW-WEAK if M1b turns up in print.
- **New sizes from the synthesis graphs, not in this package:** girth 6 at n = 189; girth 7 at n = 82–115, 117 and 122; girth 8 at n = 183, 184, 199 and 200; z(n;2) at n = 94 and 97. See `synthesis-graphs`.

**Second independent search (merged 2026-12-22).** A separate session ran its own girth-6 annealer and published 57 values for 65 ≤ n ≤ 192 (branch `claude/sweep-girth5-low`, `research/results/girth6/`, with its own checker and an independent re-check). We compared every one of them with this package: 48 equal our value, 8 are below it (n = 100, 101, 121, 122, 123, 169, 186, 192), and **one is above it: n = 152, 673 edges against our 672.** That graph is now the certificate for the n = 152 row, in `certs/girth6-merged/girth6_n152_e673.g6`; credit for it goes to the second search. It passes `check.py` and a separate BFS girth check (bipartite 75+77, girth exactly 6). We re-ran the referee's baselines at n = 152: PG(2,9) min-degree deletion 669, PG(2,8) plus 6 greedy vertices 669, the Gács–Héger 156-vertex 702-edge graph minus 4 vertices at most 702 − 36 + 3 = 669, the Damásdi–Héger–Szőnyi formulas 640, and 98₁₀ deletions at most 980 − 440 + ex(44) ≤ 652. Jacklinge12 (re-fetched 2026-12-22) has no girth-6 graph below n = 186. The row stays **NEW-STRONG**, now +5 over Marshall and +4 over the best derivation. The 672-edge graph is kept as `certs/main/girth6_n152_e672.g6` and still verified, but no row cites it. We note that our own z(76;2) certificate (`certs/zarankiewicz-z2/z2_n76_e673.g6`, 76+76) is also a 152-vertex girth-6 graph with 673 edges; we had not carried it over to the girth-6 table. The classification counts do not change.

**Competing claim that beats us: (8, 92).** Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede, arXiv:2511.07247v3 (Nov 2026), Table 6, give a 4-regular girth-8 graph on 90 vertices. Adding a 2-vertex path between two vertices at distance 5 gives **92 vertices and 183 edges**, more than our 182. That graph is included as `certs/competing/girth8_n92_e183_Exoo2026_n90_plus_P2.g6`, and the checker verifies it. The same 90-vertex graph plus greedy vertices ties our n = 93 and 94 values.

## How to verify

```
cd research/results/higher-girth && python3 check.py            # add --baseline98 to re-run the 98_10 baseline (~30 s)
```
`check.py` needs only the Python 3 standard library. It has its own graph6 decoder, exact BFS girth, bipartition and C4 tests. For each certificate it checks:
- the vertex count n;
- the edge count;
- that the graph is simple;
- that the girth is **exactly** g. For z(n;2) rows it instead checks a balanced n+n bipartition and the absence of 4-cycles.

It also:
- rebuilds the 98₁₀ configuration from its difference sets;
- checks every row of `results.csv` against its certificate.

`CHECK_OUTPUT.txt` is the output of `python3 check.py --baseline98`: **ALL PASS**. That covers 133/133 main, 12/12 addendum, 1/1 girth6-merged, 1/1 competing, 6/6 z2 and the 98₁₀ file, and 0 inconsistencies in the 153 rows of `results.csv`.

## Files

- `results.csv`: one row per value. Columns:
  - family, girth, n, value;
  - previous_best and its source;
  - Marshall 2011 lower and upper bounds;
  - trivial_baseline (see below);
  - classification, cert, note.

  The meaning of trivial_baseline depends on the rows:
  - main rows: the best induced subgraph of a classical host that our swap search found;
  - addendum rows: the 98₁₀ derivation;
  - z2 rows: the classical construction.
- `certs/main/girth{g}_n{n}_e{m}.g6`: the 133 main-sweep graphs (graph6, one line each).
- `certs/addendum-98-10/girth6_n{n}_e{m}.g6`: girth 6, n = 186–198.
- `certs/girth6-merged/girth6_n{n}_e{m}.g6`: girth-6 graphs taken from the second independent search, where it beats ours (only n = 152, 673 edges). `certs/main/girth6_n152_e672.g6` is our superseded graph.
- `certs/prior-graphs/configuration_98_10_bipartite_196.g6`: incidence graph of the published 98₁₀ configuration, as we rebuilt it.
- `certs/zarankiewicz-z2/z2_n{n}_e{m}.g6`: C4-free n+n bipartite graphs.
- `certs/competing/`: the competitor's (8,92) graph with 183 edges. **It is not ours.**
- `check.py`, `CHECK_OUTPUT.txt`: the checker and its output.

The search code, the logs and the raw prior-art downloads are on branch `claude/sweep-girth6`, under `research/results/higher-girth/{code,prior,verification}`. They are not copied here.

## Method

- **Search:** a girth-g simulated annealer (`gg.cpp` on that branch). It keeps, for every pair of vertices, the number of paths of length 1..g−2 between them. Adding the edge pq is legal exactly when that count is 0.
  - The move picks a pair joined by 1–2 short paths, deletes edges on those paths, adds pq, then fills greedily.
  - Acceptance is simulated annealing on the edge count, with a tabu list.
- **Driver:** chains over n. Going down, it deletes a minimum-degree vertex; going up, it adds an isolated vertex. It re-optimises after each step.
- **Seeds:**
  - published graphs (Afzaly–McKay, House of Graphs);
  - PG(2,q) and W(q) incidence graphs;
  - the O'Keefe–Wong (7,6)-cage;
  - for the addendum, deletions from 98₁₀ and the Jacklinge12 graphs.
- **Run time:** about 2 hours on 4 cores for the main sweep, and 15 minutes for the addendum.
- **Baselines:** `induced.cpp` computed the best induced subgraph on n vertices of each classical host: PG(2,q) for q = 5, 7, 8, 9, 11; the (7,6)-cage; W(3); W(4); the (4,7)-cage; and the 152-vertex (5,7)-graph.
- **Central referee:** classified the 133 main rows against Marshall 2011, Afzaly–McKay, House of Graphs, the Kulak/Exoo spectra of small regular graphs (arXiv:2511.07247, arXiv:2503.06466), Gács–Héger 2008, Damásdi–Héger–Szőnyi 2013, the Jacklinge12 repositories and OEIS. It also tested the trivial derivations listed in `results.csv`.

## Results

The `previous best` column gives the best value we found published before this work; for NOT-NEW rows it is the value that ties or beats ours.

### A. NEW-STRONG (31 rows: 27 from the central referee, 4 from the n = 186–192 addendum)

Updated 2026-12-22: nine girth-6 rows moved to B (they follow from the one-vertex split M1), and girth 7 n = 76–81 moved to C.

| g | n | value | previous best | source of previous best | classification | best derivation checked / note |
|---|---|---|---|---|---|---|
| 6 | 66 | 195 | 193 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 190; near miss 194 (Afzaly-McKay c345_n64e189 + 2 greedy vertices); equals the M1b split of PG(2,5), k=2 (NEW-STRONG only while M1b is unpublished) |
| 6 | 67 | 198 | 195 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 194; near miss 197 (Afzaly-McKay c345_n64e189 + 3 greedy vertices) |
| 6 | 68 | 204 | 199 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 199 |
| 6 | 69 | 208 | 204 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 204 |
| 6 | 70 | 213 | 208 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 209 |
| 6 | 71 | 216 | 212 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 213 |
| 6 | 72 | 221 | 217 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 218 |
| 6 | 73 | 224 | 222 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 222 |
| 6 | 74 | 228 | 227 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 227 |
| 6 | 119 | 468 | 465 | Marshall 2011, Table B.2 | NEW-STRONG | cage deletion 464 |
| 6 | 120 | 472 | 467 | Marshall 2011, Table B.2 | NEW-STRONG | was 471; raised 2026-12-22 using our own z(60;2) graph `certs/zarankiewicz-z2/z2_n60_e472.g6`; cage deletion 470; equals the M1b split of PG(2,7), k=3 (NEW-STRONG only while M1b is unpublished) |
| 6 | 152 | 673 | 668 | Marshall 2011, Table B.2 | NEW-STRONG | value from the second independent search (`certs/girth6-merged/`), replacing our 672; best derivation 669 (PG(2,9) deletion; PG(2,8) + 6 greedy vertices; Gács–Héger 156/702 minus 4 vertices); equals the M1b split of PG(2,8), k=3 (NEW-STRONG only while M1b is unpublished) |
| 7 | 69 | 139 | 138 | Marshall 2011, Table B.3 | NEW-STRONG | cage deletion 130; near miss 138 ((4,7)-cage HoG51036 +2) |
| 7 | 70 | 141 | 140 | Marshall 2011, Table B.3 | NEW-STRONG | cage deletion 133; near miss 140 (HoG57797 (4,7)-graph on 70) |
| 7 | 71 | 144 | 143 | Marshall 2011, Table B.3 | NEW-STRONG | cage deletion 133; near miss 143 (HoG57796 +3) |
| 7 | 73 | 149 | 148 | Marshall 2011, Table B.3 | NEW-STRONG | cage deletion 138 |
| 7 | 74 | 151 | 150 | Marshall 2011, Table B.3 | NEW-STRONG | cage deletion 142 |
| 7 | 75 | 153 | 152 | Marshall 2011, Table B.3 | NEW-WEAK | House of Graphs 51036 or 57796 plus greedy additions: 153 |
| 8 | 95 | 190 | 187 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 185 |
| 8 | 97 | 195 | 191 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 191; near miss 194 (HoG50946 (4,8)-graph on 96 +1) |
| 8 | 98 | 198 | 193 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 194 |
| 8 | 99 | 201 | 196 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 197 |
| 8 | 100 | 204 | 200 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 200 |
| 8 | 101 | 208 | 201 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 202 |
| 8 | 102 | 209 | 202 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 205 |
| 8 | 103 | 211 | 204 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 208 |
| 8 | 110 | 228 | 224 | Marshall 2011, Table B.4 | NEW-STRONG | cage deletion 227 |
| 6 | 188 | 926 | 925 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-STRONG | thin margin: +1 over Jacklinge12; 98_10 deletion at most 909; equals the M1b split of PG(2,9), k=3 (NEW-STRONG only while M1b is unpublished) |
| 6 | 190 | 933 | 932 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-STRONG | thin margin: +1 over Jacklinge12; 98_10 deletion at most 926; **superseded** by 935 (`../synthesis-graphs/`, M1b) |
| 6 | 191 | 937 | 936 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-STRONG | thin margin: +1 over Jacklinge12; 98_10 deletion at most 934; **superseded** by 938 (`../synthesis-graphs/`) |
| 6 | 192 | 944 | 940 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-STRONG | thin margin: +1 over the 98_10 deletion bound 943 (not stated in print); +4 over Jacklinge12 |

### B. NEW-WEAK (91 rows): beat the published tables, but equal a plain deletion from (or addition to) a classical cage, or a one-vertex split (M1) of one

| g | n | value | previous best | source of previous best | classification | what the value equals |
|---|---|---|---|---|---|---|
| 6 | 65 | 192 | 191 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,5) replaced by 4 points (gain 6); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 185; near miss 191 (Afzaly-McKay c345_n64e189 + 1 greedy vertex)) |
| 6 | 76 | 238 | 237 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the (7,6)-cage (O'Keefe-Wong) |
| 6 | 93 | 326 | 325 | Marshall 2011, Table B.2 | NEW-WEAK | (7,6)-cage (O'Keefe-Wong, HoG 35500) + greedy vertex additions |
| 6 | 94 | 330 | 329 | Marshall 2011, Table B.2 | NEW-WEAK | (7,6)-cage (O'Keefe-Wong, HoG 35500) + greedy vertex additions |
| 6 | 96 | 340 | 339 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 97 | 346 | 344 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 98 | 352 | 350 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 99 | 358 | 356 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 100 | 364 | 362 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 101 | 370 | 368 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 102 | 376 | 375 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 103 | 382 | 381 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,7) incidence graph |
| 6 | 117 | 462 | 461 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,7) replaced by 4 points (gain 6); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 451; near miss 461 (PG(2,7) HoG58100 + 3 vertices)) |
| 6 | 118 | 465 | 463 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,7) replaced by 5 points (gain 9); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 457) |
| 6 | 121 | 476 | 469 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 122 | 483 | 475 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 123 | 490 | 482 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 124 | 496 | 489 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 125 | 503 | 496 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 126 | 510 | 504 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 127 | 516 | 511 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 128 | 523 | 519 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 129 | 530 | 526 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 130 | 537 | 534 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 131 | 544 | 541 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 132 | 552 | 549 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 133 | 558 | 556 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 134 | 565 | 564 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 135 | 572 | 571 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,8) incidence graph |
| 6 | 149 | 663 | 662 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,8) replaced by 4 points (gain 6); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 646; near miss 662 (PG(2,8) HoG58118 + 3)) |
| 6 | 150 | 666 | 664 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,8) replaced by 5 points (gain 9); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 653) |
| 6 | 151 | 669 | 666 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,8) replaced by 6 points (gain 12); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 660) |
| 6 | 157 | 708 | 695 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 158 | 715 | 703 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 159 | 722 | 711 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 160 | 729 | 720 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 161 | 736 | 728 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 162 | 744 | 737 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 163 | 751 | 745 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 164 | 759 | 754 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 165 | 766 | 762 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 166 | 774 | 771 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 167 | 782 | 779 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 168 | 790 | 788 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 169 | 798 | 796 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 170 | 806 | 805 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 171 | 814 | 813 | Marshall 2011, Table B.2 | NEW-WEAK | best vertex deletion from the PG(2,9) incidence graph |
| 6 | 185 | 916 | 915 | Marshall 2011, Table B.2 | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,9) replaced by 4 points (gain 6); was NEW-STRONG until 2026-12-22 (earlier note: cage deletion 858; near miss 915 (PG(2,9)+3; also Jacklinge 186/918 minus a degree-3 vertex)) |
| 6 | 186 | 920 | 918 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,9) replaced by 5 points (gain 10); was NEW-STRONG until 2026-12-22 (earlier note: thin margin: +2 over Jacklinge12; 98_10 deletion gives at most 892) |
| 6 | 187 | 922 | 921 | Jacklinge12/high-girth-records (self-published GitHub 2026-12-01) | NEW-WEAK | follows from the one-vertex split (M1) without search: a point of PG(2,9) replaced by 6 points (gain 12); was NEW-STRONG until 2026-12-22 (earlier note: thin margin: +1 over Jacklinge12; 98_10 deletion at most 900) |
| 8 | 104 | 211 | 206 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph; **superseded** by 213 (`../synthesis-graphs/`) |
| 8 | 105 | 213 | 209 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph; **superseded** by 215 (`../synthesis-graphs/`) |
| 8 | 106 | 216 | 212 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph; **superseded** by 217 (`../synthesis-graphs/`) |
| 8 | 107 | 219 | 215 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 108 | 222 | 218 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 109 | 224 | 221 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 111 | 230 | 227 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 112 | 233 | 230 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 113 | 236 | 233 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 114 | 238 | 236 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph; **superseded** by 239 (`../synthesis-graphs/`) |
| 8 | 115 | 241 | 239 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 116 | 244 | 242 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 117 | 247 | 245 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 118 | 250 | 248 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 119 | 253 | 252 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 128 | 280 | 278 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 129 | 283 | 281 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 130 | 286 | 284 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 131 | 289 | 287 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 132 | 293 | 290 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 133 | 296 | 293 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 134 | 299 | 296 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 135 | 302 | 299 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 136 | 306 | 302 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 137 | 309 | 306 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 138 | 312 | 309 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 139 | 316 | 312 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 140 | 320 | 316 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 141 | 322 | 319 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 142 | 325 | 322 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 143 | 328 | 325 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 144 | 331 | 328 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 145 | 334 | 332 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 146 | 337 | 335 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 147 | 340 | 338 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 148 | 344 | 342 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 149 | 347 | 345 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 150 | 350 | 348 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 151 | 354 | 352 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 154 | 364 | 363 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |
| 8 | 155 | 368 | 367 | Marshall 2011, Table B.4 | NEW-WEAK | best vertex deletion from the W(4) = GQ(4,4) incidence graph |

### Addendum: girth 6, n = 186–198, and the configuration 98₁₀

The symmetric configuration 98₁₀ was published by Funk, Labbate and Napolitano (Discrete Math. 309 (2009) 741–747, Thm 1.1) and is listed in Davydov et al., arXiv:1312.3837, Table 7.1. Its incidence graph is 10-regular and bipartite on 196 vertices, with 980 edges and girth 6. Neither Marshall's Table B.2 nor the Jacklinge12 repository used it. `check.py` rebuilds it independently from difference sets over Z₇². Point (a,i) lies on line (b,j) iff a − b ∈ D_ij, where:
- D00 = {(x, x²)}
- D01 = {(0,0), (0,1), (0,3)}
- D10 = {(0,2), (0,3), (0,5)}
- D11 = {(x, 6x²)}

The checker confirms that the result is 10-regular with girth 6.

**n = 193–198 (NOT-NEW, table corrections).** These values follow directly from 98₁₀, either by deleting k ≤ 3 vertices or by greedily adding 1–2 vertices. Our greedy baseline reproduces every one of them: 952, 961, 970, 980, 982, 985. They are listed in section C. They correct Marshall's table (937, 946, 954, 963, 972, 981) and the Jacklinge12 values at n = 193 and 194 (945, 950). They are not new constructions.

**n = 186–192 (own prior-art check for this package).** We compared each value with three sources.

1. *98₁₀ derivations.* Deleting k vertices from any 10-regular girth-6 graph on 196 vertices leaves at most 980 − 10k + ex(k; {C3,C4,C5}) edges. That bound is 892, 900, 909, 917, 926, 934 and 943 for n = 186…192, and the deletion search reaches it at every n (`check.py --baseline98`, which also tries greedy edge fills). We also tried deleting k + j vertices for j = 1–3 and then re-adding j vertices, each joined greedily to vertices pairwise at distance ≥ 4, followed by an edge fill. This never beat the plain deletion bound.
2. *Jacklinge12/high-girth-records.* This is a self-published GitHub repository, commit 0a855fe of 2026-12-01; we fetched `girth6/graphs_girth6.txt` again from raw.githubusercontent.com on 2026-12-22. Its girth-6 range is n = 186–194, with 918, 921, 925, 929, 932, 936, 940, 945 and 950 edges. We decoded and checked every graph: girth exactly 6 and the stated edge count. We also tested the trivial n±1 moves:
   - J(n+1) minus a minimum-degree vertex gives 918, 921, 925, 929, 932, 936 and 940 for n = 186–192;
   - J(n−1) plus a greedy vertex and an edge fill gives 921, 925, 927, 932, 935 and 939 for n = 187–192.
3. *House of Graphs.* We queried the live API on 2026-12-22 for girth exactly 6 with 183 ≤ n ≤ 198. It returned 233 graphs. Every one of them is cubic, except the 192-vertex, 576-edge Berman 96₆ graph. The PG(2,9) incidence graph (n = 182) is outside that range.

Marshall's upper bounds (932, 939, 947, 970, 977, 985) are not contradicted. **Our values beat all three sources at n = 186, 187, 188, 190, 191 and 192, so we first classified them NEW-STRONG.** On 2026-12-22, n = 186 and 187 became NEW-WEAK, because they follow from the one-vertex split (M1) of PG(2,9) without search. n = 190 and 191 are superseded by the synthesis graphs (935 and 938). The margins were thin:
- +2, +1, +1, +1, +1 and +4 over the self-published Jacklinge12 values;
- only +1 over the 98₁₀ deletion bound at n = 192 (944 against 943).

At **n = 189** we have nothing better than Jacklinge12's 929. Their value stands.


### C. NOT-NEW: independent certificates only (23 rows)

**These rows are not new results.** Each value ties a published value, ties a trivial derivation of a published graph, or loses to one: (8, 92) is **BEATEN**. The certificates here are independent constructions, kept only so the table is complete and as cross-checks.

| g | n | value | previous best | source of previous best | classification | why it is not new |
|---|---|---|---|---|---|---|
| 6 | 153 | 677 | 677 | derivation: Gacs-Heger 2008 156-vertex 702-edge graph minus a connected vertex set | NOT-NEW | ties a trivial derivation of a published graph |
| 6 | 154 | 685 | 685 | derivation: Gacs-Heger 2008 156-vertex 702-edge graph minus a connected vertex set | NOT-NEW | ties a trivial derivation of a published graph |
| 6 | 155 | 693 | 693 | derivation: Gacs-Heger 2008 156-vertex 702-edge graph minus a connected vertex set | NOT-NEW | ties a trivial derivation of a published graph |
| 6 | 156 | 702 | 702 | Gacs-Heger 2008 (PG(2,9) minus a Baer subplane); Damasdi-Heger-Szonyi 2013 Prop 3.33 | NOT-NEW | ties a published value |
| 7 | 76 | 155 | 155 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | ties a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 156 (`../synthesis-graphs/`) |
| 7 | 77 | 157 | 157 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | ties a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 158 (`../synthesis-graphs/`) |
| 7 | 78 | 159 | 159 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | ties a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 160 (`../synthesis-graphs/`) |
| 7 | 79 | 161 | 162 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | BEATEN by a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 163 (`../synthesis-graphs/`) |
| 7 | 80 | 163 | 165 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | BEATEN by a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 165 (`../synthesis-graphs/`) |
| 7 | 81 | 165 | 168 | derivation: House of Graphs 57798 (Eze-Jajcay-Jajcayova-Zavacka (4,7)-graph on 72 vertices) + greedy vertex additions (referee 2026-12-22) | NOT-NEW | BEATEN by a trivial derivation of a published graph; was NEW-STRONG until 2026-12-22; superseded by 168 (`../synthesis-graphs/`) |
| 8 | 64 | 115 | 115 | Afzaly-McKay data page, b46_n64e115.maybe | NOT-NEW | ties a published value |
| 8 | 65 | 118 | 118 | derivation: Afzaly-McKay b46_n64e115 + 1 vertex | NOT-NEW | ties a trivial derivation of a published graph |
| 8 | 92 | 182 | 183 | Exoo-Goedgebeur-Jooken-Stubbe-Van den Eede arXiv:2511.07247v3 (4,8)-graph on 90 vertices + 2-vertex path | NOT-NEW | BEATEN: competing value 183 > ours |
| 8 | 93 | 185 | 185 | derivation: same Exoo et al. 2026 90-vertex (4,8)-graph + 3 greedy vertices | NOT-NEW | ties a trivial derivation of a published graph |
| 8 | 94 | 187 | 187 | derivation: same Exoo et al. 2026 90-vertex (4,8)-graph + 4 greedy vertices | NOT-NEW | ties a trivial derivation of a published graph |
| 8 | 96 | 192 | 192 | House of Graphs 50946 (4-regular girth 8); Eze-Jajcay-Jajcayova-Zavacka arXiv:2503.06466 | NOT-NEW | ties a published value |
| 8 | 152 | 357 | 357 | Jacklinge12/high-girth-records girth8 README (value stated, graph not published) | NOT-NEW | ties a published value |
| 6 | 193 | 952 | 952 | derivation: 98_10 configuration (Funk-Labbate-Napolitano 2009) minus a 3-vertex path | NOT-NEW | table correction: Marshall 2011 has 937 and Jacklinge12 has 945 |
| 6 | 194 | 961 | 961 | derivation: 98_10 configuration (Funk-Labbate-Napolitano 2009) minus an edge's 2 ends | NOT-NEW | table correction: Marshall 2011 has 946 and Jacklinge12 has 950 |
| 6 | 195 | 970 | 970 | derivation: 98_10 configuration (Funk-Labbate-Napolitano 2009) minus 1 vertex | NOT-NEW | table correction: Marshall 2011 has 954 |
| 6 | 196 | 980 | 980 | 98_10 configuration (Funk-Labbate-Napolitano 2009) incidence graph | NOT-NEW | table correction: Marshall 2011 has 963 |
| 6 | 197 | 982 | 982 | derivation: 98_10 configuration + 1 vertex joined to 2 non-collinear points | NOT-NEW | table correction: Marshall 2011 has 972 |
| 6 | 198 | 985 | 985 | derivation: 98_10 configuration + 2 vertices (greedy addition + edge fill reaches 985) | NOT-NEW | table correction: Marshall 2011 has 981 |

### D. Subsection: Zarankiewicz numbers z(n;2)

The certificates come from the companion run, `research/results/zarankiewicz-z2` on the same branch, and are re-verified here: balanced n+n bipartition, no 4-cycle, and the stated number of ones.
- **Prior art.** Exact values are known for n ≤ 32. For n = 33–40, Leaps in Bounds (Dec 2026) holds certificates that this run only matched; we do not claim those n. For n > 40 there is no table. Dybizbański–Dzido–Radziszowski 2013 give exact values only at n = q²+q+1−h for h ≤ 3.
- **Only n = 93 beats a published value:** 919 against the 918 of Jacklinge12's 93+93 girth-6 graph.
- **n = 59, 60, 75, 76 and 95 are first explicit values.** Nothing is published to compare against, so we classify them NEW-WEAK. They beat our classical baselines by 2–4.
- **n = 96 was found while packaging.** The girth-6 certificate `girth6_n192_e944.g6` is bipartite 96+96, so z(96;2) ≥ 944. This is 4 more than Jacklinge12's 96+96 graph (940) and 1 more than deleting 2 points and 2 lines from 98₁₀ (at most 980 − 40 + 3 = 943).
- **What the z2 run itself withdrew.** It first claimed n = 96, 98, 99 and 100 and withdrew them because of 98₁₀. Its value 942 at n = 96 is superseded by the 944 above.
- **Other balanced girth-6 certificates are not claimed.** The n = 194, 196 and 198 graphs give z(97) ≥ 961, z(98) ≥ 980 and z(99) ≥ 985, but these are 98₁₀ derivations.

These z2 rows were **not** part of the central referee's 133-row classification; the labels below are ours.

**Update 2026-12-22.**
- z(95;2) is superseded by **935**, the M1b point-and-line split of PG(2,9) with k = 4. That value is NEW-STRONG in [`../synthesis-graphs/`](../synthesis-graphs/).
- z(94;2) ≥ 926 is new there as well. It is NEW-WEAK, and it is also the M1b value for k = 3.
- The values at n = 59, 60, 75, 76 and 93 (465, 472, 666, 673 and 919) are exactly the M1b corollary values (q+1)(q²+q+1) + (k+1)² for q = 7, 7, 8, 8, 9 and k = 2, 3, 2, 3, 2. No search is needed for them. They were rebuilt independently by the synthesis referee and by `../synthesis-graphs/check_synthesis.py` part E.
- The four NEW-WEAK rows keep their label.
- z(93;2) stays NEW-STRONG only while M1b is unpublished (`../../RESULTS.md`, section 9).

| n | value (ones) | previous best | source of previous best | classification | note |
|---|---|---|---|---|---|
| 59 | 465 | - | none published | NEW-WEAK | first explicit value (no table exists for n>40); +2 over classical baseline (PG(2,7) + rows/cols); a 59_8 configuration (existence open) would give 472 (certificate `certs/zarankiewicz-z2/z2_n59_e465.g6`) |
| 60 | 472 | - | none published | NEW-WEAK | first explicit value; +2 over best PG(2,8) deletion found but PG(2,8) minus 13 points and 13 lines is NOT excluded from reaching 472 (certificate `certs/zarankiewicz-z2/z2_n60_e472.g6`) |
| 75 | 666 | - | none published | NEW-WEAK | first explicit value; +2 over classical baseline (PG(2,8) + rows/cols; <=664 proven for that construction); a 75_9 configuration (existence open) would give 675 (certificate `certs/zarankiewicz-z2/z2_n75_e666.g6`) |
| 76 | 673 | - | none published | NEW-WEAK | first explicit value; +4 over classical baseline (PG(2,9) minus 15+15); a 76_9 configuration (existence open) would give 684 (certificate `certs/zarankiewicz-z2/z2_n76_e673.g6`) |
| 93 | 919 | 918 | Jacklinge12/high-girth-records girth6 n=186 graph (bipartite 93+93; self-published 2026-12-01) | NEW-STRONG | thin margin: +1 over a self-published value; a 93_10 configuration (existence open) would give 930 (certificate `certs/zarankiewicz-z2/z2_n93_e919.g6`) |
| 95 | 933 | - | none published | NEW-WEAK | **superseded** by 935 (M1b, `../synthesis-graphs/`); first explicit value; +3 over Jacklinge12 95+94 graph extended to 95+95 (930); a 95_10 configuration (existence open) would give 950; the girth-6 n=190 certificate (95+95) also has 933 (certificate `certs/zarankiewicz-z2/z2_n95_e933.g6`) |
| 96 | 944 | 940 | Jacklinge12/high-girth-records girth6 n=192 graph (bipartite 96+96) | NEW-STRONG | observation made while packaging: the girth-6 n=192 certificate is bipartite 96+96; thin margin +1 over 98_10 minus 2 points and 2 lines (943) (certificate `certs/addendum-98-10/girth6_n192_e944.g6`) |

## Caveats

- **Lower bounds only.** The prior-art search was wide but cannot be exhaustive. A value equal to a simple deletion from a known cage (NEW-WEAK) may be written down somewhere we did not look, such as a thesis, a conference talk or an unindexed table.
- **Thin margins.** Most NEW-STRONG gains are +1 to +3. The girth-7 gains are all +1, and the six remaining girth-7 NEW-STRONG rows (n = 69–75) have not been rechecked against greedy additions to the Eze et al. (4,7)-graphs (House of Graphs 57796–57798), which overturned n = 76–81.
- **Recheck of girth 7, n = 69–75 (done 2026-12-22, after the line above was written).** Randomised deletions and additions starting from House of Graphs 51036, 57796, 57797 and 57798 reach 138, 140, 143, 148, 150 and 153 at n = 69, 70, 71, 73, 74 and 75. So n = 75 is NEW-WEAK, and the other five rows stay NEW-STRONG with margin +1. Code: `recheck-girth7/`.
- **Split constructions.** Nine girth-6 rows follow from the one-vertex split M1, and several others equal the point-and-line split M1b. See the update above.
- **Configurations of unknown existence.** For n = 186–192, a 93₁₀ to 96₁₀ configuration would give a 10-regular girth-6 graph with 930–960 edges, beating our value at that n. Davydov et al. (Table 7.1) list such configurations only as non-cyclic, with existence otherwise unknown. For the same reason, configurations 59₈, 60₈, 75₉, 76₉, 93₁₀ and 95₁₀ would beat the z(n;2) values at n = 59, 60, 75, 76, 93 and 95 (472, 480, 675, 684, 930 and 950).
- **z(60;2) is not settled against PG(2,8).** Deleting 13 points and 13 lines from PG(2,8) could still reach 472 if 49 incidences exist among the deleted sets. The best we found is 47.
- **Baselines are heuristic.** Cage-deletion and greedy-addition baselines come from randomized searches and are not proven optimal. The exception is the closed-form bound 980 − 10k + ex(k) for deletions from a 10-regular host.
- **Self-published competitors.** The Jacklinge12 repositories and the (8,152) README value are self-published and unrefereed. We verified their graphs but treated them as prior art regardless.
- **Recent competitor.** Exoo et al. arXiv:2511.07247 is v3 of November 2026. Its 90-vertex (4,8)-graph beats our (8, 92) and ties our (8, 93–94).

## Credit to prior work and competing claims

- **Exact data:**
  - B. D. McKay and M. Afzaly, *Extremal graphs and Turán numbers*: data page and graph files (c345, c3456, c34567, b46).
  - E. Abajo and A. Diánez, DAM 158 (2010).
  - E. Abajo, C. Balbuena and A. Diánez, DAM 158 (2010).
- **Synthesis session** (branch `claude/wonderful-mayer-hfb7ft`) and its referee, 2026-12-22. The synthesis session found the split constructions M1 and M1b and the better graphs now in `../synthesis-graphs/`. The referee found the HoG 57798 chains and the n = 120 value of 472.
- **Second independent search:** the girth-6 sweep on branch `claude/sweep-girth5-low` (`research/results/girth6/`). It found the n = 152 graph with 673 edges used here, and independently reproduced 48 of our other girth-6 values.
- **Compiled lower-bound tables:** K. Marshall, PhD thesis, University of Newcastle, 2011, Tables B.2–B.4.
- **Constructions used or tied:**
  - A. Gács and T. Héger, 2008: PG(2,q) minus a Baer subplane;
  - Z. Damásdi, T. Héger and T. Szőnyi, 2013;
  - M. Funk, D. Labbate and V. Napolitano, Discrete Math. 309 (2009): the 98₁₀ configuration;
  - A. A. Davydov, G. Faina, M. Giulietti, S. Marcugini and F. Pambianco, arXiv:1312.3837;
  - the O'Keefe–Wong (7,6)-cage;
  - generalized quadrangles W(q).
- **Graph databases:**
  - House of Graphs: ids 35500, 50946, 50947, 51036, 57796–57798, 58100, 58118 and 58119;
  - A. E. Brouwer's cage pages;
  - the AGT-Kulak smallRegGirthGraphs spectra.
- **Competing and related 2026 work:**
  - G. Exoo, J. Goedgebeur, J. Jooken, L. Stubbe and Van den Eede, arXiv:2511.07247v3. Their graph **beats our (8, 92)**.
  - Eze, Jajcay, Jajcayová and Zavacká, arXiv:2503.06466. Their (4,8)-graph on 96 vertices ties our (8, 96).
  - GitHub **Jacklinge12/high-girth-records**: girth 6 for n = 186–194, girth 8 for n = 177–200, and the README value (8, 152) = 357. Our girth-6 values for n = 186–188 and 190–192 beat it by 1–4; its value at n = 189 stands.
  - GitHub **Jacklinge12/girth7-records**: girth 7 for n = 57–63 and 86–293. It does not overlap our girth-7 rows (n = 69–81).
  - Leaps in Bounds: z(n;2) for n ≤ 40 and cage records. We did not improve any of them.
