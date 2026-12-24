# Referee report: claimed upper bounds for bi-regular cages n({4,m};7)

Referee: independent agent, 2026-12-22 (UTC). **Revision 2** re-checks the updated certificates: {4,9} is now 150 instead of 151, {4,13} is now 217 instead of 218, {4,11} is unchanged at 185, and {4,7} has moved to `certs/not_new/`. I wrote the checker from scratch and did not read
`research/results/biregular-cages/code/` or any scratchpad tools.

## Verdict

| Triple | Claimed | GJV arXiv:2411.17351v2 | Live record (Jacklinge12, 2026-12-01) | Certificate | Class | Reason |
|---|---|---|---|---|---|---|
| ({4,7};7)  | 126 (`certs/not_new/`) | 142 | **115** | valid | **NOT-NEW** | The graph is valid, but 126 > 115. The public GitHub record already beats it. |
| ({4,9};7)  | 150 | 191 | 153 | valid | **NEW-WEAK** | Valid. It beats the live record by 3, which is small, and that record is an unrefereed AI-found GitHub repo three weeks old. |
| ({4,11};7) | 185 | 242 | 193 | valid | **NEW-STRONG** | Valid. It beats the live record by 8 and GJV by 57. No better value was found anywhere. |
| ({4,13};7) | 217 | 268 | 235 | valid | **NEW-STRONG** | Valid. It beats the live record by 18 and GJV by 51. No better value was found anywhere. |

Lower bounds from the GJV tables (Moore bound): 92, 118, 144, 170. When m is odd, parity adds 1 to each of these:
the order is 1+13m and the degree sum is 53m, which is odd. None of the claims is anywhere near a lower bound,
so all of them are upper bounds only.

## 1. Certificate verification

Checker: `research/results/biregular-cages/referee_checker.py`, which uses only the standard library, plus networkx 3.7
as an optional cross-check. For each file it does the following:
- It decodes graph6 itself, rejecting bad characters, a wrong byte length and nonzero padding bits. It also checks
  that its own decoding equals `networkx.from_graph6_bytes` edge for edge.
- It checks for one graph per file and a simple graph (no loops and no repeated edges), and that the order matches the filename.
- It counts vertices of each degree and requires the degree set to be exactly {r,m}, with both degrees present.
- It computes girth three independent ways, all exact with no cap:
  1. BFS from every vertex, taking the minimum of d(u)+d(w)+1 over non-tree edges. A root is pruned only when no
     shorter cycle can still be found from it.
  2. Edge deletion: girth = 1 + min over edges uv of dist_{G-uv}(u,v).
  3. `networkx.girth`.
- It reports connectivity, with its own DFS and with `networkx.is_connected`.

Sanity tests of the checker: the Petersen graph, with the file named as if it were a {3,4} graph, is correctly
rejected because its degree set is {3}. The Heawood graph plus one chord, with degrees {3,4} and girth 4, is accepted
under its correct name and rejected when the name claims g=5. As an independent control, I also checked the
Jacklinge12 graphs: all 7 are valid at the orders they claim.

SHA-256 of the certificate files:
```
9fed56b923e19c345cd85993a2b51cbd679467ccc24d899bc37abe4083a2dd67  certs/r4_m9_g7_n150.g6
ad05a47eb7d182e26d93644ec6c4a2e6874c9cd3df52fe69551f123f8b2e7ff0  certs/r4_m11_g7_n185.g6
7ed0a91bf68b86919f95ce4c1afb550490cdad36aa09862af060b478fcec7e37  certs/r4_m13_g7_n217.g6
ab32059c56d7354afedbeaa21d4fa120fda6cfad75f56bf9bae094a3f8714e91  certs/not_new/r4_m7_g7_n126.g6
```

Full checker output (`python3 -I referee_checker.py certs certs/not_new`, exit code 0):
```
== r4_m11_g7_n185.g6
  graphs in file: 1
  order n = 185 (filename 185) -> OK
  edges = 377; simple: OK
  degree counts: {4: 183, 11: 2}
  degree set == {4,11} with both present: OK
  girth (BFS all roots)   = 7
  girth (edge deletion)   = 7
  networkx graph6 decoder agrees with own decoder: True
  girth (networkx.girth)  = 7  [networkx 3.7]
  networkx: connected=True, degree set=[4, 11], selfloops=0
  girth == 7: OK
  connected components = 1 (connected)
  VERDICT: VALID for n({4,11};7) <= 185
== r4_m13_g7_n217.g6
  graphs in file: 1
  order n = 217 (filename 217) -> OK
  edges = 443; simple: OK
  degree counts: {4: 215, 13: 2}
  degree set == {4,13} with both present: OK
  girth (BFS all roots)   = 7
  girth (edge deletion)   = 7
  networkx graph6 decoder agrees with own decoder: True
  girth (networkx.girth)  = 7  [networkx 3.7]
  networkx: connected=True, degree set=[4, 13], selfloops=0
  girth == 7: OK
  connected components = 1 (connected)
  VERDICT: VALID for n({4,13};7) <= 217
== r4_m9_g7_n150.g6
  graphs in file: 1
  order n = 150 (filename 150) -> OK
  edges = 305; simple: OK
  degree counts: {4: 148, 9: 2}
  degree set == {4,9} with both present: OK
  girth (BFS all roots)   = 7
  girth (edge deletion)   = 7
  networkx graph6 decoder agrees with own decoder: True
  girth (networkx.girth)  = 7  [networkx 3.7]
  networkx: connected=True, degree set=[4, 9], selfloops=0
  girth == 7: OK
  connected components = 1 (connected)
  VERDICT: VALID for n({4,9};7) <= 150
== r4_m7_g7_n126.g6
  graphs in file: 1
  order n = 126 (filename 126) -> OK
  edges = 255; simple: OK
  degree counts: {4: 124, 7: 2}
  degree set == {4,7} with both present: OK
  girth (BFS all roots)   = 7
  girth (edge deletion)   = 7
  networkx graph6 decoder agrees with own decoder: True
  girth (networkx.girth)  = 7  [networkx 3.7]
  networkx: connected=True, degree set=[4, 7], selfloops=0
  girth == 7: OK
  connected components = 1 (connected)
  VERDICT: VALID for n({4,7};7) <= 126
```

Every graph has exactly two vertices of degree m (the hubs). The other vertices all have degree 4. Every graph is connected.

## 2. Prior-art check (PLAYBOOK §4)

- **GJV paper, arXiv:2411.17351.** The latest version is v2, dated 2026-11-29. I downloaded the v2 source. Its
  `tables.tex` is still dated Nov 2024. In Table "r=4, m from 5 till 10/10 till 13", the g=7 upper bounds are:
  {4,7}: 142 (Th. 2.1 of monotoDn-cages); {4,9}: 200→191 (their Th. genUpperBound); {4,11}: 242 (Constr. odd);
  {4,13}: 268. Nothing in the v2 main text updates these numbers. For comparison, the Moore bound is attained
  for even m: {4,8}:105, {4,10}:131, {4,12}:157 (Exoo–Jajcay).
- **Authors' data repo, github.com/tiboat/biregGirthGraphs.** The last commit is 2024-11-14. `regToBireg/found_graphs`
  has r4_m9_g7_n194 and r4_m11_g7_n242. It has no {4,7} or {4,13} files at g=7, and nothing better than the paper.
- **github.com/Jacklinge12/bireg-cages-records.** I cloned it. It has a single commit, 8b4bf14, dated 2026-12-01,
  and `git ls-remote` shows only `main`. Its values are {4,5}:89, {4,7}:115, {4,9}:153, {4,11}:193, {4,13}:235,
  {5,6}:159 and {5,7}:266. My checker confirmed all 7 graphs. There are no commits after 2026-12-01, and no forks
  turned up in search. I re-checked on 2026-12-22 for revision 2 (`git fetch` and `ls-remote`): HEAD is still 8b4bf14.
  GitHub search for "bi-regular cages" and "biregular cage" still finds only this repo, and GJV is still at v2. The forks API endpoint was not accessible from this session.
- **GitHub repository search.** Queries: 'biregular cage', 'bi-regular cages', 'biregular girth', 'bireg cages',
  'biregular cages', 'bi-regular cage', 'semiregular cage', 'cage girth', 'biregular graph girth'. The only
  relevant hit is Jacklinge12. Other hits were unrelated: Samuel-Tucker (union-closed hypergraphs);
  ramuza0113-sketch/cage-problem-lean4 and AGT-Kulak/smallRegGirthGraphs (regular cages, which I cloned and grepped,
  with no bi-regular content); arhancanli (regular (8,7)). Code search for "bi-regular cage" and "2411.17351"
  found only tiboat/biregGirthGraphs and arXiv RSS dumps.
- **arXiv search via export API, sorted by date.** Queries: biregular+cage, "bi-regular"+cage, "biregular cages",
  cages+girth, semiregular+girth. In the last 60 days the hits were: 2411.17351v2 (above); 2612.29653 (girth-6
  cages are bipartite); 2612.25442 (chromatic numbers of Moore cages); 2611.09513 ((d,5)-graphs with excess);
  2511.07247v3 (regular cages). None gives bounds on n({r,m};7). Also checked: 2604.22395 "On balanced biregular
  cages" (April 2026). It is a different problem that requires equally many vertices of each degree, and it gives
  no bounds below the claims.
- **House of Graphs.** I queried the API directly (`POST /api/enquiry`) for girth=7, min degree=4, max degree
  m ∈ {7,9,11,13}, and order ≤300. It returned **0 graphs** for each m. As a control, the same query without
  the max-degree filter returns 73 graphs, so the query itself works.
- **Exoo's pages (ginger.indstate.edu/ge/...).** These returned HTTP 503, so I could not check them. Exoo's
  bi-regular work (biregOdd) is already reflected in the GJV tables.
- **Implicitly known.** Deleting vertices from any graph with minimum degree 4 creates vertices of degree ≤3,
  unless every deleted vertex's neighbours had degree above 4. So no ({4,m};7)-graph follows by deletion from
  the published Moore graphs for even m ({4,8}:105, {4,10}:131, {4,12}:157, {4,14}:183), nor from the
  Jacklinge12 graphs. No published graph exists for these triples at or below the claimed orders. Caveat: the
  even-m Moore values (131 for {4,10}, 157 for {4,12}) are well below the claims for the odd m next to them.
  So a cleverer modification of those graphs could plausibly beat the claims. That would be a new construction,
  not existing knowledge, so it does not change the classification. It does suggest the odd-m records are soft.

## 3. Caveats

- The "previous record" for {4,9}, {4,11} and {4,13} is an AI-generated, unrefereed GitHub repo from 2026-12-01.
  I verified its graphs, so the values it states are genuine. Any claim should cite both GJV and that repo.
- The record should be re-checked (Jacklinge12 and the GJV arXiv version) right before anything is announced.
- ({4,7};7) ≤ 126 improves the GJV table value of 142, but not the live record of 115. Do not claim it.
- Checker change in revision 2: directory arguments now process only `*.g6` files. Before this, the
  `certs/not_new/` subdirectory was read as a malformed certificate. The verification logic is unchanged.
