# Referee report 2: bi-regular cage claims n({4,m};7), m = 7, 9, 11, 13

Referee: independent agent (did not read or run `code/`, `referee_checker.py` or `REFEREE_REPORT.md`).
Date: 2026-12-22 (UTC). Convention: GJV, arXiv:2411.17351. n({r,m};g) is the smallest order of a graph of girth exactly g whose degree set is exactly {r,m}.

## Verdict

| Claim | Certificate valid? | Best prior bound found (source) | Classification |
|---|---|---|---|
| ({4,7};7) ≤ 108 | yes | 115 (Jacklinge12, 2026-12-01); 130 (Loop Zenodo, 2026-11-28); GJV 142 | **NEW-STRONG** |
| ({4,9};7) ≤ 134 | yes | **133** (Loop Zenodo 10.5281/zenodo.24641243, 2026-11-28/29; I verified the graph independently) | **NOT-NEW** |
| ({4,11};7) ≤ 161 | yes | 193 (Jacklinge12 and Loop Zenodo); GJV 242 | **NEW-STRONG** |
| ({4,13};7) ≤ 192 | yes | **194** (Loop Zenodo); 235 (Jacklinge12); GJV 268 | **NEW-WEAK** (beats the real record by only 2) |

Definitions used: NEW-STRONG means a valid certificate that beats every bound I found by a clear margin, with the prior-art checks clean. NEW-WEAK means valid and new, but the margin over the true record is small, or there is a caveat the claim must state. NOT-NEW means valid, but a smaller or equal published graph exists. INVALID means the certificate fails a check.

**The "live records" in the brief are incomplete.** A Zenodo deposit predates the Jacklinge12 repo. It is "New records in combinatorics and discrete geometry (November 2026)" by "Loop", record 24641243 (v1.2.0, 2026-11-29), with v1.0.0 as record 24630885 (2026-11-28). It mirrors github.com/loopstudioapp/science, whose HEAD is dac76e2 (2026-11-29) with no commits since. Its folder `results/005-biregular-cages` claims these bounds for g = 7: ({4,5})≤72, ({4,7})≤130, **({4,9})≤133**, ({4,11})≤193, **({4,13})≤194**, ({5,6})≤152, ({5,7})≤152, ({5,10})≤296, **({5,11})≤300**, ({5,12})≤302, ({5,13})≤320. I converted all 11 girth-7 edge lists to graph6 and checked them with my own checker. All are valid: simple, the stated order, the stated degree set, girth 7 by own BFS and by networkx, and connected. The output is below. GitHub repository search for the requested terms does not find this repo, because its name and description never mention cages. Only the Zenodo search caught it.

Consequences:
* ({4,9};7): 134 > 133. NOT-NEW.
* ({4,13};7): the record to beat is 194, not 235. 192 is still new, but only by 2.
* A future r5_m11_g7 claim must beat **300** (Zenodo), not GJV's 322.
* Other girth-7 records the project should know about: ({4,5};7)≤72 and ({5,6};7), ({5,7};7)≤152 (Zenodo) are below Jacklinge12's 89, 159 and 266.

## 1. Independent certificate check

Checker: `research/results/biregular-cages/referee2_checker.py`, written from scratch (also at `/tmp/claude-0/s/220196581525/scratchpad/referee2/referee2_checker.py`).
* Its own graph6 decoder is strict. It checks the charset, the header for n<63, n<258048 and larger, the exact body length and zero padding bits, and that the file holds exactly one line.
* Simplicity: no loops, and the adjacency is symmetric. graph6 cannot encode multi-edges.
* It checks the order against the filename, and that the degree set is exactly {r,m} with r≠m, with counts and a handshake check.
* Girth by its own BFS from every vertex, exact, with early cut-off. It is cross-checked two ways: `networkx.girth` (nx 3.7), and the shortest cycle in `networkx.minimum_cycle_basis`.
* Its decoder output is compared with `networkx.from_graph6_bytes`.
* Connectivity is checked by its own BFS and by `networkx.is_connected`.
* Sanity tests on known graphs gave the right girths: Petersen 5, K4 3, C7 7, Heawood 6, McGee 7, a path ∞.

Full output (`python3 -I referee2_checker.py certs`):

```
networkx 3.7
== r4_m11_g7_n161.g6
   sha256 019b7a884adb02ccc4a49052cd170a76b83baf0bc294f01567056cb47451336b
   order n=161 (filename 161) OK
   simple: loops=0 symmetric=True -> OK; edges=329
   degree set [4, 11] counts {4: 159, 11: 2} (expected exactly {4,11}) OK
   handshake check: 4*159+11*2 = 658 = 2E=658
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r4_m13_g7_n192.g6
   sha256 678c84f6068c8e25c347a451c4b7668b318105778d0314fe84d9d3c3a20ec60d
   order n=192 (filename 192) OK
   simple: loops=0 symmetric=True -> OK; edges=393
   degree set [4, 13] counts {4: 190, 13: 2} (expected exactly {4,13}) OK
   handshake check: 4*190+13*2 = 786 = 2E=786
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r4_m7_g7_n108.g6
   sha256 fd653ebde90937842c1d0fbdcbbd14b0b6ebe9a3baacc7b891a25c967410aaa6
   order n=108 (filename 108) OK
   simple: loops=0 symmetric=True -> OK; edges=219
   degree set [4, 7] counts {4: 106, 7: 2} (expected exactly {4,7}) OK
   handshake check: 4*106+7*2 = 438 = 2E=438
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r4_m9_g7_n134.g6
   sha256 1824ffac17725025e91e1d7d2e18f1adf7851b057caf1cd3e84a02a02e3306e9
   order n=134 (filename 134) OK
   simple: loops=0 symmetric=True -> OK; edges=273
   degree set [4, 9] counts {4: 132, 9: 2} (expected exactly {4,9}) OK
   handshake check: 4*132+9*2 = 546 = 2E=546
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
ALL VALID: True  (4 files)
```

SHA-256 of the files:
```
019b7a884adb02ccc4a49052cd170a76b83baf0bc294f01567056cb47451336b  certs/r4_m11_g7_n161.g6
678c84f6068c8e25c347a451c4b7668b318105778d0314fe84d9d3c3a20ec60d  certs/r4_m13_g7_n192.g6
fd653ebde90937842c1d0fbdcbbd14b0b6ebe9a3baacc7b891a25c967410aaa6  certs/r4_m7_g7_n108.g6
1824ffac17725025e91e1d7d2e18f1adf7851b057caf1cd3e84a02a02e3306e9  certs/r4_m9_g7_n134.g6
```

Structure, for information (`analyze_structure.py` in the scratchpad):

| file | #deg-m | distance between the two m-vertices | BFS levels from an m-vertex | excess over the Moore bound 1+13m |
|---|---|---|---|---|
| r4_m7 n108 | 2 | 5 | 1,7,21,63,15,1 | 16 |
| r4_m9 n134 | 2 | 4 | 1,9,27,81,16 | 16 |
| r4_m11 n161 | 2 | 3 | 1,11,33,99,17 | 17 |
| r4_m13 n192 | 2 | 4 | 1,13,39,117,22 | 22 |

The two m-vertices are never adjacent, so these are not GJV Construction 3 (`constr:odd`, which makes w1~w2). Deleting them leaves a girth-7 graph with 2m vertices of degree 3. Each graph is a full (4,m) Moore tree of depth 3 plus 15 to 22 extra vertices.

## 2. Prior-art check (PLAYBOOK §4)

**GJV, arXiv:2411.17351.** The latest version is v2, dated Sun 29 Nov 2026 19:14 UTC. It is also published as Ars Math. Contemp. (DOI 10.26493/1855-3974.3497.56c). I downloaded the TeX of v1 and v2: `tables.tex` is byte-identical, and the `main.tex` changes are editorial only. The relevant rows of the appendix tables (lower bound / upper bound):
* ({4,7};7): 92 Moore / 142, underlined, from girth monotonicity (Balbuena–Marcote 2011)
* ({4,9};7): 118 / 200 → 191 (GJV Thm genUpperBound)
* ({4,11};7): 144 / 118162 → 242 (Constr. odd, 4-1T)
* ({4,13};7): 170 / 268, underlined, girth monotonicity
* ({5,11};7): 232 / 118250 → 322 (Constr. odd, 5-1T)
* For comparison, the even neighbours are cages that meet the Moore bound: ({4,6};7)=79 [APBV 2009 Cor. 2], ({4,8};7)=105 and ({4,10};7)=131 [Exoo–Jajcay Thm 1.2], ({4,12};7)=157 [APBV Cor. 2].

**Jacklinge12/bireg-cages-records.** `git ls-remote` and a fresh clone show one commit, 8b4bf14 (2026-12-01 18:17 −0600). There are no commits after 2026-12-01. The repo was created 2026-12-02 00:17Z and pushed 00:18Z. It claims ({4,5};7)≤89, ({4,7})≤115, ({4,9})≤153, ({4,11})≤193, ({4,13})≤235, ({5,6})≤159 and ({5,7})≤266. The GitHub API metadata endpoint is blocked in this session. The created, updated and pushed dates come from `gh search repos`.

**GitHub repository search** (`gh search repos`) for "biregular cage", "bi-regular cages", "biregular girth", "bireg cages", "biregular cages", "bi-regular cage", "bireg-cages", "biregGirthGraphs", "semiregular cage", "degree set girth" and "bi-regular graphs girth":
* The only hit created or updated after 2026-12-01 is Jacklinge12/bireg-cages-records.
* tiboat/biregGirthGraphs (the GJV code) was last pushed 2024-11-14 (HEAD b371eba), with metadata updated 2026-02-04.
* These searches miss loopstudioapp/science (see above).

**Zenodo** ("bi-regular cages"): one hit, record 24641243 (Loop, 2026-11-29). See the top of this report. **This is the decisive prior art for ({4,9};7).** That graph (133 vertices, degrees {4:127, 9:6}, girth 7, connected) is described as "piece-glue: ({4,5};7)-graph r4_m5_g7_n72 glued at its 6 degree-5 vertices to a copy of r4_n67_1". SHA-256 of its el.gz is 966fc112c1b5fcfd98afa7a6d2141e09172e54906f1a2902538ef9f326272364. SHA-256 of the archive science-v1.2.zip is 818201e453f9ad022506e49e57c3491ee4cfaf2d9e58bbc009a838b19a91d362.

Own check of the Zenodo girth-7 graphs (own decoder and BFS girth, plus networkx.girth):
```
r4_m11_g7_n193.g6 n 193 loops 0 degs {4: 189, 11: 4} girthBFS 7 nx.girth 7 comps 1
r4_m13_g7_n194.g6 n 194 loops 0 degs {4: 188, 13: 6} girthBFS 7 nx.girth 7 comps 1
r4_m5_g7_n72.g6 n 72 loops 0 degs {4: 66, 5: 6} girthBFS 7 nx.girth 7 comps 1
r4_m7_g7_n130.g6 n 130 loops 0 degs {4: 126, 7: 4} girthBFS 7 nx.girth 7 comps 1
r4_m9_g7_n133.g6 n 133 loops 0 degs {4: 127, 9: 6} girthBFS 7 nx.girth 7 comps 1
r5_m10_g7_n296.g6 n 296 loops 0 degs {5: 288, 10: 8} girthBFS 7 nx.girth 7 comps 1
r5_m11_g7_n300.g6 n 300 loops 0 degs {5: 296, 11: 4} girthBFS 7 nx.girth 7 comps 1
r5_m12_g7_n302.g6 n 302 loops 0 degs {5: 300, 12: 2} girthBFS 7 nx.girth 7 comps 1
r5_m13_g7_n320.g6 n 320 loops 0 degs {5: 319, 13: 1} girthBFS 7 nx.girth 7 comps 1
r5_m6_g7_n152.g6 n 152 loops 0 degs {5: 150, 6: 2} girthBFS 7 nx.girth 7 comps 1
r5_m7_g7_n152.g6 n 152 loops 0 degs {5: 151, 7: 1} girthBFS 7 nx.girth 7 comps 1
```

**arXiv, last 60 days** (export.arxiv.org API, submittedDate 2026-10-23 to 2026-12-22). Queries: abs:cage, abs:cages, abs:biregular, abs:"bi-regular", abs:girth AND cat:math.CO (all 61), abs:cage AND cat:math.CO, abs:semiregular AND abs:girth, abs:"degree set", abs:"Moore bound".
* There is no paper on bi-regular or (D;g) cages.
* The closest are 2611.26037 (an improved Moore bound for regular graphs of girth 7 and 11, a lower bound only), 2612.09916 (McGee uniqueness for excess 2), 2612.29653 (girth-6 cages are bipartite) and 2611.09000 (a trivalent graph of girth 14). None affects these upper bounds.
* Also checked: Exoo–Goedgebeur–Jooken–Stubbe–Van den Eede, arXiv:2511.07247 v3 (27 Nov 2026), "cage problem and beyond". Its TeX covers only regular variants (spectra, egr, vgr, (k,g,no g+1)), with no bi-regular graphs.
* Araujo-Pardo–Kiss, arXiv:2604.22395 ("balanced biregular cages", v2 May 2026) gives no girth-7 values with r=4, apart from generic formulas that are far larger.

**Literature for odd m from Moore ({4,m+1};7)-graphs.** I asked whether a construction such as 13m+11 (102, 128, 154 and 180 for m=7, 9, 11, 13) is in the literature. Each of those values would beat all four claims.
* Exoo–Jajcay, "Biregular cages of odd girth", JGT (doi 10.1002/jgt.21860). From GJV's account and OpenAlex/abstract sources: Moore-bound bi-regular cages exist for all even m ≥ m0 when r is even, and for all m when r is odd. It gives no explicit odd-m result for even r, and the derivation of an odd-m graph from the even-m Moore graph is not stated anywhere I could find. I could not open the full text (Wiley paywall).
* Araujo-Pardo–Balbuena–Valenzuela 2009 (DM 309, doi 10.1016/j.disc.2008.02.012) gives ({r, k(r−1)}; g) cages for g ∈ {5,7,11}. For r=4 that means m ∈ {6,12,…}, so nothing for odd m. The full text was blocked (403 at both ScienceDirect and the bibrepo.uca.es mirror), so I am relying on the abstract and GJV's citations.
* Strong indirect evidence: GJV's tables (v2, 29 Nov 2026) are a careful literature survey by experts and cite both papers. For odd m with r=4, g=7 they still list only girth-monotonicity, Chartrand–Gould–Kapoor union bounds, and their own constructions: 142, 191, 242, 268. If a published 13m+c construction existed, they would have used it. Neither Loop/Zenodo nor Jacklinge12 used one either.
* OpenAlex lists every work citing Exoo–Jajcay (15) and APBV 2009 (23). None gives girth-7 odd-m bi-regular bounds. Gyürki–Jajcay–Jánoš–Širáň–Wang 2024 (bi-coset graphs) builds bipartite graphs, which have even girth, so it cannot give girth 7.
* My own attempt: delete a degree-(m+1) vertex v from a Moore ({4,m+1};7)-graph and attach a new degree-m vertex to m of v's neighbours. This leaves one degree-3 vertex at distance ≤5 from everything nearby, plus every other degree-(m+1) vertex unrepaired. It does not obviously close. I found no 13m+O(1) derivation.
* **Caveat:** the claims sit only 3, 3, 4 and ≥9 above the even-neighbour Moore cages (105, 131, 157, M=183). Any short "drop one degree" derivation from those cages would supersede them. None is known to me, but this is the main residual risk, and the write-up should say so.

Not done: House of Graphs (it covers regular cages and was not queried), and an OEIS search (no relevant sequence is expected).

## 3. Classification and reasons

* **({4,7};7) ≤ 108: NEW-STRONG.** The certificate is valid: 106 vertices of degree 4, 2 of degree 7, girth 7, connected. It beats Jacklinge12's 115 by 7, Zenodo's 130 and GJV's 142. The Moore lower bound is 92. The caveat about Moore-graph derivations above applies.
* **({4,9};7) ≤ 134: NOT-NEW.** The certificate is valid: 132 vertices of degree 4, 2 of degree 9, girth 7, connected. But a 133-vertex ({4,9};7)-graph was deposited on Zenodo on 2026-11-28/29, and I verified it. The brief's "live record 153" is wrong.
* **({4,11};7) ≤ 161: NEW-STRONG.** The certificate is valid: 159 of degree 4, 2 of degree 11, girth 7, connected. It beats the best known 193 (Jacklinge12 and Zenodo) by 32, and GJV's 242.
* **({4,13};7) ≤ 192: NEW-WEAK.** The certificate is valid: 190 of degree 4, 2 of degree 13, girth 7, connected. The real record is Zenodo's 194, not 235, so the improvement is only 2. It is still new; any claim must cite 194 as the previous bound.
* No r5_m11_g7 file was present when I ran, and I re-listed the directory at the end. If one is added, it must beat 300 (Zenodo).

## Round 3 (2026-12-22): all 7 top-level certificates, and the new r=5 triples

The top level of `certs/` now holds 7 files. `r4_m9_g7_n134.g6` has moved to `certs/not_new/`. The new files are `r5_m9_g7_n280`, `r5_m11_g7_n286`, `r5_m12_g7_n289` and `r5_m13_g7_n292`.

### Checker output (`python3 -I referee2_checker.py certs`, full run including the networkx minimum-cycle-basis cross-check)

```
networkx 3.7
== r4_m11_g7_n161.g6
   sha256 019b7a884adb02ccc4a49052cd170a76b83baf0bc294f01567056cb47451336b
   order n=161 (filename 161) OK
   simple: loops=0 symmetric=True -> OK; edges=329
   degree set [4, 11] counts {4: 159, 11: 2} (expected exactly {4,11}) OK
   handshake check: 4*159+11*2 = 658 = 2E=658
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r4_m13_g7_n192.g6
   sha256 678c84f6068c8e25c347a451c4b7668b318105778d0314fe84d9d3c3a20ec60d
   order n=192 (filename 192) OK
   simple: loops=0 symmetric=True -> OK; edges=393
   degree set [4, 13] counts {4: 190, 13: 2} (expected exactly {4,13}) OK
   handshake check: 4*190+13*2 = 786 = 2E=786
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r4_m7_g7_n108.g6
   sha256 fd653ebde90937842c1d0fbdcbbd14b0b6ebe9a3baacc7b891a25c967410aaa6
   order n=108 (filename 108) OK
   simple: loops=0 symmetric=True -> OK; edges=219
   degree set [4, 7] counts {4: 106, 7: 2} (expected exactly {4,7}) OK
   handshake check: 4*106+7*2 = 438 = 2E=438
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r5_m11_g7_n286.g6
   sha256 d86ddce1809d876b2e5d773fe323451176d72549ebab8c06366b5d7fdf9c2c3b
   order n=286 (filename 286) OK
   simple: loops=0 symmetric=True -> OK; edges=718
   degree set [5, 11] counts {5: 285, 11: 1} (expected exactly {5,11}) OK
   handshake check: 5*285+11*1 = 1436 = 2E=1436
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r5_m12_g7_n289.g6
   sha256 907e536f91aaa77c94b0f740386cc0bbd90f100f0521d2ecdc077f902f22cbc1
   order n=289 (filename 289) OK
   simple: loops=0 symmetric=True -> OK; edges=726
   degree set [5, 12] counts {5: 288, 12: 1} (expected exactly {5,12}) OK
   handshake check: 5*288+12*1 = 1452 = 2E=1452
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r5_m13_g7_n292.g6
   sha256 823ec88802e7c9f0e33c5081ce39bd18fabdaedc9e463cf7aa3db062e4a8df16
   order n=292 (filename 292) OK
   simple: loops=0 symmetric=True -> OK; edges=734
   degree set [5, 13] counts {5: 291, 13: 1} (expected exactly {5,13}) OK
   handshake check: 5*291+13*1 = 1468 = 2E=1468
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
== r5_m9_g7_n280.g6
   sha256 8c9aa6ba5d6d5ecf3a10c214cdb76eda44b16b9d433038f49610e2bd2d0aa617
   order n=280 (filename 280) OK
   simple: loops=0 symmetric=True -> OK; edges=702
   degree set [5, 9] counts {5: 279, 9: 1} (expected exactly {5,9}) OK
   handshake check: 5*279+9*1 = 1404 = 2E=1404
   girth own-BFS=7  networkx.girth=7  nx.min_cycle_basis=7  (expected 7) OK
   own decoder == networkx decoder: True
   connected: own components=1, networkx is_connected=True
   VERDICT: VALID
ALL VALID: True  (7 files)
```

SHA-256:
```
019b7a884adb02ccc4a49052cd170a76b83baf0bc294f01567056cb47451336b  certs/r4_m11_g7_n161.g6
678c84f6068c8e25c347a451c4b7668b318105778d0314fe84d9d3c3a20ec60d  certs/r4_m13_g7_n192.g6
fd653ebde90937842c1d0fbdcbbd14b0b6ebe9a3baacc7b891a25c967410aaa6  certs/r4_m7_g7_n108.g6
d86ddce1809d876b2e5d773fe323451176d72549ebab8c06366b5d7fdf9c2c3b  certs/r5_m11_g7_n286.g6
907e536f91aaa77c94b0f740386cc0bbd90f100f0521d2ecdc077f902f22cbc1  certs/r5_m12_g7_n289.g6
823ec88802e7c9f0e33c5081ce39bd18fabdaedc9e463cf7aa3db062e4a8df16  certs/r5_m13_g7_n292.g6
8c9aa6ba5d6d5ecf3a10c214cdb76eda44b16b9d433038f49610e2bd2d0aa617  certs/r5_m9_g7_n280.g6
```

Structure of the r=5 files, for information:
* Each has exactly one vertex of degree m (the hub). Removing it leaves one connected component.
* BFS levels from the hub:

| file | BFS levels | excess over the Moore bound 1+21m |
|---|---|---|
| {5,9} | 1, 9, 36, 144, 89, 1 | 90 |
| {5,11} | 1, 11, 44, 176, 54 | 54 |
| {5,12} | 1, 12, 48, 192, 36 | 36 |
| {5,13} | 1, 13, 52, 208, 18 | 18 |

### Prior art for ({5,m};7), m = 9, 11, 12, 13

* **GJV** (arXiv:2411.17351 v2 = Ars Math. Contemp.; the tables are unchanged from v1). Lower / upper bounds:
  * ({5,9};7): 190 / 312 → **290** (Constr. odd, 5-1T)
  * ({5,11};7): 232 / 118250 → **322**
  * ({5,12};7): 253 / 451 → **385** (Constr. even)
  * ({5,13};7): 274 / 456 → **386**
* **Loop Zenodo** (record 24641243; `claims.tsv` and `MANIFEST.tsv` in the v1.2 zip):
  * **({5,11};7) ≤ 300**: mixed glue
  * **({5,12};7) ≤ 302**: mixed glue
  * **({5,13};7) ≤ 320**: hub-glue of the 152-vertex (5,7) graph and a 170-vertex graph
  * ({5,10};7) ≤ 296
  * Nothing for ({5,9};7).
  * I had already verified all three relevant graphs with my checker (output in the Section 2 block above). The upstream GitHub repo loopstudioapp/science is still at HEAD dac76e2 (2026-11-29).
* **Jacklinge12/bireg-cages-records:** `git ls-remote` HEAD is still 8b4bf14 (2026-12-01). For r=5 it claims only ({5,6};7) ≤ 159 and ({5,7};7) ≤ 266. Nothing for m ≥ 9.
* **Zenodo search, Nov–Dec 2026** (API, sorted by most recent; q = biregular, "bi-regular", cages, cage girth, "degree set" girth, biregular OR "bi-regular" OR cages, "biregular cage(s)", "bi-regular cage", 2411.17351):
  * The only bi-regular cage deposit is Loop 24641243 (and its v1.0.0, 24630885).
  * Hits I looked at and judged not relevant:
    * 25289780 (Xia, "twenty-five new bounds", 2026-12-16): its cage item is the regular n(5,13) ≤ 113460 at girth 13.
    * 25541246 (R(C4,K_{1,52}) = 60, 2026-12-22): this mentions only bipartite biregular girth-10 graphs.
    * 25402267 and 25405325: excess-2 regular graphs.
    * Several palette-index "biregular" deposits: a different topic.
* **GitHub** (`gh search repos`, sorted by update):
  * Searches: "biregular cage", "bi-regular cages", "biregular girth", "bireg cages", "biregular cages", "bi-regular cage", "biregular", "cage girth records", "new records combinatorics". The only cage-related hit updated after 2026-11 is Jacklinge12. The other "biregular" hits are a palette-index Lean formalisation and Frankl union-closed (d,3)-biregular graphs, both unrelated.
  * `gh search code` for "bi-regular cage", "biregular cages", "r5_m9_g7", "r5_m11_g7" and "2411.17351" found no new ({5,m};7) data. It found the GJV repo, RSS dumps, the arXiv 2604.22395 corpus, and a mixed-cages project.
* No arXiv paper on bi-regular cages appeared in the last 60 days (Section 2). The Exoo–Jajcay odd-r Moore-cage existence result does not apply here: GJV still lists these four triples well above the Moore bound, so no known cage reaches it.

### Round-3 classification (all 7 top-level files)

| File | Valid | Previous best (source) | Margin | Class |
|---|---|---|---|---|
| r4_m7_g7_n108 | yes | 115 (Jacklinge12); 130 Zenodo; 142 GJV | −7 | **NEW-STRONG** |
| r4_m11_g7_n161 | yes | 193 (Jacklinge12 and Zenodo); 242 GJV | −32 | **NEW-STRONG** |
| r4_m13_g7_n192 | yes | 194 (Zenodo); 235 Jacklinge12; 268 GJV | −2 | **NEW-WEAK** |
| r5_m9_g7_n280 | yes | 290 (GJV); none in Zenodo or Jacklinge12 | −10 | **NEW-STRONG** |
| r5_m11_g7_n286 | yes | 300 (Zenodo); 322 GJV | −14 | **NEW-STRONG** |
| r5_m12_g7_n289 | yes | 302 (Zenodo); 385 GJV | −13 | **NEW-STRONG** |
| r5_m13_g7_n292 | yes | 320 (Zenodo); 386 GJV | −28 | **NEW-STRONG** |
| (not_new/) r4_m9_g7_n134 | yes | 133 (Zenodo) | +1 | NOT-NEW (moved out of the top level) |

Caveats:
* For ({5,11}), ({5,12}) and ({5,13}) the previous bound to cite is the Loop Zenodo deposit, not GJV.
* ({5,9};7) improves only on GJV, so 290 → 280.
* The residual risk from Section 2 still applies: a derivation from a Moore-type ({r,m±1};7) graph has not been ruled out. For r=5 the claims sit 90, 54, 36 and 18 above the Moore bound, which is far more room than for r=4.
