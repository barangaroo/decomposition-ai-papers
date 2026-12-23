# Bi-regular cages n({r,m};g): sweep of 22 Dec 2026

An ({r,m};g)-graph has girth exactly g and degree set exactly {r,m}, with both degrees present.
n({r,m};g) is the smallest order of such a graph. We use the convention of GJV (arXiv:2411.17351).

## Results (girth 7), final after round 2 (22 Dec 2026)

**Correction to round 1.** Round 1 claimed ({4,9};7) ≤ 150 and ({4,13};7) ≤ 217 as new. Both were already beaten by a
Zenodo deposit we had missed: "Loop", *New records in combinatorics and discrete geometry (November 2026)*,
Zenodo record 24641243 (mirror: github.com/loopstudioapp/science, results/005-biregular-cages).
It has ({4,9};7) ≤ 133 and ({4,13};7) ≤ 194. Round 1's ({4,11};7) ≤ 185 was new, and is now superseded by 161.
The round-1 files are kept in `certs/superseded/`.

| triple | ours | best prior (source) | GJV published | Moore lower bound | class |
|---|---|---|---|---|---|
| ({4,7};7)  | **108** | 115 (Jacklinge12) | 142 | 92 | NEW-STRONG |
| ({4,11};7) | **161** | 193 (Jacklinge12, Zenodo) | 242 | 144 | NEW-STRONG |
| ({4,13};7) | **192** | 194 (Zenodo) | 268 | 170 | NEW-WEAK |
| ({5,9};7)  | **280** | 290 (GJV) | 290 | 190 | NEW-STRONG |
| ({5,11};7) | **280** | 300 (Zenodo) | 322 | 232 | NEW-STRONG |
| ({5,12};7) | **287** | 302 (Zenodo) | 385 | 253 | NEW-STRONG |
| ({5,13};7) | **286** | 320 (Zenodo) | 386 | 274 | NEW-STRONG |
| ({4,9};7)  | 133 | 133 (Zenodo) | 191 | 118 | NOT-NEW (ties) |

Verification: independent referees wrote their own checkers (REFEREE_REPORT.md, REFEREE_REPORT_2.md). REFEREE_REPORT_2
classifies the r=4 files and the earlier r=5 files (286/289/292). The final r=5 files for m=11, 12 and 13 (280/287/286) came
from the same runs afterwards. They were checked with the round-2 referee's own checker (`referee2_checker.py`); output in
`logs/final_check.txt`. Prior art is unchanged, because these are the same triples.

### Method that worked: frozen Moore tree (+ frozen star for the second hub)
In any ({r,m};7)-graph, the ball of radius 3 around a degree-m vertex is a tree with 1+m(1+(r-1)+(r-1)^2) vertices.
`code/biregT.cpp` fixes that tree (frozen edges) and runs the SA only on the remaining edges. It finds the Moore-bound
graphs ({4,8};7)=105, ({4,10};7)=131 and ({4,12};7)=157 instantly.

r=4 with odd m needs two hubs (parity). With `STAR=1`, the second hub is an extra vertex whose star onto the extra
vertices is also frozen. The near-solutions then fall short only at ordinary vertices, and `code/polish.cpp`
(ejection-chain repair) often finishes them. The descending sweeps are `code/stardesc.sh` and `code/r5desc.sh`
(r=5, one hub).

Search ceilings reached: ({4,7};7) failed at 107, ({4,9};7) at 132, ({4,11};7) at 160, ({4,13};7) at 191.
For r=5: m=11 failed at 278, m=12 at 285, m=13 at 284. m=9 was not pushed below 280.

## Round 3: sweep of the whole small table (frozen Moore tree + ejection chains)

Every open cell with upper bound ≤ 520 from GJV and the Loop Zenodo deposit was swept with `code/cellsweep.py`.
For each cell it ran short probes across the gap and then descended. Referee: `REFEREE_REPORT_3.md` (own checker,
Zenodo-first prior art). Result: 21 new upper bounds (19 NEW-STRONG, 2 NEW-WEAK), listed in `results.csv`. Certificates are in
`certs/round3/`. The largest gains are at girth 10 for r=3: for example ({3,7};10) 178→144, ({3,8};10) 202→165,
({3,10};10) 246→205. Girth 12 for r=3, girth 8 for r=4 and ({5,10};7) also improved.

({4,14};7) = 183 meets the Moore bound, so it is exact. It is classified NOT-NEW, because Exoo–Jajcay (JGT 2016, Th. 1.2)
very probably covers every even m ≥ 8 for r=4, g=7. The referee could not read the paywalled theorem to confirm the
threshold.

No improvement in: ({4,8};8), ({4,5};7), ({4,12};8), ({5,7};7) (gaps 2–4); ({3,6};12), ({3,9};12), ({3,12};12),
({3,4};12), ({3,5};12); ({4,5};8), ({4,6};8), ({4,7};8), ({4,13};8); ({5,6};7), ({5,6};8), ({5,8};8), ({5,9};8);
({4,5};9), ({4,6};9).

## Files
- `certs/*.g6`: certificates in graph6.
- `results.csv`: summary (final).
- `record_table.md`: live record table with sources, compiled from primary literature.
- `REFEREE_REPORT.md`, `referee_checker.py`: independent verification.
- `derived_r4_m14_g7_n256.txt`: a ({4,14};7) graph on 256 vertices, built by the literature agent from GJV's general theorem. That case is not tabulated anywhere, so this is not claimed as a record.
- `code/`:
  - `bireg.cpp`: simulated annealing with fixed degree targets. It keeps girth ≥ g, removes edges on short u–v paths, adds uv, refills greedily, and uses tabu.
  - `chain.py`, `chain2.py`: descending chains (delete a degree-r vertex, repair).
  - `biregT.cpp`: the same search with the hub's Moore tree frozen. It solves ({4,10};7) at its exact value 131 instantly, but for odd m it always ended one edge short at the second hub.
  - `flex.cpp`: flexible-degree variant.
  - `check.py`, `gather.py`, `g6tostate.py`.
- `logs/`: run logs.

How the results were found: the {4,11} and {4,13} chains started from random greedy starts, reached 191 and 228
quickly, then went down by chaining. The {4,9} chain started from the Jacklinge12 153-vertex graph.
Build with `g++ -O2 -march=native -o bireg code/bireg.cpp`.
- `seeds_downloaded/` (not committed): third-party graphs from github.com/Jacklinge12/bireg-cages-records and github.com/tiboat/biregGirthGraphs.

### Round 3, pass 2 (descent with longer runs)
- ({4,11};8): 233 → 232. ({3,7};12): 304 → 300. Both were checked with the round-3 referee's checker; output in
  `logs/round3_pass2_check.txt`. The triples are the same as in REFEREE_REPORT_3, so the prior art is unchanged. The 233 and 304 files are now in `certs/superseded/`.
- The other cells did not go lower with 2×300 s runs at the next feasible order.
