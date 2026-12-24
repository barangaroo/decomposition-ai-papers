# Girth 5: new lower bounds for ex(n;{C3,C4}), n = 124 to 202

## Problem

ex(n;{C3,C4}) is the largest number of edges in a graph on n vertices with no
triangle and no 4-cycle, that is, with girth at least 5. It is OEIS
[A006856](https://oeis.org/A006856). Erdős and Simonovits asked whether
ex(n;{C3,C4}) ~ (n/2)^{3/2}
([Erdős Problem #573](https://www.erdosproblems.com/573); also #48 in the
"Extremal Graph Theory" part of the graphs problem collection). Exact values
are known only up to n = 53. For larger n the best known values are lower
bounds from explicit graphs. The latest survey of these bounds is
J. Goedgebeur, J. Jooken, G. Joret and T. Van den Eede, *Improved lower
bounds on the maximum size of graphs with girth 5*,
[arXiv:2508.05562v2](https://arxiv.org/abs/2508.05562), Tables 1 (50 <= n <= 198)
and 8 (197 <= n <= 203). Their graphs are at
[AGT-Kulak/searchMaxSizeMinGirth](https://github.com/AGT-Kulak/searchMaxSizeMinGirth).
Each certificate here is a single explicit graph, so anyone can check it.

## Results

21 graphs, each proving ex(n;{C3,C4}) >= value. Every one beats the best
lower bound we could find in print or online (checked December 2026).

"Previous best" means the larger of the value in arXiv:2508.05562v2 and any
public claim we found. The only such claim is n = 198, where
github.com/Jacklinge12/girth5-records gives 1167.

| n | **value** | previous best | source of previous best | gain | classification |
|---|---|---|---|---|---|
| 124 | **630** | 629 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 132 | **684** | 683 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 134 | **695** | 694 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 136 | **706** | 705 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 137 | **712** | 711 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 187 | **1095** | 1094 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 188 | **1102** | 1101 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 189 | **1108** | 1107 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 190 | **1115** | 1114 | arXiv:2508.05562v2 Table 1 | +1 | NEW-WEAK |
| 191 | **1122** | 1120 | arXiv:2508.05562v2 Table 1 | +2 | NEW-STRONG |
| 192 | **1130** | 1126 | arXiv:2508.05562v2 Table 1 | +4 | NEW-STRONG |
| 193 | **1137** | 1133 | arXiv:2508.05562v2 Table 1 | +4 | NEW-STRONG |
| 194 | **1144** | 1139 | arXiv:2508.05562v2 Table 1 | +5 | NEW-STRONG |
| 195 | **1152** | 1146 | arXiv:2508.05562v2 Table 1 | +6 | NEW-STRONG |
| 196 | **1160** | 1153 | arXiv:2508.05562v2 Table 1 | +7 | NEW-STRONG |
| 197 | **1168** | 1160 | arXiv:2508.05562v2 Tables 1 and 8 | +8 | NEW-STRONG |
| 198 | **1177** | 1167 | github Jacklinge12/girth5-records (arXiv:2508.05562v2 has 1166) | +10 | NEW-STRONG |
| 199 | **1185** | 1173 | K. Marshall, PhD thesis, Newcastle 2011 (as listed in arXiv:2508.05562v2 Table 8) | +12 | NEW-STRONG |
| 200 | **1193** | 1184 | Marshall 2011 (arXiv:2508.05562v2 Table 8) | +9 | NEW-STRONG |
| 201 | **1200** | 1195 | Marshall 2011 (arXiv:2508.05562v2 Table 8) | +5 | NEW-STRONG |
| 202 | **1207** | 1206 | Marshall 2011 (arXiv:2508.05562v2 Table 8) | +1 | NEW-WEAK |

What the classes mean:

- **NEW-STRONG**: beats the best published value by 2 or more edges.
- **NEW-WEAK**: beats the best published value by exactly 1 edge. These are
  genuine new records, but they are small, and a longer run of the published
  local search could plausibly reach them.

We also ruled out the obvious one-vertex derivations from published graphs.
All ten NEW-WEAK values and all eleven NEW-STRONG values pass both tests:

- Deleting a minimum-degree vertex from any published graph on n+1 vertices
  gives at most the old record. The published graphs are all graphs in the
  four result sets `iter{1,2}{Up,Down}Xtra_150` in
  AGT-Kulak/searchMaxSizeMinGirth `resultGraphs/`, up to 150 per order each.
  The best graph in those sets equals the paper's value for every n here.
- Adding one vertex to any of the top 20 published graphs on n-1 vertices,
  joined to a maximum set of vertices that are pairwise at distance >= 3,
  gives at most the old record. That maximum set was found by an exact clique
  search. The one exception is n = 198, where this gives 1167 (the
  Jacklinge12 value). Our 1177 is 10 higher.

The previous best for every n is stored in `previous_records.csv`, along
with the older value from the literature before arXiv:2508.05562. The checker
reads this file.

## Method

The search is simulated annealing with tabu moves on girth-5 graphs, written
in C++. The state is always a graph of girth >= 5. For every non-adjacent pair
p,q the program keeps c(p,q), the number of paths of length 1 to 3 between
them. A pair with c = 0 can be added as an edge right away. A move picks a
non-adjacent pair with c in {1,2}, deletes one edge from each blocking path,
adds the pair, and then greedily adds every pair that has become free. Moves
are accepted by an annealing rule on the edge count, and recently deleted
edges are tabu.

A driver chains the runs across n. Each order is restarted from:

- its own best graph;
- the best graphs at n+1 and n+2, with 1 or 2 minimum-degree vertices deleted;
- the best graphs at n-1 and n-2, with 1 or 2 isolated vertices added.

The chain was seeded with the published best graphs from
AGT-Kulak/searchMaxSizeMinGirth for 50 <= n <= 203. That includes the
12-regular 203-vertex graph of G. Exoo with 1218 edges, which is the top of
the chain. We did not keep a per-graph record of which chain produced each
final certificate. The certificates themselves are the evidence.

## How to verify

```
cd research/results/girth5 && python3 -I check_girth5.py --selftest certs no_literature
```

Python 3 standard library only, about one second. For each `n<N>_e<E>.g6`, the
checker:

1. decodes the graph6 strictly: valid characters, exact length, zero padding;
2. confirms N vertices, no loops and exactly E edges;
3. proves there is no C3 and no C4, in two independent ways:
   - (a) the common-neighbour criterion: adjacent vertices share no
     neighbour, and two vertices never share two neighbours;
   - (b) an exact BFS girth computation, which must give at least 5;
4. compares E with `previous_records.csv`.

`--selftest` first checks the checker on known graphs. It must accept the
Petersen graph and C7, and it must reject C3, C4, Petersen with one extra
edge, and a graph6 string with bad padding. The saved output is in
`CHECK_OUTPUT.txt`, where all 28 certificates pass.

## Caveats

- These are lower bounds only. They say nothing about upper bounds, and a
  finite table cannot settle the asymptotic question of Erdős #573.
- "Previous best" covers arXiv:2508.05562v2 (still v2 on 22 Dec 2026), the
  AGT-Kulak repository, Marshall 2011 (through that paper's tables), OEIS
  A006856 (exact values only, n <= 53), Erdős problem #573 and the
  Jacklinge12 repositories. A bound in an obscure thesis or an unindexed
  preprint could have been missed.
- The NEW-WEAK (+1) values are the most likely to be matched or beaten soon by
  any longer run of existing methods.
- The search is heuristic. Our graphs are not claimed to be optimal.

## Separate section: n = 204 to 210, no literature value

The tables in arXiv:2508.05562v2 stop at n = 203. We know of no published
lower bound for n >= 204, so these values are **not claimed as records over
anything**. They are recorded only as verified constructions, in
`no_literature/`.

| n | value |
|---|---|
| 204 | 1225 |
| 205 | 1232 |
| 206 | 1240 |
| 207 | 1247 |
| 208 | 1255 |
| 209 | 1263 |
| 210 | 1271 |

The n = 204 value is trivial. Take Exoo's 203-vertex graph with 1218 edges
and add one vertex joined to 7 vertices that are pairwise at distance >= 3.
This already gives 1218 + 7 = 1225, and an exact clique search finds no
larger such extension. Some of the published 1213-edge graphs give the same
1225 with a 12-set. The values for n = 205 to 210 were not compared against
repeated vertex extensions, so they may be equally weak.

## Related work and negative results

- **claude/sweep-girth5-low** (child branch, `research/results/girth5-low/`
  on that branch) targeted n = 54 to 130, for about 3 hours on 4 cores. It
  ran the same SA/tabu code on n = 54 to 77, 97 to 109, 129 and 130, and a
  CP-SAT large-neighbourhood search on n = 97 to 99, 129 and 130. It found
  **no improvement**: every run matched the arXiv:2508.05562v2 value or fell
  short. That branch has no certificates. Our n = 124 result lies in a range
  that sweep did not run.

## Credit and competing claims

- J. Goedgebeur, J. Jooken, G. Joret, T. Van den Eede, arXiv:2508.05562
  (v2). They hold the previous records for most orders here, and their
  published graphs
  ([AGT-Kulak/searchMaxSizeMinGirth](https://github.com/AGT-Kulak/searchMaxSizeMinGirth))
  were our starting points.
- K. Marshall, *Extremal networks and connectivity*, PhD thesis, University of
  Newcastle (2011). This is the source of the n = 199 to 203 values.
- E. Abajo, C. Balbuena, A. Diánez, *New families of graphs without short
  cycles and large size*, Discrete Appl. Math. 158 (2010). This is the source
  of several earlier values in the same tables.
- G. Exoo made the 203-vertex 12-regular girth-5 graph. Other start graphs in
  the AGT-Kulak repository are due to N. Afzaly and B. McKay (n <= 64) and
  L. K. Jørgensen (n = 96 and 156).
- **Competing claim:** github.com/Jacklinge12/girth5-records (commit c2f5621,
  1 Dec 2026) claims ex(198;{C3,C4}) >= 1167. It adds one vertex to the
  published 1160-edge graph on 197 vertices. That claim is valid and beat the
  paper's 1166, and our 1177 supersedes it. Its README notes that it was also
  produced by an AI coding agent (Claude). We found no other public claim for
  any n in 124 to 210.
