# E(63) = 112 and E(64) = 115 for bipartite graphs without C4 and C6

E(N) is the largest number of edges of a bipartite graph on N vertices without 4- and 6-cycles; ex(m,n) is the same with sides m and n.

**STATE: proved, by a computer-assisted proof; see the first lines of `THEOREM.md`.** No person outside the campaign has read it. This file and `REFUTATIONS.md` are older working texts.
Known before: the Afzaly-McKay page lists 112 and 115 as lower bounds only (read by the coordinator). No other literature search was made for this text.

## 1. Lower bounds
`graph_*_112.txt` (63 vertices) and `graph_*_115.txt` (64 vertices), taken from the Afzaly-McKay files; `python3 check_graphs.py` checks sizes, edge count, no C4, no C6.

## 2. Upper bounds
**Claim A.** No such graph has 63 vertices and 113 edges. **Then E(63) = 112** (more than 113 edges would contain a subgraph with exactly 113).
**Claim B.** E(64) = 115: a graph with 116 edges on 64 vertices has average degree 3.625, so some vertex has degree <= 3; deleting it leaves >= 113 edges on 63 vertices, against Claim A.

**Proof of Claim A, split by split.** Let the sides be m <= n, m + n = 63. U(a,b) is the bound for ex(a,b) from the inputs, closed under deleting a vertex of least degree.

| m, n | argument | certificate | state |
|---|---|---|---|
| m <= 24 | deletion gives U(m,n) <= 110 | none needed | done, implication |
| 25, 38 | deletion gives U = 112 | none needed | done, implication |
| 26, 37 | deletion gives U = 112, using ex(26,36) <= 109 | `../outer/` for (26,36) | done, implication |
| 27, 36 | by hand, `PROFILES.md` (minimum degrees 3 and 4 force the large side to be 3-regular: 108 edges), using ex(26,36) <= 109 and ex(27,35) <= 110 | `../outer/implications63.jsonl` | done, implication, replay clean |
| 28, 35 | one root profile, split into 9 cases, each refuted by SAT with cake_lpr, using ex(27,35) <= 110, ex(28,34) <= 110, ex(25,34) <= 102 | `../outer/implications63.jsonl` | done, implication, replay clean |
| 29, 34 | all 79968 pairs of degree sequences have an exact LP certificate, no SAT | `lp/pairfar_29_34_113.jsonl.gz` | done, implication; exact audit pass (0 missing, 0 bad) |
| 30, 33 | 169425 pairs: 169424 by LP, the last by 2 SAT refutations and LP | `lp3033/` | done, implication; exact audit pass (0 missing, 0 bad) |
| 31, 32 | 186219 pairs: 186218 by LP, the last by 37 SAT refutations with live types and LP (c4star) | `lp3132/` | done, implication; exact audit pass for the LP part, replay pass for the last pair |

Auxiliary cells: ex(27,35) <= 110 by hand and ex(28,34) <= 110 by counting (`PROFILES.md`, `../outer/implications63.jsonl`); ex(25,34) <= 102 and ex(26,36) <= 109 (`../outer/README.md`).

## 3. Methods
- Root profiles: `PROFILES.md` (complete text, to be checked with an own program); their CNFs: `../README.md`, Lemma 5; refereed at commit 29b493e (`../referee/`).
- LP certificates for pairs of degree sequences: thread zar's method, code copy in `lp/`. Each certificate is an integer vector, checked without floating point by `lp/audit.py`.
- The published value E(62) = 110 is **not** used.

## 4. Inputs
The bounds read are listed per split (`lp/assumes_29_34*.csv`, `lp3033/assumes_30_33.csv`, `lp3132/assumes_31_32.csv`, `../outer/implications63.jsonl`). **The claims are theorems only when every input is proved.** What is still open, who checked what, and two versions of the
statement: `REFUTATIONS.md`. ex(25,34) <= 102 is proved (g8-d, audit); ex(26,36) <= 109 uses none of the open cells (`../outer/minimal_26_36.csv`). `strict/` ((26,33) and (27,32) at 103 edges) is not needed.
