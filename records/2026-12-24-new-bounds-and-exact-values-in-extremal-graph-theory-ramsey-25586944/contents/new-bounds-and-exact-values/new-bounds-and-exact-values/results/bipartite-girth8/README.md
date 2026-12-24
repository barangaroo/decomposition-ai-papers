# Balanced bipartite graphs of girth ≥ 8: ex(n,n;{C4,C6})

## Problem

ex(n,n;{C4,C6}) is the largest number of edges in a bipartite graph whose two parts both have n vertices and which
contains no 4-cycle and no 6-cycle, so its girth is at least 8. This is the balanced, girth-8 case of the bipartite
Turán (Zarankiewicz-type) problem for even cycles. Neuwirth (arXiv:math/0102210, 2001) proved the general upper bound
e³ − (v+w)e² + 2vwe − v²w² ≤ 0, with equality exactly for incidence graphs of generalized quadrangles. That gives
exact values only at n = q³+q²+q+1 (n = 15, 40, 85, 156). No table of balanced values has been published. Neither
value sequence is in OEIS.

## Verdict (referee, 2026-12-22, plus packaging checks)

| Group | Rows | Status |
|---|---|---|
| **EXACT, conditional** | n = 18, 20, 27: ex = **54, 62, 91** | Valid **only if** Afzaly–McKay's lists of extremal graphs are complete. That claim is unrefereed data. Probably new but shallow: present it as *"determined from Afzaly–McKay data plus W(3) deletions"*, not as a search result. |
| **NEW-STRONG** | 31 rows: n = 42–53 and 87–105 | Above every published value and above every trivial baseline we computed. Only **9** of them are not implied by another row: n = 42, 44, 46, 48, 50, 53, 87, 90, 94. Fifteen have a margin of only +1 or +2. |
| **NEW-WEAK** | 12 rows: n = 36, 56, 57, 58, 60, 70, 80, 115, 117, 120, 125, 140 | Each equals a plain deletion from the generalized quadrangle W(q). `reference/wq_deletions.txt` holds an explicit deletion for each one. Most of them beat a published bound, but only bounds from regular-cage constructions that never tried to maximise edges. |
| **NOT-NEW** | none | No claimed value reaches or exceeds a published value. No claim exceeds Neuwirth's upper bound. |

"NEW-WEAK" means the value equals a deletion of n points and n lines from W(q), for q = 3, 4 or 5. The referee
used this definition. For NEW-STRONG, the packaging also counted **W(q) plus added vertex pairs** as a trivial baseline
(see below). The source package had already dropped rows that equal W(q) plus pendant pairs (n = 41 and 86).

### Changes made since the source package

- **n = 97: 472 → 473.** The referee deleted 4 vertex pairs from the n=101 certificate (greedy, cheapest pair first)
  and got a balanced (97,97) girth-8 graph with 473 edges. That graph is now the certificate. The 472 graph is in
  `certs/superseded/`.
- **n = 96: 466 → 468.** This was found during packaging and has **not been refereed**. The checker's add-pair step
  (part C) takes the n=95 certificate and adds a new left vertex u and a new right vertex v with the edge uv. It joins
  u to one old right vertex and v to two old left vertices, and all the distance conditions hold. The result has 468
  edges and girth 8. `networkx` 3.7 also confirms 192 vertices, 468 edges, girth 8 and parts (96,96). The 466 graph,
  which was the n=95 graph plus a pendant pair, is in `certs/superseded/`. This is the third slip of the same kind:
  the source package's monotonicity check looked only at the +2 pendant step.
- **n = 57, 58, 117: NEW-STRONG → NEW-WEAK.** The source package's W(q) deletion baselines were 237, 242 and 607. The
  packaging search found deletions with 238 (W(4)), 244 (W(4)) and 608 (W(5)), which equal the claimed values.
- **n = 125** has no baseline in the source package. A W(5) deletion gives 668, so the row is NEW-WEAK. The referee
  had already said so.
- **Margins recomputed** against the best of: the source package's deletion baselines, the checker's own W(q) deletion
  search, and the W(3)/W(4) plus-added-pairs chains. Several margins shrank, for example n=87 from +31 to +1.

## Results (`records.csv`, `certs/`)

### Exact values (conditional)

| n | ex(n,n;{C4,C6}) | upper bound | lower bound |
|---|---|---|---|
| 18 | **54** | b46(36) = 55; the list has 1 graph, with part sizes (16,20) only | W(3) deletion, `certs/bip8_n18_e54.g6` |
| 20 | **62** | b46(40) = 63; 1 graph, (19,21) only | W(3) deletion, `certs/bip8_n20_e62.g6` |
| 27 | **91** | b46(54) = 92; 2 graphs, (23,31) and (26,28) only | W(3) deletion, `certs/bip8_n27_e91.g6` |

The argument: a balanced bipartite girth-8 graph on 2n vertices has at most b46(2n) edges, where b46 is the
Afzaly–McKay maximum over bipartite girth-≥8 graphs of that total order. If it had exactly b46(2n) edges it would be
extremal, so it would be one of the listed graphs. Every listed graph is connected, so its bipartition is unique,
and no listed graph splits (n,n). Hence ex(n,n) ≤ b46(2n) − 1. The data page marks these three files as "exact ne
and complete list": no "≥" prefix, and no "some" or "maybe" in the file name. The referee re-downloaded the
general-graph lists c34567 for the same orders. They have the same counts and the same part sizes, so the argument
also works from ex(2n;{C3,…,C7}). Sanity check: the same reading gives ex(17,17) = 51 and ex(19,19) = 58, both
consistent with the +2 sandwich 51+2 ≤ 54 ≤ 58−2.

### Lower bounds

The margin is measured against the best trivial baseline. "Implied" means another row's certificate gives the
value in one trivial step, either deleting vertex pairs or adding one vertex pair. Part C of the checker computes it.

| n | edges | class | best trivial baseline | margin | published lower bound | implied by |
|---|---|---|---|---|---|---|
| 36 | 136 | NEW-WEAK | 136 W(3) del. | 0 | 108 (arXiv:1111.3279) | – |
| 42 | 166 | NEW-STRONG | 165 W(3)+pairs | +1 | – | – |
| 43 | 169 | NEW-STRONG | 168 W(3)+pairs | +1 | – | n=42 + pair |
| 44 | 173 | NEW-STRONG | 172 W(3)+pairs | +1 | 132 (Balbuena 2009) | – |
| 45 | 177 | NEW-STRONG | 175 W(3)+pairs | +2 | – | n=46 − pair |
| 46 | 182 | NEW-STRONG | 179 W(3)+pairs | +3 | – | – |
| 47 | 186 | NEW-STRONG | 183 W(4) del. | +3 | – | n=48 − pair |
| 48 | 192 | NEW-STRONG | 188 W(4) del. | +4 | – | – |
| 49 | 196 | NEW-STRONG | 194 W(4) del. | +2 | – | n=48 + pair |
| 50 | 202 | NEW-STRONG | 200 W(4) del. | +2 | 200 (Gács–Héger; arXiv:1111.3279) | – |
| 51 | 207 | NEW-STRONG | 205 W(4) del. | +2 | – | n=50 + pair |
| 52 | 212 | NEW-STRONG | 210 W(4) del. | +2 | – | n=51 + pair |
| 53 | 217 | NEW-STRONG | 215 W(4) del. | +2 | – | – |
| 56 | 232 | NEW-WEAK | 232 W(4) del. | 0 | 224 | n=57 − pair |
| 57 | 238 | NEW-WEAK | 238 W(4) del. | 0 | – | n=58 − pair |
| 58 | 244 | NEW-WEAK | 244 W(4) del. | 0 | – | n=57 + pair |
| 60 | 256 | NEW-WEAK | 256 W(4) del. | 0 | 240 | – |
| 70 | 320 | NEW-WEAK | 320 W(4) del. | 0 | 210 (Balbuena 2009) | n=80 − pairs |
| 80 | 385 | NEW-WEAK | 385 W(4) del. | 0 | 320 | n=87 − pairs |
| 87 | 431 | NEW-STRONG | 430 W(4)+pairs | +1 | – | – |
| 88 | 434 | NEW-STRONG | 433 W(4)+pairs | +1 | – | n=87 + pair |
| 89 | 438 | NEW-STRONG | 437 W(4)+pairs | +1 | – | n=88 + pair |
| 90 | 442 | NEW-STRONG | 440 W(4)+pairs | +2 | – | – |
| 91 | 446 | NEW-STRONG | 444 W(4)+pairs | +2 | – | n=90 + pair |
| 92 | 450 | NEW-STRONG | 447 W(4)+pairs | +3 | – | n=91 + pair |
| 93 | 455 | NEW-STRONG | 451 W(4)+pairs | +4 | – | n=94 − pair |
| 94 | 460 | NEW-STRONG | 455 W(4)+pairs | +5 | – | – |
| 95 | 464 | NEW-STRONG | 459 W(4)+pairs | +5 | 380 (Balbuena 2009) | n=94 + pair |
| 96 | 468 | NEW-STRONG | 464 W(5) del. | +4 | – | n=95 + pair |
| 97 | 473 | NEW-STRONG | 470 W(5) del. | +3 | – | n=101 − 4 pairs |
| 98 | 480 | NEW-STRONG | 476 W(5) del. | +4 | – | n=97 + pair |
| 99 | 488 | NEW-STRONG | 483 W(5) del. | +5 | – | n=98 + pair |
| 100 | 496 | NEW-STRONG | 490 W(5) del. | +6 | – | n=99 + pair |
| 101 | 505 | NEW-STRONG | 496 W(5) del. | +9 | – | n=100 + pair |
| 102 | 509 | NEW-STRONG | 503 W(5) del. | +6 | – | n=101 + pair |
| 103 | 514 | NEW-STRONG | 509 W(5) del. | +5 | – | n=102 + pair |
| 104 | 520 | NEW-STRONG | 516 W(5) del. | +4 | – | n=103 + pair |
| 105 | 526 | NEW-STRONG | 524 W(5) del. | +2 | – | n=104 + pair |
| 115 | 593 | NEW-WEAK | 593 W(5) del. | 0 | 575 | n=117 − pairs |
| 117 | 608 | NEW-WEAK | 608 W(5) del. | 0 | – | – |
| 120 | 629 | NEW-WEAK | 629 W(5) del. | 0 | 600 | – |
| 125 | 668 | NEW-WEAK | 668 W(5) del. | 0 | 625 (D(3,5)) | – |
| 140 | 789 | NEW-WEAK | 789 W(5) del. | 0 | 420 (Balbuena 2009) | – |

How to read the "implied" column:
- Rows 97–105 form one chain. Each row follows from its neighbour, and n=97 follows from n=101. So the chain as a
  whole carries independent content, but no single row of it does.
- The referee's list of redundant rows was n = 43, 45, 47, 49, 56, 57, 58, 70, 80, 91, 92, 93, 95, 96, 98, 99, 100,
  103 and 104. It used deletion and the +2 pendant step. The general add-pair step also flags 51, 52, 88, 89, 97, 101,
  102 and 105.
- The W(3)+pairs and W(4)+pairs baselines come from a greedy chain, plus a randomized chain at n=44 and n=89, both
  computed during packaging. A cleverer choice of added pairs, or a W(q) deletion followed by additions, could close
  the +1 and +2 margins.

**Side notes.** These do not change any classification. A balanced bipartite girth-8 graph is also a general
girth-8 graph on 2n vertices:
- n=99 (488 edges on 198 vertices) and n=100 (496 on 200) beat Jacklinge12's self-published general girth-8 records,
  486 and 491. The referee noted this.
- n=52 (212 on 104 vertices) and n=53 (217 on 106) are each one more than this repo's `higher-girth` package values,
  211 and 216, for general ex(104;{C3..C7}) and ex(106;{C3..C7}). That package is unchanged here. Those two rows
  there should be updated to 212 and 217, using these certificates. (Resolved on 2026-12-22: those
  `higher-girth` rows now point to `../synthesis-graphs/`. That package holds 213 on 104 vertices, which is the n=53
  graph minus its two degree-2 vertices, and 217 on 106.)

### Update 2026-12-22: better values from the synthesis graphs

The synthesis session (branch `claude/wonderful-mayer-hfb7ft`) pooled every thread's graphs. It improved four rows
of this table by +1. The certificates are in [`../synthesis-graphs/`](../synthesis-graphs/) (`b8_n*.g6`), and that
package's checker verifies the balanced split and girth exactly 8. This package's files, `records.csv` and
`check_bip8.py` are unchanged.

| n | here | synthesis | referee class there | how the referee sees it |
|---|---|---|---|---|
| 91 | 446 | **447** | NEW-STRONG (thin, +1) | nothing published; best derivation found 446 (W(4) + pairs, Jacklinge12 n=184 minus 2, our neighbours) |
| 92 | 450 | **451** | NEW-STRONG (thin, +1) | nothing published; best derivation found 450 (W(4) + 7 pairs, our n=93 minus a pair) |
| 96 | 468 | **469** | NEW-WEAK | our n=94 certificate (460) plus 2 added pairs gives 469: a ledger fill-in |
| 105 | 526 | **527** | NEW-WEAK | our n=103 certificate (514) plus 2 added pairs gives 527: a ledger fill-in |

The referee's NEW-WEAK label for n = 96 and 105 means the new value follows from
our own neighbouring certificates. It still beats every W(q) deletion (464 and 524), so under this package's
convention those rows would stay NEW-STRONG and be marked "implied". This package's certificates also
give general girth-8 values, which are now packaged in `synthesis-graphs`:
- from n=53: 213 on 104 vertices, 215 on 105 and 217 on 106;
- from n=99: 488 on 198;
- from n=100: 492 on 199 and 496 on 200.


## Prior art (referee, 2026-12-22)

- **Upper bounds.** Neuwirth 2001 (arXiv:math/0102210, Thm 4.1). It is exact only at GQ orders. No claim here exceeds
  it.
- **Exact small values.** Afzaly–McKay's extremal-graph data page, the "b46" and "c34567" lists
  (https://users.cecs.anu.edu.au/~bdm/data/extremal.html). These are unpublished ("papers in preparation") and not
  peer-reviewed. They give ex(n,n) directly whenever some extremal graph splits evenly, which happens for n ≤ 31
  except 18, 20 and 27.
- **Regular girth-8 constructions** give the "published" column:
  - Abreu, Araujo-Pardo, Balbuena and Labbate, arXiv:1111.3279;
  - Balbuena, DMTCS 11 (2009);
  - Gács–Héger;
  - D(3,q) (Lazebnik–Ustimenko–Woldar).
  None of them tries to maximise edges.
- **Searched with no balanced table found:**
  - Hoory 2002; de Caen–Székely; García-Vázquez, Balbuena, Marcote and Valenzuela (2006/07);
  - Abajo–Diánez, DAM 158 (2010), which covers general graphs only;
  - Garnick–Nieuwejaar 1992 and Garnick–Kwong–Lazebnik, which cover girth 5;
  - OEIS, with several windows of both sequences;
  - Jacklinge12/high-girth-records girth8 (n = 177–200, all bipartite but unbalanced, for example parts (107,93));
  - AGT-Kulak (girth 5 only).
- **Not accessed:** Marshall's 2011 thesis, Table B.4, which covers general graphs. No House of Graphs balanced table
  was found, but that search was not exhaustive.
- `reference/source_wq_deletion_baselines.txt` holds the source package's own W(q) deletion baselines. They came from
  a tabu search and are superseded where the packaging search did better.

## How to verify

```
python3 -I check_bip8.py           # about 35 s
python3 -I check_bip8.py --quick   # skips the W(q) deletion search (part D3)
```

`check_bip8.py` uses only the Python 3 standard library. It was written fresh for this package. It does not import or
copy the search code (`gf.cpp`, `binduced.cpp`), the source package's `independent_check.py`, or the referee's `chk.py`.
It checks the following:

- **A. Certificates.** Each certificate is decoded with a strict graph6 parser. The checker confirms 2n vertices and E
  edges, and 2-colours the graph. A subset sum over components decides whether an (n,n) split exists. Girth is
  computed two ways: BFS from every root, and 1 + min over edges uv of dist_{G−uv}(u,v). Both must equal exactly 8,
  and an explicit 8-cycle must be verified. The superseded graphs are checked too.
- **B. Exact values.** The Afzaly–McKay sparse6 files in `reference/afzaly-mckay/` (SHA-256 pinned) are decoded. Each
  listed graph is re-checked: order, edges, bipartite, girth ≥ 8. Every achievable part size is listed, and the
  checker confirms that none is (n,n).
- **C. Dominance between rows.** For each row the checker computes what the other certificates give. It deletes
  vertex pairs greedily from every larger certificate, and adds one vertex pair to the n−1 certificate. The added
  pair is a new u–v edge, with u joined to old right vertices pairwise at distance ≥ 6 and v joined to old left
  vertices pairwise at distance ≥ 6, where every such left/right pair is at distance ≥ 5. Each constructed graph is
  re-checked. A row beaten this way is a FAIL; this is how n=96 was caught.
- **D. Trivial baselines.** The checker builds W(3), W(4) and W(5) from scratch over GF(q), with GF(4) by table. It
  verifies the explicit deletion witnesses for every NEW-WEAK row and every exact row, runs the W(3)/W(4) plus-pairs
  chain, and, unless `--quick` is given, runs its own seeded W(q) deletion search at every n.
- **E. `records.csv`.** Every value must equal its certificate. NEW-WEAK rows must be reached by a W(q) witness.
  NEW-STRONG rows must be above every baseline and every published value. The "implied" flags must match part C.
- **Self-tests:** Heawood (girth 6); W(2) = Tutte–Coxeter (girth 8, 45 edges); C8; C7 (not bipartite); K_{1,3} (no
  balanced split); two copies of K_{1,3} (balanced only through the subset sum); and rejection of a graph6 string
  with nonzero padding.

Output is in `CHECK_OUTPUT.txt`, with ALL CHECKS PASSED in about 33 s on Python 3.13. Certificate hashes are in
`certs/SHA256SUMS`. The referee independently checked all 46 original certificates, plus the n=97 473-edge graph,
with their own checker and with networkx 3.7.

## Caveats

- **The exact values depend on unrefereed data.** If Afzaly–McKay's lists for 36, 40 or 54 vertices are incomplete,
  only 54 ≤ ex(18,18) ≤ 55 (and similarly for n = 20 and 27) holds. The lower bounds are W(3) deletions, so the
  only content is the reading of the Afzaly–McKay upper bound.
- **The NEW-STRONG margins are against our own trivial baselines.** Those baselines come from heuristic searches,
  not proofs. Fifteen rows are +1 or +2, so a stronger W(q) deletion or extension search could turn some of them
  NEW-WEAK. Nothing is published for n = 42–53 or 87–105, so "new" here means "not in any source we found".
- **The n = 96 value (468) has not been refereed.** It was found while packaging. The 466 value that the referee
  saw is still valid as a weaker bound.
- **No House of Graphs table was found, but that search was not exhaustive.** Marshall's thesis was not accessible,
  though it covers general graphs, not balanced bipartite ones. Re-check OEIS and arXiv right before announcing
  anything.
- **The search code is not in this package.** The source package (`code/gf.cpp`, `bdriver.py`, `binduced.cpp`, about
  1.5 h on 4 cores) is in the session scratchpad, not in this repo. The certificates stand on their own.

## Credit

- Afzaly and McKay, extremal-graph data for {C4,C6}-free bipartite (b46) and girth-≥8 (c34567) graphs.
- Neuwirth (2001), for the upper bound and GQ equality.
- Abreu, Araujo-Pardo, Balbuena and Labbate (arXiv:1111.3279); Balbuena (DMTCS 2009); Gács–Héger;
  Lazebnik–Ustimenko–Woldar. These give the regular-graph lower bounds.
- Jacklinge12/high-girth-records (GitHub, self-published, AI-generated), for the general girth-8 values at 177–200
  vertices.
