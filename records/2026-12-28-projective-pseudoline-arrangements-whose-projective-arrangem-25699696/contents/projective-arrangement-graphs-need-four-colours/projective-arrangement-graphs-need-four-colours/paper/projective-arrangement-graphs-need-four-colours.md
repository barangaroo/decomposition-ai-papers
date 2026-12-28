---
title: "Projective Pseudoline Arrangements Whose Projective Arrangement Graphs Need Four Colours: Infinitely Many, and None With 7 to 11 Pseudolines"
subtitle: "Every simple projective arrangement of $n\\equiv2\\pmod 6$ pseudolines with the maximum number $(n(n-1)-5)/3$ of triangles has a projective arrangement graph (crossings as vertices, adjacent when cyclically consecutive along a pseudoline) that is not 3-colourable; such arrangements exist for every $n=24\\cdot2^t+2$, so a conjecture of Chiu, Felsner, Scheucher, Schröder, Steiner and Vogtenhuber fails for infinitely many $n$. Every arrangement of 7 to 11 pseudolines is 3-colourable"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25699696 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

The projective arrangement graph of a simple arrangement of $n$ pseudolines in the projective plane has the crossings as vertices. Two crossings are adjacent when they are cyclically consecutive along a pseudoline. A proper 3-colouring of this graph is the same as an antipodal 3-colouring of the arrangement graph of the corresponding great-pseudocircle arrangement on the sphere. Chiu, Felsner, Scheucher, Schröder, Steiner and Vogtenhuber conjectured that such a colouring exists for every $n\ge7$ [2, Conjecture 17(c)]. Roch restates this as Conjecture 3 of the dissertation [1]. Seamons [3] refuted it with one arrangement of 26 great circles, using a count of triangles and one pentagon.

We record three consequences. First, every simple projective arrangement with $n\equiv2\pmod3$ pseudolines and at least $(n(n-1)-5)/3$ triangles has a graph that needs four colours. For $n\equiv2\pmod6$ these are exactly the arrangements with the most triangles possible, whose structure (one pentagon of edges on no triangle) Blanc already determined [4]. Second, by Blanc's existence result for such arrangements [4], the conjecture fails for every $n=24\cdot2^t+2$ ($t\ge0$). We give explicit arrangements for $n=26,50,98,194$, checked by two separate programs. Both facts follow at once from [3] and [4]. Third, by two independent exhaustive computations, the conjecture holds for $7\le n\le11$. For $n=5$ and for two of the four arrangements with $n=6$ four colours are needed. So the smallest counterexample has between 12 and 26 pseudolines; Chiu et al.'s experiments behind the threshold $n\ge7$ are not published, and this computation probably repeats part of them. Standard-library Python programs replay the certificates in a few seconds. Preprint, not peer reviewed.

# 1. Introduction and prior work

A **simple projective arrangement** $\mathcal A$ of $n$ pseudolines is a family of $n$ simple closed noncontractible curves in the real projective plane, any two crossing exactly once, with no point on three of them. Its **projective arrangement graph** $\overline G_{\mathcal A}$ has the $\binom n2$ crossings as vertices. Along each pseudoline the $n-1$ crossings lie on a cycle, and two crossings are adjacent when they are consecutive on that cycle. Roch [1, p. 34] defines $\overline G_{\mathcal A}$ from a Euclidean arrangement: the edges of the arrangement graph, plus one edge per pseudoline joining its first and last crossing. This is the same graph. It is 4-regular, so Brooks' theorem gives $\chi(\overline G_{\mathcal A})\le4$ for $n\ge5$. Lifting $\mathcal A$ to the sphere gives a centrally symmetric arrangement of great-pseudocircles. Proper colourings of $\overline G_{\mathcal A}$ are exactly the colourings of the spherical arrangement graph that give antipodal crossings the same colour [1, p. 34], [3, Section 1]. We write $la$ for the crossing of pseudolines $l$ and $a$.

Felsner, Hurtado, Noy and Streinu conjectured that the arrangement graph of every simple arrangement of great circles is 3-colourable [7] (cited as stated in [2, Conjecture 1]). Chiu et al. proved this for triangle-saturated great-pseudocircle arrangements [2, Theorem 2]. Based on computer experiments with small arrangements, they proposed three strengthenings, of which the third reads:

> [2, Conjecture 17(c)] Every simple arrangement of $n \ge 7$ great-pseudocircles has an antipodal 3-coloring.

The journal version of [2] numbers it Conjecture 8(c), as cited by Roch, who restates it as [1, Conjecture 3, p. 34]: $\chi(\overline G_{\mathcal A})=3$ for every simple projective arrangement of $n\ge7$ pseudolines.

Seamons [3] refuted the conjecture, observing that the triangle–pentagon structure of a triangle-maximal arrangement of the kind Blanc constructed [4] rules out three colours. Seamons used a simple projective arrangement of 26 pseudolines with 215 triangles. In it the 215 triangles together with one pentagon cover every crossing exactly twice. Hence every independent set has at most 108 of the 325 vertices, and three colours do not suffice. Seamons realised this with 26 great circles whose integer coordinates round straight-line data of Parpalak and Utkin [5]. Seamons states one example and makes no claim about other $n$. The same counting, for one face class of a 4-regular planar graph made of triangles and a single pentagon, is [2, Lemma 5].

Blanc [4, Lemma 3.0.8] proved that when a projective arrangement with $n\equiv2\pmod6$ has $(n(n-1)-5)/3$ triangles, the five segments on no triangle bound a pentagon, and [4, Corollary 5.0.13] gives such arrangements for every $n=24\cdot2^t+2$. This note records three things that, as far as we found, are not stated explicitly in [2], [3] or [4], although the first two follow at once from them.

- Seamons' counting applies to every arrangement with $n\equiv2\pmod 3$ and $(n(n-1)-5)/3$ triangles (Theorem 3; for $n\equiv2\pmod 6$ the pentagon is Blanc's).
- Combined with [4, Corollary 5.0.13], this gives infinitely many counterexamples (Corollary 4).
- An exhaustive computation shows that no counterexample has 7 to 11 pseudolines (Theorem 5).

We searched arXiv, OpenAlex (including the works citing [2], [4] and Roch's earlier paper on colouring problems for pseudoline arrangements), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub and the web on 28 December 2026. We searched for the conjecture and in words ("antipodal 3-coloring great-pseudocircle arrangement", "projective arrangement graph 3-colorable pseudolines", "chromatic number arrangement graph great circles" and others). Only [3] addresses the conjecture. This is not a claim of priority. Theorem 3 and Corollary 4 are immediate consequences of [3] and [4].

![The 26-pseudoline arrangement of [3] in the affine chart $Z=1$: 25 straight lines with the integer coefficients of [3, Table 1]; the 26th pseudoline is the line at infinity. Exact data. Shaded: the 190 bounded triangles (25 more triangles meet the line at infinity). Red: the pentagon, whose five edges are the only edges of the projective arrangement graph lying on no triangle. Panel (b) enlarges the region around the pentagon. The drawing script asserts the counts 215, 190 and 5.](figures/fig1_witness.pdf){width=100%}

: Known results on 3-colouring projective (antipodal) arrangement graphs. Here $p_3$ is the number of triangles.

| Source | Arrangements | Statement |
|:------------|:---------------------------|:---------------------------|
| Brooks; [1, p. 34] | all simple, $n\ge5$ | $\chi(\overline G_{\mathcal A})\le4$ |
| [2, Conjecture 17(c)] | all simple, $n\ge7$ | conjectured $\chi(\overline G_{\mathcal A})=3$ |
| [3] | one arrangement, $n=26$ (great circles) | $\chi(\overline G_{\mathcal A})=4$ |
| Theorem 3 (here) | $n\equiv2\pmod3$, $p_3\ge(n(n-1)-5)/3$ | $\chi(\overline G_{\mathcal A})=4$ |
| Corollary 4 (here) | $n=24\cdot2^t+2$, $t\ge0$ | some arrangement has $\chi(\overline G_{\mathcal A})=4$ |
| Theorem 5 (here) | all simple, $7\le n\le11$ | $\chi(\overline G_{\mathcal A})=3$ (exhaustive) |
| Theorem 5 (here) | $n=5$; $n=6$ | $\chi=4$ for the unique one; for 2 of 4 |

# 2. Results

Lemmas 1 and 2, on which the proofs rest, are stated and proved in Section 3.

**Theorem 3.** Let $n\ge5$ with $n\equiv2\pmod3$, and let $\mathcal A$ be a simple projective arrangement of $n$ pseudolines with at least $(n(n-1)-5)/3$ triangular cells. Then $\overline G_{\mathcal A}$ has exactly $(n(n-1)-5)/3$ triangles (3-cycles). They are pairwise edge-disjoint, and the remaining five edges form a 5-cycle. Hence $\alpha(\overline G_{\mathcal A})\le(n(n-1)-2)/6<\binom n2/3$ and $\chi(\overline G_{\mathcal A})=4$.

For $n\equiv2\pmod6$, $(n(n-1)-5)/3$ is the largest possible number of triangles [4, Theorem 2 and Lemma 3.0.8], and Blanc's Lemma 3.0.8 already shows that at equality the five segments on no triangle bound a pentagon; with Seamons' count [3], Theorem 3 says that every triangle-maximal arrangement is a counterexample. Our proof recovers the 5-cycle from parity and also shows that at equality every 3-cycle is a triangular cell. For odd $n\ge7$ the hypothesis cannot hold, because then $p_3\le n(n-2)/3$ [4, Corollary 2.0.7]. For $n=5$ it holds: the unique arrangement has 5 triangles.

**Corollary 4** (Theorem 3 with [4, Corollary 5.0.13]). For every $t\ge0$ there is a simple projective arrangement of $n=24\cdot2^t+2$ pseudolines with $\chi(\overline G_{\mathcal A})=4$. For $t=0$ it can be taken to consist of great circles [3]. For $t\le3$ ($n=26,50,98,194$), an explicit arrangement is given in the archive.

**Theorem 5** (computer-assisted). For $7\le n\le11$, every simple projective arrangement of $n$ pseudolines has $\chi(\overline G_{\mathcal A})=3$. (The numbers of isomorphism classes, 11, 135, 4382, 312356 and 41848591, are those of OEIS A006248; the programs reproduce them for $n\le10$.) For $n=5$ the unique arrangement has $\chi=4$. For $n=6$, two of the four classes have $\chi=4$: the arrangement whose graph has 10 3-cycles (10 triangles and 6 pentagons), and one whose graph has 7 3-cycles.

**Proposition 6.** Let $n\ge5$, and suppose every edge of $\overline G_{\mathcal A}$ lies on a 3-cycle. Let $H$ have one vertex per 3-cycle and one edge per crossing, joining the two 3-cycles through it. Then $H$ is a simple cubic graph, $\overline G_{\mathcal A}$ is the line graph of $H$, and $\chi(\overline G_{\mathcal A})=3$ if and only if $H$ is 3-edge-colourable. For the saturated arrangement with $n=6$, $H$ is the Petersen graph.

Proposition 6 is the projective counterpart of the cubic premedial graph of Chiu et al. [2, Theorem 2 and the discussion before Theorem 3]. It explains one of the two failures at $n=6$ (the other arrangement is not saturated). A triangle-saturated arrangement with a non-3-edge-colourable triangle graph would be a counterexample of a different kind. None exists for $n\le11$ (Theorem 5). For $n=12$ no arrangement is triangle-saturated [4, Theorem 3], so this mechanism cannot occur there; whether some other counterexample with 12 pseudolines exists is open.

# 3. Proofs

: How the statements depend on each other and on the literature.

| Statement | Uses |
|:-----------|:------------------------------------|
| Lemma 1 | definitions only |
| Lemma 2 | known ([2, Lemma 5], [3, Lemma 2]); proved here for completeness |
| Theorem 3 | Lemma 1, Lemma 2, Brooks' theorem |
| Corollary 4 | Theorem 3; [4, Corollary 5.0.13] (from Figure 4, Lemma 4.0.9, Corollary 4.0.10); for $t\le3$ the explicit words |
| Theorem 5 | two exhaustive programs (Section 4) |
| Proposition 6 | Lemma 1 |

**Lemma 1.** Let $n\ge5$.
(a) Every 3-cycle of $\overline G_{\mathcal A}$ has vertex set $\{la,lb,ab\}$ for three distinct pseudolines $l,a,b$.
(b) Two distinct 3-cycles of $\overline G_{\mathcal A}$ share no edge.
(c) The corners of a triangular cell span a 3-cycle, and distinct triangular cells give distinct 3-cycles. So the number $p_3(\mathcal A)$ of triangular cells is at most the number of 3-cycles.

*Proof.* Two crossings share at most one pseudoline. So an edge, which joins two crossings consecutive on a pseudoline $l$, lies on $l$ only. Each cycle of a pseudoline has length $n-1\ge4$.

(a) Let $u,v,w$ be a 3-cycle with $u=la$, $v=lb$ on the pseudoline $l$ of the edge $uv$. If $w$ also contained $l$, then $u,v,w$ would be pairwise consecutive on a cycle of length at least 4, which is impossible. So $w$ shares a pseudoline with $la$ other than $l$, namely $a$, and one with $lb$, namely $b$. Hence $w=ab$.

(b) By (a), a 3-cycle through the edge $la\,lb$ has third vertex $ab$.

(c) The sides of a triangular cell lie on three pseudolines $l,a,b$. Its corners are $la,lb,ab$, and its sides are edges of the graph. On $l$, the crossings $la$ and $lb$ are joined by at most one edge, so two triangular cells with the same corners have the same three sides. At $la$ the four edges alternate between $l$ and $a$ in the rotation. The two sides at $la$ are rotation-consecutive, and two rotation-consecutive edges of a degree-4 vertex bound exactly one corner. So the two cells have the same corner at $la$ and coincide. $\square$

**Lemma 2** ([2, Lemma 5], [3, Lemma 2 and p. 2]). Let $G$ be a 4-regular graph whose edge set is the disjoint union of the edge sets of $t$ triangles and one 5-cycle $C$. Then $2\alpha(G)\le t+2$, and $G$ has no proper 3-colouring.

*Proof.* Every vertex lies on exactly two members of the family. A triangle contains at most one vertex of an independent set and $C$ at most two, so $2\alpha\le t+2$.

Suppose $c$ is a proper 3-colouring, and let $V_a$ be the class of a colour $a$. Each triangle has exactly one vertex of each colour. A vertex $v$ lies on $(4-\deg_C v)/2$ triangles. Counting pairs (vertex of $V_a$, triangle through it) gives $t=2|V_a|-|V_a\cap V(C)|$. So $|V_a\cap V(C)|\equiv t\pmod 2$ for all three colours. But in a proper 3-colouring of a 5-cycle the colour multiplicities are $2,2,1$ in some order, because an independent set of $C_5$ has at most two vertices. These multiplicities do not all have the same parity, a contradiction. $\square$

*Proof of Theorem 3.* Let $T$ be the set of all 3-cycles. By Lemma 1(b),(c) they are pairwise edge-disjoint and $|T|\ge(n(n-1)-5)/3$. Let $R$ be the set of edges on no 3-cycle. Since $\overline G_{\mathcal A}$ has $2\binom n2=n(n-1)$ edges, $|R|=n(n-1)-3|T|\le5$. Also $|R|\equiv n(n-1)\equiv2\pmod 3$, so $|R|\in\{2,5\}$. A vertex on $\tau$ members of $T$ has $R$-degree $4-2\tau$, which is even. So $R$ is an edge-disjoint union of cycles, none of length 3, because every 3-cycle is in $T$. Total length 2 is impossible, and total length 5 forces a single 5-cycle. Hence $|R|=5$, $|T|=(n(n-1)-5)/3$, and Lemma 2 applies. Moreover $|T|\ge p_3(\mathcal A)\ge(n(n-1)-5)/3=|T|$, so by Lemma 1(c) every 3-cycle is a triangular cell.

For $n\equiv2\pmod 3$, $t+2=(n(n-1)+1)/3$ is odd, so $\alpha\le\lfloor(t+2)/2\rfloor=(n(n-1)-2)/6$. Then $3\alpha<n(n-1)/2=|V|$, so $\chi\ge4$. Brooks' theorem gives $\chi\le4$: the graph is connected, 4-regular and not $K_5$, since it has $\binom n2\ge10$ vertices. $\square$

*Proof of Corollary 4.* Blanc [4, Corollary 5.0.13] shows that the bound $(n(n-1)-5)/3$ of [4, Theorem 2] is reached for every $n=24\cdot2^t+2$. The proof starts from the 26-pseudoline arrangement of [4, Figure 4] and applies the doubling lemma [4, Lemma 4.0.9] through [4, Corollary 4.0.10], which maps a projective arrangement of $n$ pseudolines reaching the bound to one of $2n-2$ pseudolines reaching it. Theorem 3 applies to each of these arrangements. For $t=0$, the great circles of [3] form an arrangement with 215 triangles (Figure 1; checked in the archive).

For $t\le3$ we do not rely on the proof of the doubling lemma, which [4] presents with figures, nor on [4, Figure 4]. The program `doubling.py` performs the doubling on wiring diagrams, starting from the great circles of [3]. It replaces one pseudoline by a bundle of wires that cross each other in rounds of odd-even transposition, one round between consecutive crossings of the replaced pseudoline. It produces reduced words of the longest permutation, that is, simple arrangements, for $n=50,98,194$. Two separate programs check that their graphs have $(n(n-1)-5)/3$ edge-disjoint triangles and a 5-cycle as the remaining edges. $\square$

*Proof of Proposition 6.* By Lemma 1(b) the 3-cycles partition the edge set, and each vertex, having degree 4, lies on exactly two of them. So $H$ is cubic. Two vertices are adjacent exactly when they lie on a common 3-cycle, that is, when the corresponding edges of $H$ share an end. Two edges of $H$ cannot share both ends, since two crossings lying on the same two edge-disjoint triangles would make those triangles share the edge between them. So $\overline G_{\mathcal A}=L(H)$, and its vertex colourings are the edge colourings of $H$. For $n=6$, `small.py` shows that $H$ is cubic with 10 vertices and girth 5. The Petersen graph is the only such graph. $\square$

# 4. Verification

All programs are in the archive. The quick checks are in `verify/` (Python 3.9 or later, standard library only; each refuses to run under `python -O`). Total time: under 60 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

: Quick replay (run in `verify/`).

| Command | What it checks |
|:--------------|:----------------------------------------------|
| `python3 witness26.py` | the great circles of [3, Table 1], in exact rational arithmetic, by two separate parametrisations: simple, 325 vertices, 215 edge-disjoint 3-cycles, remaining edges a 5-cycle, $\alpha\le108$ |
| `python3 doubling.py` | rebuilds the arrangements for $n=26,50,98,194$ by doubling and checks they equal the shipped words |
| `python3 recount.py` | separate code: recounts 3-cycles and remaining edges of the shipped words |
| `python3 small.py` | Theorem 5 for $n=4,\dots,8$ and Proposition 6 at $n=6$: all commutation classes, projective classes by canonical form, exact colouring |
| `python3 stress.py` | 86 attacks: Lemma 2 exhaustively on $C_5$ and $n=5$; the false variant "triangles plus any even leftover" refuted on 56 wiring words (one projective class) of 8 pseudolines with 16 triangles; corrupted and perturbed certificates rejected; `-O` refused |

The cases $n=9,10,11$ of Theorem 5 use two independent heavy programs in `enumeration/`, with their recorded outputs.

*Method A* (`enumeration/method_a/proj3.c`, C). Every simple projective arrangement of $n$ pseudolines arises from a simple Euclidean arrangement of $n-1$ pseudolines by adding the line at infinity: take any pseudoline to infinity. Euclidean arrangements of $m$ pseudolines are commutation classes of reduced words of the longest permutation of $m$ letters. The program enumerates the lexicographically least word of each class, builds the projective graph, colours it by exact backtracking and re-checks the colouring. The class counts 1232944 and 112018190 for $m=8,9$ agree with OEIS A006245.

For $n=11$ the program keeps only words in which the cell between the line at infinity and the two lowest wires at the left end is a triangle (letter 1 before letter 2). This loses no projective class. Every simple projective arrangement has a triangle ([1, Section 3.1.2, p. 69], attributing this to Levi); take a side $\ell$ of a triangle $\Delta$ as the line at infinity. The rest is a Euclidean arrangement in which $\Delta$ is an unbounded cell. A Euclidean arrangement with any unbounded cell marked as its north cell can be drawn as a wiring diagram with that cell on top: the arrangement graph of a marked arrangement is acyclic [1, Lemma 2.1], citing Felsner and Weil, and a topological order of it gives the wiring diagram [1, Section 2.1.1]. The unbounded cells of a wiring diagram, in cyclic order, are the top cell, the cells between consecutive wires at the left end, the bottom cell and the cells at the right end. Marking as north the unbounded cell that lies $m-1$ steps before $\Delta$ in this cyclic order therefore puts $\Delta$ between the two lowest wires at the left end. Since $\Delta$ is a triangle, those two wires cross before either meets another wire, which means letter 1 precedes letter 2. For $n\le8$ the restricted and unrestricted runs give the same projective classes. The $n=11$ run covered 4,716,589,110 words in about 3.3 hours on 3 cores, with no failure.

*Method B* (`enumeration/method_b/`, Python, written separately with Google Antigravity). It builds arrangements by single-element extensions on the centrally symmetric cell complex of the sphere and identifies isomorphic ones by a canonical form. Class counts 1, 1, 1, 4, 11, 135, 4382, 312356 for $n=3,\dots,10$ agree with OEIS A006248. Every class is coloured, and every colouring is re-verified. Every arrangement of 11 pseudolines arises from one of 10 by adding a pseudoline, and a new pseudoline corresponds to a monotone path in the dual graph of the sphere's cell complex from a cell to its antipode. The program lists every such path, the same generator that reproduces the class counts up to $n=10$. For $n=11$ it colours all 462,112,413 single-element extensions of the 312356 classes with $n=10$, with repeats, and finds no failure.

The two methods agree on every $n\le11$: both find the same failures at $n=5,6$ and none for $7\le n\le11$.

# 5. Scope and limits

- The conjecture was refuted by Seamons [3]. Theorem 3 and Corollary 4 are immediate consequences of [3] and of Blanc's Lemma 3.0.8 and Corollary 5.0.13 [4], recorded because they are not stated explicitly there.
- Corollary 4 for $t\ge4$ rests on Blanc's Corollary 5.0.13 and doubling lemma [4, Lemma 4.0.9], whose proof is given with figures. For $t\le3$ explicit words are checked.
- For $t\ge1$ the arrangements of Corollary 4 are pseudoline arrangements. Whether they are stretchable is not addressed.
- Corollary 4 covers only $n=24\cdot2^t+2$. If triangle-maximal arrangements exist for every $n\equiv2\pmod 6$, $n\ge26$, as conjectured in [4], Theorem 3 gives a counterexample for each such $n$. The triangle-maximal 26-pseudoline arrangements enumerated by Parpalak and Utkin [6] (2324 classes) are all counterexamples by Theorem 3. Their published examples for larger $n$ [6] have one triangle fewer than Theorem 3 requires.
- No counterexample is known with $n\not\equiv2\pmod6$, $n\ge7$, or with $12\le n\le25$. The counting of Lemma 2 cannot produce one, because for those $n$ the hypothesis of Theorem 3 fails.
- Theorem 5 for $n\ge9$ rests on computer enumerations that are too long for the quick replay. Their outputs are recorded, and the two programs are independent.
- [7] was not read; it is cited as stated in [2]. The journal version of [2] was not read; its numbering is taken from [1].
- The proofs were checked by AI referees, not peer reviewed or formalised.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems (Claude; Method B of the enumeration was written with Google Antigravity); the author directed the work.

# References

[1] S. M. Roch. *Arrangements: Combinatorial and Computational Problems.* Doctoral dissertation, TU Berlin, 2026. doi:10.14279/depositonce-25298.

[2] M.-K. Chiu, S. Felsner, M. Scheucher, F. Schröder, R. Steiner, B. Vogtenhuber. Coloring circle arrangements: new 4-chromatic planar graphs. arXiv:2205.08181v1, 2022. Journal version: European Journal of Combinatorics 121 (2024), 103839, doi:10.1016/j.ejc.2023.103839.

[3] J. W. G. Seamons. A counterexample to the antipodal colouring conjecture for great-pseudocircle arrangements. Zenodo preprint, 2026. doi:10.5281/zenodo.22969049.

[4] J. Blanc. The best polynomial bounds for the number of triangles in a simple arrangement of n pseudo-lines. arXiv:0801.2845v2, 2008. Published in Geombinatorics 21 (2011), 5–17 (journal version not read; bibliographic data as listed in [3]).

[5] R. Parpalak, D. Utkin. The $18\cdot2^t+1$ triangle-maximal series of straight lines. arXiv:2604.22035v1, 2026.

[6] R. Parpalak, D. Utkin. Enumeration and classification of triangle-maximal pseudoline arrangements. arXiv:2607.29236v1, 2026.

[7] S. Felsner, F. Hurtado, M. Noy, I. Streinu. Hamiltonicity and colorings of arrangement graphs. Discrete Applied Mathematics 154 (2006), 2470–2483, doi:10.1016/j.dam.2006.04.006.
