---
title: "Infinitely Many Line Arrangements Whose Arrangement Graphs Have Odd Chromatic Number Three"
subtitle: "For each positive integer $t$, doubling each side line of a regular $(6t+3)$-gon in a fixed rotational pattern gives $12t+6$ lines; their crossings, joined when consecutive along a line, can be properly 3-coloured so that every crossing sees some colour an odd number of times among its neighbours. This answers the second part of a conjecture of Roch"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25692736 · Preprint, not peer reviewed"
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

The arrangement graph of a simple arrangement of pseudolines has the crossings as vertices. Two crossings are adjacent when they are consecutive along a pseudoline. An odd colouring of a graph is a proper vertex colouring in which every vertex has a colour that occurs an odd number of times in its neighbourhood. In his 2026 dissertation, Roch conjectured that every simple Euclidean or projective arrangement has odd chromatic number at most four. He also conjectured that some infinite family of Euclidean arrangements has odd chromatic number exactly three. We prove the second statement with straight lines. For every integer $t\ge1$, replace each side line $\langle x,e(\theta_k)\rangle=1$ of a regular $(6t+3)$-gon circumscribed about the unit circle by the two lines $\langle x,e(\theta_k)\rangle=1+\varepsilon$ and $\langle x,e(\theta_k-\delta)\rangle=1-\varepsilon$, with $0<\delta\ll\varepsilon$ small and the same turn $-\delta$ for every side. The resulting arrangement of $12t+6$ lines has an arrangement graph with odd chromatic number $3$. The colouring is given by a closed formula that is equivariant under the rotation of the polygon. The proof reduces the check to at most 21 local classes, the same for every $t\ge2$ (17 of them occur for $t=1$), and these are listed in a table. Standard-library Python programs check the formula on every member with $t\le 30$ and the straight-line crossing orders for $m=3,9,15,21,27,33$. Two smaller observations: the first statement of the conjecture, read literally, fails for simple projective arrangements of four and five pseudolines, which need five colours; and the projective arrangement graph of a simple arrangement of $n\ge4$ pseudolines cannot have odd chromatic number three when $n\equiv 2,3\pmod 4$. Preprint, not peer reviewed.

# 1. Introduction and prior work

A simple Euclidean arrangement of $n$ pseudolines is a family of $n$ simple curves in the plane, each unbounded in both directions, such that every two curves cross exactly once and no point lies on three of them. Following Roch [1, Section 2.1, p. 7], its **arrangement graph** $G_{\mathcal A}$ has the crossings as vertices; edges correspond to the arcs between two successive crossings along a pseudoline. For the projective arrangement graph $\overline{G_{\mathcal A}}$, each pseudoline also contributes an edge between its first and its last crossing [1, p. 34]. An **odd colouring** of a graph is a proper vertex colouring such that every vertex has a colour that is used an odd number of times in its neighbourhood. The **odd chromatic number** $\chi_o$ is the least number of colours in an odd colouring [1, p. 34]. All arrangements considered below have $n\ge3$ pseudolines, so their graphs have no isolated vertices (every pseudoline carries at least two crossings); `common.py` checks the odd condition at vertices of positive degree, which is then every vertex.

Roch [1, pp. 34–35] notes that $\chi_o(G_{\mathcal A})\le 6$ by a colouring of the rows of a wiring diagram. He notes that a pair of adjacent triangles of the Euclidean arrangement (shaded in [1, Figure 2.26]) implies $\chi_o(G_{\mathcal A}),\chi_o(\overline{G_{\mathcal A}})\ge 4$. He reports that, by computer, among arrangements without such a pair there seem to be only few with odd chromatic number three, and he draws an arrangement of 8 pseudolines with $\chi_o(G_{\mathcal A})=3$ [1, Figure 2.27]. He then states:

> **Conjecture 4** [1, p. 35]. For every simple Euclidean or projective arrangement of pseudolines $\mathcal A$, the arrangement graph can be odd colored using four colors, i.e. $\chi_o(G_{\mathcal A}),\chi_o(\overline{G_{\mathcal A}})\le 4$. Moreover, there exists an infinite family of arrangements $\mathcal A$ with $\chi_o(G_{\mathcal A})=3$.

The second sentence concerns the Euclidean graph $G_{\mathcal A}$; the symbol carries no overline in the source. We prove it (Theorem 1), for arrangements of straight lines. Roch's earlier paper on colouring problems for pseudoline arrangements [2] does not treat odd colourings.

We found no earlier proof of either statement of Conjecture 4. We searched arXiv, OpenAlex (including the works citing [1] and [2]), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub code, issues and pull requests, and the web, on 27 December 2026, and checked the citing works and Roch's later papers again on 28 December 2026. We searched by the conjecture and in words ("odd coloring pseudoline arrangement graph", "odd chromatic number arrangement graph", "proper conflict-free coloring arrangement graph" and others; the log is in the archive). This is not a claim of priority.

![Wiring diagram of the doubled regular $9$-gon ($t=1$, $n=18$ lines, $153$ crossings), exact. Each crossing is drawn in its colour under the formula of Theorem 1 (blue $0$, red $1$, green $2$). The drawing script asserts that this is an odd colouring of the arrangement graph. Wiring diagrams are explained in Section 3.1.](figures/fig1_wiring.pdf){width=100%}

| Source | Arrangements | Statement |
|:---------------|:-----------------------|:---------------------------|
| Roch [1, p. 34] | all simple Euclidean | $\chi_o(G_{\mathcal A})\le 6$ |
| Roch [1, p. 35] | with a pair of adjacent (Euclidean) triangles | $\chi_o(G_{\mathcal A}),\chi_o(\overline{G_{\mathcal A}})\ge4$ |
| Roch [1, Fig. 2.27] | one arrangement, $n=8$ | $\chi_o(G_{\mathcal A})=3$ |
| Roch [1, Conj. 4] | all simple Euclidean or projective | $\le 4$ (conjectured); infinitely many with $\chi_o(G_{\mathcal A})=3$ (conjectured) |
| Theorem 1 | doubled regular $(6t+3)$-gon as in Section 2, $n=12t+6$, integer $t\ge1$ (lines) | $\chi_o(G_{\mathcal A})=3$ |
| Proposition 2 | all simple, $n=4,5$ | $\chi_o(\overline{G_{\mathcal A}})=5$ |
| Proposition 3 | all simple, $n\ge4$, $n\equiv 2,3 \pmod 4$ | $\chi_o(\overline{G_{\mathcal A}})\ne3$ |

Table: Known statements on odd colourings of arrangement graphs and the results of this paper.

# 2. Results

Let $t\ge1$ be an integer, $m=6t+3$ and $q=(m-1)/2=3t+1$. Write $e(\varphi)=(\cos\varphi,\sin\varphi)$. Fix $0<\varphi_0<\pi/m$ and put $\theta_k=2\pi k/m+\varphi_0$ for $k\in\mathbb Z_m$. For $\varepsilon,\delta>0$ let
$$L_k^0=\{x:\langle x,e(\theta_k)\rangle=1+\varepsilon\},\qquad L_k^1=\{x:\langle x,e(\theta_k-\delta)\rangle=1-\varepsilon\}.$$
For $\varepsilon=\delta=0$ these are the side lines of a regular $m$-gon circumscribed about the unit circle, each taken twice. Call the arrangement of the $2m$ lines $\mathcal A_t$ (for $\varepsilon,\delta$ as in Lemma 4).

**Theorem 1.** For every integer $t\ge1$ and all sufficiently small $\varepsilon>0$ and $\delta>0$ with $\delta$ small compared with $\varepsilon$, $\mathcal A_t$ is a simple arrangement of $12t+6$ straight lines and $\chi_o(G_{\mathcal A_t})=3$.

So the second statement of Conjecture 4 holds.

**Proposition 2.** For every simple arrangement $\mathcal A$ of $n=4$ or $n=5$ pseudolines, $\chi_o(\overline{G_{\mathcal A}})=5$ and $\chi_o(G_{\mathcal A})=4$.

So the first statement of Conjecture 4, read literally, fails for simple projective arrangements with $n=4,5$. This also differs from the remark in [1, p. 35] that for $n>3$ no arrangement requiring more than four colours was found. For $n=4$ the projective graph is the octahedron; its value is elementary and we do not claim it as new.

**Proposition 3.** Let $G$ be a finite simple 4-regular graph with an odd 3-colouring. Then every colour class has even size. Consequently $\chi_o(\overline{G_{\mathcal A}})\neq 3$ for every simple arrangement of $n\ge4$ pseudolines with $n\equiv 2,3\pmod 4$.

# 3. Proofs

## 3.1 Notation

Name the crossings of $\mathcal A_t$ as follows (bundle indices mod $m$):

- $T(k)=L_k^0\cap L_k^1$;
- $X(k,d,a,b)=L_k^a\cap L_{k+d}^b$ for $1\le d\le q$ and $a,b\in\{0,1\}$.

Since $m$ is odd, each pair of distinct bundles is $\{k,k+d\}$ for exactly one $k$ and one $d\in\{1,\dots,q\}$. So these are the $m+4mq=\binom{2m}{2}$ crossings, each named once.

A **wiring diagram** draws a Euclidean arrangement of $n$ pseudolines as $n$ horizontal wires on tracks $1,\dots,n$. A letter $r$ of a word over $\{1,\dots,n-1\}$ is a crossing of the wires on tracks $r$ and $r+1$. Every simple Euclidean arrangement has such a drawing [1, Section 2.1.1, p. 8], and the arrangement graph can be read from the word. The archive builds $\mathcal A_t$ as a word (Section 4).

| Step | Uses | Gives |
|:---|:---|:---|
| Lemma 4 | formula (1), $m$ odd | order of crossings on every line; simplicity |
| Lemma 5 | Lemma 4 | neighbourhoods |
| rotation | Lemmas 4, 5, $3\mid m$ | reduction to bundle index $0$ |
| bands | Lemma 5, $q\ge4$ | reduction to at most 21 classes |
| Table 3 | Lemma 5, colour formula | every class is proper and odd |
| triangle | Lemma 5 | lower bound $3$ |

Table: How the proof of Theorem 1 is put together.

## 3.2 The crossing order

**Lemma 4.** For every odd $m\ge3$ there are $\varepsilon>0$ and $\delta>0$ such that the $2m$ lines form a simple arrangement. Moreover $L_k^s$, traversed in the direction $e(\theta_k-s\delta+\pi/2)$, meets its crossings in the order
$$\begin{aligned}&X(k-q,q,0,s),\,X(k-q,q,1,s),\,\dots,\,X(k-1,1,0,s),\,X(k-1,1,1,s),\\ &X(k,1,s,1),\,X(k,1,s,0),\,\dots,\,X(k,q,s,1),\,X(k,q,s,0),\,T(k).\end{aligned}$$
More precisely, there is $\varepsilon_0>0$ and for each $0<\varepsilon<\varepsilon_0$ a $\delta_0(\varepsilon)>0$ such that this holds whenever $0<\delta<\delta_0(\varepsilon)$.

*Proof.* Let two lines be $\langle x,e(\varphi_1)\rangle=c_1$ and $\langle x,e(\varphi_2)\rangle=c_2$, with $\beta=\varphi_2-\varphi_1\not\equiv0\pmod\pi$. The point $c_1e(\varphi_1)+v\,e(\varphi_1+\pi/2)$ of the first line lies on the second exactly when
$$v=\frac{c_2-c_1\cos\beta}{\sin\beta}.\tag{1}$$

*No parallels.* Modulo $\pi$ the normal directions are $\theta_k$ and $\theta_k-\delta$. If $2\pi k/m\equiv2\pi k'/m\pmod\pi$ then $m\mid 2(k-k')$, so $k=k'$ because $m$ is odd. So the $\theta_k$ are $m$ directions modulo $\pi$ spaced by $\pi/m$. For $0<\delta<\pi/m$ all $2m$ directions are distinct, and every two lines meet exactly once.

*Unperturbed positions.* For $\varepsilon=\delta=0$ we have $c_1=c_2=1$, and $\beta=\pm2\pi d/m$ for the partner bundle $k\pm d$. Then (1) gives $v=\pm\tan(\pi d/m)$. Since $0<\pi d/m\le\pi q/m<\pi/2$, these $2q$ values are distinct and increase from $-\tan(\pi q/m)$ to $\tan(\pi q/m)$ through the partner bundles $k-q,\dots,k-1,k+1,\dots,k+q$. Let $g>0$ be the least gap between consecutive values.

*Between blocks.* For two lines from different bundles, $|\sin\beta|\ge\sin(\pi/m)/2$ once $\delta<\pi/(2m)$. So the right side of (1) is a smooth function of $(\varepsilon,\delta)$ near $(0,0)$. Once $\varepsilon$ and $\delta$ are small, every crossing of $L_k^s$ with bundle $k\pm d$ lies within $g/3$ of $\pm\tan(\pi d/m)$. The four crossings of two bundles therefore form a block, and the blocks appear in the order above.

*Inside a block.* On $L_k^a$ we have $c_1=1+\sigma_a\varepsilon$ with $\sigma_0=1$ and $\sigma_1=-1$. The crossings with $L_j^0$ and $L_j^1$ have $c_2=1+\varepsilon$ and $c_2=1-\varepsilon$, and angles $\beta$ differing by $\delta$. By (1), and since $\partial v/\partial\beta$ is bounded near these points,
$$v(L_j^0)-v(L_j^1)=\frac{2\varepsilon}{\sin\beta}+O(\delta),$$
with the implied constant depending only on $m$. Take $\delta$ small compared with $\varepsilon$.

- For $j=k+d$ we have $\sin\beta>0$, so on $L_k^a$ the crossing with $L_j^1$ comes first: $X(k,d,a,1)$, then $X(k,d,a,0)$.
- For $j=k-d$ we have $\sin\beta<0$, so on $L_k^b$ the crossing with $L_j^0$ comes first: $X(k-d,d,0,b)$, then $X(k-d,d,1,b)$.

*The twin crossing.* On $L_k^0$, $\beta=-\delta$ and (1) gives $v=\bigl((1+\varepsilon)\cos\delta-(1-\varepsilon)\bigr)/\sin\delta=2\varepsilon/\delta+O(\delta)$. On $L_k^1$, $\beta=\delta$ and $v=\bigl((1+\varepsilon)-(1-\varepsilon)\cos\delta\bigr)/\sin\delta=2\varepsilon/\delta+O(\delta)$. The direction $e(\theta_k-\delta+\pi/2)$ of $L_k^1$ is the direction of $L_k^0$ turned by $-\delta$. All other crossings have $|v|\le\tan(\pi q/m)+1$. Hence for $\delta$ small compared with $\varepsilon$, $T(k)$ comes last on both lines.

*Simplicity.* Along every line the $2m-1$ crossings have distinct parameters, so no point lies on three lines. $\square$

## 3.3 Neighbourhoods

**Lemma 5.** In $G_{\mathcal A_t}$ (bundle indices mod $m$):

- $T(k)$ has exactly the neighbours $X(k,q,0,0)$ and $X(k,q,1,0)$.
- On $L_k^a$, the crossing $X(k,d,a,b)$ has these neighbours:
  - if $b=1$: the predecessor $X(k-1,1,1,a)$ when $d=1$, or $X(k,d-1,a,0)$ when $d\ge2$; and the successor $X(k,d,a,0)$;
  - if $b=0$: the predecessor $X(k,d,a,1)$; and the successor $X(k,d+1,a,1)$ when $d<q$, or $T(k)$ when $d=q$.
- On $L_{k+d}^b$, the crossing $X(k,d,a,b)$ has these neighbours:
  - if $a=0$: the predecessor $X(k-1,d+1,1,b)$ when $d<q$, and none when $d=q$; and the successor $X(k,d,1,b)$;
  - if $a=1$: the predecessor $X(k,d,0,b)$; and the successor $X(k+1,1,b,1)$ when $d=1$, or $X(k+1,d-1,0,b)$ when $d\ge2$.

*Proof.* Read off the orders of Lemma 4. For the neighbours on $L_{k+d}^b$, write the order of Lemma 4 for the line $L_{k+d}^b$; then $X(k,d,a,b)$ appears in its first half. $\square$

So the degree-2 vertices are the $T(k)$ and the degree-3 vertices are the $X(k,q,0,b)$; all others have degree 4.

## 3.4 The colouring and the proof of Theorem 1

Since $3\mid m$, the residue $k\bmod3$ is well defined for $k\in\mathbb Z_m$. Define, modulo 3,
$$c(T(k))=2-k,\qquad c(X(k,d,a,b))=\begin{cases}-k&a\neq b,\\ 2-k&a=b=0,\ d<q,\\ 1-k&a=b=0,\ d=q,\\ 2-k&a=b=1,\ d=1,\\ 1-k&a=b=1,\ d\ge2.\end{cases}$$

*Rotation.* The map $L_k^s\mapsto L_{k+1}^s$ (rotation of the polygon by $2\pi/m$ counter-clockwise) carries the order of Lemma 4 on $L_k^s$ to the order on $L_{k+1}^s$. So it induces an automorphism $\rho$ of $G_{\mathcal A_t}$, with $T(k)\mapsto T(k+1)$ and $X(k,d,a,b)\mapsto X(k+1,d,a,b)$. Every case of $c$ has the form "constant $-k$", so $c(\rho v)=c(v)-1$. Being an odd colouring is preserved by automorphisms and by permuting colours. So it suffices to check the vertices with $k=0$; their neighbours have bundle index $-1$, $0$ or $1$.

*Bands.* By Lemma 5, every neighbour of $X(0,d,a,b)$ is either $T(0)$ or a vertex $X(k',d',a',b')$ with $k'\in\{-1,0,1\}$ and $d'\in\{d-1,d,d+1\}$. The cases of Lemma 5 depend on $q$ only through $d=1$ and $d=q$, and $c$ depends on $d$ only through whether $d=1$, $d=q$, or neither. For $q\ge4$ the five bands $\{1\}$, $\{2\}$, $\{3,\dots,q-2\}$, $\{q-1\}$, $\{q\}$ are disjoint, and:

- for $d$ in the middle band, $d\pm1\in\{2,\dots,q-1\}$;
- for $d=2$, $d-1=1$ and $d+1\le q-1$;
- for $d=q-1$, $d+1=q$ and $d-1\ge2$;
- for $d=1$ the neighbours have $d'\le2<q$;
- for $d=q$ they have $d'\ge q-1>1$.

Hence the colour of $X(0,d,a,b)$ and the multiset of its neighbours' colours depend only on $(a,b)$ and the band of $d$, and are the same for every $q\ge4$. So are those of $T(0)$.

*Check.* Table 3 lists $T(0)$ and $X(0,d,a,b)$ for $d$ in each band, computed for $q=7$ ($t=2$), where all five bands occur; the middle band is shown by $d=3$. In every row the colour of the vertex is absent from its neighbours. Some colour occurs an odd number of times among its neighbours: 3:1 at degree 4, 2:1 at degree 3, 1:1 at degree 2. For $q=4$ ($t=1$) the middle band is empty, and the 16 classes $X(0,d,a,b)$ in the other four bands, with $T(0)$, match the profiles (own colour and neighbour colours; the neighbour labels themselves can differ) of the classes of the same bands for $q=7$, class by class; these 17 profiles take seven distinct values (both facts are asserted by `check.py`). Hence $c$ is an odd 3-colouring of $G_{\mathcal A_t}$ for every $t\ge1$.

*Lower bound.* By Lemma 5, $T(0)$, $X(0,q,0,0)$ and $X(0,q,1,0)$ are pairwise adjacent. So $\chi_o\ge\chi\ge3$, and $\chi_o(G_{\mathcal A_t})=3$. $\square$

| vertex | band | colour | neighbours (colour) | counts |
|:------------|:-----|:------|:--------------------------------------------------|:----------|
| T(0) | – | 2 | X(0,7,0,0):1, X(0,7,1,0):0 | 0:1, 1:1 |
| X(0,1,0,0) | 1 | 2 | X(0,1,0,1):0, X(0,1,1,0):0, X(0,2,0,1):0, X(−1,2,1,0):1 | 0:3, 1:1 |
| X(0,1,0,1) | 1 | 0 | X(0,1,0,0):2, X(0,1,1,1):2, X(−1,1,1,0):1, X(−1,2,1,1):2 | 1:1, 2:3 |
| X(0,1,1,0) | 1 | 0 | X(0,1,0,0):2, X(0,1,1,1):2, X(0,2,1,1):1, X(1,1,0,1):2 | 1:1, 2:3 |
| X(0,1,1,1) | 1 | 2 | X(0,1,0,1):0, X(0,1,1,0):0, X(1,1,1,1):1, X(−1,1,1,1):0 | 0:3, 1:1 |
| X(0,2,0,0) | 2 | 2 | X(0,2,0,1):0, X(0,2,1,0):0, X(0,3,0,1):0, X(−1,3,1,0):1 | 0:3, 1:1 |
| X(0,2,0,1) | 2 | 0 | X(0,1,0,0):2, X(0,2,0,0):2, X(0,2,1,1):1, X(−1,3,1,1):2 | 1:1, 2:3 |
| X(0,2,1,0) | 2 | 0 | X(0,2,0,0):2, X(0,2,1,1):1, X(0,3,1,1):1, X(1,1,0,0):1 | 1:3, 2:1 |
| X(0,2,1,1) | 2 | 1 | X(0,1,1,0):0, X(0,2,0,1):0, X(0,2,1,0):0, X(1,1,0,1):2 | 0:3, 2:1 |
| X(0,3,0,0) | mid | 2 | X(0,3,0,1):0, X(0,3,1,0):0, X(0,4,0,1):0, X(−1,4,1,0):1 | 0:3, 1:1 |
| X(0,3,0,1) | mid | 0 | X(0,2,0,0):2, X(0,3,0,0):2, X(0,3,1,1):1, X(−1,4,1,1):2 | 1:1, 2:3 |
| X(0,3,1,0) | mid | 0 | X(0,3,0,0):2, X(0,3,1,1):1, X(0,4,1,1):1, X(1,2,0,0):1 | 1:3, 2:1 |
| X(0,3,1,1) | mid | 1 | X(0,2,1,0):0, X(0,3,0,1):0, X(0,3,1,0):0, X(1,2,0,1):2 | 0:3, 2:1 |
| X(0,6,0,0) | q−1 | 2 | X(0,6,0,1):0, X(0,6,1,0):0, X(0,7,0,1):0, X(−1,7,1,0):1 | 0:3, 1:1 |
| X(0,6,0,1) | q−1 | 0 | X(0,5,0,0):2, X(0,6,0,0):2, X(0,6,1,1):1, X(−1,7,1,1):2 | 1:1, 2:3 |
| X(0,6,1,0) | q−1 | 0 | X(0,6,0,0):2, X(0,6,1,1):1, X(0,7,1,1):1, X(1,5,0,0):1 | 1:3, 2:1 |
| X(0,6,1,1) | q−1 | 1 | X(0,5,1,0):0, X(0,6,0,1):0, X(0,6,1,0):0, X(1,5,0,1):2 | 0:3, 2:1 |
| X(0,7,0,0) | q | 1 | T(0):2, X(0,7,0,1):0, X(0,7,1,0):0 | 0:2, 2:1 |
| X(0,7,0,1) | q | 0 | X(0,6,0,0):2, X(0,7,0,0):1, X(0,7,1,1):1 | 1:2, 2:1 |
| X(0,7,1,0) | q | 0 | T(0):2, X(0,7,0,0):1, X(0,7,1,1):1, X(1,6,0,0):1 | 1:3, 2:1 |
| X(0,7,1,1) | q | 1 | X(0,6,1,0):0, X(0,7,0,1):0, X(0,7,1,0):0, X(1,6,0,1):2 | 0:3, 2:1 |

Table: The 21 classes at bundle index $0$ for $q=7$, with the colour of each vertex, its neighbours and their colours (Lemma 5), and the number of neighbours of each colour. Index $-1$ stands for $m-1$.

## 3.5 Proof of Proposition 2

Let $n=4$. Each pseudoline carries three crossings, joined by two arcs and by the extra edge of $\overline{G_{\mathcal A}}$, so it forms a triangle. Each crossing lies on two pseudolines, so $\overline{G_{\mathcal A}}$ is 4-regular on 6 vertices. Two crossings are non-adjacent only if they share no pseudoline, and the pairs $\{12,34\}$, $\{13,24\}$, $\{14,23\}$ are the only such pairs. So $\overline{G_{\mathcal A}}$ is the octahedron, and its independent sets have at most two vertices.

Suppose an odd colouring uses at most four colours. With classes of size at most two, at least two classes are antipodal pairs. A vertex $v$ in any remaining pair or singleton then has two monochromatic antipodal pairs among its four neighbours, so every colour appears an even number of times at $v$. Hence at most one class is an antipodal pair, so the six vertices need at least $1+4=5$ colours (one class of size two and four singletons). Five colours suffice: colour one antipodal pair with one colour and the other four vertices with four distinct colours. The value $\chi_o(G_{\mathcal A})=4$ for $n=4$, and both values for $n=5$, are checked exhaustively by the program `small.py` over all reduced words (Section 4). $\square$

## 3.6 Proof of Proposition 3

Let $C_0,C_1,C_2$ be the colour classes and $e_{ij}$ the number of edges between $C_i$ and $C_j$ (indices mod 3). A vertex $v\in C_i$ has its four neighbours in $C_{i+1}\cup C_{i+2}$, split 3:1, the only odd splits of 4. Put $f(v)=|N(v)\cap C_{i+1}|-|N(v)\cap C_{i+2}|\in\{\pm2\}$ and $F_i=\frac12\sum_{v\in C_i}f(v)$. Then $F_i\equiv|C_i|\pmod2$, and
$$e_{i,i+1}=2|C_i|+F_i,\qquad e_{i,i+2}=2|C_i|-F_i.$$
Counting $e_{01}$, $e_{12}$ and $e_{20}$ from both of their classes gives $F_0+F_1=2(|C_1|-|C_0|)$, $F_1+F_2=2(|C_2|-|C_1|)$ and $F_2+F_0=2(|C_0|-|C_2|)$. So the $F_i$ all have the same parity, and adding the three equations gives $F_0+F_1+F_2=0$. Hence all $F_i$ are even, and so is every $|C_i|$.

For $n\ge4$ the first and last crossings of a pseudoline are not consecutive on it. They could only be adjacent through another pseudoline, but they lie on different second pseudolines, which cross the first only once each. So the extra edges create no multiple edges, and $\overline{G_{\mathcal A}}$ is a 4-regular simple graph with $\binom n2$ vertices. That number is odd exactly when $n\equiv2,3\pmod4$. $\square$

The argument is elementary; we did not check whether it appears in the literature.

# 4. Verification

The archive's `verify/` folder holds four Python programs and a shared module `common.py` (Python 3.9 or later, standard library only, exact integer or 90-digit decimal arithmetic). Each refuses to run under `python3 -O`. Total time: under 30 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

- `common.py` builds the arrangement from a wiring word. Letter $r$ swaps the wires on tracks $r$ and $r+1$, and the program asserts that every pair of wires crosses exactly once. It also builds the arrangement graph, the word of $\mathcal A_t$ (from the local orders of the regular $m$-gon), the labels $T(k)$ and $X(k,d,a,b)$, the graph read off Lemma 4, and the colour formula.
- `check.py` asserts four things. The word graph equals the graph of Lemma 4 for $t\le12$. For $t\le30$ (up to 66,795 vertices) the formula uses exactly the colours $0,1,2$, is an odd colouring, and $T(0),X(0,q,0,0),X(0,q,1,0)$ form a triangle. The map from the 63 classes (the 21 classes of Table 3 for each residue of $k$ mod 3) to colours and neighbour colours covers the five bands, is the same for $t=2,\dots,30$, and every class is proper and odd; for $t=1$ the 51 classes (no middle band) agree with it. Table 3 equals the computed rows twice over: as typed into the program, and as printed in the paper source in the archive, where the table must have the expected header and exactly the 21 expected rows, each with five non-empty cells equal to the expected text. The band of every $d\le q$ is compared with a separately written definition for all $t\le30$. Last line: `CHECK OK: …`.
- `geometry.py` computes the straight lines with $\varphi_0=\pi/(3.7m)$, $\varepsilon=10^{-4}m^{-2}$ and $\delta=10^{-8}m^{-4}$ in 90-digit decimal arithmetic, for $m=3,9,15,21,27,33$. It sorts the crossings along each line and asserts the order of Lemma 4. It also reverses the turn of the single line $L_0^1$ for $m=9$ and finds that the crossing $L_0^0\cap L_5^0$ has four neighbours forming two adjacent pairs, so that it lies on two triangles.
- `small.py` proves the finite part of Proposition 2 and checks the doubled regular triangle ($n=6$). It generates all reduced words of the longest permutation (16 for $n=4$, 768 for $n=5$) by applying, in every possible order, swaps of adjacent wires that have not yet crossed; every simple Euclidean arrangement has such a word. For each graph it finds the odd chromatic number by backtracking over colourings, introducing new colours in order (colourings that differ by a permutation of colours are equivalent).
- `stress.py` checks Theorem 1 by a second route for $t\le10$, straight from the word: at each degree-4 crossing, exactly one of its two wires shows equal colours on both sides. It rejects 171 mutations: each case of the colour formula shifted, single recoloured vertices, exchanged crossings in a block, corrupted words; and, fed to the checks of `check.py` themselves, a fourth colour on some $T(k)$ (also one appearing only from $t=5$ on), merged bands, exchanged band names (also only for $q\ge10$), altered entries of the typed Table 3, altered digits and names in the printed Table 3, duplicated, shifted, truncated or missing printed rows, malformed separator rows, stray spaces, no-break spaces or an altered caption around the printed table, and an empty typed table. It tests Proposition 3 by brute force on 47 distinct labelled 4-regular circulant graphs, and checks the `-O` refusals.

The programs do not check Lemma 4 for general $m$, nor the band argument; these are proved in Section 3. `geometry.py` gives a numerical, not certified, confirmation of Lemma 4 for the six values of $m$ listed; the gaps it reports between consecutive crossings are far above the working precision. Logs from a fresh unzip are in `logs/`.

# 5. Scope and limits

- Theorem 1 gives one arrangement for each $n\equiv6\pmod{12}$, $n\ge18$. For other $n$ it says nothing. The direction of the turn matters: for $m=9$, reversing the turn of the single line $L_0^1$ puts the crossing $L_0^0\cap L_5^0$ on two triangles whose other vertices are its four neighbours. Indeed, by (1) the twin parameter on $L_0^0$ and $L_0^1$ becomes $-2\varepsilon/\delta+O(\delta)$, so $T(0)$ moves to the beginning of both lines while all other orders stay as in Lemma 4. Then $X(5,4,0,0)$ is adjacent to $T(0)$ and $X(5,4,0,1)$, which are adjacent to each other, and to $T(5)$ and $X(5,4,1,0)$, which are adjacent to each other (`geometry.py` confirms this numerically). In a proper 3-colouring each of the two colours other than its own then appears twice around it, so that arrangement has no odd 3-colouring.
- We do not address the first statement of Conjecture 4, $\chi_o\le4$, beyond Proposition 2.
- The proofs are written on paper and were checked by AI referees. They have not been peer reviewed or formalised.
- The construction of $\mathcal A_t$ and the colour formula were found by Google Antigravity, an AI system, during a search directed by the author. The proofs, the programs and all checks were then redone separately.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] S. M. Roch, *Arrangements: Combinatorial and Computational Problems*, doctoral dissertation, Technische Universität Berlin, Berlin 2026 (defence 15 December 2025). doi:10.14279/depositonce-25298.

[2] S. M. Roch, Coloring problems on arrangements of pseudolines, arXiv:2402.12564v1 (2024).
