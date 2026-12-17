---
title: "Largest odd independent sets in even-dimensional hypercubes times odd cycles and in 4×n and 4×4×n tori"
subtitle: "Exact values for three families of toroidal grids (partly Lean-checked, partly computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "17 December 2026 · doi:10.5281/zenodo.25298169 · Preprint, not peer reviewed"
geometry: margin=2.5cm
header-includes:
  - \usepackage{tikz}
  - \usepackage{graphicx}
  - \usepackage{float}
---

# Abstract

A set $S$ of vertices is *odd independent* if it is independent and every vertex outside $S$ has either no neighbour or an odd number of neighbours in $S$; $\alpha_{\rm od}$ denotes the largest size of such a set. Problem 27 of Caro, Petruševski, Škrekovski and Tuza (arXiv:2510.01897v1) asks for $\alpha_{\rm od}$ of Cartesian products of paths and cycles. We determine it for three infinite families. For every even $r\ge2$ and odd $n\ge3$, $\alpha_{\rm od}(Q_r\,\square\,C_n)=2^r\lfloor n/3\rfloor$, where $Q_r$ is the $r$-cube; since $Q_{2k}\cong C_4^{\square k}$ this covers every product of $k\ge1$ four-cycles with one odd cycle. For every $n\ge3$, $\alpha_{\rm od}(C_4\,\square\,C_n)$ is $3n/2$ when $4\mid n$ and $4\lfloor n/3\rfloor$ otherwise, and $\alpha_{\rm od}(C_4\,\square\,C_4\,\square\,C_n)$ is $6n$ for even $n$ and $16\lfloor n/3\rfloor$ for odd $n$. The odd-cycle bound comes from a parity identity: in any graph whose distinct vertices have an even number of common neighbours, a vertex of $G$ selected in layers $i$ and $i+2$ of $G\,\square\,C_n$ is selected in every layer $i+2k \bmod n$. The counting step of this bound is checked in Lean 4 with Mathlib. The even case of the third family rests on an exhaustive enumeration of four-layer windows of $C_4\,\square\,C_4$, done by two independent programs. Earlier results give parts of these formulas: Gonzalez (Zenodo, 2026) gave a finite transfer formula for every such product and the value $3mn/8$ for $C_m\,\square\,C_n$ when $4\mid m,n$; Caro et al. gave $\alpha_{\rm od}(C_3\,\square\,C_4)=4$ and a product construction whose proof yields the lower bounds here other than $3n/2$; and the known torus bounds give $20n/3$ for $C_4\,\square\,C_4\,\square\,C_n$. As far as we found, the parity identity and the upper bounds not covered by these results are new (the exact list is in Section 1). Not peer reviewed.

# 1. Introduction and prior work

Let $G$ be a finite simple graph. A set $S\subseteq V(G)$ is *odd independent* if $S$ is independent and $|N(v)\cap S|$ is $0$ or odd for every $v\notin S$. Caro, Petruševski, Škrekovski and Tuza introduced the largest size $\alpha_{\rm od}(G)$ of such a set [1] and studied it on grids [2]. Their Problem 27 [2, p. 26] asks to determine $\alpha_{\rm od}$ and the strong odd chromatic number for the $d$-dimensional grid graphs (Cartesian products of $d$ paths and/or cycles), $d\ge2$, or to improve their bounds. All products here are Cartesian; $C_n$ is the cycle of length $n\ge3$ and $Q_r$ the $r$-dimensional cube.

**Known results.** Gonzalez [3, Theorem 1] expresses $\alpha_{\rm od}(H\,\square\,C_q)$, for $H$ a product of paths and cycles, as the largest weight of a closed walk of length $q$ (and $\alpha_{\rm od}(H\,\square\,P_q)$ by a path formula) in a finite max-plus transfer matrix on pairs of layers. This determines every finite instance by a finite computation, but gives no closed formula. He proved $\alpha_{\rm od}(C_m\,\square\,C_n)\le 3mn/8$ for all $m,n\ge3$ (his Theorem 5, for the larger class of independent sets in which no vertex has all four neighbours selected) and equality when $4\mid m$ and $4\mid n$ [3, Corollary 8]. Fernández Burló [4, Corollary 1.4] proved the bound $\frac{2d-1}{4d}m^d$ on $C_m^{\square d}$ for $d\ge2$ and $m\ge3$, with equality when $4d\mid m$; for unequal sides, all at least four, the same bound $\frac{2d-1}{4d}N$ on a torus with $N$ vertices is Proposition 2 of [5]. Caro et al. [2, p. 6] state $\alpha_{\rm od}(C_3\,\square\,C_4)=4$. Their Theorem 22 in [1] gives $\alpha_{\rm od}(G\,\square\,H)\ge|V(H)|\,\alpha_{\rm od}(G)$ when $G$ has an automorphism moving every vertex to a neighbour with all orbits of even length and $H$ is bipartite with even degrees (their $\mu[G,H]$ with matchings between equal labels is $G\,\square\,H$). A note by an AI system on GitHub [6, Theorem 1, Lean-checked for finite groups] proves $|S|\le\frac{r-1}{2r}|\Gamma|$ for independent sets with no full neighbourhood in an abelian Cayley graph of degree $r\ge3$, which covers tori with sides of length three. The SCOPE repository [7] determines all odd independent sets of the prism $K_2\,\square\,C_n$, with $\alpha_{\rm od}=(n-1)/2$ for odd $n$. For cubes, [1, Proposition 28(ii)] gives $\alpha_{\rm od}(Q_4)=6$, $\alpha_{\rm od}(Q_6)=24$ and $\alpha_{\rm od}(Q_8)=112$, and [1, Problem 40] asks for $\alpha_{\rm od}(Q_d)$ for even $d$.

**What is added here.** Closed formulas for three families (Table 1), of which several parts were known or follow directly from known results. The case $4\mid n$ of Theorem 3 is Gonzalez's Corollary 8 with $m=4$, and $n=3$ is [2, p. 6]. For even $n$, Theorem 22 of [1] with $G=C_n$ (rotation) and $H=C_4$ or $H=Q_r$ ($r$ even) gives the lower bounds $4\lfloor n/3\rfloor$ and $2^r\lfloor n/3\rfloor$ (using $\alpha_{\rm od}(C_n)\ge\lfloor n/3\rfloor$), and with $G=Q_4$, $\alpha_{\rm od}(Q_4)=6$ and $H=C_n$ it gives the lower bound $6n$ of Theorem 4; $n=4$ in Theorem 4 is $\alpha_{\rm od}(Q_6)=24$ [1]. For $n=3$, Theorem 22 with $G=C_3\,\square\,C_4$ and $H=Q_{r-2}$ gives $2^r$ in Theorem 2, matched by the partition into triangles. For odd $n\ge5$, Theorem 22 as stated does not apply (the rotation of $C_n$ has an orbit of odd length), but its proof does not use the orbit condition for the sets used here: with $S=\{3j: 0\le j<\lfloor n/3\rfloor\}$ in $C_n$ on one colour class of $H$ and $S+1$ on the other, it gives exactly the construction of Section 3.2. We therefore credit the constructions of Theorem 2 to [1]. The four-periodic set of Theorem 3 for $4\mid n$ also appears, for $n=4$, in the list of extremal toroidal sets in [2, p. 33]. Computational result 7 is a special case of [7]. As far as we found, the parity identity and bound of Theorem 1, the upper bounds of Theorem 2 for odd $n\ge5$, the upper bounds of Theorem 3 for $n\ge5$ with $4\nmid n$ and $n\ne6$ (for $n=6$, Proposition 2 of [5] gives at most $9$ with equality excluded, hence $8$), and the upper bound $6n$ of Theorem 4 for even $n\ge6$ are new. The transfer formula of [3] is used here only as an independent check (Section 4).

**Search statement.** On 16 December 2026 we searched arXiv (abstract queries "odd independence", "odd independent", "strong odd coloring"; no hit on these products beyond [1, 2]), Zenodo through DataCite, GitHub code and repositories (queries naming odd independent sets on tori, cubes and cycles, and the arXiv identifier of [2]; this found public formalisations of other problems from [2], on the square grid and its Conjecture 28, none on these families), and the works citing [2] on Semantic Scholar (one: [1]). An independent referee search on 17 December 2026 found [6] and [7]. The OpenAlex citation list of [2] could not be retrieved on that date because of an API rate limit; OpenAlex reports four citing works. We found no earlier statement of the parts listed as new above. This is not a claim of priority.



\begin{table}[t]
\centering
\small
\begin{tabular}{p{3.2cm}p{4.2cm}p{6.4cm}}
\hline
Source & Setting & Statement \\
\hline
Gonzalez [3, Thm 1] & every finite product of paths and cycles & $\alpha_{\rm od}$ equals a max-plus transfer value (closed walk if the last factor is a cycle) \\
Gonzalez [3, Thm 5, Cor 8] & $C_m\square C_n$, $m,n\ge3$ & $\le 3mn/8$; equality if $4\mid m,n$ \\
{}[4, Cor 1.4]; [5, Prop 2] & $d$-fold torus, $d\ge2$, $N$ vertices (sides equal, or all $\ge4$) & $\le\frac{2d-1}{4d}N$; for $C_4\square C_4\square C_n$, $n\ge4$: $\le 20n/3$ ($n=3$: from [6]) \\
{}[1, Prop 28(ii)] & $Q_4$, $Q_6$, $Q_8$ & $6$, $24$, $112$ \\
{}[1, Thm 22]; [2, p. 6] & $G\square H$ as above; $C_3\square C_4$ & $\ge|V(H)|\alpha_{\rm od}(G)$; $=4$ \\
{}[6, Thm 1] & abelian Cayley graph, degree $r\ge3$ & independent, no full neighbourhood: $\le\frac{r-1}{2r}|\Gamma|$ \\
{}[7] & $K_2\square C_n$, $n$ odd & $=(n-1)/2$ \\
\hline
This paper, Thm 2 & $Q_r\square C_n$, $r\ge2$ even, $n$ odd & $=2^r\lfloor n/3\rfloor$ \\
This paper, Thm 3 & $C_4\square C_n$, all $n\ge3$ & $=3n/2$ if $4\mid n$ ([3]); $=4\lfloor n/3\rfloor$ otherwise \\
This paper, Thm 4 & $C_4\square C_4\square C_n$, all $n\ge3$ & $=6n$ ($n$ even); $=16\lfloor n/3\rfloor$ ($n$ odd) \\
\hline
\end{tabular}
\caption{Results on $\alpha_{\rm od}$ of products of cycles relevant to this paper. Statements of others are as read in the cited versions; for [3] and [4] the author read the Zenodo PDFs (v4 and v1).}
\end{table}

\begin{figure}[H]
\centering
\resizebox{\textwidth}{!}{\begin{tikzpicture}[line width=0.3pt]\input{figures/figure1.tex}\end{tikzpicture}}
\caption{Extremal sets in $C_4\,\square\,C_4\,\square\,C_n$, drawn exactly from the constructions in Section 3 (script \texttt{paper/figures/make\_figure1.py}). Each $4\times4$ square is one layer, a copy of $C_4\,\square\,C_4$ with wrap-around; black cells are selected. (a) $n=7$: the two colour classes $P,Q$ on consecutive layers followed by an empty layer, and one extra empty layer (Theorem 2). (b) Even $n$: the two colour classes alternate, each missing an antipodal pair of vertices; four of the $n$ layers are shown (Theorem 4).}
\end{figure}

# 2. Results

For a graph $G$ we write the vertices of $G\,\square\,C_n$ as $(x,i)$ with $x\in V(G)$ and $i\in\mathbb Z/n$. The *column* of $x$ is $\{x\}\times\mathbb Z/n$ and *layer* $i$ is $V(G)\times\{i\}$.

**Theorem 1.** Let $G$ be a finite simple graph in which any two distinct vertices have an even number of common neighbours, let $n\ge3$ and let $S$ be an odd independent set of $G\,\square\,C_n$. If $(x,i)\in S$ and $(x,i+2)\in S$, then $(x,i+2k)\in S$ for every integer $k$ (indices modulo $n$). If $n$ is odd, then any two vertices of $S$ in the same column are at cyclic distance at least three, and $|S|\le |V(G)|\lfloor n/3\rfloor$.

**Theorem 2.** Let $G$ be as in Theorem 1, and suppose in addition that $G$ is bipartite and every vertex of $G$ has even degree. Then $\alpha_{\rm od}(G\,\square\,C_n)=|V(G)|\lfloor n/3\rfloor$ for every odd $n\ge3$. In particular, for every even $r\ge2$ and odd $n\ge3$,
$$\alpha_{\rm od}(Q_r\,\square\,C_n)=2^r\lfloor n/3\rfloor,$$
and, since $Q_{2k}\cong C_4^{\square k}$, $\alpha_{\rm od}(C_4^{\square k}\,\square\,C_n)=4^k\lfloor n/3\rfloor$ for every $k\ge1$ and odd $n\ge3$.

**Theorem 3.** For every $n\ge3$,
$$\alpha_{\rm od}(C_4\,\square\,C_n)=\begin{cases}3n/2,& 4\mid n,\\ 4\lfloor n/3\rfloor,& 4\nmid n.\end{cases}$$

**Theorem 4.** For every $n\ge3$,
$$\alpha_{\rm od}(C_4\,\square\,C_4\,\square\,C_n)=\begin{cases}6n,& n \text{ even},\\ 16\lfloor n/3\rfloor,& n\text{ odd}.\end{cases}$$

The hypotheses of Theorems 1 and 2 cannot simply be dropped:

**Computational result 6.** $\alpha_{\rm od}(C_8\,\square\,C_5)=10$, while $|V(C_8)|\lfloor 5/3\rfloor=8$. Here $C_8$ is bipartite and $2$-regular, but two vertices at distance two in $C_8$ have exactly one common neighbour. A set of size ten is, with $C_8$ and $C_5$ indexed from $0$,
$\{(0,0),(0,3),(1,4),(2,0),(2,3),(4,2),(4,4),(5,3),(6,2),(6,4)\}$.

**Computational result 7.** For odd $n$ with $3\le n\le21$, $\alpha_{\rm od}(K_2\,\square\,C_n)=(n-1)/2$ (for all odd $n$ this is proved in [7]). This is below $2\lfloor n/3\rfloor$ for every such $n$ except $n=5$. Here $K_2$ satisfies the hypothesis of Theorem 1 and is bipartite, but its degrees are odd, so the equality of Theorem 2 needs the degree condition.

# 3. Proofs

\begin{table}[h]
\centering
\small
\begin{tabular}{lll}
\hline
Statement & Uses & Where checked \\
\hline
Theorem 1 & parity identity (3.1) & paper; counting step in Lean (Section 4) \\
Theorem 2 & Theorem 1 + three-layer construction & paper; construction checked by code \\
Theorem 3 & Theorem 1 (repeat propagation) + case analysis & paper; all $n\le60$ by code \\
Lemma 5 & exhaustive enumeration & two independent programs \\
Theorem 4 & Lemma 5 (even $n$), Theorem 2 (odd $n$) & paper; construction checked by code \\
\hline
\end{tabular}
\caption{Proof map.}
\end{table}

## 3.1 Theorem 1

Let $A$ be the adjacency matrix of $G$ over $\mathbb F_2$ and $s_i\in\mathbb F_2^{V(G)}$ the indicator of layer $i$ of $S$, indices modulo $n$. The hypothesis on common neighbours says that $A^2$ is diagonal over $\mathbb F_2$, with $(A^2)_{xx}=\deg x$.

Suppose $(x,i)\in S$. Every neighbour of $(x,i)$ is outside $S$ and has the selected neighbour $(x,i)$, so it has an odd number of selected neighbours. Since $n\ge3$, the two vertical neighbours of $(x,i\pm1)$ are distinct, and the count at $(x,i+1)$ gives $s_i(x)+s_{i+2}(x)+(As_{i+1})(x)=1$, that is, $s_{i+2}(x)=(As_{i+1})(x)$. In the same way $s_{i-2}(x)=(As_{i-1})(x)$. For every neighbour $y$ of $x$ in $G$, the count at $(y,i)$ gives $s_{i-1}(y)+s_{i+1}(y)=1+(As_i)(y)$. Summing over the $\deg x$ neighbours $y$,
$$s_{i-2}(x)+s_{i+2}(x)=\big(A(s_{i-1}+s_{i+1})\big)(x)=\deg x+(A^2s_i)(x)=\deg x+\deg x\cdot s_i(x)=0. \tag{3.1}$$
So $(x,i)\in S$ implies $s_{i-2}(x)=s_{i+2}(x)$. If $(x,i),(x,i+2)\in S$, applying this at $i+2$ gives $(x,i+4)\in S$, and at $i$ gives $(x,i-2)\in S$; by induction $(x,i+2k)\in S$ for every integer $k$.

If $n$ is odd, $2$ generates $\mathbb Z/n$, so a repeat at distance two would put $(x,j)$ in $S$ for every $j$, against the independence of $(x,i)$ and $(x,i+1)$. Hence two vertices of $S$ in one column are at cyclic distance at least three. A column with $k\ge2$ selected vertices then has $k$ cyclic gaps of length at least three, so $3k\le n$; for $k\le1$ also $k\le\lfloor n/3\rfloor$. Summing over the $|V(G)|$ columns gives $|S|\le|V(G)|\lfloor n/3\rfloor$. $\square$

## 3.2 Theorem 2

The upper bound is Theorem 1. For the lower bound let $P,Q$ be the two colour classes of $G$ and write $n=3k+t$ with $t\in\{0,1,2\}$; then $k\ge1$. Put $P,Q,\emptyset$ on layers $3j,3j+1,3j+2$ for $0\le j<k$ and leave the last $t$ layers empty. The set has $k(|P|+|Q|)=|V(G)|\lfloor n/3\rfloor$ vertices. It is independent: $P$ and $Q$ are independent in $G$, and vertically adjacent selected vertices would lie in consecutive layers carrying $P$ and $Q$, which are disjoint. Every layer carrying $P$ is preceded by an empty layer (for layer $0$ this is layer $n-1$, which is empty) and followed by a layer carrying $Q$; every layer carrying $Q$ is followed by an empty layer. Now take an unselected vertex $(v,i)$.

* If layer $i$ carries $P$, then $v\in Q$, all $\deg v$ neighbours of $v$ lie in $P$, the layer below is empty, and $(v,i+1)$ is selected: $\deg v+1$ selected neighbours, an odd number.
* If layer $i$ carries $Q$, then symmetrically $v\in P$ has $\deg v$ selected neighbours in the layer, $(v,i-1)$ is selected and the layer above is empty: $\deg v+1$.
* If layer $i$ is empty, layer $i-1$ is empty or carries $Q$, and layer $i+1$ is empty or carries $P$. Since $v$ lies in exactly one of $P,Q$, the vertex $(v,i)$ has $0$ or $1$ selected neighbours.

Thus the set is odd independent. The cube $Q_r$ is bipartite and $r$-regular, and two distinct vertices of $Q_r$ have two common neighbours if they are at distance two and none otherwise; so $Q_r$ with $r$ even satisfies all hypotheses. $\square$

The construction does not use that $n$ is odd: $\alpha_{\rm od}(G\,\square\,C_n)\ge|V(G)|\lfloor n/3\rfloor$ for every $n\ge3$ and every bipartite $G$ with even degrees.

## 3.3 Theorem 3

Label $C_4$ as $0,1,2,3$ in cyclic order; any two distinct vertices of $C_4$ have $0$ or $2$ common neighbours, so Theorem 1 applies. Let $S$ be odd independent in $C_4\,\square\,C_n$.

*No column has two vertices of $S$ at cyclic distance two.* Then, with independence, the vertices of $S$ in each column are at cyclic distance at least three, each column holds at most $\lfloor n/3\rfloor$ of them, and $|S|\le4\lfloor n/3\rfloor$.

*Some column has a repeat at distance two.* By Theorem 1 that column, say of the vertex $0$, is selected on all layers of one parity, and $n$ is even (for odd $n$ this is impossible, as shown in 3.1); shift the indices so that $(0,i)\in S$ for all even $i$. The neighbours $1,3$ of $0$ cannot be selected on even layers. On an odd layer $i$, the vertex $(0,i)$ already has the two selected neighbours $(0,i\pm1)$, so exactly one of $(1,i),(3,i)$ is in $S$. Then $(2,i)\notin S$ for odd $i$, and $(2,i)$ has exactly one selected neighbour in its layer, so its vertical count is even: $s_{i-1}(2)=s_{i+1}(2)$ for all odd $i$, and the vertex $2$ is selected on all even layers or on none. Consider $(1,i)$ for even $i$, which is unselected; its neighbours in the layer are $0$ (selected) and $2$.

* If $2$ is never selected, $(1,i)$ has one selected neighbour in its layer, so its vertical count is even: the odd layers $i-1,i+1$ make the same choice between $1$ and $3$. All odd layers make the same choice and $|S|=n/2+n/2=n$.
* If $2$ is selected on all even layers, the vertical count at $(1,i)$ must be odd, so consecutive odd layers make different choices. The $n/2$ odd layers alternate cyclically, so $n/2$ is even, $4\mid n$, and $|S|=n/2+n/2+n/2=3n/2$.

Hence $|S|\le\max\big(4\lfloor n/3\rfloor,\ n,\ 3n/2\cdot[4\mid n]\big)$. For $4\mid n$, $3n/2>4n/3\ge4\lfloor n/3\rfloor$. For even $n$ with $4\nmid n$ we have $n\ge6$ and $4\lfloor n/3\rfloor\ge n$ (since $n=6$ gives $8$ and for $n\ge10$, $4\lfloor n/3\rfloor\ge4(n-2)/3\ge n$). This gives the upper bounds.

For $4\nmid n$ the construction of Theorem 2 with $G=C_4$ attains $4\lfloor n/3\rfloor$. For $4\mid n$ take $0$ and $2$ on all even layers, $1$ on layers $\equiv1$ and $3$ on layers $\equiv3\pmod 4$. The set is independent. For even $i$, the vertices $(1,i)$ and $(3,i)$ are unselected and have $2$ selected neighbours in the layer and exactly $1$ vertically, $3$ in all. For odd $i$, the vertices $(0,i)$ and $(2,i)$ have $1$ selected neighbour in the layer and $2$ vertically, and the unselected one of $(1,i),(3,i)$ has none. This is the set of [3, Corollary 8] restricted to $m=4$. $\square$

## 3.4 Theorem 4

For odd $n$ this is Theorem 2 with $r=4$, since $C_4\,\square\,C_4\cong Q_4$. Let $n$ be even. Write $T=C_4\,\square\,C_4$, with vertices $(a,b)\in(\mathbb Z/4)^2$; its two colour classes $E,O$ (even and odd $a+b$) have eight vertices each.

**Lemma 5.** Let $A,B,C,D$ be independent sets of $T$ with $A\cap B=B\cap C=C\cap D=\emptyset$, such that in the four-layer graph $T\,\square\,P_4$ with layers $A,B,C,D$ every unselected vertex of the two middle layers has $0$ or an odd number of selected neighbours, and every selected vertex of the middle layers has none. Then $|A|+|B|+|C|+|D|\le24$, and $24$ is attained.

*Proof.* Exhaustive enumeration (Section 4). There are 743 independent sets in $T$. The program `check.py` fixes the ordered middle pair $(B,C)$; the conditions at $B$ then force or forbid each position of $A$ outside a set of free positions, and the largest admissible $A$ is the forced set together with a largest independent set among the free positions not adjacent to it (and similarly for $D$). Of the $743^2$ ordered pairs, 214,347 are disjoint and admit both an $A$ and a $D$; the largest total is $24$. The program `stress.py` recomputes the maximum on $Q_4$, labelled by binary words, by testing every candidate $A$ directly, and every candidate $D$ only for pairs that have an admissible $A$ and satisfy $\max|A|+8\ge25-|B|-|C|$, restricted to pairs with $|B|+|C|\ge9$ (a larger total needs this, since every independent set of $T$ has at most $8$ vertices). The witness for $24$ is four consecutive layers of the set below. $\square$

Let $S$ be odd independent in $T\,\square\,C_n$ with layers $X_0,\dots,X_{n-1}$. For each $i$, the four layers $X_i,X_{i+1},X_{i+2},X_{i+3}$ have distinct indices ($n\ge4$) and satisfy the hypotheses of Lemma 5. Summing over the $n$ values of $i$ counts every vertex of $S$ four times, so $4|S|\le24n$ and $|S|\le6n$.

For the construction let $X_i=E\mathbin{\backslash}\{(0,0),(2,2)\}$ for even $i$ and $X_i=O\mathbin{\backslash}\{(1,0),(3,2)\}$ for odd $i$; this has $6n$ vertices. The neighbourhoods of $(0,0)$ and $(2,2)$ are disjoint and together form $O$, and likewise those of $(1,0)$ and $(3,2)$ form $E$. An unselected odd vertex on an even layer therefore has three selected neighbours in its layer and $0$ or $2$ in the neighbouring layers; an unselected even vertex on an odd layer likewise. A vertex of the omitted pair of its own layer's class has no selected neighbours in its layer (they all have the other parity) and none vertically (the neighbouring layers contain only vertices of the other parity). The set is independent because layers of the same class are not adjacent and consecutive layers use different classes. $\square$

# 4. Verification

The archive contains two Python programs (standard library only; Python 3.9 or later) and the Lean source. Every success line is printed after assertions, and both programs refuse to run under `python3 -O`.

```
cd verify
python3 check.py
python3 stress.py
```

`check.py` (about 3 seconds on an Apple M5 Max, one thread) checks: even common-neighbour counts in $Q_1,\dots,Q_8$, $C_4$, $C_4\,\square\,C_4$ and $K_2$, and an odd count in $C_8$; the constructions of Theorems 2–4 (217 instances of the construction of Theorem 2, which is valid for every $n\ge3$, 111 of them with odd $n$: $Q_2$ and $Q_4$ with $3\le n\le61$, $Q_6$ with $3\le n\le31$, $Q_8$ with $3\le n\le13$, and the $4\times4$ torus with $3\le n\le61$; Theorem 4 for all even $4\le n\le60$); $\alpha_{\rm od}(C_4\,\square\,C_n)$ for $3\le n\le60$ by the closed-walk formula of [3, Theorem 1], against Theorem 3; Lemma 5; and Computational results 6 and 7 (with the factors exchanged for $C_8\,\square\,C_5$, so that the base is $C_5$). Its last lines are

```
even common-neighbour counts: Q_1..Q_8, C4, C4xC4, K2; not C8
Theorem 2 constructions checked: 217
Theorem 4 construction 6n checked, even n = 4..60
Theorem 3 values alpha_od(C4 x C_n) checked, n = 3..60
Lemma 5: layers 743 middle pairs 214347 max window 24
C8 x C5: alpha_od = 10 > 8 = spacing value
K2 x C_n, odd n = 3..21: 1 2 3 4 5 6 7 8 9 10
  below 2 floor(n/3) for n = 3 7 9 11 13 15 17 19 21
check.py: all assertions held
```

`stress.py` (about five minutes) shares no code with `check.py`. It builds each product graph explicitly and tests odd independence from the definition. It recomputes Lemma 5 by brute force on $Q_4$; it skips a middle pair $(B,C)$ only when $B\cap C\neq\emptyset$ (no window), when no admissible $A$ or $D$ exists (no window), when $|B|+|C|\le8$, or when the largest admissible $A$ satisfies $|A|+8<25-|B|-|C|$; the last two rule out a total of $25$ because every layer has at most $8$ vertices. It computes $\alpha_{\rm od}$ by exhaustive branch and bound on 17 whole graphs: $C_4\,\square\,C_n$ for $3\le n\le10$; $C_4\,\square\,C_4\,\square\,C_n$ for $n=3,4,5$; $Q_2\,\square\,C_3$ and $Q_4\,\square\,C_3$; $K_2\,\square\,C_n$ for $n=3,5,7$; and $C_8\,\square\,C_5$. All agree with the statements above. It asserts the failures of the formulas outside the hypotheses. As mutation tests, on eleven extremal witnesses it checks that every single-vertex addition, every replacement of a selected vertex by one of its neighbours, and sets naming nonexistent vertices are rejected: 1992 rejected mutations; it also rejects the eleven lists with a repeated vertex. Both validators reject vertices outside the graph. Its last lines are

```
Lemma 5 by brute force on Q4: max window 24 (witness of size 24)
exhaustive alpha_od on whole graphs: 17 cases agree
boundary: C8 x C5 = 10 > 8; K2 x C3 = 1 < 2; K2 x C7 = 3 < 4
mutations rejected: 1992 (530 additions, 1440 swaps, 22 bogus-vertex sets)
stress.py: all assertions held
```

The programs check the constructions, Lemma 5 and finite cases. They do not check the paper proofs of Theorems 1–4 beyond the finite ranges listed.

**Lean.** `lean/CycleSpacing.lean` (Lean 4.34.1, Mathlib commit d13f23b7, pinned in `lean/lakefile.toml`; build with `lake build` in `lean/`) works with a symmetric matrix $a$ over $\mathbb F_2$ whose square has zero off-diagonal entries and with layer indicators $s:\mathbb Z/n\to V\to\mathbb F_2$. Its hypotheses `Layers` are vertical independence and the parity of the count at every vertex that has a selected neighbour. It proves the identity $s_{i-2}(x)=s_{i+2}(x)$ when $s_i(x)=1$ (`conserved`), the exclusion of repeats at distance two for odd $n$ (`spacing`), and the bound $\sum_{i,x}[s_i(x)=1]\le|V|\cdot(n/3)$ with natural-number division (`bound`). `#print axioms CycleSpacing.bound` reports only `propext`, `Classical.choice` and `Quot.sound` (`logs/axioms.log`); the source contains no `sorry`, `admit`, `native_decide` or `axiom` declaration. That every odd independent set of $G\,\square\,C_n$ satisfies `Layers`, with $a$ the adjacency matrix of $G$ modulo two, is shown in Section 3.1 and is not formalised. The constructions and Theorems 2–4 are not formalised.

# 5. Scope and limits

* The paper proofs of Theorems 1–4 were checked by the author and by AI referees, not by peer review. The step from graphs to the Lean hypotheses (Section 3.1), the constructions and the case analysis of Theorem 3 are proved on paper only.
* Lemma 5, and through it the upper bound of Theorem 4 for even $n$, is computer-assisted.
* Problem 27 of [2] also asks for the strong odd chromatic number; we do not treat it. We give no new exact values for products with path factors other than $K_2=P_2$ (Computational result 7; Lemma 5 concerns four-layer windows, not $\alpha_{\rm od}$ of $T\,\square\,P_4$), for other side lengths apart from Computational result 6, or for $Q_r\,\square\,C_n$ with even $r\ge6$ and even $n$ (for $4\mid n$, lifting the $112$-vertex set of $Q_8\cong Q_6\,\square\,C_4$ in [1] modulo four and the bound of [6] give $28n$ for $r=6$); for these, the remark after the proof of Theorem 2 gives a lower bound.
* Computational result 6 shows that Theorem 1 fails without the common-neighbour hypothesis; we do not characterise $\alpha_{\rm od}(G\,\square\,C_n)$ for other bases.
* The citation list of [2] on OpenAlex was not read (rate limit); see the search statement in Section 1.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] Y. Caro, M. Petruševski, R. Škrekovski, Zs. Tuza, *The odd independence number of graphs, I: Foundations and classical classes*, preprint, arXiv:2509.20763v2 (v1 2025, v2 16 February 2026).

[2] Y. Caro, M. Petruševski, R. Škrekovski, Zs. Tuza, *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*, preprint, arXiv:2510.01897v1 (2025).

[3] F. Gonzalez, *Odd Independence in Grid Products, Chessboard Graphs, and Pentagonal Laves Tilings*, preprint v4, Zenodo (18 August 2026). doi:10.5281/zenodo.21994869

[4] A. Fernández Burló, *The odd independence density of the d-dimensional grid*, preprint v1, Zenodo (2026). doi:10.5281/zenodo.24690142

[5] A. R. Pullagurla, *Odd independence in leaper graphs and grid tori, and powers of rectangular bishop graphs*, preprint, Zenodo (5 December 2026). doi:10.5281/zenodo.24864369

[6] *A bound for independent sets with no full neighbourhood in abelian Cayley graphs*, informal note written by an AI system, GitHub repository keaghan12/odd-independence-cayley-bound, commit 11267420 (December 2026). https://github.com/keaghan12/odd-independence-cayley-bound

[7] *Odd-independent-set polynomial of circular ladders*, SCOPE-Science/SCOPE2026 repository, result dated 18 October 2026, commit 8faabcd3. https://github.com/SCOPE-Science/SCOPE2026
