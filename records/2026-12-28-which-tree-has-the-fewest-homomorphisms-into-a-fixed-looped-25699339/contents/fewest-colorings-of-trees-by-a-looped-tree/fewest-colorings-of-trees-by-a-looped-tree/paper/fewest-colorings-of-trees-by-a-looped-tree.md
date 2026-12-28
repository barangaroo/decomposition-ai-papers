---
title: 'Which Tree Has the Fewest Homomorphisms into a Fixed Looped Tree of Depth Three? An Exact Answer at Every Order'
subtitle: 'For the target graph $\widehat T(400,3,800)$ of Galvin, McMillon, Nir and Redlich we determine, at every number of vertices $n$, the unique tree with the fewest homomorphisms into the target, every tree with fewer homomorphisms than the path $P_n$, and the largest integer $d_H(n)\le n-1$ such that every tree of diameter at most $d_H(n)$ has at least as many homomorphisms as $P_n$ (computer-assisted)'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25699339 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float,tikz}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

An $H$-coloring of a graph $G$ is a homomorphism from $G$ to $H$, that is, a map of vertices that sends edges to edges. Galvin, McMillon, Nir and Redlich showed that for the target $H=\widehat T(400,3,800)$, a rooted tree of depth three with a loop at its root, the path $P_n$ does not have the fewest $H$-colorings among trees on $n$ vertices once $n$ is large; a tree $E_n$ with one fork does better. They noted that it remains open which tree on $n$ vertices has the fewest $\widehat T(400,3,800)$-colorings, and asked (their Problem 4.2) for the largest integer $d_H(n)$ (here taken at most $n-1$, the largest possible diameter) such that every tree of diameter at most $d_H(n)$ has at least as many $H$-colorings as $P_n$. We answer both for this $H$ at every order $n$. The minimizer is unique up to isomorphism. It is $E_7$ at $n=7$; at every odd $n\ge9$ and every even $n\ge 10866$ it is the tree $D_n$ with a fork of arm lengths $1$ and $2$ at **each** end of a long path; at every other order it is the path. Accordingly $d_H(n)=4$ at $n=7$, $d_H(n)=n-4$ at the orders where $D_n$ wins, and $d_H(n)=n-1$ (no tree beats the path) otherwise. At $n=10866$ the tree $D_n$ beats the path by a relative margin of only $1.049\times10^{-8}$. Outside the three families $P_n,E_n,D_n$ every tree has at least $402065063319533201/401900468261728001$ times as many $H$-colorings as $P_n$, with equality only for one tree on nine vertices. The proof normalizes the four level counts of a rooted tree by the leading eigenvalue and adds a fifth coordinate for the alternating term of the path count, which comes from a negative eigenvalue of almost the same modulus. A finite list of 338 rational vectors and 35 operators standing for paths of every positive length satisfy an explicit finite system of conic inclusions (for bare paths, for extensions of the sublist $\mathcal D$ by paths of positive length only, and for products of list entries in a fixed pattern), which is enough to separate every tree outside three special families from the path; 37,011 exact inclusions and 6,904,327 strict inequalities certify this, and two separately written exact programs check them. The result is computer-assisted and not peer reviewed.

# 1. Introduction and prior work

For graphs $T$ and $H$ write $\operatorname{hom}(T,H)$ for the number of maps $V(T)\to V(H)$ that send every edge of $T$ to an edge of $H$ (an $H$-coloring of $T$); a loop at a vertex of $H$ allows both ends of an edge to map there. All trees here are finite with at least one vertex, the order of a tree is its number of vertices, and lengths and diameters are numbers of edges. Let $P_n$ be the path on $n$ vertices.

Galvin, McMillon, Nir and Redlich [1, p. 2] write $T(x,y,z)$ for the rooted tree in which the root has $x$ children, each child of the root has $y$ children and each grandchild of the root has $z$ children, and [1, p. 4] $\widehat T(x,y,z)$ for the graph obtained by adding a loop at the root. They define $E_n$ [1, p. 4] as the tree obtained from $P_{n-1}$ by adding a pendant edge at the third vertex from one end; equivalently, for $n\ge5$, $E_n$ has one vertex of degree three, with arms of lengths $1$, $2$ and $n-4$ (for $n=4$ the construction gives $P_4$; below we use the name $E_n$ only for $n\ge5$). Their Theorem 1.4 [1, p. 4] states that $\operatorname{hom}(E_n,\widehat T(400,3,800))<\operatorname{hom}(P_n,\widehat T(400,3,800))$ for all sufficiently large $n$, so for this target the path is not the minimizer once $n$ is large. In their concluding section [1, p. 15] they note that $E_7$ is the tree on seven vertices with the fewest $T(18,3,32)$-colorings, that "it remains open which tree on $n$ vertices admits the fewest $\widehat T(400,3,800)$-colorings", and they pose:

> **Problem 4.2** [1, p. 15]. For $H=\widehat T(400,3,800)$, or any other graph, what is the largest function $d_H(n)$ for which all trees of diameter at most $d_H(n)$ admit at least as many $H$-colorings as $P_n$?

Theorem 1 below answers the minimizer question and Problem 4.2 for $H=\widehat T(400,3,800)$ at every order. It does not address Problem 4.2 for other targets.

**Related work.** Google DeepMind's Lean formalization of [1] contains the statements behind Theorem 1.4, including rational isolating intervals for the four eigenvalues used in Section 3.1 below [3, lines 394–481]; we use those intervals only as a cross-check and verify them by substitution. Two research drafts dated 17 December 2026 in a public GitHub repository [4, 5] (added to the repository on 22 December 2026) study fixed weighted targets: [4, Sections 1, 5, 6] describes eventual minimizers for finite connected nonbipartite weighted targets that are not regular (for a regular target all trees of a given order have the same count) as two bounded rooted trees joined by a long path and leaves the finite determination for $\widehat T(400,3,800)$ unevaluated, and [5, Sections 1–2] proves a logarithmic lower bound on $d_H(n)$ for this target. The two-ended shape in [4] suggested testing $D_n$; our proof does not depend on the correctness of either draft. A public GitHub issue [6] (comment of 20 December 2026) reports an exact integer certificate that $\operatorname{hom}(E_n,H)/\operatorname{hom}(P_n,H)\le 99999/100000$ for every $n\ge32772$; it concerns $E_n$ only. A later paper of Galvin, Marmorino, McMillon, Nir and Redlich [2] studies targets for which paths do minimize $H$-colorings among trees; it does not treat the minimizer for this target.

We found no earlier determination of the minimizing trees or of $d_H(n)$ for $\widehat T(400,3,800)$. We searched arXiv, OpenAlex (including works citing [1] and [2]), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, the Hexagon preprint server, the Palomar registry, GitHub (code, issues and pull requests) and a collection of public Lean and proof repositories on 28 December 2026, with the problem's names and with the object in words ("tree with fewest H-colorings", "minimum number of homomorphisms from a tree into a fixed graph", "diameter threshold trees fewer colorings than the path" and others; the log is in the archive). This is not a claim of priority.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\textwidth]{figures/fig1_nine.pdf}
\caption{The four trees on nine vertices that matter at $n=9$, with their exact numbers $Z=\operatorname{hom}(T,\widehat T(400,3,800))$ of colorings. Squares mark vertices of degree three or more. The two-fork tree $D_9$ has the fewest colorings, followed by the one-fork tree $E_9$ and the path; the five-arm tree $S$ attains the bound of Theorem 2. Exact: the counts are computed from the drawn edges by \texttt{paper/figures/make\_figures.py}, which asserts them and writes the drawing as LaTeX.}
\end{figure}

| Source | Target $H$ | Statement |
|:-------|:-----------|:----------|
| Galvin–McMillon–Nir–Redlich [1, Thm 1.4] | $\widehat T(400,3,800)$ | $\operatorname{hom}(E_n,H)<\operatorname{hom}(P_n,H)$ for all sufficiently large $n$ |
| Galvin–McMillon–Nir–Redlich [1, p. 15] | $T(18,3,32)$, no loop | $E_7$ minimizes among trees on seven vertices |
| GitHub issue [6] (unreviewed) | $\widehat T(400,3,800)$ | $\operatorname{hom}(E_n,H)\le 0.99999\operatorname{hom}(P_n,H)$ for $n\ge32772$ |
| Draft [4, Sections 5–6] (unreviewed) | finite connected nonbipartite non-regular weighted targets | eventual minimizers are two bounded rooted trees joined by a path; this target not evaluated |
| Draft [5, Sections 1–2] (unreviewed) | $\widehat T(400,3,800)$ | logarithmic lower bound on $d_H(n)$ |
| **This paper, Theorem 1** | $\widehat T(400,3,800)$ | **unique minimizer, all trees below the path, and exact $d_H(n)$, at every $n$** |
| **This paper, Theorem 2** | $\widehat T(400,3,800)$ | **sharp ratio bound for every tree other than $P_n$, $E_n$, $D_n$** |

: What is known about trees with few $H$-colorings for the targets of [1]. Theorem and page numbers were read in the cited versions.

# 2. Results

Fix $H=\widehat T(400,3,800)$ and write $Z(T)=\operatorname{hom}(T,H)$. The constant map to the looped root shows $Z(T)>0$. A *fork* is a vertex with two arms, of lengths $1$ and $2$.

* For $n\ge5$, $E_n$ is a fork with a third arm of length $n-4$ at its vertex.
* For $n\ge7$, $D_n$ joins the vertices of two forks by a path of length $n-7$; at length zero the two vertices are identified, so $D_7$ has one vertex of degree four with arms $1,1,2,2$.
* $S$ is the tree on nine vertices with five arms of lengths $1,1,2,2,2$ at one vertex.

For $n\ge1$ let $d_H(n)$ be the largest integer in $[0,n-1]$ such that every tree of order $n$ and diameter at most $d_H(n)$ has $Z(T)\ge Z(P_n)$. Since every tree on $n$ vertices has diameter at most $n-1$, the value $n-1$ means that no tree has fewer colorings than the path, and then Problem 4.2 places no upper limit on $d_H(n)$.

**Theorem 1.** At every order $n$ the tree with the fewest $H$-colorings is unique up to isomorphism. Table 2 lists it, the value $d_H(n)$ and all trees $T$ with $Z(T)<Z(P_n)$, in increasing order of $Z$. The only tree on $n$ vertices with $Z(T)=Z(P_n)$ is $P_n$.

| Order $n$ | Minimizer | $d_H(n)$ | Trees with fewer colorings than $P_n$ |
|:---|:---|:---|:---|
| $1\le n\le6$ | $P_n$ | $n-1$ | none |
| $n=7$ | $E_7$ | $4$ | $E_7$ |
| odd $n\ge9$ | $D_n$ | $n-4$ | $D_n$, $E_n$ |
| even $8\le n\le 10864$ | $P_n$ | $n-1$ | none |
| $n=10866$ | $D_n$ | $n-4$ | $D_n$ |
| even $n\ge 10868$ | $D_n$ | $n-4$ | $D_n$, $E_n$ |

: The answer to the open minimizer question and to Problem 4.2 of [1, p. 15] for $H=\widehat T(400,3,800)$; $d_H(n)$ is an integer in $[0,n-1]$.

**Theorem 2.** If $T$ is a tree of order $n$ that is not $P_n$, not $E_n$ (when $n\ge5$) and not $D_n$ (when $n\ge7$), then
$$
\frac{Z(T)}{Z(P_n)}\ \ge\ \frac{402065063319533201}{401900468261728001},
$$
with equality only for $T=S$.

**Corollary 3.** Theorems 1 and 2 hold for every finite undirected graph $H'$ whose vertex set has a partition into four nonempty cells such that each vertex of cell $i$ has exactly $kM_{ij}$ neighbors in cell $j$, for one positive integer $k$ and the matrix $M$ of Section 3.1 (a loop at a vertex counts that vertex once among its own neighbors). In particular there are arbitrarily large simple bipartite graphs with the same minimizers and the same $d_H(n)$.

The diameters explain the table: for $n\ge5$, $E_n$ has diameter $(n-4)+2=n-2$, and for $n\ge7$, $D_n$ has diameter $2+(n-7)+2=n-3$ (also at $n=7$, where it is $4$). Where some tree beats the path, $d_H(n)$ is one less than the smallest diameter of such a tree. At $n=10864$ the tree $D_n$ already has fewer colorings than $E_n$, but both still have more than the path; at $n=10866$ only $D_n$ beats the path.

# 3. Proofs

| Step | Input | Conclusion |
|:-----|:------|:-----------|
| Section 3.1 | four level counts, spectral expansion | rooted-tree calculus; Lemma 4 (path estimate) |
| Section 3.2 | Lemma 4, interval bounds | Lemma 5: extensions by paths of every positive length reduce to 35 operators |
| Section 3.3 | — | Lemma 6: the conic comparison survives joining and extending |
| Section 3.4 | rational certificate | Lemma 7 (finite inequalities), Lemma 8 (every other tree) |
| Section 3.5 | Lemmas 4, 8; enumeration of small trees | Theorem 2 |
| Section 3.6 | three integer sequences, spectral tails | Lemma 9; Theorem 1; Corollary 3 |

: Map of the proof.

## 3.1. Normalizing a rooted tree

The four levels of $H$ have sizes and neighbor counts
$$
w=(1,400,1200,960000)^{\mathsf T},\qquad
M=\begin{pmatrix}
1&400&0&0\\
1&0&3&0\\
0&1&0&800\\
0&0&1&0
\end{pmatrix},
$$
where $M_{ij}$ is the number of neighbors in level $j$ of a vertex in level $i$ (the entry $M_{00}=1$ is the loop). For a rooted tree $F$ let $X_i$ be the number of homomorphisms $F\to H$ sending the root to **one specified** vertex of level $i$; by the symmetry of $H$ this depends only on $i$. The one-vertex tree has $X=\mathbf 1=(1,1,1,1)^{\mathsf T}$. Attaching a new root by an edge to the old root replaces $X$ by $MX$. Identifying the roots of two otherwise disjoint rooted trees multiplies their vectors entry by entry, written $\odot$. Both rules follow by conditioning on the image of the common root. Finally $Z=w^{\mathsf T}X$.

Put $\langle x,y\rangle_w=\sum_i w_ix_iy_i$. Since $w_iM_{ij}=w_jM_{ji}$, the matrix $M$ is self-adjoint for this product. Its characteristic polynomial is
$$
p(t)=t^4-t^3-1203t^2+803t+320000,
$$
as one sees from the tridiagonal recurrence for the leading principal minors of $tI-M$, which start with $1$ and $t-1$ and have off-diagonal products $400,3,800$. The four roots $\lambda,\mu,\nu,\xi$ lie in the open intervals
$$
(28.393,28.394),\quad(-28.386,-28.385),\quad(20.428,20.429),\quad(-19.436,-19.435),
$$
respectively: $p$ changes sign across each interval, the intervals are disjoint and $p$ has degree four. The same intervals occur in [3, lines 394–481].

For a root $t$ of $p$ the vector $v_t=(t^3-803t,\,t^2-800,\,t,\,1)^{\mathsf T}$ is an eigenvector (the bottom three rows of $Mv_t=tv_t$ hold identically and the top row is $p(t)=0$), and the spectral projection is $J_tx=v_t\langle v_t,x\rangle_w/\langle v_t,v_t\rangle_w$. Distinct eigenvalues give $w$-orthogonal eigenvectors. Define
$$
K=M/\lambda,\quad r=\mu/\lambda,\quad A=\langle\mathbf 1,J_\lambda\mathbf 1\rangle_w,\quad z=w/A,\quad b=\langle\mathbf 1,J_\mu\mathbf 1\rangle_w/A .
$$
Here $A>0$ since $v_\lambda$ is positive, and $-1<r<0$. To a rooted tree with $s$ edges we attach the pair
$$
(x,c)=(\lambda^{-s}X,\ r^s)\in\mathbb R_{\ge0}^4\times[-1,1].
$$
Then $z^{\mathsf T}x=Z/(A\lambda^s)$. The scalar $c$ records the alternating term of the path count. Identifying roots multiplies pairs coordinatewise, scalar included, and attaching a path of length $j$ at the root and moving the root to its far end acts by $(x,c)\mapsto(K^jx,r^jc)$.

**Lemma 4.** Let $\beta=8692994/10^7$. For $n\ge1$ and $s=n-1$,
$$
\frac{Z(P_n)}{A\lambda^s}=1+br^s+e_s,\qquad |b-\beta|<10^{-8},\qquad |e_s|<0.02\,(0.72)^s.
$$

*Proof.* $Z(P_n)=\langle\mathbf 1,M^s\mathbf 1\rangle_w$. Expand $M^s$ in the four projections. For $t=\nu,\xi$ we have $|t/\lambda|<0.72$, and the two coefficients $\langle\mathbf 1,J_t\mathbf 1\rangle_w/A$ are nonnegative with sum less than $0.02$. These bounds and the bound on $b$ are rational interval evaluations (Section 4.1). $\square$

## 3.2. Replacing all positive path lengths by 35 operators

For pairs write $(x,c)\cdot(y,d)=(x\odot y,cd)$. A pair $(L,u)$ of an entrywise nonnegative $4\times4$ matrix and a scalar with $|u|\le1$ acts by $(L,u)(x,c)=(Lx,uc)$. Let $\mathcal L$ consist of the 33 operators $(K^j,r^j)$, $1\le j\le33$, and the two operators $(L_j,r^j)$, $j=34,35$, where, with entrywise absolute values,
$$
B_*=|\nu/\lambda|^{34}|J_\nu|+|\xi/\lambda|^{34}|J_\xi|,\qquad L_j=J_\lambda+r^jJ_\mu-B_* .
$$
Both $L_{34}$ and $L_{35}$ are entrywise positive (Section 4.1).

**Lemma 5.** For every integer $m\ge1$ the operator $(K^m,r^m)$ is entrywise at least a convex combination of operators in $\mathcal L$, with equality in the scalar.

*Proof.* For $m\le33$ take $(K^m,r^m)$ itself. For $m\ge34$, $r^m$ lies between $r^{35}$ and $r^{34}$ because $-1<r<0$; write $r^m=\theta r^{34}+(1-\theta)r^{35}$ with $\theta\in[0,1]$. Since $L_{34}$ and $L_{35}$ are affine in $r^j$ with the **same** subtracted matrix $B_*$, the combination $\theta L_{34}+(1-\theta)L_{35}$ equals $J_\lambda+r^mJ_\mu-B_*$. The terms of $K^m$ from $\nu$ and $\xi$ have absolute value at most $B_*$ entrywise because $|\nu/\lambda|,|\xi/\lambda|<1$ and $m\ge34$. No bound on $m$ is used. $\square$

## 3.3. A comparison that survives joining and extending

Let $\eta=87/100$. A finite list $Y=\{(y_j,t_j)\}$ of pairs **covers** a pair $(x,c)$ if there are $a_j\ge0$ with
$$
\sum_j a_jy_j\le x\ \text{(entrywise)},\qquad \sum_j a_j(1+qt_j)\ge1+qc\quad\text{for all } q\in[-\eta,\eta]. \tag{1}
$$
By linearity in $q$ it suffices to check $q=\pm\eta$ with the same coefficients. Taking $q=0$ gives $\sum_ja_j\ge1$.

**Lemma 6.** (a) If $Y$ covers $(x,c)$ and each element of $Y$ is covered by a list $Y_j'$, then $\bigcup_jY_j'$ covers $(x,c)$. (b) If $Y$ covers $(x,c)$, then $(L,u)Y$ covers $(L,u)(x,c)$ for every operator as in Section 3.2, and $Y\cdot(v,d)$ covers $(x,c)\cdot(v,d)$ for every pair $(v,d)$ with $v\ge0$, $|d|\le1$. Consequently, if $Y$ covers $(x,c)$ and $Y'$ covers $(x',c')$, then the pairwise products $Y\cdot Y'$ cover $(x,c)\cdot(x',c')$. (c) If $Y$ covers $(x,c)$ and every $(y_j,t_j)\in Y$ satisfies
$$
z^{\mathsf T}y_j>1+\beta t_j+\tfrac{1}{1000}, \tag{2}
$$
then $z^{\mathsf T}x>1+\beta c+\tfrac1{1000}$.

*Proof.* (a) Substitute the covers of the $y_j$ into (1) and multiply coefficients; both inequalities are preserved because all coefficients are nonnegative. (b) Apply the nonnegative matrix $L$ to the vector inequality and replace $q$ by $qu$, which stays in $[-\eta,\eta]$. Multiplication by $(v,d)$ is the case $L=\operatorname{diag}(v)$, $u=d$. For products, first cover $(x,c)\cdot(x',c')$ by $Y\cdot(x',c')$, then each $y_j\cdot(x',c')$ by $y_j\cdot Y'$, and use (a). (c) Since $z\ge0$, $z^{\mathsf T}x\ge\sum_ja_jz^{\mathsf T}y_j$. At least one $a_j$ is positive, so $\sum_ja_jz^{\mathsf T}y_j>\sum_ja_j(1+\beta t_j)+\tfrac1{1000}\sum_ja_j\ge1+\beta c+\tfrac1{1000}$, using (1) at $q=\beta\in[-\eta,\eta]$ and $\sum_ja_j\ge1$. $\square$

Keeping only the leading eigenvalue would force a comparison with $1$ at both parities, which fails here. The signed coordinate lets the alternating term, whose sign depends on the parity of the number of edges, pass through every multiplication.

## 3.4. The finite certificate and the reduction of trees

The archive file `verify/points.txt` contains three ordered lists $\mathcal P,\mathcal C,\mathcal D$ of 21, 78 and 239 pairs (338 in all). They are auxiliary rational vectors and need not come from trees. Let $\mathcal B=\mathcal P\cup\mathcal C$ and $\mathcal U=\mathcal C\cup\mathcal D$, name the entries of $\mathcal P$ by $p_0,\dots,p_{20}$, and let $o=(\mathbf 1,1)$ be the one-vertex tree. Products and operator images of lists mean all choices of entries.

**Lemma 7 (finite certificate).** The following covers hold in the sense of (1).

| Pair or list covered | Covering list | Rows |
|:---|:---|---:|
| $\ell o$ for $\ell\in\mathcal L$, by length | $\{p_0\}$ for length 1, $\{p_1\}$ for length 2, $\{p_2,\dots,p_{20}\}$ otherwise | 35 |
| $\mathcal L\mathcal D$ | $\mathcal C$ | 8,365 |
| $\mathcal B\cdot\mathcal B$ (unordered, with repetition) | $\mathcal D$ | 4,950 |
| $\mathcal B\cdot\mathcal D$ | $\mathcal D$ | 23,661 |

Moreover every element of each of the following three lists satisfies (2):

1. products of three entries of $\mathcal P$, except triples containing both $p_0$ and $p_1$;
2. $a\cdot(\ell b')$, where $a$ and $b'$ are products of two entries of $\mathcal P$, $\ell\in\mathcal L$ or $\ell$ is the identity, and the index pair of $a$ is not $\{0,1\}$;
3. $\mathcal B\cdot\mathcal U\cdot\mathcal U$.

*Proof by exact computation.* The 37,011 rows of `verify/weights.txt` give the coefficients for (1) (Section 4.2). The three lists have $\binom{23}{3}-21=1750$, $230\cdot231\cdot36=1912680$ and $99\binom{318}{2}=4989897$ elements, 6,904,327 in all, and each strict inequality is checked exactly (Section 4.3). $\square$

**Lemma 8.** Let $T$ be a tree of order $n$ other than $P_n$, $E_n$, $D_n$. For a suitable root, its pair $(x,c)$ satisfies $z^{\mathsf T}x>1+\beta c+\tfrac1{1000}$.

*Proof.* A *branch* at a vertex $v$ is $v$ together with one incident edge and the whole component of $T$ beyond that edge, rooted at $v$. We first show: (i) every branch is covered by $\mathcal B$; (ii) the union at $v$ of two or more branches is covered by $\mathcal D$; (iii) a branch that reaches a vertex of degree at least three is covered by $\mathcal C$. Follow the branch from $v$ through vertices of degree two until a leaf or a vertex $u$ with at least two onward branches. If a leaf is reached the branch is a bare path of positive length, covered by $\mathcal P$ by Lemma 5, the first row of Lemma 7 and Lemma 6. Otherwise, by induction on the number of edges, each onward branch at $u$ is covered by $\mathcal B$; combine two of them by $\mathcal B\cdot\mathcal B\to\mathcal D$ and each further one by $\mathcal B\cdot\mathcal D\to\mathcal D$ (Lemma 6(b) and (a)); this proves (ii) at $u$. Then extend from $u$ back to $v$ by a path of positive length using Lemma 5 and the row $\mathcal L\mathcal D\to\mathcal C$, giving (iii) and hence (i). Statement (ii) at $v$ follows in the same way.

If $T$ has $l\ge2$ leaves then $l=2+\sum_{\deg v\ge3}(\deg v-2)$; trees with at most two leaves are paths.

* *Three leaves.* One vertex of degree three with three bare arms. If the arm lengths include both $1$ and $2$, then $T=E_n$. Otherwise the three arms are covered by entries of $\mathcal P$ whose indices never include both $0$ and $1$ (length 1 uses only $p_0$, length 2 only $p_1$), so every product lies in list 1.
* *Four leaves.* Either two vertices of degree three joined by a path of length $L\ge1$, or one vertex of degree four, which we treat as $L=0$ after splitting its four arms into two pairs. Each end then carries two bare arms. If both pairs have lengths $\{1,2\}$, then $T=D_n$. (At a vertex of degree four with arm lengths $1,1,2,2$, the pairing $\{1,2\},\{1,2\}$ gives $D_7$; otherwise choose a pairing with an ordinary pair.) Otherwise root $T$ at an end whose pair is not $\{1,2\}$; its index pair is then not $\{0,1\}$. Cover the far pair as a product of two entries of $\mathcal P$, apply Lemma 5 to the joining path (the identity when $L=0$), and multiply by the near pair: every product lies in list 2.
* *Five or more leaves.* We find a vertex at which the branches can be grouped into one factor covered by $\mathcal B$ and two factors covered by $\mathcal U$. If some vertex has degree at least five, take one branch and two groups of at least two branches each (covered by $\mathcal D$). If the maximum degree is four, take a vertex of degree four; since it accounts for only four leaves, some branch reaches another vertex of degree at least three and is covered by $\mathcal C$; use one other branch as the $\mathcal B$ factor and the remaining two together as the $\mathcal D$ factor. If the maximum degree is three, there are at least three vertices $a,b,c$ of degree three. Let $m$ be their median, the unique vertex lying on all three paths between them. If $m$ is one of $a,b,c$, say $m=b$ on the path from $a$ to $c$, then $m$ has degree three and its branches towards $a$ and $c$ reach vertices of degree three. Otherwise the paths from $m$ to $a,b,c$ leave $m$ along three different edges, so $m$ has degree three and its branches towards $a$ and $b$ reach vertices of degree three. In both cases two branches at $m$ are covered by $\mathcal C$ and the third by $\mathcal B$. Every product lies in list 3.

In each case Lemma 6 transports (2) from the listed products to the pair of $T$. The scalar is $r^{n-1}$ whatever the root. $\square$

## 3.5. Proof of Theorem 2

Let $s=n-1\ge14$. By Lemma 4, $1+br^s\le1.87$, $|(\beta-b)r^s|<10^{-8}$ and $|e_s|<0.02(0.72)^{14}$. The rational inequality $1.00041\,[1.87+0.02(0.72)^{14}]+10^{-8}<1.871$ then gives
$$
1+\beta r^s+0.001>1.00041\,(1+br^s+e_s),
$$
so Lemma 8 yields $Z(T)>1.00041\,Z(P_n)$ for every tree of order $n\ge15$ outside the three families. This is stronger than Theorem 2, whose constant is about $1.0004095$.

For $1\le n\le14$ we enumerate all unrooted trees: add one leaf in every position to every tree of the previous order, starting from the one-vertex tree (every tree with an edge has a leaf to delete, so none is missed). Duplicates are removed with a canonical string: a rooted tree is encoded by a pair of brackets around the sorted encodings of its child subtrees, and an unrooted tree by the least such string over all roots. Among the 5,447 trees of these orders, exactly one outside the three families attains the ratio of Theorem 2 and none has a smaller ratio. Explicitly, with $d=M\mathbf 1=(401,4,801,1)^{\mathsf T}$ and $h=M^2\mathbf 1=(2001,2804,804,801)^{\mathsf T}$,
$$
Z(S)=\sum_iw_id_i^2h_i^3=402065063319533201,\qquad Z(P_9)=w^{\mathsf T}M^8\mathbf 1=401900468261728001 .\qquad\square
$$

## 3.6. Comparing the three special families

Let $f=d\odot h=(802401,11216,644004,801)^{\mathsf T}$, the vector of a fork rooted at its vertex. Conditioning at an end of the long path gives, whenever the trees are defined,
$$
Z(P_n)=\langle\mathbf 1,M^{n-1}\mathbf 1\rangle_w,\qquad Z(E_n)=\langle\mathbf 1,M^{n-4}f\rangle_w,\qquad Z(D_n)=\langle f,M^{n-7}f\rangle_w .
$$
Abbreviate these as $P,E,D$.

**Lemma 9.** For $n\ge7$ the strict orders are: $E<P<D$ at $n=7$; $D<E<P$ at odd $n\ge9$; $P<E<D$ at even $8\le n\le 10862$; $P<D<E$ at $n=10864$; $D<P<E$ at $n=10866$; and $D<E<P$ at even $n\ge 10868$.

*Proof.* For $7\le n\le 11000$ start from $M^6\mathbf 1$, $M^3f$ and $f$, multiply each by $M$ at every step and compare the three exact integers; there are no ties. For larger $n$ divide by $A\lambda^{n-1}$; the coefficients of $(t/\lambda)^{n-1}$ are
$$
a_t(P)=\frac{\langle\mathbf 1,J_t\mathbf 1\rangle_w}{A},\qquad a_t(E)=\frac{\langle\mathbf 1,J_tf\rangle_w}{At^3},\qquad a_t(D)=\frac{\langle f,J_tf\rangle_w}{At^6}.
$$
For each of the differences $P-E$ and $E-D$ let $\Delta_t$ be the difference of coefficients. Rational intervals give $\Delta_\lambda>0.0000619$, $|\Delta_\mu|<0.001$, $|\Delta_\nu|+|\Delta_\xi|<0.03$ and $|r|<0.999745$. For $n-1\ge11000$ we have $(0.999745)^{11000}<0.061$ and $(0.72)^{11000}<10^{-6}$, so the other terms change the difference by less than $0.001\cdot0.061+0.03\cdot10^{-6}<0.0000619$. Hence $D<E<P$ for all $n>11000$. A second check is described in Section 4.4. $\square$

*Proof of Theorem 1.* For $n\le4$, Theorem 2 applies to every tree other than $P_n$ and gives the claim. At $n=5,6$ a direct substitution shows $Z(E_n)>Z(P_n)$. For $n\ge7$ combine Theorem 2 with Lemma 9; strictness in both gives uniqueness and shows that equality with $Z(P_n)$ holds only for $P_n$. The diameters $n-2$ of $E_n$ and $n-3$ of $D_n$ (Section 2), together with the fact that every other tree has more colorings than the path, give $d_H(n)$. $\square$

*Proof of Corollary 3.* Counting edges in both directions between consecutive cells forces the cell sizes to be $mw_i$, where $m$ is the size of cell zero. Conditioning on the image of the root gives the same recurrences with $kM$ in place of $M$, so every count is multiplied by $mk^{n-1}$, which cancels in every comparison and ratio. For a simple bipartite example take the bipartite double cover of $H$ (two copies of the vertex set, each adjacency of $H$, including the root loop, joined across the copies), and replace each vertex by $k$ independent copies and each edge by all edges between the corresponding groups; grouping by level gives the required partition with $m=2k$. Since $T(400,3,800)$ is a tree, the bipartite double cover of $H$ is two copies of $T(400,3,800)$ with an edge joining their roots; for $k=1$ this is the simple graph suggested in [1, p. 4], whose counts are those of $H$ multiplied by $2$. $\square$

# 4. Verification

The finite computation is part of the proof. Run in `verify/`:

| Command | Last line of output |
|:---|:---|
| `python3 -B verify.py` | `Strict separation at three, four and at least five leaves: 1750 1912680 4989897` |
| `sh run_independent.sh` | `1750, 1912680, 4989897 strict comparisons.` |
| `python3 -B stress.py` | `Five corruptions rejected by both programs and two false mathematical bounds rejected.` |

`verify.py` needs Python 3.10 or later and only the standard library. `run_independent.sh` compiles `independent.cpp` (C++17 and GMP with its C++ interface; set `CXX` or `GMP_PREFIX` to override `c++` and `/opt/homebrew`) in a temporary directory and runs it. `stress.py` uses both. Run times: under two minutes in total on an Apple M5 Max (observed over several runs: verify.py 2.7–6.4 s, run_independent.sh 4.1–13 s including compilation, stress.py 14–35 s; the archived logs are one such run); allow several minutes on a slower machine. All three programs refuse to run with assertions disabled (`python3 -O`, `-DNDEBUG`).

## 4.1. Rational enclosures

`verify.py` bisects each isolating interval of Section 3.1 another 115 times, keeping opposite endpoint signs, and evaluates the eigenvector formulas in exact rational interval arithmetic. This gives $J_t$, $A$, $z$, $b$, the bounds of Lemmas 4 and 9, and an entrywise upper bound on $B_*$. Short operators use the integer matrices $M^j$ divided by $\lambda^j$. Let $G=10^{18}$. Each row of `points.txt` has a list name and five integers: four nonnegative coordinates and a scalar in $[-G,G]$, in units of $1/G$. For each operator $(L,u)$ the program computes nonnegative integers $L'_{ij}\le GL_{ij}$ (lower ends of the enclosures rounded down, after subtracting the upper bound on $B_*$ for $L_{34},L_{35}$, whose lower bounds are strictly positive) and an integer $u'$ with $|u'/G-u|\le1/G$. The entries of $z$ are rounded down to the same grid; $\beta$ is used exactly.

## 4.2. Cover witnesses

`weights.txt` lists the rows in the order of the table in Lemma 7. Within a Cartesian product the left index runs in the outer loop; in the unordered square, $i$ increases and $j=i,\dots,98$. A line is a single index (weight one) or pairs `index weight` with positive integer weights $h_j$. The weights give a ray: the coefficients in (1) are $a_j=\theta h_j$ with a common $\theta>0$. Write the covered input as lower bounds $X_i/G^2$ and a scalar in $[(T-e)/G^2,(T+e)/G^2]$: for a product, integer products and $e=0$; for an operator applied to an integer generator $(v,t)$, $X=L'v$, $T=u't$ and $e=G$ (valid since $|t|\le G$); for a bare path, $v=(G,G,G,G)^{\mathsf T}$ and $t=G$. With covering generators $(Y_j/G,T_j/G)$, the program checks for $s\in\{-87,87\}$ and every coordinate $i$
$$
X_i\sum_jh_j(100G+sT_j)\ \ge\ (100G^2+sT+87e)\sum_jh_jY_{ji}. \tag{3}
$$
Choosing $\theta=\max_{s=\pm87}(100G^2+sT+87e)/\bigl(G\sum_jh_j(100G+sT_j)\bigr)$ (both denominators are positive because $|T_j|\le G$) makes both scalar inequalities of (1) hold at the worst end of the scalar interval, and (3) gives the coordinate inequalities for the same $\theta$, also when a coordinate is zero.

## 4.3. Final comparisons

For a triple of generators the program forms, in each coordinate, the product of the three integers over $G^3$ and compares with the rounded-down $z$ and the exact $\beta$. In list 2 the two pairs each have denominator $G^2$ and one grid matrix is applied, giving denominator $G^5$; the scalar error is at most $1/G$, so $\beta/G$ is added to the right side. All comparisons are strict after clearing denominators. Lemma 5 is applied to one path at a time through Lemma 6, so no bound on the number of paths or on accumulated rounding is needed.

## 4.4. Independent routes and stress tests

* `verify.py` checks the small cases by marking a centroid (a vertex whose removal leaves components of at most $n/2$ vertices) and combining, at the centroid, rooted components of order at most eight (each branch at the centroid is such a component together with the centroid): 89,053 marked types through order 17, which include every tree of these orders; the trees of the three families and $S$ are recognized by comparing with their encodings at every possible root.
* `independent.cpp` was written separately. It enumerates the 5,447 unrooted trees through order 14 as in Section 3.5, evaluates the projections by polynomial division, $J_t=\bigl(p(X)/(X-t)\bigr)\big|_{X=M}/p'(t)$, encloses all quantities by directed integer arithmetic in units of $10^{-55}$ (operator grid $10^{-23}$), checks the ray multiplier as an exact rational, uses an upper bound on $A$ with the original $w$ in (2), and evaluates the list-2 products in the opposite order.
* For Lemma 9 it recovers each coefficient $a_t$ from four consecutive exact values of each sequence by the same polynomial division, builds the three trees directly through order 80, bounds the $\nu,\xi$ contributions for $n\ge81$ by their absolute values at exponent 80, and checks, for each of $P-E$, $E-D$, $P-D$, positivity at odd $n\ge81$ (the orders below 81 are covered by the exact comparison) and the even switch orders $10868$, $10864$, $10866$ respectively (strictly above the error bound there and strictly below its negative two orders earlier).
* `stress.py` computes the counts of $P_n,E_n,D_n$ for $7\le n\le10$ from explicit edge lists by its own recursion, spot-checks the prescribed orderings of the three sequences at 23 orders, including all orders from 10860 to 10871, by reduction modulo $p(X)$, checks the equality case $S$, confirms that both programs reject five corrupted certificates each, and confirms that two false mathematical bounds (an inflated gap and a delayed crossing of $D$ and $P$) fail. It also checks the four refusals with assertions disabled.

`paper/figures/make_figures.py` and `verify/illustrate.py` each compute the four counts of Figure 1 from the drawn edge lists and assert them. The logs in `logs/` are runs from a fresh copy of this archive.

# 5. Scope and limits

- The result concerns the single target $\widehat T(400,3,800)$ and the graphs of Corollary 3. Problem 4.2 for other targets and Problems 4.3 and 4.4 of [1] are not addressed.
- The reduction (Sections 3.1–3.6) is proved on paper and was checked by AI referees; it has not been peer reviewed or formalized in a proof assistant. The finite part is checked by two exact programs written separately.
- The drafts [4, 5] are unreviewed; our proof does not use them. The formalization [3] was read at the stated commit and not recompiled; we use it only to cross-check the eigenvalue intervals, which are verified directly.
- Of [2] we read the title and abstract. Of [6] we read the issue and its comments and did not rerun its check.

# 6. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] D. Galvin, E. McMillon, J. Nir, A. Redlich, *Long paths need not minimize $H$-colorings among trees*, arXiv:2510.18770v1, 2025. <https://arxiv.org/abs/2510.18770v1>

[2] D. Galvin, P. Marmorino, E. McMillon, J. Nir, A. Redlich, *Hoffman-London graphs: When paths minimize $H$-colorings among trees*, arXiv:2512.23828v1, 2025. <https://arxiv.org/abs/2512.23828v1>

[3] Google DeepMind, `formal-papers-2025`, Lean formalization of arXiv:2510.18770, file `arxiv/2510.18770/Papers/arxiv_2510_18770/StronglyLeontovich.lean`, commit 2b76ada, lines 394–481. <https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2510.18770/Papers/arxiv_2510_18770/StronglyLeontovich.lean#L394-L481>

[4] *Fixed primitive weighted targets: eventual structure of homomorphism-minimizing trees*, research draft dated 17 December 2026, GitHub repository aadrianvv/kiwi-math-slopdrop, commit bb866af. <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/graphs-and-algorithms/s1137-hoffman-london-weighted-tree-minima/PROOF.md>

[5] *A Perron-root tilt excludes small-diameter and high-degree minimizers*, research draft dated 17 December 2026, GitHub repository aadrianvv/kiwi-math-slopdrop, commit bb866af. <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/graphs-and-algorithms/s1137-hoffman-london-weighted-tree-minima/hoffman-london-perron-root-tilt.md>

[6] the-omega-institute/trureturing, GitHub issue 46041, *Preregister (Tier 1) Galvin et al. Problem 4.4 on arbitrarily small tree homomorphism ratios*, comment of 20 December 2026. <https://github.com/the-omega-institute/trureturing/issues/46041#issuecomment-7889062784>
