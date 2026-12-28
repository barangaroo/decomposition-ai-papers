---
title: 'Among trees of the same order, paths minimize homomorphisms into complete multipartite graphs with at most four distinct part sizes'
subtitle: 'For every complete multipartite graph $H$ with at least three parts whose sizes take at most four distinct values, and for every tree $T$ on $n$ vertices, $\hom(T,H)\ge\hom(P_n,H)$; the same holds for three, four, five or six parts of arbitrary sizes (computer-assisted)'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25716452 · Preprint, not peer reviewed"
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
  - \DeclareMathOperator{\Var}{Var}
  - \DeclareMathOperator{\disc}{disc}
  - \renewcommand{\hom}{\operatorname{hom}}
---

# Abstract {-}

For a tree $T$ and a graph $H$, $\hom(T,H)$ is the number of maps $V(T)\to V(H)$ that send edges to edges. Galvin, Marmorino, McMillon, Nir and Redlich call $H$ Hoffman–London if the path $P_n$ minimizes $\hom(T,H)$ among all trees $T$ on $n$ vertices, for every $n$. They proved that every complete bipartite graph is Hoffman–London and asked (Problem 6.4 of arXiv:2512.23828v1) whether the same holds for every complete multipartite graph with at least three parts. We prove that it does whenever the part sizes take at most four distinct values, with no bound on the number of parts: every tree $T$ on $n$ vertices has $\hom(T,H)\ge\hom(P_n,H)$, and if the part sizes are not all equal, equality holds only for the path. We also prove the inequality, with the same equality cases, for three, four, five or six parts of arbitrary sizes, and for any number of parts when the largest part has at most a third of the vertices. All results are proved for weighted proper colourings with positive real weights, which give $\hom(T,H)$ when the weights are the part sizes. The proofs split off the lightest colour, encode rooted trees by a scalar and a polynomial, use an exact identity for merging two pendant paths, and reduce the remaining cases to finitely many polynomial inequalities; a variance bound removes the last configuration once there are five or more colours. The polynomial inequalities are checked by testing the signs of all nonzero coefficients, 2,254 polynomials with 130,844,348 nonzero coefficients for the main theorem and 5,436 further polynomials for the other cases, each by two separately written exact programs. In general the question remains open for seven or more parts with at least five distinct part sizes; there our results cover only the lists that satisfy the spectral condition of Theorem 5 (for example, when the largest part has at most a third of the vertices) or pass the finite test.

# 1. Introduction and prior work

All graphs are finite. A tree on $n\ge1$ vertices is written $T_n$ or $T$, $P_n$ is the path on $n$ vertices, and a *homomorphism* from $T$ to $H$ (an $H$-colouring) is a map $V(T)\to V(H)$ sending every edge of $T$ to an edge of $H$. Write $\hom(T,H)$ for their number.

Galvin, Marmorino, McMillon, Nir and Redlich [1, Definition 1.3] call a graph $H$ *Hoffman–London* if $\hom(P_n,H)=\min_{T}\hom(T,H)$ for all $n\ge1$, the minimum over trees on $n$ vertices, and *strongly Hoffman–London* if $\hom(P_n,H)<\hom(T,H)$ for every tree $T\ne P_n$ on $n$ vertices and every $n$. They prove that every complete bipartite graph $K_{a,b}$ is Hoffman–London [1, Theorem 2.6], note that every regular graph is Hoffman–London because all trees on $n$ vertices then have the same count [1, Observation 2.3], and classify the minimizing trees for every graph on at most three vertices [1, Section 5]. Their Problem 6.4 [1, p. 31] asks whether every complete $r$-partite graph with $r\ge3$ is Hoffman–London, and the remark after it observes that such colourings may be viewed as weighted proper colourings.

A complete $r$-partite graph $H=K_{p_1,\ldots,p_r}$ has $r$ nonempty parts of sizes $p_1,\ldots,p_r$, with an edge between two vertices exactly when they lie in different parts. For positive real weights $a=(a_1,\ldots,a_r)$ on $r$ labelled colours and a tree $T$ put
$$
Z_a(T)=\sum_{\sigma}\ \prod_{v\in V(T)}a_{\sigma(v)},
$$
the sum over all proper colourings $\sigma:V(T)\to\{1,\ldots,r\}$ (adjacent vertices get different colours). Then $\hom(T,K_{p_1,\ldots,p_r})=Z_p(T)$ (Lemma 9). We say that the *path comparison holds* for $a$ if for every $n\ge1$ and every tree $T$ on $n$ vertices
$$
Z_a(T)\ge Z_a(P_n),\qquad\text{with strict inequality when $T$ is not a path and the $a_i$ are not all equal.}
$$
If all $a_i$ equal $\alpha$, every tree has $Z_a(T)=r(r-1)^{n-1}\alpha^n$, so all trees tie.

**Main result.** Theorem 1 proves the path comparison for every list of $r\ge3$ positive weights taking at most four distinct values. With integer weights this says that every complete multipartite graph with at least three parts and at most four distinct part sizes is Hoffman–London, and strongly Hoffman–London unless all parts have the same size (Corollary 7). Along the way we prove the path comparison for arbitrary weights with three, four, five or six colours (Theorems 3, 4 and 2), for any number of colours when $3\max_ia_i\le\sum_ia_i$ (Theorem 5), and a finite sufficient test for any given list (Theorem 6). Figure 1 shows how the parts depend on each other, and Table 1 places the results among the known ones. We do not answer Problem 6.4 in full: it remains open in general for seven or more parts with at least five distinct sizes and $3\max_i p_i>\sum_ip_i$, apart from the lists covered by Theorem 5 (whose hypothesis $\max_ip_i\le\lambda/2$ is weaker than the one-third condition) or by the test of Theorem 6.

**Prior work and search.** The source paper [1] proves the cases of complete bipartite graphs, regular graphs (which include complete multipartite graphs with equal parts) and graphs on at most three vertices (which include $K_3=K_{1,1,1}$). A research draft dated 17 December 2026 in a public GitHub repository [2] was recorded in our notes, while it was available, as stating a path-minimization result for two-state weighted models; such a result would contain the case of Theorem 1 with at most two distinct part sizes. The repository returned HTTP 404 on 28 December 2026, so we could not read the draft again, and nothing below depends on it. We found no other treatment of complete multipartite graphs with three or more parts in this question. We searched arXiv, OpenAlex (including the works citing [1]), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite repositories, the Hexagon preprint server, the Palomar registry, public GitHub repositories, issues and pull requests (including the public result trackers the-omega-institute/trureturing and FlareZ123/sniper) and a collection of public Lean and proof repositories on 28 December 2026, with the problem's label and with the object in words ("paths minimize homomorphisms from trees into complete multipartite graphs", "weighted proper colourings of trees minimized by the path" and others; the log is in the archive). This is not a claim of priority.

\begin{figure}[H]
\centering
\includegraphics[width=\textwidth]{figures/fig1_proofmap.pdf}
\caption{Schematic proof map. An arrow means that the target uses the source. Boxes with a double border are proved with finite polynomial sign checks (Section 10); the numbers of polynomials checked are written in them. Theorem 6 is a test for a given list of weights; Theorems 1 and 2 run its argument with the weights as variables. The drawing is generated by \texttt{paper/figures/make\_figures.py}.}
\end{figure}

| Source | Setting | Statement |
|:-------|:--------|:----------|
| Galvin et al. [1, Thm 2.6] | $K_{a,b}$, two parts | Hoffman–London; for $a\ne b$ the minimizers are the trees with a balanced bipartition |
| Galvin et al. [1, Obs. 2.3] | regular $H$, e.g. equal part sizes | all trees on $n$ vertices tie |
| Galvin et al. [1, Section 5] | all $H$ on at most three vertices, e.g. $K_3$ | minimizing trees classified |
| Research draft [2] (unreviewed; no longer accessible, not reread) | two-state weighted models | path minimization recorded in our notes; would cover at most two distinct part sizes |
| **This paper, Theorem 3** | three parts, any sizes | **path comparison; strict for nonpaths unless all sizes equal** |
| **This paper, Theorem 4** | four parts, any sizes | **same** |
| **This paper, Theorem 2** | five or six parts, any sizes | **same** |
| **This paper, Theorem 5** | any number of parts, $\max p_i\le\lambda/2$ with $\lambda$ as in Theorem 5 (sufficient: $3\max p_i\le\sum p_i$) | **same** |
| **This paper, Theorem 1** | any number $r\ge3$ of parts, at most four distinct sizes | **same** |

: Known results on Problem 6.4 of [1] and the results of this paper. "Path comparison" means $\hom(T,H)\ge\hom(P_n,H)$ for every tree $T$ on $n$ vertices and every $n$, with strict inequality for every non-path unless all part sizes are equal. Theorem and section numbers of [1] were read in arXiv:2512.23828v1.

# 2. Results

Throughout, $a=(a_1,\ldots,a_r)$ is a list of positive reals, $Z_a$ is the weighted count above, and the path comparison is the property defined in Section 1.

**Theorem 1.** Let $r\ge3$ and let $a_1,\ldots,a_r>0$ take at most four distinct values. Then the path comparison holds for $a$: for every $n\ge1$ and every tree $T$ on $n$ vertices, $Z_a(T)\ge Z_a(P_n)$, and if two of the $a_i$ differ, equality forces $T=P_n$. There is no bound on $r$ or on the multiplicities of the values.

**Theorem 2.** The path comparison holds for every list of five or six positive weights.

**Theorem 3.** The path comparison holds for every list of three positive weights.

**Theorem 4.** The path comparison holds for every list of four positive weights.

**Theorem 5.** Let $r\ge3$ and let $\lambda>0$ be the solution of $\sum_i a_i/(\lambda+a_i)=1$. If $\max_ia_i\le\lambda/2$, the path comparison holds for $a$. A sufficient special case is $3\max_i a_i\le\sum_i a_i$.

The left side of the equation for $\lambda$ decreases continuously from $r$ to $0$, so $\lambda$ exists and is unique. If $3\max_ia_i\le\sum_ia_i$ then $1=\sum_ia_i/(\lambda+a_i)\ge\sum_ia_i/(\lambda+\max_ia_i)$, so $\lambda\ge\sum_ia_i-\max_ia_i\ge2\max_ia_i$.

**Theorem 6** (a finite test). Let $r\ge5$ and let $a_1\le\cdots\le a_r$ be positive. Suppose that (i) $\sum_ia_i\ge3a_r$, or (ii) the path comparison holds for $(a_2,\ldots,a_r)$ and the path tests and threshold tests (5.4) of Section 5.4, the pair tests of Section 5.5 and the opposite-arm tests (5.12) of Section 5.6 hold for $a/a_1$. Then the path comparison holds for $a$.

Each test in (ii) is an inequality between rational functions of the weights, finite in number for each $r$. Applied recursively, (ii) reduces the hypothesis on $(a_2,\ldots,a_r)$ to the same test with one colour fewer, down to Theorem 4. Failure of a test is inconclusive.

**Corollary 7.** Let $H$ be a complete $r$-partite graph, $r\ge3$, whose part sizes take at most four distinct values, or with $r\in\{3,4,5,6\}$ and arbitrary part sizes, or whose part sizes satisfy the hypothesis of Theorem 5 (for example, largest part at most a third of all vertices). Then $H$ is Hoffman–London. It is strongly Hoffman–London if and only if its parts do not all have the same size.

*Proof.* By Lemma 9, $\hom(T,H)=Z_p(T)$ with $p$ the list of part sizes, so Theorems 1–5 give the Hoffman–London property and the strict inequality when the sizes are not all equal. If all sizes are equal, $H$ is regular and the star on four vertices ties with $P_4$, so $H$ is not strongly Hoffman–London. $\square$

**Computational result 8.** The test of Theorem 6 succeeds for the twelve weights $1,2,3,4,5,6,7,8,9,100,150,10000$ and for each of its final segments $(a_k,\ldots,a_{12})$ with at least five entries, using alternative (ii) at every step. Hence the path comparison holds for this list, which has twelve distinct values and $3\max_ia_i>\sum_ia_i$ and is covered by none of Theorems 1–5; for Theorem 5, $\sum_ia_i/(1813+a_i)<1$, so $\lambda<1813<2\max_ia_i=20000$.

**Lemma 9.** For part sizes $p_1,\ldots,p_r\ge1$ and every tree $T$, $\hom(T,K_{p_1,\ldots,p_r})=Z_p(T)$.

*Proof.* A homomorphism $\varphi$ determines the map $\sigma$ sending each vertex of $T$ to the part containing its image. Adjacent vertices of $T$ go to adjacent vertices of $H$, which lie in different parts, so $\sigma$ is a proper colouring. Conversely, for a proper colouring $\sigma$ every choice of a vertex of part $\sigma(v)$ for each $v$ is a homomorphism, and there are $\prod_v p_{\sigma(v)}$ such choices. $\square$

The rest of the paper proves Theorems 1–6. Section 3 proves Theorem 5, Section 4 Theorem 3, Section 5 sets up the common argument for four or more colours, Section 6 finishes four colours, Section 7 proves Theorem 6, Section 8 Theorem 2 and Section 9 Theorem 1. Section 10 describes the computations.

# 3. A spectral condition: proof of Theorem 5

Write $M$ for the $r\times r$ matrix with $M_{ij}=a_j$ for $i\ne j$ and $M_{ii}=0$. For a tree $U$ rooted at $u$ let $x(U)\in\mathbb R^r$ have $i$-th entry the weighted count of proper colourings of $U$ with $u$ coloured $i$, omitting the weight of $u$. A single vertex has $x={\bf1}$, and if $u$ has children $c_1,\ldots,c_k$ with subtrees $U_1,\ldots,U_k$ then $x(U)$ is the coordinatewise product of the vectors $Mx(U_j)$. Thus $Z_a(U)=\sum_ia_ix(U)_i$. Trees on at most three vertices are paths, and a tree with two leaves is a path, so it suffices to treat trees with exactly three leaves and trees with at least four leaves. If all weights are equal every tree has the same count, so assume they are not all equal.

## 3.1. Three leaves

**Order of the coordinates.** Let $v=M^t{\bf1}$ with $t\ge0$. Whenever $a_i<a_j$ we have $v_i\ge v_j$ and $a_iv_i<a_jv_j$, and $v_i>v_j$ when $t\ge1$. For $t=0$ this is clear, and the step from $v$ to $Mv$ follows from
$$
(Mv)_i-(Mv)_j=a_jv_j-a_iv_i,\qquad a_j(Mv)_j-a_i(Mv)_i=(a_j-a_i)\sum_{k\ne i,j}a_kv_k+a_ia_j(v_i-v_j),
$$
where the sum is nonempty because $r\ge3$.

**Positivity.** The off-diagonal entries of every power $M^h$, $h\ge1$, are positive: for $h=1$ they are weights; for $h=2$, $(M^2)_{ij}=\sum_{k\ne i,j}a_ka_j>0$ because there is a third colour; and $(M^{h})_{ij}\ge(M^{h-1})_{ik}a_j$ for any $k\ne i,j$. The matrix $K=\operatorname{diag}(a)M^h$ is symmetric, because $\operatorname{diag}(a)M$ is symmetric with off-diagonal entries $a_ia_j$.

A tree with exactly three leaves consists of three paths of lengths $\ell_1,\ell_2,\ell_3\ge1$ (numbers of edges) sharing an end vertex $c$. Move the third path so that it hangs from the far end $v$ of the second path; the result is the path $P_n$. Put $R=M^{\ell_1}{\bf1}$, $g=M^{\ell_3}{\bf1}$ and $h=\ell_2$. Rooting both trees at $c$,
$$
Z_a(T)=\sum_{i,j}K_{ij}R_ig_i,\qquad Z_a(P_n)=\sum_{i,j}K_{ij}R_ig_j,\qquad
Z_a(T)-Z_a(P_n)=\sum_{i<j}K_{ij}(R_i-R_j)(g_i-g_j),
$$
using the symmetry of $K$. By the order of the coordinates, $R$ and $g$ are both strictly decreasing in the weight, so every term is nonnegative, and a pair of colours with different weights gives a positive term. Hence $Z_a(T)>Z_a(P_n)$. This part does not use the hypothesis $\max_ia_i\le\lambda/2$.

## 3.2. Four or more leaves

Put $x_i=a_i/(\lambda+a_i)$, so $\sum_ix_i=1$, and $h_i=1-x_i$, $C=\sum_ix_ih_i\le1$, $\pi_i=x_ih_i/C$, $f_i=C/h_i$, and $P_{ij}=x_j/h_i$ for $i\ne j$, $P_{ii}=0$. Then $P$ is a stochastic matrix, reversible with stationary distribution $\pi$ (because $\pi_iP_{ij}=x_ix_j/C$), and $\mathbb E_\pi f=\sum_ix_i=1$. Root $T$ anywhere, give the root a colour of law $\pi$, and colour each child independently by the transition $P$ from its parent. A proper colouring $\sigma$ then has probability $C^{-1}\prod_vx_{\sigma(v)}h_{\sigma(v)}^{1-d(v)}$, where $d(v)$ is the degree. Since $a_i=\lambda x_i/h_i$ and $\sum_v(2-d(v))=2$,
$$
\frac{C\,Z_a(T)}{\lambda^n}=\mathbb E\prod_{v}f(\sigma(v))^{2-d(v)}. \tag{E1}
$$
Let $u=\max_ix_i$, $\rho=u/(1-u)$ and $V=\Var_\pi f$. The hypothesis $\max_ia_i\le\lambda/2$ gives $u\le1/3$ and $\rho\le1/2$, and $V>0$ because the weights are not all equal.

*Spectrum.* Conjugating by $\operatorname{diag}(\sqrt\pi)$ turns $P$ into $S=zz^{\top}-\operatorname{diag}(x_i/h_i)$ with $z_i=\sqrt{x_i/h_i}$. Its quadratic form is nonpositive on the hyperplane $z^{\perp}$ and at least $-\rho\|w\|^2$ everywhere. So $S$ has one positive eigenvalue, the eigenvalue $1$ of $\sqrt\pi$, and all its other eigenvalues lie in $[-\rho,0]$. Hence $P$ maps the mean-zero functions in $L^2(\pi)$ to themselves with spectrum in $[-\rho,0]$.

*The path.* For $P_n$ only the two ends have $d(v)\ne2$, and $d=1$ there, so (E1) and $\log(1+y)\le y$ give
$$
\log\frac{C Z_a(P_n)}{\lambda^n}=\log\big(1+\langle f-1,P^{n-1}(f-1)\rangle_\pi\big)\le\rho^{n-1}V\le V/16
$$
for $n\ge5$, the smallest order of a tree with four leaves.

*A tree with $k\ge4$ leaves.* Remove the leaves; the remaining tree $T'$ is nonempty and the colouring restricted to it is the same Markov chain on $T'$, because $\pi$ is stationary and $P$ is reversible. Given the colours on $T'$, a leaf attached to $w$ contributes the factor $(Pf)(\sigma(w))$ in expectation. Jensen's inequality for the logarithm and $\sum_{v\in T'}(2-d(v))=2-k$ give
$$
\log\frac{C Z_a(T)}{\lambda^n}\ge(k-2)g-ke\ge2g-4e,\qquad g=-\mathbb E_\pi\log f,\quad e=-\mathbb E_\pi\log(Pf),
$$
where $0\le e\le g$ because $\mathbb E_\pi Pf=1$ and, by concavity and stationarity, $\mathbb E_\pi\log Pf\ge\mathbb E_\pi P(\log f)=\mathbb E_\pi\log f$. For $s>0$, integrating $(t-1)/t$ from $1$ to $s$ gives
$$
\frac{(s-1)^2}{2\max(1,s)}\le s-1-\log s\le\frac{(s-1)^2}{2\min(1,s)}.
$$
The functions $f$ and $Pf$ take values in $[C,C/(1-u)]$ and have mean one; in particular $C\le1\le C/(1-u)$. Therefore $g=\mathbb E_\pi(f-1-\log f)\ge(1-u)V/(2C)$, $e\le\Var_\pi(Pf)/(2C)\le\rho^2V/(2C)$, and
$$
2g-4e\ge\frac{1-u-2\rho^2}{C}\,V\ge\frac V6 .
$$
Since $V/6>V/16$, $Z_a(T)>Z_a(P_n)$. Together with Section 3.1 this proves Theorem 5. $\square$

# 4. Three colours: proof of Theorem 3

The notation of this section is local to it. By symmetry and scaling (which multiplies every count on $n$ vertices by the same factor) the weights are $t,1/k,k$ with
$$
0<t\le 1/k\le 1\le k,\qquad B=k+1/k,\qquad d=2/B,\qquad D=B/2,\qquad L=B-t .
$$
When all weights are one, every tree has $3\cdot2^{n-1}$ colourings. Otherwise $L>D\ge1$, $tL\le1$, $Bt<2$ and $N=BL-2>0$.

## 4.1. Keeping the parity of each component

Colour exactly an independent set $I$ with the weight-$t$ colour. A component of $T-I$ whose bipartition classes have sizes $i,j$ has $k^{i-j}+k^{j-i}$ colourings by the other two colours; this is at least $B$ for odd order and at least $2$ for even order (singletons included). Put
$$
F(T)=\sum_{I\ \rm independent}t^{|I|}\,B^{\#\text{ odd components of }T-I}\,2^{\#\text{ even components of }T-I}.
$$
Then $Z(T)\ge F(T)$, with equality for paths. If $k>1$ and $T$ is not a path, the inequality is strict: take a vertex of degree at least three and let $I$ be the set of vertices at distance two from it; $I$ is independent and the component of the vertex is a star with bipartition imbalance at least two. Put $S_n=F(P_n)$. It suffices to prove $F(T)\ge S_n$ for every tree, and $F(T)>S_n$ for nonpaths when $B=2$.

## 4.2. Three coordinates

For a rooted tree write $X=(h,p,q)^{\top}$. In $h$ the root lies in $I$ and its weight $t$ is omitted. In $p$ and $q$ the root is outside $I$ and the factor of its own component is omitted; that component has odd order in $p$ and even order in $q$. All coordinates are nonnegative and $p+q>0$. Identifying two roots gives the product
$$
(h,p,q)\circ(z,u,v)=(hz,\ pu+qv,\ pv+qu).
$$
Attaching a new root by one edge gives $MX$, and joining two rooted trees at a common vertex gives $\langle X,Y\rangle=X^{\top}KY$, where
$$
M=\begin{pmatrix}0&B&2\\t&0&1\\0&1&0\end{pmatrix},\qquad K=\begin{pmatrix}t&0&0\\0&B&2\\0&2&B\end{pmatrix}.
$$
For example, an unselected new root changes the parity of the component it joins, and if its child is selected it starts an odd component and contributes $th$ to the new $p$. The product is associative with identity $V_0=(1,1,0)$, $F=\langle V_0,X\rangle$ for a rooted tree with profile $X$, and $M^{\top}K=KM$. Write $V_i=M^iV_0$ for a pendant path (*arm*) of $i$ edges. Then $V_1=(B,t,1)$, $V_2=(Bt+2,Bt+1,t)$, $S_n=\langle V_0,V_{n-1}\rangle$, and
$$
M^3=(1+Bt)M+2t\,{\rm Id}. \tag{4.1}
$$

Suppose the assertion fails. Take the least order $n$ with a failure, and at that order a nonpath $T$ minimizing $F$ among all trees, with the fewest leaves among such nonpaths. For $B>2$, $F(T)<S_n$; for $B=2$, $F(T)\le S_n$. A three-edge segment with both interior vertices of degree two cannot occur: by (4.1) it can be replaced by one edge or by identifying its ends, with positive coefficients and orders $n-2,n-3$; paths satisfy the same recurrence, and the one-edge replacement of a nonpath is a nonpath. So every arm ending at a branching vertex has length 1 or 2.

For $a\ge1$ the cone $\mathcal{C}_a=\{(h,p,q)\ge0:h\ge p+aq\}$ is closed under $\circ$: writing $h=p+aq+f$, $z=u+av+g$, the slack of the product is $(a^2-1)qv+f(u+av)+g(p+aq)+fg\ge0$. In particular $V_1,V_2\in\mathcal{C}_L$ since $tL\le1$, and products of them also satisfy $p\ge tq$, by expanding $(p-tq)(u-tv)+(1-t^2)qv$. We use the generating rays $\mathcal{R}=\{V_0,(L,0,1),(1,0,0)\}$ of $\mathcal{C}_L$.

## 4.3. The two sides of a terminal branch

Let $u$ be a vertex joined to $w$ whose other branches are at least two arms of lengths 1 or 2. Let $U=(h,p,q)$ be their product at $u$, $Y=(h_Y,p_Y,q_Y)$ the profile at $w$ on the other side, $m$ the number of vertices on the side of $u$, and $l=n-m$. Thus $F(T)=\langle Y,MU\rangle$. We claim
$$
(MU)_h<(MU)_p+d(MU)_q,\qquad t h_Y>D p_Y+q_Y. \tag{4.2}
$$
If all arms at $u$ have length two, there are at least four of them.

*Merging two arms.* For $1\le i\le j\le2$ write $D_{ij}=V_i\circ V_j-V_{i+j}$. The rows of $D_{ij}^{\top}K/t$ are
$$
\begin{array}{c|rrr}
 11 & BL-2&-(BL-2)&-B+2t\\
 12 & B-2t&-(B-2t)&Bt-2\\
 22 & 2-Bt&-(2-Bt)&B^2t-B-2t
\end{array}
$$
Each row is nonnegative on $\mathcal{C}_D$: at $h=p+Dq$ the coefficients of $q$ are $(B^2-4)L/2$, $(B^2-4)/2$ and $(B^2-4)t/2$, and the coefficients of $h$ are positive. Hence if $MY\in\mathcal{C}_D$, merging two arms into one does not increase $F(T)$, and the decrease is strict when $B>2$, since $q_{MY}=p_Y>0$ (select all neighbours of the root of $Y$) and the remaining factors have positive $p$. For $B=2$, $p+q$ is multiplicative and $h/(p+q)>1$ for each arm, so with at least three arms the remaining arm makes the decrease strict. With exactly two arms and $MY$ of ratio one, merging gives the same value and removes a leaf; if the result is a nonpath this contradicts the choice of $T$, and otherwise $T$ had three leaves and $Y$ was an end-rooted path. All path messages $V_i$, $i\ge1$, have ratio $h/(p+q)$ above one, since the ratio evolves by $r\mapsto2/(1+tr)$, which maps $[1,1/t)$ into $(1,1/t)$ for $0<t<1$. So $MY$ cannot have ratio one, and the second inequality of (4.2) holds.

*A projection to two shorter paths.* For $G=MU=(H,J,Q)$ define $\Pi G=\alpha V_0+\beta V_1$ with
$$
\beta=\frac{B(H-J)-2Q}{N},\qquad\alpha=H-B\beta .
$$
The coordinates $h$ and $p+dq$ of $G$ and $\Pi G$ agree, so
$$
\langle Y,G-\Pi G\rangle=(B-4/B)\,q_Y\,(Q-\beta). \tag{4.3}
$$
For every product $U$ of short arms, including the empty product, and all $l\ge1$,
$$
\langle V_{l-1},MU\rangle\ge S_{l+m},\qquad\langle V_{l-1},\Pi MU\rangle\ge S_{l+m}, \tag{4.4}
$$
both strict if $B=2$ and $U$ has at least two arms. For the first, use the table above with $V_l\in\mathcal{C}_L$ on the other side ((4.1) and the initial vectors put every $V_l$ in $\mathcal{C}_L$): merge a pair of arms; an arm of length 3 or 4 expands by (4.1) into a positive combination of short arms, possibly of length zero; the path benchmark expands by the same recurrence; induction on the number of arms ends at a path. For $B=2$ the strict ratio of $V_l$ makes the first merge strict. For the second, by (4.1) it suffices to take $l=1,2,3$. Write $A_l(U)=N\langle V_{l-1},\Pi MU\rangle$, a linear form in $U$. Table 2 checks (4.4) for zero, one and two arms. With at least three arms, if some arm has length one choose the pair $11$ or $12$; Table 2 gives $A_l(D_{ij}\circ W)\ge0$ for every $W\in\mathcal{R}$, hence for the product of the remaining arms. If all arms have length two, set one further arm aside; Table 2 gives $A_l(D_{22}\circ V_2\circ W)\ge0$ for $W\in\mathcal{R}$. Merge the pair and apply (4.1) as before. When $B=2$ the projected test coincides with the unprojected one by (4.3).

Now suppose $H\ge J+dQ$, contrary to the first inequality of (4.2). Then $\beta\ge0$ and $(L-d)\alpha=Bt(h-p)+(B-2t-2d)q\ge0$, because $h-p\ge Lq$ and $BtL+B-2t-2d=tN+B-2d\ge0$. If $Q\ge\beta$, then (4.3), minimality at the smaller orders $l,l+1$ and (4.4) give $F(T)\ge\alpha S_l+\beta S_{l+1}\ge S_{l+m}$, strictly at $B=2$. If $Q<\beta$, then $t(h-p)<q$, so $tL<1$; put
$$
c=\frac{q-t(h-p)}{1-tL},\qquad b=p-tc,\qquad a=t(h-p)+q-(1+tL)c .
$$
Then $0<c\le q$, $b\ge p-tq\ge0$, $a\ge0$ and $MU=aV_0+bV_1+cV_2$; minimality at $l,l+1,l+2<n$ and the first part of (4.4) again contradict the choice of $T$. So (4.2) holds. The third row of Table 2 gives $\beta\ge0$ for two or three arms all of length two, which rules out those cases.

## 4.4. What can occur next to the terminal vertex

*A two-edge move.* On a path of two edges let the middle vertex carry the product $R=(H,u_0,v_0)$ of all its other branches. The source end has profile $A\circ g$, where $A=(h,p,q)$ stays and $g=V_1$ or $V_2$ is moved; the destination end has profile $X=(z,i,j)$. Put
$$
E=Bu_0+2v_0,\quad J=2u_0+Bv_0,\quad C=(g_h-g_p)/g_q\in\{L,1/t\},\quad W=B^2-4 .
$$
Then $C\ge L>D$ and $d\le J/E\le D$. The old value minus the value after moving $g$ to the destination, divided by $t g_q>0$, is
$$
(CJ-E)(hi-zp)+(CE-J)(hj-zq)+HW(qi-pj), \tag{4.5}
$$
by expanding $\langle R\circ MX,M(A\circ g)\rangle-\langle R\circ M(X\circ g),MA\rangle$; both $CJ-E$ and $CE-J$ are positive.

*No leaf at $w$ other than through $u$.* Otherwise move an arm from $u$ to that leaf, with $R$ the decoration at $w$ and $X=V_0$. The remaining product $A$ is in $\mathcal{C}_L$ with $q>0$, so (4.5) is at least $q\{J[CL+1-(E/J)(C+L)]+HW\}$. The bracket is at least $CL+1-D(C+L)=L^2+1-BL+(C-L)(L-D)\ge1-tL\ge0$, strictly when $B=2$ (as $t<1$), and $HW>0$ when $B>2$. Every rooted profile has $h>0$.

*No pendant path of length two at $w$.* Otherwise $Y=V_2\circ Z$ with $Z=(z,i,j)$, and (4.2) gives $z>i+Dj$: the coefficients of $i,j$ in $Dp_Y+q_Y$ are at least those in $t(Bt+2)(i+Dj)$, the differences being $(D-t)(1+Bt)$ and $(2-Bt)(1+Bt)/2$. If $u$ has a leaf, move the length-two arm from $w$ to that leaf, using (4.5) with $A=Z$, $X=V_0$ and $R$ the remaining decoration at $u$. Since $h>p+Dq$ and $H\ge u_0+Dv_0=J/2$, the expression exceeds $q\{(CJ-E)D-(CE-J)+HW\}\ge q\{J(1-D^2)+HW\}\ge0$ by at least $(CJ-E)(h-p-Dq)>0$. If all arms at $u$ have length two, write $U=V_2\circ A$ with $A=(h,p,q)\in\mathcal{C}_D$ and replace one length-two arm at each end of $uw$ by a single length-four arm, trying both ends. The sum of the two decreases divided by $t$ is
$$
\begin{aligned}
&\big(2\langle V_2\circ A,M(V_2\circ Z)\rangle-\langle V_4\circ A,MZ\rangle-\langle A,M(V_4\circ Z)\rangle\big)/t\\
&\quad=\delta[pz+hi-2pi-2qj]+\epsilon[qz+hj]-2\zeta[qi+pj],
\end{aligned}
$$
with $\delta=B+2t-B^2t$, $\epsilon=B^2t^2-Bt-4t^2+2$, $\zeta=2-Bt$. Here $\delta>0$: at $t=1/k$ it equals $1/k-1/k^3$, and it increases as $t$ decreases. The identities
$$
D\epsilon-\delta=(B^2-4)t(1+Bt)/2,\qquad D\delta+\epsilon-2\zeta=(B^2-4)(1-Bt+2t^2)/2
$$
give $\epsilon>0$ and show that both left sides are nonnegative. Using $h\ge p+Dq$ and $z>i+Dj$ (the coefficient of $z$ is positive), the sum is at least $(D\delta+\epsilon-2\zeta)(qi+pj)+2(D\epsilon-\delta)qj\ge0$, so one of the replacements strictly decreases the value.

## 4.5. The farthest branching vertex

Root $T$ at a leaf and let $u$ be a vertex of degree at least three farthest from it; its child branches are arms of length 1 or 2. Let $w$ be its parent. By (4.2) with $Y=V_0$, $w$ is not the root. By Section 4.4 every child of $w$ other than $u$ is itself a branching vertex, terminal in the sense of Section 4.3, so the product $R=(H,u_0,v_0)$ of their messages at $w$ satisfies $H\le u_0+dv_0$, by the first inequality of (4.2) and the closure of $h\le p+dq$ under products (which follows from $d^2\le1$); the empty product also satisfies it. Let $X=(z,i,j)$ be the profile on the side of the parent of $w$ and put $s=J/E\in[d,D]$, $\eta=H/E\in[0,1/B]$ with $E,J,W$ as in Section 4.4. As $Y=R\circ MX$, the second inequality of (4.2), $tH(Bi+2j)>E(tz+j)/2+Ji/2$, becomes
$$
z<(2B\eta-s/t)\,i+(4\eta-1/t)\,j. \tag{4.6}
$$
Choose an arm $g$ at $u$ whose removal leaves a leaf at $u$ (if all arms have length two, moving one leaves at least three by Section 4.3), and move $g$ to the parent of $w$, a two-edge move. Put $a=Cs-1>0$, $b=C-s>0$, $V=ap+bq$ for $A=(h,p,q)$. After division by $E$, (4.5) is strictly greater than $i f+j g_0$, by (4.6) and $V>0$, where
$$
f=ah-(2B\eta-s/t)V+\eta Wq,\qquad g_0=bh-(4\eta-1/t)V-\eta Wp. \tag{4.7}
$$
Both are linear in $A$. For an arm leaving a leaf, $A=V_1\circ T'$ with $T'\in\mathcal{C}_L$ and either value of $C$; otherwise $A=V_2^{\circ3}\circ T'$ with $C=1/t$. It suffices to take $T'\in\mathcal{R}$. Both are affine in $\eta$, so it suffices to check $\eta\in\{0,1/B\}$; $g_0$ is affine and $f$ at most quadratic in $s$. Table 2 shows they are nonnegative on the whole interval $[d,D]$. So the move strictly decreases $F$, the final contradiction. $\square$

## 4.6. The finite sign table for three colours

| Quantity tested for nonnegativity | Range | Count | Nonzero coefficients | Max. degree |
|:--------------------|:------------------------------------------|-----:|------:|-----:|
| $A_l(U)-N\langle V_{l-1},V_m\rangle$ | $l=1,2,3$; $U=V_0,V_1,V_2,V_1^{\circ2},V_1\circ V_2,V_2^{\circ2}$ with $m=1,2,3,3,4,5$ | 18 | 352 | 15 |
| $A_l(D_{ij}\circ R)$ | same $l$; $ij=11,12,22$ with $R=T',T',V_2\circ T'$, $T'\in\mathcal{R}$ | 27 | 1,312 | 17 |
| $B(H-J)-2Q$ | $(H,J,Q)=MV_2^{\circ j}$, $j=2,3$ | 2 | 82 | 11 |
| five values from (4.7) | three choices of $C$ and arms, $T'\in\mathcal{R}$, $\eta\in\{0,1/B\}$ | 90 | 2,957 | 14 |

: The 137 polynomial tests for three colours, in the variables of (4.8). Counts of nonzero coefficients and maximum degrees are copied from the program output (Section 10).

For the five values use $g_0(d),g_0(D),f(d),f(D)$ and $m_f=2f((d+D)/2)-(f(d)+f(D))/2$; with $s=(1-y)d+yD$, $0\le y\le1$, the quadratic is $(1-y)^2f(d)+2y(1-y)m_f+y^2f(D)$, also when $d=D$. For each entry cancel positive rational factors and positive monomial denominators, write the numerator as $\sum c_{ij}B^it^j$ with integer coefficients and degrees $a,b$ in $B,t$, and substitute $k=1+x$, $1/t=k+y$ with $x,y\ge0$:
$$
\sum_{i,j}c_{ij}\big(1+(1+x)^2\big)^i(1+x)^{a-i}(1+x+y)^{b-j}, \tag{4.8}
$$
which is the value multiplied by $k^a(k+y)^b$. Expanding and testing every coefficient gives the counts in Table 2: all nonzero coefficients are positive (seven entries of the first row vanish identically), with no assumption of distinct weights.

# 5. The common argument for four or more colours

In Sections 5–9, $r\ge4$. Divide all weights by the smallest, which divides every count on $n$ vertices by the same factor. One colour of weight $1$ is *distinguished*; the other $q=r-1$ colours are *ordinary*, with weights $s$ listed with repetition, all $s\ge1$. Sums over $s$ run over the ordinary colours with repetition. Put
$$
B=\sum_s s,\qquad Ex=\sum_s s\,x_s,\qquad A={\bf1}s^{\top}-\operatorname{diag}(s),\qquad \ell_j=EA^{j-1}{\bf1}\ \ (j\ge1).
$$
So $\ell_j$ is the weighted number of proper colourings of $P_j$ by the ordinary colours. We assume that the weights are not all equal, so that some $s>1$.

## 5.1. Splitting off the distinguished colour

Define
$$
F(T)=\sum_{I\ \rm independent}\ \prod_{C\in{\rm comp}(T-I)}\ell_{|C|},\qquad S_l=F(P_l).
$$

**Lemma 10.** If the path comparison holds for the ordinary weights, then $Z(T)\ge F(T)$ for every tree $T$, with equality when $T$ is a path, and $Z(P_l)=S_l$. If moreover $T$ is not a path and the ordinary weights are not all equal, $Z(T)>F(T)$. Consequently, the path comparison holds for the whole list as soon as $F(T)\ge S_n$ for every tree $T$ on $n$ vertices and every $n$, provided the ordinary weights are not all equal.

*Proof.* Sort the proper colourings by the set $I$ of vertices with the distinguished colour. Given $I$, the rest is an independent choice of a proper ordinary colouring on each component $C$ of $T-I$, whose weighted number is at least $\ell_{|C|}$ by hypothesis, with equality when $C$ is a path. Components of a path minus $I$ are paths. For a nonpath, the term $I=\varnothing$ is strict. $\square$

## 5.2. Rooted profiles

A *profile* of a rooted tree is a pair $X=(h_X,X(z))$ of a scalar and a polynomial: $h_X$ is the sum of the terms of $F$ with the root in $I$, and in the other terms the factor $\ell_j$ of the component containing the root is replaced by $z^{j-1}$. We write
$$
x=X(A){\bf1}\in\mathbb R^q,\qquad EX=Ex,\qquad F(X)=h_X+EX ,
$$
so $F(X)$ is $F$ of the rooted tree. Identifying the roots of two rooted trees gives the product $X\circ Y=(h_Xh_Y,X(z)Y(z))$, and attaching a new root by one edge gives $MX=(EX,\ h_X+zX(z))$; both follow by conditioning on whether the root is in $I$. All quantities below depend on a profile only through $h_X$ and $x$ (polynomials in $A$ commute), and we identify profiles with the same $h_X$ and $x$. A single vertex has $V_0=(1,1)$; an arm of $i$ edges, rooted at its end, has $V_i=M^iV_0$, with coordinates $h_i$ and $v_i=(v_i(s))_s$, and $S_l=F(V_{l-1})$. Put $e=(1,0)$ and $\theta_k=(0,z^k)$. Genuine profiles have nonnegative coefficients, $h_X>0$ and $x>0$.

Because $\operatorname{diag}(s)A$ is symmetric, $A$ is self-adjoint for $\langle x,y\rangle_s=\sum_s s\,x_sy_s$. Hence
$$
\langle X,Y\rangle:=h_Xh_Y+E(X\circ Y)=h_Xh_Y+\sum_s s\,x_sy_s,\qquad (MX)_s=h_X+EX-s\,x_s,
$$
the count of joining two rooted trees at their roots is $F(X\circ Y)=\langle X,Y\rangle$, $M$ is self-adjoint for $\langle\cdot,\cdot\rangle$, and joining two roots by an edge gives $\langle MX,Y\rangle$. These identities extend by linearity to signed profiles.

In the coordinates $(h_X,x)$, $M$ is the transfer matrix of the full palette (distinguished colour first). For weights $w_1,\ldots,w_m$ the matrix ${\bf1}w^{\top}-\operatorname{diag}(w)$ has characteristic polynomial $\prod_i(z+w_i)\big(1-\sum_iw_i/(z+w_i)\big)$, a diagonal matrix plus a rank-one matrix. Expanding, with $e'_k$ and $e_k$ the elementary symmetric functions of the ordinary and of all weights,
$$
A^q=\sum_{k=2}^{q}(k-1)e'_kA^{q-k},\qquad M^r=\sum_{k=2}^{r}(k-1)e_kM^{r-k}. \tag{5.1}
$$
The first identity lets us reduce every profile polynomial modulo $z^q-\sum_k(k-1)e'_kz^{q-k}$ without changing $x$; since the coefficients are nonnegative, a profile with nonnegative coefficients reduces to a nonnegative combination of $e,\theta_0,\ldots,\theta_{q-1}$. The second gives a linear recurrence with nonnegative coefficients satisfied by $V_i$, by $S_l$, and by every count obtained by inserting a path of variable length.

**Lemma 11** (order). Let $X$ have nonnegative coefficients. Then $x_s$ is weakly decreasing and $s\,x_s$ weakly increasing in $s$. Also $h_i\ge\max_sv_i(s)$, and for a product $J$ of arms and $y=Y(A){\bf1}$ with $Y$ nonnegative, $J(A)y\le h_Jy$ coordinatewise. For nonnegative $X,Y$, $E(X\circ Y)\ge EX\,EY/B$, and the reverse inequality holds for an increasing and a decreasing vector. The class $h_X\le EX/B$ is closed under products of nonnegative profiles.

*Proof.* It suffices to check powers of $A$ applied to ${\bf1}$. For $s<u$ and a vector $v$,
$$
(Av)_s-(Av)_u=uv_u-sv_s,\qquad u(Av)_u-s(Av)_s=(u-s)\sum_{j\ne s,u}j\,v_j+su(v_s-v_u),
$$
so both properties pass from $v$ to $Av$. The same argument for the full palette, where the distinguished weight $1$ is the smallest, gives $h_i\ge v_i(s)$. For one arm, $V_i(A)y=Y(A)v_i\le h_iY(A){\bf1}$ because $Y(A)$ has nonnegative entries; iterate over the arms. The covariance inequality for two decreasing vectors under the weights $s/B$ (sum the products of pairwise differences) gives $E(X\circ Y)=\sum_ss\,x_sy_s\ge EX\,EY/B$. Finally $h_Xh_Y\le EX\,EY/B^2\le E(X\circ Y)/B$. $\square$

## 5.3. Merging two arms

For $i,j\ge1$ put $D_{ij}=V_i\circ V_j-V_{i+j}$ and
$$
b_0(s)=0,\quad b_{i+1}(s)=h_i-s\,b_i(s),\quad f_s=(s-1)b_i(s)b_j(s),\quad d=Ef .
$$

**Lemma 12** (merge identity). $h_i-v_i(s)=(s-1)b_i(s)$, and, displaying scalar and ordinary vector,
$$
D_{ij}=(d,\,-f),\qquad MD_{ij}=(-d,\,(s f_s)_s). \tag{5.2}
$$
Each $b_i(s)$, $i\ge1$, is positive and weakly decreasing in $s$, so $d>0$.

*Proof.* Let $H(x)=\sum_ih_ix^i$ and $v(x,s)=\sum_iv_i(s)x^i$. The rule for $M$ gives
$$
v(x,s)=\frac{(1+x)H(x)}{1+sx},\qquad H(x)=1+x\,Ev(x,\cdot)=\frac{\prod_s(1+sx)}{1-\sum_{k=2}^r(k-1)e_kx^k},
$$
so $h_i-v_i(s)=(s-1)\,[x^{i-1}]\,H(x)/(1+sx)$, and $[x^{i-1}]\,H(x)/(1+sx)=b_i(s)$ by the recurrence defining $b_i$. Cancelling the factor $1+sx$ in the numerator of $H$ shows positivity (the other ordinary colours give degree one, the denominator every degree from two on), and comparing two such cancellations shows the monotonicity. The polynomial part of the generating series of the arms is $K(x)/(1-xz)$ with $K(x)=1+xH(x)$; by partial fractions the ordinary vector of the product of two arms has generating series $(xK(y)v(x,s)-yK(x)v(y,s))/(x-y)$, and for the joined arm both $K$'s are replaced by $1$. The difference is $-xy(s-1)H(x)H(y)/((1+sx)(1+sy))$, which is the ordinary part of (5.2). The arm product and the joined arm are two rootings of the same path, so $F(D_{ij})=0$, which gives the scalar, and the rule for $M$ gives $MD_{ij}$. $\square$

## 5.4. A smallest failure and the path threshold

Suppose some tree has $F(T)<S_n$. Take the least such order $n$, then a tree $T$ of that order minimizing $F$, with the fewest leaves among the minimizers. It is not a path. A segment of $r$ edges whose interior vertices have degree two cannot occur: by (5.1) the count is a positive combination of the counts of the trees in which the segment is replaced by $r-k$ edges, $2\le k\le r$ (zero edges meaning that its ends are identified), all of smaller order, and the path benchmark satisfies the same recurrence. So every pendant arm has length at most $q$.

**Lemma 13.** Let $u$ be a branching vertex joined to $w$ such that all other branches at $u$ are arms; let $U$ be their product, $Y$ the profile of the other side at $w$, $G=MU$, $\kappa=h_G=EU$, $m=1+\sum_{\rm arms}i$ and $l=n-m$. Then $F(T)=\langle G,Y\rangle$, and for any two arms $i,j$ at $u$ with $J$ the product of the others,
$$
\langle D_{ij}\circ J,MY\rangle<0 . \tag{5.3}
$$
The inequality remains true when any of the factors of $J$ are omitted.

*Proof.* Merging the two arms into one removes a leaf and leaves $u$ of degree at least two; the resulting tree either is a path, with value $S_n>F(T)$, or has value larger than $F(T)$ by the choice of $T$. This is (5.3). If $K$ is a product of arms omitted from $J=J'\circ K$, the ordinary vector of $D'=D_{ij}\circ J'$ is nonpositive by (5.2) and the nonnegative entries of $J'(A)$; by self-adjointness and Lemma 11, $\langle D'\circ K,Y'\rangle\ge h_K\langle D',Y'\rangle$ for every $Y'$ with nonnegative coefficients, and $Y'=MY$ is such. $\square$

Put
$$
\Pi(X)=B\,F(X)-F(MX)=\sum_s s(s-1)x_s,\qquad \Gamma_l=BS_l-S_{l+1}=\Pi(V_{l-1}),
$$
$W=\Gamma_1$, $p_l=S_l/\Gamma_l$, $\tau_l=Wp_l-B$,
$\tau=\tau_2$ and $N=WS_2-B\Gamma_2$. Here $\Gamma_l>0$ and $W>0$, and by the opposite order of $s-1$ and $v_{l-1}(s)$ (Lemma 11), $\Gamma_l\le W\,EV_{l-1}/B$, so $\tau_l>0$. Note $\tau_1=1$.

*Path tests.* $N>0$, $\Gamma_2>0$, and $\Gamma_lS_2-\Gamma_2S_l\ge0$ for $1\le l\le r$.

*Threshold tests.* For $1\le i\le j\le q$, $1\le k\le q$ and $0\le a<q$, with $D=M(D_{ij}\circ V_k)$:
$$
-h_D>0,\qquad \langle D,\ B\Gamma_2\theta_a+N(E\theta_a)e\rangle\ge0. \tag{5.4}
$$

By (5.1) the path tests extend to all $l$ (each expression is a fixed linear combination of path counts), so $p_l\le p_2$, $\tau_l\le\tau$, and $\tau\ge\tau_1=1$. If $u$ in Lemma 13 has at least three arms, then
$$
h_Y>\tau\,EY/B . \tag{5.5}
$$
Indeed $\tau/B=N/(B\Gamma_2)$, so the vectors in (5.4) are the reduced monomials scaled to $h=\tau E/B$. The linear form $\phi(Y)=\langle M(D_{ij}\circ V_k),Y\rangle$ is therefore nonnegative on every $Y$ with nonnegative reduced coefficients and $h_Y=\tau EY/B$, and its coefficient $\phi(e)=h_D$ of $h_Y$ is negative. If (5.5) failed, $\phi(Y)\ge0$, contradicting (5.3) with the third arm $k$ retained.

**Lemma 14** (path ratio). $S_{l+m}/S_l\le S_{2+m}/S_2$ for all $l,m\ge1$. 

*Proof.* Let $a$ denote all normalized weights, $\beta_i=\sqrt{a_i}$. The full transfer matrix is conjugate to $\beta\beta^{\top}-\operatorname{diag}(a)$, whose quadratic form is negative on $\beta^{\perp}$; it is entrywise nonnegative with positive off-diagonal entries, so it has one positive eigenvalue $\lambda$, which dominates all absolute values of eigenvalues. Expanding the end vector in an orthonormal eigenbasis, $\bar s_l=S_l/\lambda^{l-1}=c+\sum_jd_j(-t_j)^{l-1}$ with $0\le t_j\le1$ and $c,d_j\ge0$. For odd $l$, $\bar s_{l+m}/\bar s_l\le1$; for even $l$ it is at least $1$. For odd $m$ along even $l$ the numerator decreases and the denominator increases; for even $m$ the ratio is $1+\sum_jd_jt_j^{l-1}(1-t_j^m)/\bar s_l$, also nonincreasing. Hence the maximum over $l$ is at $l=2$. $\square$

## 5.5. A correction for two arms

For a product $U$ of arms with $G,\kappa,m$ as in Lemma 13 define
$$
C(X)=\kappa F(X)-\langle G,X\rangle=\sum_s s\,(s\,u_s-h_U)\,x_s,\qquad\beta=C(\theta_0)/W ,
$$
where $u_s$ are the coordinates of $U$; $C$ ignores $h_X$. We shall prove
$$
\kappa S_l-\beta\Gamma_l\ge S_{l+m}\qquad(l\ge1) \tag{5.7}
$$
for every product of arms of lengths at most $q$, and that the smallest failure has no terminal vertex with exactly two arms.

*Pair tests.* For $1\le i\le j\le q$ let $U=V_i\circ V_j$, $m=i+j+1$, $d$ as in (5.2), and
$$
\begin{aligned}
Q_k&=\Pi(\theta_k),\quad C_k=C(\theta_k),\quad \Lambda_k=dF(\theta_k)+\langle MD_{ij},\theta_k\rangle,\quad \rho=\Lambda_0/(dW),\\
\mu_k&=W\Lambda_k-\Lambda_0Q_k,\quad \nu_k=d(WC_k-C_0Q_k),\quad T_l=\kappa S_l-S_{l+m},\quad R_l=WT_l-C_0\Gamma_l .
\end{aligned}
$$
Here $Q_0=W$ and $\rho\ge B/W$ by (5.2). Require $W\kappa-BC_0\ge0$, $C_0\ge0$ and $d>0$. For $1\le k<q$ require $\mu_k>0$ and $\mu_kT_2-\nu_kS_2\ge0$; an index $k$ may be omitted if $\mu_k=0$ and $\nu_k\le0$. Finally require one of the following alternatives:

* (first) $\Lambda_0\Gamma_2\ge WdS_2$;
* (second) $R_l\ge0$ for $1\le l\le r$, and for every retained $k$ and $1\le l\le r$
$$
\Lambda_kR_l+Q_k(dC_0S_l-\Lambda_0T_l)+C_k(\Lambda_0\Gamma_l-dWS_l)\ge0 . \tag{5.8}
$$

The left side of (5.8) equals $(d\mu_kR_l-\nu_k(dWS_l-\Lambda_0\Gamma_l))/(dW)$, and in the second alternative (5.1) extends all these tests to every $l\ge1$. Let $\gamma$ be the maximum of $0$ and the ratios $\nu_k/\mu_k$ over the retained $k$, and $\eta=\beta-\gamma\rho$. Then for all $l\ge1$
$$
R_l\ge0,\qquad(\kappa-\gamma)S_l\ge S_{l+m},\qquad(\kappa-\gamma)S_l-\eta\Gamma_l\ge S_{l+m}. \tag{5.9}
$$
For the second inequality with $\gamma>0$ use $T_l/S_l=\kappa-S_{l+m}/S_l\ge T_2/S_2\ge\gamma$ (Lemma 14 and the slope test); for $\gamma=0$ use $R_l\ge0$ and $C_0\ge0$. The third inequality is $R_l/W-\gamma(S_l-\rho\Gamma_l)\ge0$; for $\gamma=0$ it is $R_l\ge0$, and otherwise it is (5.8) for the maximizing index divided by $\mu_k>0$.

In the first alternative $\rho\ge p_2\ge p_l$, so $S_l-\rho\Gamma_l\le0$. By (5.2), $G=V_m+MD_{ij}$. For one arm, the computation $s\,v_{m-1}(s)-h_{m-1}=(s-1)b_m(s)$ shows that the functional $C$ of $V_m$ is $\sum_ss(s-1)b_m(s)x_s$; hence
$$
T_l=\sum_ss(s-1)b_m(s)v_{l-1}(s)-dS_l,\qquad C_0=\sum_ss(s-1)b_m(s)-\Lambda_0 .
$$
The covariance of the decreasing vectors $b_m$ and $v_{l-1}$ under the weights $s(s-1)/W$ gives $R_l\ge\Lambda_0\Gamma_l-dWS_l\ge0$. So the first and third inequalities of (5.9) hold, and the second follows as before.

**Lemma 15.** Suppose the path and threshold tests of Section 5.4 and the pair tests of Section 5.5 hold. Then every product of arms of lengths at most $q$ satisfies (5.7), and every terminal configuration (a vertex $u$ as in Lemma 13) in the smallest failure satisfies
$$
\text{at least three arms},\qquad h_G<EG/B,\qquad h_Y>\tau\,EY/B . \tag{5.10}
$$

*Proof.* *Exactly two arms do not occur.* Write $Y=h_Ye+\sum_ky_k\theta_k$ with $y_k\ge0$. By (5.3) with $J$ empty and (5.2), $d\,h_Y>\sum_ky_k\langle MD_{ij},\theta_k\rangle$, so $F(Y)>\sum_ky_k\Lambda_k/d$. The choice of $\gamma$ gives $C_k\le\eta Q_k+\gamma\Lambda_k/d$ for every $k$: with equality at $k=0$, because $C_k-\eta Q_k-\gamma\Lambda_k/d=(\nu_k-\gamma\mu_k)/(dW)$, and in the permitted flat cases. Since $C$ and $\Pi$ ignore the scalar,
$$
F(T)=\kappa F(Y)-C(Y)\ge(\kappa-\gamma)F(Y)-\eta\,\Pi(Y).
$$
If $\eta<0$, use $\Pi(Y)>0$, minimality ($F(Y)\ge S_l$) and the second inequality of (5.9). If $\eta\ge0$, the bound equals $(\kappa-\gamma-B\eta)F(Y)+\eta F(MY)$, whose first coefficient $\kappa-B\beta+\gamma(B\rho-1)$ is nonnegative because $W\kappa\ge BC_0$ and $B\rho\ge B^2/W>1$; minimality at the orders $l,l+1<n$ and the third inequality of (5.9) give $F(T)\ge S_{l+m}=S_n$. Both cases contradict the failure.

*(5.7).* For two arms it is $R_l\ge0$. For no arms ($U=V_0$, $G=V_1$) it is an equality. For one arm, $C(X)=\sum_ss(s-1)b_m(s)x_s$ and the covariance comparison above proves it. For three or more arms put $J_l=(\tau_l,1)$; then the left side of (5.7) is $(\Gamma_l/W)\langle G,J_l\rangle$. Merge a pair of arms with a third arm present: by (5.4) and $\tau_l\le\tau$, $\langle M(D_{ij}\circ V_k),J_l\rangle\ge0$, and the argument of Lemma 13 extends this to any further factors because $MJ_l$ has nonnegative coefficients. So merging does not increase the left side. If the joined arm is longer than $q$, expand it by (5.1), omitting arms of length zero; each term has fewer arms, and the benchmark $S_{l+m}$ has exactly the same expansion. Induction on the number of arms proves (5.7).

*(5.10).* The first and last parts were shown above and in (5.5). If the middle one fails, $C_0=B\kappa-EG\ge0$, so $\beta\ge0$. The vectors $s\,u_s$ (increasing) and $y_s$ (decreasing) give $C(Y)\le C_0EY/B$ by Lemma 11. By (5.5), $F(Y)>(B+\tau)EY/B=Wp_2EY/B\ge Wp_lEY/B$, so $C(Y)\le\beta F(Y)/p_l$, and (5.7) gives $F(T)\ge(\kappa-\beta/p_l)F(Y)\ge(S_{l+m}/S_l)F(Y)\ge S_n$, a contradiction. $\square$

## 5.6. Arms on the two sides of an edge

Root the smallest failure $T$ at a leaf and let $u$ be a branching vertex farthest from the root, with parent $w$. The children of $u$ are arms, so (5.10) holds. The parent $w$ is not the root: otherwise $Y=V_0$, and (5.5) would give $1>\tau\ge1$. Suppose $w$ has a pendant child arm of length $j$. Write $Y=V_j\circ Z$, choose an arm $i$ at $u$, and let $A_0$ be the product of the other arms at $u$. Define the two decreases
$$
\begin{aligned}
D_1&=\langle M(V_i\circ A_0),V_j\circ Z\rangle-\langle M(V_{i+j}\circ A_0),Z\rangle,\\
D_2&=\langle M(V_i\circ A_0),V_j\circ Z\rangle-\langle MA_0,V_{i+j}\circ Z\rangle .
\end{aligned} \tag{5.11}
$$
Both moves join the two arms into one; each removes a leaf, and both ends keep degree at least two because $u$ has at least three arms and $w$ has a parent. So both decreases are negative.

*Opposite-arm tests.* For $0\le k<q$ let $r_k=(A^k{\bf1})_{s_{\min}}$, the coordinate at a smallest ordinary weight. For each ordered pair $1\le i,j\le q$ require numbers $\varpi,b\ge0$, not both zero, such that $\varpi D_1+bD_2\ge0$ for every $A_0\in\mathcal{H}$ and $Z\in\mathcal{Z}_j$, where
$$
\mathcal{H}=\{e\}\cup\{\theta_k+r_ke:0\le k<q\},\qquad
\mathcal{Z}_j=\{e\}\cup\{B\Gamma_2h_j\theta_k+N\,E(V_j\circ\theta_k)\,e:0\le k<q\}. \tag{5.12}
$$
(One may take $b=1-\varpi$ and intersect closed intervals in $[0,1]$.)

**Lemma 16.** If the path, threshold and pair tests of Sections 5.4–5.5 and the opposite-arm tests hold, $w$ has no pendant child arm.

*Proof.* The expression $\varpi D_1+bD_2$ is bilinear in $(A_0,Z)$. The product $A_0$ lies in the cone generated by $\mathcal{H}$: its reduced coefficients are nonnegative and its scalar is at least its largest ordinary coordinate (Lemma 11), which sits at the smallest ordinary weight. By (5.5), $h_jh_Z>\tau E(V_j\circ Z)/B$, so $Z$ lies in the cone generated by $\mathcal{Z}_j$. In both cases assign to each monomial the least admissible scalar and put the surplus on $e$. Hence $\varpi D_1+bD_2\ge0$, contradicting the negativity of both decreases. $\square$

# 6. Four colours: proof of Theorem 4

Let the weights be $1\le a\le b\le c$ after normalization, the distinguished colour having weight $1$ and the ordinary weights $a,b,c$ ($q=3$). By Theorem 3 the path comparison holds for $(a,b,c)$, so by Lemma 10 it suffices to show $F(T)\ge S_n$, and strictness follows when $a,b,c$ are not all equal. If $a=b=c$, then $3\max_i a_i=3a\le1+3a$ and Theorem 5 applies. The quantity $F(T)-S_n$ is a polynomial in $a,b,c$, so it suffices to prove $F(T)\ge S_n$ for $1<a<b<c$; continuity gives the ties.

Assume $1<a<b<c$ and take the smallest failure of Section 5.4. The path, threshold, pair (second alternative for every pair) and opposite-arm tests hold by Table 3, with the choices $(\varpi,b)$ of Table 4. By Lemmas 15 and 16 the farthest branching vertex $u$ has at least three arms, its parent $w$ has a parent $x$, and $w$ has no pendant arm. So every child of $w$ other than $u$ is a branching vertex whose children are arms; it satisfies the middle inequality of (5.10), and the product $R$ of their messages at $w$ (possibly empty) satisfies $h_R\le ER/B$ by Lemma 11. Writing $m_k=E\theta_k$ and splitting the scalar among the monomials up to their capacities $m_k/B$, $R$ lies in the cone generated by
$$
\mathcal{L}=\{\theta_k,\ B\theta_k+m_ke:\ 0\le k\le2\}.
$$
Let $X$ be the profile of the side of $x$ off the edge $xw$, so $Y=R\circ MX$. Choose two arms $i,j$ at $u$ and let $T'$ be the product of the remaining arms, which lies in the cone of $\mathcal{H}$; put $A_0=V_i\circ T'$. Move the arm $j$ from $u$ to $x$ (along two edges). Define
$$
\begin{aligned}
\mathcal{J}(R,X)&=\langle MD_{ij},R\circ MX\rangle,\\
\mathcal{D}(R,X)&=\langle M(A_0\circ V_j),R\circ MX\rangle-\langle MA_0,R\circ M(X\circ V_j)\rangle ,
\end{aligned}
$$
both bilinear in $(R,X)$, and $\mathcal{D}$ linear in $T'$. Here $\mathcal{D}(R,X)$ is the decrease of $F$ caused by the move, and $\mathcal{J}(R,X)<0$ by Lemma 13 (with the factor $T'$ omitted). For genuine $R$, $\mathcal{J}(R,e)>0$ because $Me=\theta_0$ and the ordinary vector of $MD_{ij}$ is positive, and
$$
\mathcal{D}(R,e)=-\sum_s s\,\big(AR(A)A_0(A){\bf1}\big)_s\,(h_j-v_j(s))<0,
$$
by commuting the ordinary operators and self-adjointness. For $Z$ in the span of $\theta_0,\theta_1,\theta_2$ put
$$
\Psi(R,Z)=\mathcal{J}(R,e)\,\mathcal{D}(R,Z)-\mathcal{D}(R,e)\,\mathcal{J}(R,Z).
$$
It is quadratic in $R$ and linear in $Z$ and $T'$, and adding a multiple of $e$ to $Z$ does not change it. Table 3 gives $\Psi(R,Z)\ge0$ for $Z$ a nonnegative combination of the monomials, $R$ in the cone of $\mathcal{L}$ and $T'$ in the cone of $\mathcal{H}$, by testing every polarized coefficient on pairs of generators of $\mathcal{L}$. Hence $\Psi(R,X)\ge0$ and
$$
\mathcal{J}(R,e)\,\mathcal{D}(R,X)\ge\mathcal{D}(R,e)\,\mathcal{J}(R,X)>0 .
$$
So the move strictly decreases $F$ and gives a tree of the same order, contradicting the choice of $T$. This proves Theorem 4. $\square$

| Check | Entries | Count | Nonzero coefficients | Max. degree |
|:----------|:------------------------------------------------------|-----:|-------:|-----:|
| Threshold | $N$, $\Gamma_2$, $\Gamma_lS_2-S_l\Gamma_2$ ($1\le l\le4$); for $i\le j$ and all $k$, $-h_D$ and the three values in (5.4) | 78 | 25,909 | 16 |
| Pairs | for $i\le j$: $W\kappa-BC_0$, $C_0$, $d$, $\mu_1,\mu_2$, $R_l$; for $k=1,2$ and all $l$: $\mu_kT_l-\nu_kS_l$ and $d\mu_kR_l-\nu_k(dWS_l-\Lambda_0\Gamma_l)$ | 150 | 154,628 | 30 |
| Opposite arms | for every ordered $(i,j)$, $\varpi D_1+bD_2$ on $\mathcal{H}\times\mathcal{Z}_j$ with Table 4 | 144 | 71,880 | 20 |
| Transfer | for every ordered $(i,j)$: $\mathcal{J}(R,e)$ on the six rays; for each $T'\in\mathcal{H}$, $-\mathcal{D}(R,e)$ on each ray and the polarized $\Psi$ on the 21 unordered pairs of rays for each monomial | 2,538 | 2,459,643 | 26 |

: The 2,910 polynomial tests for four colours, in $a=1+x$, $b=1+x+y$, $c=1+x+y+z$ with $x,y,z>0$ (arm lengths $1\le i,j,k\le3$, path orders $1\le l\le4$, monomials $\theta_0,\theta_1,\theta_2$). Every nonzero coefficient is positive and every strict test is a nonzero polynomial. Counts are copied from the program output; `four_signs.py` prints the total 2,712,060 of nonzero coefficients, and `four_matrix.py` prints the four row totals, which add up to it.

# 7. Five or more colours: a variance bound and proof of Theorem 6

In this section $r\ge5$, so $q\ge4$, and $B+1<3\max_s s$ (otherwise Theorem 5 applies). The ordinary weights are then not all equal, since $q\ge4$ equal weights $\sigma\ge1$ would give $B+1>3\sigma$.

**Lemma 17** (variance). Let $c=\sum_ss^2/B$, $\sigma^2=\sum_ss(s-c)^2/B$ and $d_0=B-c$ be the mean, the variance and the complementary mean of the ordinary weights under the probabilities $s/B$. If there are at least four ordinary weights, all at least $1$, and $B+1<3\max_ss$, then
$$
(1+d_0)\,\sigma^2>c-1 . \tag{7.1}
$$
Consequently $\tau d_0>B$.

*Proof.* Let $m$ be a largest ordinary weight and, in this proof only, $s=B-m$ the sum of the others. There are at least three others, each at least $1$, so $s\ge3$, $2m>s+1$ and $d_0\ge s$ (as $c\le m$). Dropping the factors $t\ge1$ in the other terms of $B\sigma^2$ and using the inequality between the sum of squares and the squared mean,
$$
B\sigma^2\ge m(m-c)^2+3\max(0,c-s/3)^2 .
$$
(For $c\ge s/3$, $k\ge3$ terms with sum $s$ give at least $k(c-s/k)^2\ge3(c-s/3)^2$. For $c<s/3$ the first term alone is at least $m(m-s/3)^2$, and $c-1\le s/3-1$.) It therefore suffices that
$$
g(c)=3(s+1)\big[m(m-c)^2+3(c-s/3)^2\big]-3(m+s)(c-1)
$$
is positive for every real $c$. Its leading coefficient $3(s+1)(m+3)$ is positive. With $x=s-3\ge0$ and $y=2m-s-1>0$, direct expansion gives
$$
\begin{aligned}
-4\disc_c(g)-7164={}&6x^5+90x^4+432x^3+1239x^2+4068x\\
&+y(42x^4+642x^3+3840x^2+10818x+12204)\\
&+y^2(90x^3+1062x^2+4248x+5751)+y^3(54x^2+414x+792),
\end{aligned}
$$
which is nonnegative, so the discriminant is negative and (7.1) holds. For the consequence, $W=B(c-1)>0$, and with $\mu=\sum_ss^2(s-1)/W=c+\sigma^2/(c-1)$ one computes $\Gamma_2=W(B+1-\mu)$, $S_2=B(B+2-c)$ and $\tau/B=(1+\mu-c)/(B+1-\mu)$. Then $\tau d_0>B$ is equivalent to $(\mu-c)(1+d_0)>1$, which is (7.1). $\square$

*Proof of Theorem 6.* Case (i) is Theorem 5. In case (ii), by Lemma 10 (the ordinary weights are not all equal) it suffices to show $F(T)\ge S_n$. Take the smallest failure of Section 5.4. The tests give (5.4), (5.5), Lemma 15 and Lemma 16, so with $u,w$ as in Section 5.6, $w$ has a parent $x$ and no pendant arm. Every child of $w$ other than $u$ is a branching vertex whose children are arms, since a farther branching vertex would contradict the choice of $u$ and a nonbranching child would start a pendant arm. These children satisfy the middle inequality of (5.10), so the product $R$ of their messages at $w$ (possibly empty) has $h_R\le ER/B$, and $Y=R\circ MX$, where $X$ is the profile of the side of $x$ off the edge $xw$. By Lemma 11 (covariance of $R(A){\bf1}$ with $Ax$, and of $B-s$ with $x_s$, using $E(Ax)=\sum_ss(B-s)x_s$),
$$
EY=h_X\,ER+E\big(R\circ(0,zX(z))\big)\ge d_0\,ER\,EX/B,\qquad h_Y=h_R\,EX\le ER\,EX/B .
$$
So (5.5) would require $\tau d_0<B$, contradicting Lemma 17. $\square$

The tests of Theorem 6 involve finitely many rational functions of the weights for each $r$: in Section 5.4, $1\le l\le r$, $1\le i\le j\le q$, $1\le k\le q$ and $0\le a<q$; in Section 5.5, $1\le i\le j\le q$ and $1\le k<q$; in Section 5.6, the ordered pairs $1\le i,j\le q$ and the $(q+1)^2$ pairs of generators. For a rational list they are decided in exact arithmetic. Computational result 8 is such a check (Section 10).

# 8. Five and six colours: proof of Theorem 2

Let $r\in\{5,6\}$. If $3\max_ia_i\le\sum_ia_i$, Theorem 5 applies. Otherwise we run the argument of Section 7 with the weights as variables. Put $s_i=1+\sum_{a=1}^ix_a$ for $1\le i\le q$, with every $x_a>0$; these are distinct ordinary weights above the distinguished weight. Every test below is a polynomial with integer coefficients in $x_1,\ldots,x_q$ (after clearing positive denominators), and we check that every nonzero coefficient is positive and that every strict test is a nonzero polynomial. This proves the tests for all distinct weights $1<s_1<\cdots<s_q$.

* All path tests and all threshold tests (5.4).
* In Section 5.5, every $1\le k<q$ is retained; the first alternative is used if $i$ or $j$ is odd, the second if both are even.
* In Section 5.6, the weights $(\varpi,b)$ of Table 4.

| Condition on the ordered pair $(i,j)$, in this order | $(\varpi,b)$ |
|:---|:---|
| $i=1$ | $(1,0)$ |
| $j=1$ | $(0,1)$ |
| $i=j$, or both odd | $(1,1)$ |
| both even | $(i/2,\,j/2)$ |
| $(i,j)=(4,5)$ | $\big((2+s_1+s_{q-1})h_2,\ (1+s_{q-1})B^2\big)$ |
| other even $i$, odd $j$ | $\big((i/2)\lfloor j/2\rfloor h_2,\ 2B^2\big)$ |
| remaining pairs | the weights of the reversed pair, exchanged |

: Weights for the opposite-arm tests (5.11). The row $(4,5)$ occurs only for six colours.

| Colours | Tests | Entries | Nonzero coefficients | Max. degree |
|:---|:---|---:|---:|---:|
| 5 | path | 7 | 1,054 | 8 |
| 5 | threshold (5.4) | 200 | 551,946 | 20 |
| 5 | pair | 157 | 925,165 | 28 |
| 5 | opposite arms | 400 | 2,004,478 | 25 |
| 6 | path | 8 | 4,501 | 9 |
| 6 | threshold (5.4) | 450 | 9,631,995 | 24 |
| 6 | pair | 267 | 12,430,635 | 30 |
| 6 | opposite arms | 900 | 46,517,624 | 31 |

: The polynomial tests for five and six colours. Entries are counted once each, including identically zero ones; coefficient totals add over entries. Counts are copied from the output of both programs (Section 10).

The tests therefore hold for all distinct ordinary weights above $1$, and the proof of Theorem 6 gives $F(T)\ge S_n$ on the open set where $B+1<3\max s$ and the weights are distinct. Since $F(T)-S_n$ is a polynomial in the weights, continuity extends this to ties, including ties with the distinguished weight. The path comparison for the ordinary weights holds by Theorem 4 (for $r=5$) and then by the case $r=5$ (for $r=6$), so Lemma 10 gives strictness, because the ordinary weights are not all equal. This proves Theorem 2. $\square$

# 9. Any number of colours with at most four distinct weights: proof of Theorem 1

We induct on $r$. For $r=3,4$ use Theorems 3 and 4. Let $r\ge5$. If $3\max_ia_i\le\sum_ia_i$, Theorem 5 applies. Otherwise divide by the smallest weight and distinguish one colour of weight $1$, even if the value $1$ occurs several times. The remaining $r-1$ ordinary colours take at most four distinct values, so the induction hypothesis gives the path comparison for them; they are not all equal (Section 7). By Lemma 10 it suffices to prove $F(T)\ge S_n$, and the proof of Theorem 6 does this once its tests hold. We show that for at most four distinct values the tests reduce to six polynomial calculations of fixed size, whatever the multiplicities.

Write $1\le s_1<\cdots<s_q$ for the distinct ordinary weights and $n_i\ge1$ for their multiplicities, so $2\le q\le4$ and $\sum_in_i=r-1\ge4$. Put $w_i=n_is_i$, the mass of group $i$; then $B=\sum_iw_i$.

**Lemma 18** (grouping). Every profile vector $x=X(A){\bf1}$ is constant on each group of equal ordinary weights, and on such vectors, written $(x_1,\ldots,x_q)$,
$$
Ex=\sum_{i=1}^qw_ix_i,\qquad (Ax)_i=Ex-s_ix_i .
$$
The grouped matrix ${\bf1}w^{\top}-\operatorname{diag}(s)$ has characteristic polynomial $z^q-\sum_{k=1}^qc_kz^{q-k}$ with
$$
c_k=\sum_{i=1}^qw_i\,e_{k-1}(s_{\ne i})-e_k(s)=(k-1)e_k(s)+\sum_{i=1}^q(w_i-s_i)\,e_{k-1}(s_{\ne i})\ \ge0,
$$
where $e_k(s)$ are the elementary symmetric functions of $s_1,\ldots,s_q$ and $s_{\ne i}$ omits $s_i$. The same formula with the pair $(s,w)=(1,1)$ appended gives a recurrence of degree $q+1$ with nonnegative coefficients for $M$ on profiles; its coefficient $c_1=\sum_i(w_i-s_i)$ may be positive, so the recurrence also has a term of length one less.

*Proof.* Colours of equal weight are interchangeable, so every profile vector is constant on groups. At a vertex coloured in group $i$, a neighbour may take any colour except that one, in particular the other $n_i-1$ colours of the same weight, which gives $(Ax)_i=Ex-s_ix_i$. The characteristic polynomial is $\prod_i(z+s_i)\big(1-\sum_iw_i/(z+s_i)\big)$ (a diagonal matrix plus a rank-one matrix), and $\sum_is_ie_{k-1}(s_{\ne i})=ke_k(s)$ gives the second form of $c_k$; it is nonnegative because $w_i\ge s_i$. In the coordinates $(h_X,x_1,\ldots,x_q)$, $M$ is the grouped matrix of the list with $(1,1)$ appended for the distinguished colour, which is kept as its own coordinate even when $s_1=1$. $\square$

With Lemma 18 the argument of Sections 5–7 goes through with $q$ the number of distinct ordinary weights:

* Every quantity in the tests is an expression in group-constant vectors, so it can be computed in grouped coordinates: every ordinary sum uses the masses $w_i$, and every diagonal term uses $s_i$. For example, for group $g$, $f_g=(s_g-1)b_i(s_g)b_j(s_g)$ in (5.2), $d=\sum_gw_gf_g$ and $\Pi(X)=\sum_gw_g(s_g-1)x_g$. The identities of Sections 5.2–5.3 hold as before.
* The segment reduction of Section 5.4 uses the recurrence of degree $q+1$ of Lemma 18: a segment of $q+1$ edges is a nonnegative combination of segments of $q,q-1,\ldots,0$ edges, and the path benchmark satisfies the same recurrence. So every pendant arm has length at most $q$, and profile polynomials reduce modulo the grouped characteristic polynomial, with nonnegative coefficients, to nonnegative combinations of $e,\theta_0,\ldots,\theta_{q-1}$. The path tests run over $1\le l\le q+1$, the arm lengths in (5.4)–(5.12) over $1,\ldots,q$, the monomials over $0\le a<q$, and $r_k$ is the coordinate at $s_1$. The induction on the number of arms in Lemma 15 allows the extra term in which the joined arm is one edge shorter.
* Lemma 17 is applied to the individual ordinary colours, not to the groups: the mean is $c=\sum_iw_is_i/B$, the variance $\sigma^2=\sum_iw_i(s_i-c)^2/B$, and removing one colour of the largest weight leaves at least three ordinary colours, each of weight at least $1$, even when $q=2$.

The tests are thus polynomial in the $s_i$ and $w_i$. A largest weight occurs $b\in\{1,2\}$ times, because three copies would give $B\ge3s_q$. If $q=4$ then $s_1=1$, since the whole list has at most four distinct values. We substitute
$$
s_1=\begin{cases}1+x_1,&q<4,\\ 1,&q=4,\end{cases}\qquad s_i=s_{i-1}+x_i\ (2\le i\le q),\qquad w_q=b\,s_q,\qquad w_i=l_is_i+y_i\ \ (i<q),
$$
with $l_i=1$ except $l_1=4-b$ when $q=2$ (then $n_1+b=r-1\ge4$). Every actual list is a point with $x_i>0$ for $i\ge2$, $x_1\ge0$ (when present) and $y_i\ge0$; we test the polynomials on this larger domain. Every test is expanded and every nonzero coefficient is checked to be a positive integer. For each strict test we also check that its value at $x_i=1$ ($i\ge2$), $x_1=0$ and all $y_i=0$ is positive; with nonnegative coefficients this means that some positive term involves only the variables $x_i$ with $i\ge2$, so the test is strictly positive at every actual list. The opposite-arm weights are those of Table 4 (the pair $(4,5)$ does not occur): for $(2,3)$ they are $(h_2,2B^2)$, for $(3,4)$ they are $(2B^2,2h_2)$.

| Distinct ordinary weights $q$ | Copies of the largest $b$ | Tests | Nonzero coefficients | Max. degree |
|---:|---:|---:|---:|---:|
| 2 | 1 | 82 | 11,283 | 16 |
| 2 | 2 | 82 | 12,267 | 16 |
| 3 | 1 | 281 | 2,056,407 | 20 |
| 3 | 2 | 281 | 2,089,028 | 20 |
| 4 | 1 | 764 | 62,986,835 | 28 |
| 4 | 2 | 764 | 63,688,528 | 28 |

: The six polynomial calculations for Theorem 1: 2,254 tests with 130,844,348 nonzero coefficients, all positive. Both programs (Section 10) print, for each row, the counts for each of the four kinds of test; each row of the table is the sum of these four subtotals (tests and nonzero coefficients) and the largest of their maximum degrees, and the totals 2,254 and 130,844,348 are the sums of the rows.

All tests hold, so $F(T)\ge S_n$ for every tree, and Lemma 10 gives the path comparison with strictness. This completes the induction and proves Theorem 1. $\square$

# 10. Verification

All programs are in `verify/` of the archive and use exact integer or rational arithmetic (python-flint integer polynomials, SymPy, Python fractions); nothing in a proof relies on floating point. Each program asserts every inequality it reports, prints its final success line only after all its assertions pass (some programs print intermediate summaries before a later assertion fails), and refuses to run under `python -O`. They check the finite polynomial inequalities stated in the paper; they do not check the arguments on paper that reduce the theorems to those inequalities.

| Statement | First program | Second, separately written program |
|:-------------|:------------------------------|:----------------------------------|
| Theorem 3 (Table 2) | `three_signs.py`: builds the tests from the $3\times3$ transfer matrix in SymPy and expands (4.8) | `three_reconstruct.py`: evaluates rooted products at $\pm1$ (coordinates $(h,p+q,p-q)$), works with rational functions in python-flint and evaluates the actual transfer on the boundary of (4.6) |
| Theorem 4 (Table 3) | `four_signs.py`: reduced profiles via (5.1) and the merge identity (5.2) | `four_matrix.py`: unreduced $3\times3$ operator matrices, recovering polarized coefficients by evaluating on sums of generators |
| Theorem 2 (five and six colours) | `certify.py --parts 5`, `--parts 6`: reduced profiles and (5.2) | `direct.py --flint 5 6`: joins unreduced path fragments by their sizes and forms the determinants directly |
| Theorem 1 (the six calculations) | `groups.py`: grouped coordinates with masses $w_i$ | `paths.py`: path counts from the series $\big(1-\sum_iw_iz/(1+s_iz)\big)^{-1}$, unreduced arm polynomials concatenated by their lengths |
| Lemma 17 | `variance.py`: recomputes $\disc_c(g)$ in SymPy and compares it with the displayed polynomial | `variance.py` also evaluates (7.1) exactly on 1,024 sample lists (a spot check, not a proof) |
| Computational result 8 | `certify.py` with the twelve weights | `fixed.py` with the twelve weights (direct rational evaluation) |

: The programs. For each table both programs report the same numbers of tests and of nonzero coefficients: per row for Tables 2, 3 and 5, and per row and kind of test for Table 6, whose rows are the sums of the four subtotals; the maximum degrees are reported by both programs except for three colours, where only `three_signs.py` reports them. Each of the four three- and four-colour sign programs also asserts its named test coverage (tests per named kind, identically zero entries, nonvanishing of the strict tests) and a fingerprint of all polynomials counted in its table (their values at a fixed point); for four colours the threshold and pair fingerprints of the two programs coincide.

The stress files try to break the results. `stress_three.py`, `stress_four.py`, `stress_uniform.py` and `stress_grouped.py` recompute the independent-set expansions of Lemma 10 and Section 4.1 on all 436 trees through order 11 for many lists (3,488 + 3,488 + 4,360 comparisons), compare with exhaustive colour enumeration on small trees, check the merge identity (5.2) on 1,848 cases with three to nine colours, check the grouped recurrences of Lemma 18 against the individual colours on 188 lists and one list with 103 colours, recompute every strict test of Theorem 1 at its boundary point through the second program, and check several identities used in Section 4 (the cone closure, the parity product, the identities for $\delta,\epsilon,\zeta$ and the leaf-move bracket) and the algebra of the two-arm argument. The expansion (4.5) itself is not checked symbolically; `three_reconstruct.py` instead evaluates the actual moves on the boundary of (4.6). `stress.py` is written separately from all of these: it counts weighted proper colourings of every tree through order 14 (5,447 trees) by a direct dynamic program, checks that program against exhaustive enumeration and against homomorphism counts into actual complete multipartite graphs, and checks the path comparison on all these trees for 15 lists covered by Theorems 1–5 and Computational result 8 (81,705 comparisons). It also checks boundary cases (equal weights tie on every tree; with two colours a nonpath on six vertices ties with the path, as [1, Theorem 2.6] predicts) and that a false variant (the star in place of the path) is rejected; `stress_uniform.py` checks that both fixed-list programs reject lists of fewer than three colours. Mutation tests: reversing one inequality, exchanging one pair of opposite-arm weights, or (in `variance.py`) lowering the discriminant polynomial by one makes each of the nine sign programs fail; in both three-colour programs checking $g_0(d)$ twice instead of $g_0(d)$ and $g_0(D)$ in one case is rejected through the named coverage; and making one strict threshold test vanish in `four_signs.py` is rejected (twelve mutations, each detected); every program refuses to run with assertions disabled.

To verify, install Python 3.12 with python-flint 0.9.0, SymPy 1.14.0 and NetworkX 3.7, and run in `verify/`:

| Command | Time |
|:---------------------------------------------------------------|------:|
| `python3 -B three_signs.py` | under 15 s |
| `python3 -B three_reconstruct.py` | under 15 s |
| `python3 -B four_signs.py` | under 15 s |
| `python3 -B four_matrix.py` | under 15 s |
| `python3 -B certify.py --parts 5` | under 15 s |
| `python3 -B certify.py --parts 6` | 1–2 min |
| `python3 -B direct.py --flint 5 6` | 1.5–3 min |
| `python3 -B variance.py` | under 15 s |
| `python3 -B certify.py 1 2 3 4 5 6 7 8 9 100 150 10000` | under 15 s |
| `python3 -B fixed.py 1 2 3 4 5 6 7 8 9 100 150 10000` | under 15 s |
| `python3 -B groups.py` | 5.5–9.5 min |
| `python3 -B paths.py` | 6.5–12 min |
| `python3 -B stress_three.py` | under 15 s |
| `python3 -B stress_four.py` | under 15 s |
| `python3 -B stress_uniform.py` | under 15 s |
| `python3 -B stress_grouped.py` | under 15 s |
| `python3 -B stress.py` | under 15 s |

: Replay commands and times observed on one core of an Apple M5 Max (macOS 27.2, Python 3.12.13). Each program's expected last line is listed in the archive's README; the archived logs are from a fresh unzip of the archive. Total: under 35 minutes on one core of an Apple M5 Max (observed 16–26 minutes in five full runs, including the archived one; paths.py 6.5–12 minutes, groups.py 5.5–9.5 minutes, direct.py 1.5–3 minutes, the six-colour run of certify.py 1–2 minutes, every other program under 15 seconds); allow an hour or more on a slower machine.

# 11. Scope and limits

* **What is proved.** Theorems 1–6 and Corollary 7 as stated. Problem 6.4 of [1] remains open in general for complete multipartite graphs with seven or more parts, at least five distinct part sizes and largest part larger than a third of all vertices; within that range only the lists satisfying the hypothesis of Theorem 5 or passing the test of Theorem 6 are covered. Theorem 6 is a sufficient test; when it fails nothing is concluded, and no counterexample to the path comparison is known to us.
* **How it is proved.** The reductions in Sections 3–9 are proved on paper. The finite polynomial inequalities are checked by two separately written exact programs per table. The proofs were checked by AI referees; they have not been peer reviewed or formalized in a proof assistant.
* **Sources.** We read [1] in version 1 (Definition 1.3, Observation 2.3, Theorem 2.6, Section 5, Problem 6.4 and the remark after it), and [3] in version 1 (Theorem 3.1). The draft [2] could not be read for this paper (HTTP 404 on 28 December 2026); our description of it rests on notes taken while it was public. The note [4] was read at the cited commit. Nothing in the proofs depends on [2], [3] or [4].
* **Related techniques.** The Markov-chain representation (E1), the integration of leaves and Jensen's inequality in Section 3.2 are close to the entropy bound of Csikvári and Lin [3, Theorem 3.1] and to the public note [4]; the order facts of Lemma 11 and the transfer-matrix bookkeeping are standard.

# 12. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] D. Galvin, P. Marmorino, E. McMillon, J. Nir, A. Redlich, *Hoffman-London graphs: When paths minimize $H$-colorings among trees*, arXiv:2512.23828v1, 2025. <https://arxiv.org/abs/2512.23828v1>

[2] *Paths minimize every homogeneous two-state partition function on trees*, research draft dated 17 December 2026, GitHub repository aadrianvv/kiwi-math-slopdrop, commit bb866af, file `results/graphs-and-algorithms/s1137-hoffman-london-weighted-tree-minima/hoffman-london-all-two-state.md`; the repository returned HTTP 404 on 28 December 2026.

[3] P. Csikvári, Z. Lin, *Graph homomorphisms between trees*, arXiv:1307.6721v1, 2013. <https://arxiv.org/abs/1307.6721v1>

[4] *Perron smoothing along terminal chains in tree–path domination*, public note, GitHub repository blakestone-x/math, commit 3455296, file `Tree-Homomorphisms/perron-pendant-chain-smoothing-4179/theorem.md`. <https://github.com/blakestone-x/math/blob/3455296ee8a42fb1d84784034255919b1e71f36b/Tree-Homomorphisms/perron-pendant-chain-smoothing-4179/theorem.md>
