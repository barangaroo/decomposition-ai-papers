---
title: "Waring-rank savings for two cubic forms can grow quadratically in the smaller number of essential variables, conditional on an unrefereed preprint"
subtitle: "Assuming the Euclidean tensor price of an OpenAI preprint of 24 November 2026, with explicit rates for direct sums of three-tensors in characteristic zero"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI 10.5281/zenodo.25555704 (reserved at upload) · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usetikzlibrary{shapes.geometric}
 - \usepackage{booktabs}
 - \usepackage{array}
 - \setlength{\emergencystretch}{3em}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Q}{\mathbb Q}
---

## Abstract

For a cubic form $F$ over a field of characteristic zero let $s(F)$ be its Waring rank, the least number of weighted cubes of linear forms with sum $F$, and let $d(F)$ be its number of essential variables. For two cubics $F,G$ in disjoint sets of variables we study the saving $s(F)+s(G)-s(F+G)$. Jianze Li (arXiv:2611.04502v1, Theorem 3.14, Corollary 3.15 and Open Problem 8.1) bounded this saving by $d^2/3+d/3+2$ over $\R$ and $\C$, where $d$ is the smaller essential dimension, and asked whether a subquadratic bound holds. **All theorems in this paper are conditional.** They assume the Euclidean tensor price of an OpenAI preprint of 24 November 2026 (its Theorem 1.1 and sum bound (2.3)), which has not been peer reviewed; the argument that uses it follows a lemma of Xuyang Peng (hexagon:2611.01470v1, Lemma A.1), also not peer reviewed. Under this hypothesis, for every sufficiently large $d$ there are integer cubics with smaller essential dimension exactly $d$ whose saving is at least $d^2/1400$, over $\R$, $\C$ and, with weighted cubes, every field of characteristic zero; at a prescribed smaller Waring rank $r$ the saving can be $r-O(r^{21/22})$. A companion record by the author obtains, conditionally on a different unrefereed input (a thin matrix multiplication bound of Keewoo Lee), savings of order $d^2$ for two identical concise symmetric tensors; the present construction adds an explicit constant, summands of different dimensions and the leading term $r-o(r)$. The step specific to cubics is an unconditional parameter count for a vanishing sum of cubes, which almost doubles the usual lower bound on the Waring rank of a sum of variables times quadrics. The second summand comes from Jin Xie's ordinary-rank construction (MathOverflow answer 519681 and his Lean proof WeakDirectSum). For ordinary three-tensors over $\C$, the parameters of Xie's Lean proof already put the maximum direct-sum saving at smaller largest flattening rank $d$ within $O(d^{81/41})$ of the maximum rank $M(d)$ of a $d\times d\times d$ tensor. Under the hypothesis above we improve the correction to $5\lceil d^{1/9}\rceil^{17}$, of order $d^{17/9}$, by keeping both internal coordinates of every block in the two-cut step, where Xie's Lean proof fixes the row and the column of every block to a single value, and supplying the shared label through a seven-vertex complete-graph bound. We transfer this to one integer partner valid over every field of characteristic zero, and show that two tensors of the same full format and rank $r$ can have joint rank $r+O(r^{21/22})$. Xie's repository refers to an unpublished manuscript of 21 December 2026 with specific formats and characteristic-zero corollaries that may overlap these ordinary-rank statements; we could not read it and claim no priority for them. The proofs are on paper. Python programs check the finite identities and integer estimates exactly, with 15 mutation tests.

## 1. Results

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[x=0.92cm,y=0.92cm,font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Schematic of the lower bound for the partner (Section 4), drawn by \texttt{paper/figures/make\_fig1.py} from the exact parameters. (a) The complete graph on seven vertices is grouped into parties $A,B,D$ of sizes $3,3,1$; edges inside a party are contracted, leaving $9$ edges $A$--$B$ and $3$ edges from $D$ to each of $A$ and $B$ (Lemma 13, table (15)). (b) The four planar directions assigned to the edges $AB$, $DC$, $DB$, $DA$ for the equal-ranks line $(p,b,\lambda)=(11,9,489/100)$; vector lengths are not to scale. Each weighted cut sum is $(\rho+1+\lambda)v_\pm$, and its length exceeds $2p+1=23$, which drives the contradiction in Lemma 14.}
\end{figure}

All vector spaces are finite dimensional. For three-tensors write $R$ for ordinary rank over the field in use. A direct sum puts the two tensors in disjoint spaces in **each** of the three factors. Write $d_1(T),d_2(T),d_3(T)$ for the three flattening ranks (mode ranks), $d(T)=\max_i d_i(T)$, and
$$
 \Delta(X,Y)=R(X)+R(Y)-R(X\oplus Y).
$$
For a field $K$ put
$$
 M_K(d)=\max_{X\in K^{d\times d\times d}}R(X),\qquad
 G_K(d)=\max_{\min(d(X),d(Y))=d}\Delta(X,Y).
$$
This is the parameter of Li [1, (3.10) and Theorem 3.5]. Both maxima exist; see Lemma 6. Li [1, Proposition 3.6] shows $R(T)\le d(T)(d(T)+1)/2$ over $\R$ and $\C$, so $M_K(d)\le d(d+1)/2$ for these fields, and [1, Theorem 3.5 and Corollary 3.7] bounds $G_K(d)$ by a function of order $d^2/2$.

### The hypothesis (P) and the unrefereed inputs

Every theorem and corollary of this paper assumes the following hypothesis.

> **(P)** The Euclidean price of tensors described in [8, Theorem 1.1] exists, with the properties stated there and with the sum bound [8, (2.3)].

The inputs that have not been peer reviewed, as far as we know, are these.

1. *OpenAI, Euclidean geometry in the asymptotic spectrum of tensors* [8], preprint dated 24 November 2026, read at revision `25d68c07` of the openai/math repository. Theorem 1.1 asserts, over any field and for any placement of the indices of a tensor in a real Hilbert space, a compatible price $H(T;x)$ such that (i) an index of dimension $q$ shared by a finite set $S$ of sites costs $W(S)\log_2 q$, where $W(S)$ is the mean width, so that an index shared by two sites $u,v$ costs $\|u-v\|\log_2q$; (ii) on each finite $S$ of positive diameter the price is $W(S)\log_2$ of a spectral point, so prices of tensor products add; (iii) the price depends only on the labelled distances and scales linearly. Section 2 of [8] states that a tensor obtained from a product by local maps and contractions costs at most the sum of the prices, and its (2.3) bounds the price of a sum of tensors with the same output sites by the largest price plus a constant depending only on the sites and the number of summands. Its introduction states that applying a linear map at each site cannot increase a spectral point, and hence cannot increase the price, and that contracting wires produces a tensor whose price is at most the sum of their prices. *Used in:* Lemma 14, hence Proposition 10, Lemma 15, the lower bounds in Lemma 18, Theorems 1, 3, 4, 5 and Corollary 2.
2. *Xuyang Peng, Restricted partition rank of products of diagonal tensors* [7], Hexagon preprint 2611.01470v1. Lemma A.1 bounds below the growth exponent $\alpha=\liminf_n\log_n r(n)$ of the lengths $r(n)$ of decompositions from which local maps supply a graph tensor with edges of dimension $n^{w_e+o(1)}$, by the smallest norm over the allowed cuts of the signed weighted sum of unit edge directions. Its proof uses [8, Theorem 1.1 and (2.3)]. *Used in:* the proof of Lemma 14 follows this argument; we write it out for our two cuts with a fixed displacement, so the logical dependence is on (P) only.
3. *Kirill Khoruzhii* [9, Theorem 3, (6)]: the asymptotic rank of the complete-graph tensor $G_k(d)$ is at most $d^{k^2/4}$. The Lemmata Repository page reports this statement as kernel-checked in Lean 4 (v4.35.0); we read the statement and did not compile it. It is not peer reviewed. *Used in:* Lemma 13, with $k=7$ and $d=2$.

The following parts do not use (P): Lemmas 6–9, 11–13, 16 and 19, Proposition 17, the upper bounds in Lemma 18, and Computational results 20 and 21. Xie's Lean proof [6] proves its own lower bound on the partner from a formalized planar spectral theorem; we have not checked whether that formal statement would suffice for Lemma 14, which uses only placements in the plane.

**Theorem 1 (maximum mode rank, assuming (P)).** For every sufficiently large integer $d$ let $k=\lceil d^{1/9}\rceil$. There is one integer tensor $Y$, of format $k^{17}\times k^{17}\times k^8$ and with $d(Y)>d$, such that over every field $K$ of characteristic zero and for every $X\in K^{d\times d\times d}$
$$
 0\le R(X\oplus Y)-R(Y)\le 5 k^{17}. \tag{1}
$$
In particular
$$
 M_K(d)-5\lceil d^{1/9}\rceil^{17}\le G_K(d)\le M_K(d),
 \qquad M_K(d)\ge d^2/3. \tag{2}
$$
Thus $G_K(d)/M_K(d)\to1$, and no bound $G_K(d)=o(d^2)$ holds over $\R$ or $\C$. Over $\C$ the last conclusion already follows from [6] without (P); see below. The value of $\lim M_K(d)/d^2$, if it exists, is not determined here.

Write $D_{r,K}$ for the supremum of $\Delta(X,Y)$ over pairs with $R(X)=r$, as in [1, Section 3.1].

**Corollary 2 (prescribed rank of the first summand, assuming (P)).** Over every field $K$ of characteristic zero, for every sufficiently large $r$,
$$
 r-5\left\lceil \lceil\sqrt{3r}\,\rceil^{1/9}\right\rceil^{17}\le D_{r,K}\le r .
$$

**Theorem 3 (equal formats, assuming (P)).** For every sufficiently large integer $e$ put $k=\lceil e^{1/22}\rceil+1$. For every integer $d\ge 2k^{21}$ and every field $K$ of characteristic zero there are two tensors $P,Q$ of format $d\times d\times d$ with
$$
 d_i(P)=d_i(Q)=d\quad(1\le i\le3),\qquad R(P)=R(Q)=d+e,
$$
$$
 2d+e\le R(P\oplus Q)\le 2d+e+148 k^{21}. \tag{3}
$$
Consequently, for every sufficiently large prescribed integer $r$ there are two tensors of the same full format, both of rank $r$, whose direct sum has rank at most $r+O(r^{21/22})$. The two tensors need not be equal.

Now let $F$ be a cubic form over a field $K$ of characteristic zero. Write $s(F)$ for the least number of terms $\lambda_\nu \ell_\nu^3$, $\lambda_\nu\in K$, $\ell_\nu$ linear forms over $K$, with sum $F$. Over $\R$ and $\C$ the weights can be absorbed into cube roots. The essential dimension $d(F)$ is the least number of linear forms in which $F$ can be written. It equals the rank of the first derivative map $v\mapsto\partial_vF$, since any direction in its kernel disappears in coordinates adapted to that kernel. Equivalently, the essential space is the span of the second derivatives, because the first and second derivative maps are opposite flattenings of the same symmetric tensor up to nonzero constants. Write $e(F)=s(F)-d(F)$ for the excess. Two forms in a direct sum have disjoint sets of variables, and
$$
 \Delta_s(F,G)=s(F)+s(G)-s(F+G).
$$
By restriction to either set of variables and by concatenation, $0\le\Delta_s(F,G)\le\min(s(F),s(G))$.

**Theorem 4 (essential dimension, assuming (P)).** For every sufficiently large integer $d$ there are integer cubics $F,G$ in disjoint variables such that over every field of characteristic zero
$$
 d(F)=d<d(G),\qquad \Delta_s(F,G)\ge d^2/1400. \tag{4}
$$
Hence, under (P), the maximum Waring rank saving at smaller essential dimension $d$ has order $d^2$. Over $\R$ and $\C$ it lies between $d^2/1400$ and $d^2/3+d/3+2$ [1, Corollary 3.15]. Assuming instead the hypothesis (L) of the companion record [10], the order $d^2$ also follows from [10, Corollary 3], for two identical summands; see below.

For the upper order over a general field of characteristic zero, write a cubic in $d$ variables as $\sum_{i=1}^d y_i q_i$ with quadrics $q_i$; each $q_i$ is a sum of at most $d$ weighted squares by diagonalization, and a product of three linear forms is a sum of four weighted cubes, see (27) below. So $s(F)\le4d^2$.

**Theorem 5 (prescribed smaller rank or excess, assuming (P)).** For every field of characteristic zero and every sufficiently large integer $r$ put $k=\lceil r^{1/22}\rceil+1$. There are two cubics in disjoint variables with
$$
 \min(s(F),s(G))=r,\qquad
 \Delta_s(F,G)\ge r-96 k^{21}. \tag{5}
$$
So the maximum saving divided by the smaller rank tends to one. One may instead prescribe $\min(e(F),e(G))=r$ and obtain the same lower bound. The pairs used for the two prescriptions may differ, and the two forms in a pair need not be equal.

### Earlier results and credit

Shitov [2, Theorem 4] showed that ordinary rank is not additive under direct sums over any infinite field, disproving the conjecture that he names Strassen's direct sum conjecture [2, Conjecture 1], with the original reference to Strassen given there. For symmetric tensors over an infinite field of characteristic other than $2$ and $3$, Shitov [3, Theorem 3.9] gives $A,B$ with symmetric rank of $A\oplus B$ below the sum of the ordinary ranks of $A$ and $B$ over any extension. These are existence results without a rate. In order four, Shitov [4] gives pairs over every field whose joint rank is at most $(n+1)^4$ while both ranks are at least $n^4$.

Li [1] bounds the ordinary saving in terms of rank excess, rank and maximum mode rank, and the symmetric saving in terms of excess and essential dimension, and asks in [1, Open Problem 8.1] whether the quadratic dependence on maximum mode rank, or on essential dimension in the symmetric case, can be reduced to subquadratic or linear dependence.

For ordinary three-tensors over $\C$, Jin Xie [5] answered a question of Nick Chen by showing that the ratio $R(X\oplus Y)/(R(X)+R(Y))$ can be arbitrarily close to $1/2$. His posted construction pairs a first tensor $X=\sum x_{ij}\otimes b_i\otimes c_j$ with generic entries (its aggregation bound holds for every choice of the $x_{ij}$) with a block tensor $Y$, shares the same $N$ simple terms between them, and bounds $R(Y)$ from below by differentiating a short decomposition, averaging over coordinate symmetries to obtain a tensor split across two matrix cuts, and excluding the split with Peng's Lemma A.1 [7] and a planar bound from OpenAI's preprint *Arithmetic tensor geometry* (11 December 2026, cited in [5]); the posted answer supplies a matrix multiplication triangle on the shared block label from a bound on the exponent of matrix multiplication. Xie's Lean proof [6] at revision `0987a242` (file `TensorReduction.lean`) uses a variant. It indexes the blocks by $(j,s)$ and the columns of the first tensor by $(s,x,y)$, with $n=gh^2$ and $t=ng$ (`Geo.relabel`, documented at line 991). It proves the aggregation bound, which in our notation reads $R(X\oplus Y)\le N+aw+nw+2th$, for arbitrary first tensors (`Aggregate.aggregate`, lines 115--118, where its $t$ is our $n$, the number of values of $j$, and its $h$ is our $gh$, the number of labels $(s,\alpha)$ for each $j$). Within the proof of `build_pair` (lines 1069--1099), with $n=k^{41}$, $g=w=k^{39}$ and $h=k$, it shows $R(Y)\ge N-N/k$ and concludes `RatioTest.Witnesses`. Its crossing step (`slice_crossing`, lines 1031--1049) keeps one row and one column in every block, that is, it fixes both internal coordinates of every block to a single value, and so it uses no bound on the exponent of matrix multiplication. Sections 3 and 4 follow this strategy: Lemma 9 is the aggregation bound of [5, 6] with the block indexing of [6], and the derivation, averaging and two-cut steps write out the outline of [5].

Xie's construction already allows the first tensor to vary with a fixed partner. With the parameters of [6] ($n=k^{41}$ values of $j$, $t=ng=k^{80}$ blocks $(j,s)$ with $h=k$ internal coordinates on each side, so $th=k^{81}$, and $N=k^{82}$, $w=k^{39}$), a cube input of side $n=k^{41}$ gives $R(X\oplus Y)-R(Y)\le N/k+nw+nw+2th=3k^{81}+2k^{80}\le4k^{81}$, while the partner has $d(Y)\ge(1-1/k)N/w>k^{41}$ (checked in `verify/stress.py`). Padding gives $G_{\C}(d)\ge M_{\C}(d)-O(d^{81/41})$ for all large $d$. The lower bound on $R(Y)$ is a step inside the Lean proof of `build_pair` rather than a separate theorem; the README of [6] reports a complete local build with only the standard axioms, which we did not rerun. The posted parameters of [5] ($h=k^{500}$, $t=k^{1000}$, $N=t^2$, $w=t/k^2$) give the weaker $O(d^{1999/1000})$. So the qualitative answer to the ordinary maximum-mode part of [1, Open Problem 8.1] over $\C$ follows from [5] and [6]. What we add for ordinary rank is the following. In the two-cut step we keep both internal coordinates of every block, which become the edges $DA$ and $DB$ of (15), instead of fixing both to a single value as [6] does, and we supply the triangle on the shared label by grouping a seven-vertex complete graph into parts of sizes $3,3,1$, using Khoruzhii's bound [9]. This changes the exponents available to the two cuts and improves the correction from $O(d^{81/41})$ to $5\lceil d^{1/9}\rceil^{17}$, of order $d^{17/9}$ ($81/41\approx1.976$, $17/9\approx1.889$). This step needs (P). We also transfer the bound to integer tensors valid over every field of characteristic zero, and add a balancing step that gives equal formats and equal ranks (Theorem 3).

Xie's repository [6] refers to an accompanying manuscript, *The sharp constant for the rank of direct sums of complex three-tensors*, dated 21 December 2026 in `formalization.yaml` at revision `d79e1709`. The README at that revision places "the specific tensor formats and the characteristic-zero corollaries" of the manuscript outside the formal comparison, and `formalization.yaml` lists "prescribed formats in Theorem 1.1, integer specialization and common-format estimates in Section 5" as outside its scope. We could not locate the manuscript; searches on arXiv, Zenodo, GitHub (all branches of the repository), MathOverflow and the web by author, title and repository found no copy. The possible overlap therefore extends to Theorem 1 (specific formats and rates), Corollary 2, Lemma 15 (integer specialization in characteristic zero) and Theorem 3 (common formats). We make no priority claim for the ordinary-rank statements.

For cubic forms the obstacle is different. The ordinary block tensor $Y$ gives a cubic $G$ with $s(G)\approx N$, and the cubic $F=\sum c_jx_{ji}^2$ has $s(F)\ge N$ by the usual count, which only gives a saving near $0$. Lemma 16 shows that the linear forms of a short Waring decomposition of $F$, restricted to $c=0$, cube to a zero sum, and that such a zero sum carries at most about half the parameters of a general list. This gives $s(F)\ge2N-o(N)$ (Proposition 17) and hence Theorems 4 and 5. Lemma 16 and Proposition 17 do not use (P); Theorems 4 and 5 need (P) only through the lower bound on $s(G)$ in Lemma 18. We did not find this parameter count in the literature we searched. It was checked by independent AI reviewers but not by a human referee.

A companion record by the same author [10] is conditional on its Hypothesis (L): there is a constant $C_0$ such that for every field and every $N\ge1$ the tensor $\langle N,N,\lfloor N^{1/10}\rfloor\rangle$ has rank at most $C_0N^2$, the case $\alpha=1/10$ of Keewoo Lee's theorem [11, Theorem 1.1] as stated in [10], which has not been refereed. Assuming (L), [10, Corollary 3] gives, over every field and in either of its two symmetric rank models, for every large $d$ a concise symmetric tensor $T$ in dimension $d$ with rank at least $c\,d^2$, for a constant $c>0$ that is not made explicit; its proof gives the explicit two-copy bound $2R(T)-R(T\oplus T)\ge(2-2^{3/4})R(T)$, so two copies save at least a positive constant times $d^2$. Over a field of characteristic zero this is a pair of identical cubics with $d(F)=d(G)=d$, so, assuming (L) instead of (P), the order $d^2$ in Theorem 4 also follows from [10], for identical summands and with an unspecified constant. Theorem 4 adds the explicit constant $1/1400$ and integer summands with $d(F)=d<d(G)$, and Theorem 5 gives savings $r-o(r)$ at prescribed smaller rank, which [10, Corollary 3] does not give.

We searched arXiv, OpenAlex, Zenodo, GitHub (repositories, pull requests, issues and forks), TheoremSearch, MathOverflow and the web on 22 and 23 December 2026 (zbMATH Open was queried but timed out and remained unavailable on those dates), for the problem labels and for the objects in words: direct sum rank, rank gap, maximum mode rank, Waring rank of sums of cubics in disjoint variables, and linear forms on a Fermat cubic. We found no earlier statement of Theorem 1, Corollary 2, Theorem 3, Theorem 4 or Theorem 5, apart from the overlaps with [5], [6] and [10] described above. This is not a claim of priority.

Figure 1 shows the graph grouping and the planar directions used for the lower bound on $R(Y)$. Table 1 places the theorems among the results cited above, and Table 2 shows how the lemmas feed the theorems.


\begin{table}[htbp]
\centering
\small
\caption{Results on direct-sum savings cited in Section 1, and the results of this paper. $d$ is the smaller maximum mode rank (ordinary) or essential dimension (cubics); $r$ is a prescribed rank. Constants in $O(\cdot)$ are absolute.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{3.3cm}>{\raggedright\arraybackslash}p{4.6cm}>{\raggedright\arraybackslash}p{6.6cm}@{}}
\toprule
Source & Setting & Statement \\
\midrule
Shitov [2, Thm.\ 4] & ordinary rank, order 3, every infinite field & some pair with $R(T_1\oplus T_2)<R(T_1)+R(T_2)$ \\
Shitov [3, Thm.\ 3.9] & symmetric, infinite field, char $\ne2,3$ & symmetric rank of $A\oplus B$ below $R(A)+R(B)$ \\
Shitov [4] & ordinary rank, order 4, every field & joint rank $\le(n+1)^4$, both ranks $\ge n^4$ \\
Xie [5] (posted answer) & ordinary rank, order 3, $\C$ & joint rank over total rank tends to $1/2$; with the posted parameters, $G_{\C}(d)\ge M_{\C}(d)-O(d^{1999/1000})$ (our reading, Section 1) \\
Xie [6] (Lean, rev.\ \texttt{0987a242}) & ordinary rank, order 3, $\C$; fixed partner & with its parameters, $G_{\C}(d)\ge M_{\C}(d)-O(d^{81/41})$ (our reading, Section 1) \\
Pullagurla [10, Cor.\ 3] (assuming its (L)) & identical concise symmetric tensors, either symmetric rank model, every field & two-copy saving $\ge c\,d^2$ in dimension $d$ \\
Li [1, Thm.\ 3.5, Cor.\ 3.7, Prop.\ 3.6] & ordinary rank, order 3, $\R,\C$ & $G(d)\le c_{re}(d(d-1)/2)$, of order $d^2/2$; $M(d)\le d(d+1)/2$ \\
Li [1, Thm.\ 3.14, Cor.\ 3.15] & cubics, $\R,\C$ & saving $\le d^2/3+d/3+2$ \\
This paper, Thm.\ 1 (assuming (P)) & ordinary rank, order 3, char $0$ & $M(d)-5\lceil d^{1/9}\rceil^{17}\le G(d)\le M(d)$, $M(d)\ge d^2/3$; one integer partner for every input \\
This paper, Thm.\ 3 (assuming (P)) & ordinary rank, equal full formats & two tensors of rank $r$ with joint rank $r+O(r^{21/22})$ \\
This paper, Thm.\ 4 (assuming (P)) & cubics, char $0$ (weighted cubes) & saving $\ge d^2/1400$ at smaller essential dimension $d$ \\
This paper, Thm.\ 5 (assuming (P)) & cubics, char $0$ & saving $\ge r-96(\lceil r^{1/22}\rceil+1)^{21}$ at smaller rank or excess $r$ \\
\bottomrule
\end{tabular}
\end{table}

\begin{table}[htbp]
\centering
\small
\caption{How the statements depend on each other.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{4.2cm}>{\raggedright\arraybackslash}p{6.8cm}>{\raggedright\arraybackslash}p{3.2cm}@{}}
\toprule
Statement & Uses & Section \\
\midrule
Lemma 6, Lemma 7, Lemma 8 & elementary & 2 \\
Lemma 9 (shared terms) & elementary & 3 \\
Lemmas 11--14 & [7, 8, 9]; Lemma 6 & 4 \\
Proposition 10 ($R(Y)\ge N-N/k$ over $\C$) & Lemmas 11--14; (P) via Lemma 14 & 4 \\
Lemma 15 (integer partner) & Proposition 10 & 5 \\
Theorem 1, Corollary 2 & Lemmas 6, 7, 9, 15 & 5 \\
Theorem 3 & Lemmas 6--9, 15 & 6 \\
Lemma 16 (zero sums of cubes) & elementary & 7 \\
Proposition 17 ($s(F)\ge 2N-o(N)$) & Lemma 16 & 7 \\
Lemmas 18, 19 & Lemma 15 (equal-ranks line) & 7 \\
Theorems 4 and 5 & Proposition 17, Lemmas 18, 19 & 7 \\
\bottomrule
\end{tabular}
\end{table}

## 2. Elementary facts

**Lemma 6.** A three-tensor with mode ranks $d_1,d_2,d_3$ lies in a product of subspaces of these dimensions, and projecting onto them does not change its rank. Consequently $0\le\Delta(X,Y)\le\min(R(X),R(Y))$, $0\le G_K(d)\le M_K(d)\le d^2$, and both maxima in Section 1 exist. If $X$ attains $M_K(d)$ in $K^{d\times d\times d}$ for an infinite field $K$, then $d(X)=d$.

*Proof.* Extend bases of the three supports and inspect coordinates for the first claim. Local projections onto the supports and inclusion back preserve rank in both directions. Projecting a decomposition of $X\oplus Y$ onto the spaces of $X$ gives $R(X\oplus Y)\ge R(X)$, and likewise for $Y$; this gives the bounds on $\Delta$. Expanding a tensor in $K^{d\times d\times d}$ on two axes gives $M_K(d)\le d^2$. Since $\Delta(X,Y)\le R(X)\le M_K(d(X))$, with $X$ padded to a cube of side $d(X)$, the quantities are bounded integers and their maxima exist.

For the last claim suppose $d(X)<d$. Then all three supports $U_1,U_2,U_3$ of $X$ are proper subspaces, and we may adjoin a nonzero term $e_1'\otimes e_2'\otimes e_3'$ inside the cube with $e_i'\notin U_i$. We claim that the rank increases by one. Take a shortest decomposition of the sum. Some term has a first factor $a\notin U_1$, because the first support of the sum contains $e_1'\notin U_1$. Choose a complement of $U_1$ containing $a$ and project onto $U_1$ along it. This kills the chosen term, fixes $X$, and maps the added term to $u\otimes e_2'\otimes e_3'$ with $u\in U_1$. Then project the second factor onto $U_2$ along a complement containing $e_2'$. This kills the image of the added term and fixes $X$. So $X$ is a sum of the remaining terms, and the sum has rank at least $R(X)+1$, contradicting maximality. $\square$

**Lemma 7.** Over an infinite field the maximum rank in format $a\times n\times n$ is at least $an^2/(a+2n)$. In particular $M_K(d)\ge d^2/3$.

*Proof.* A sum of $r$ products is a polynomial map in $r(a+2n)$ parameters. If $r(a+2n)<an^2$, its coordinate functions are algebraically dependent, so a nonzero polynomial vanishes on the image. A nonzero polynomial does not vanish everywhere on an infinite field, so the image is not the whole space. Take $a=n=d$. $\square$

**Lemma 8 (prefixes).** Fix a shortest decomposition $T=\sum_{\nu=1}^r a_\nu\otimes b_\nu\otimes c_\nu$. Every prefix $\sum_{\nu\le j}$ has rank $j$. In each mode, the flattening rank of a prefix equals the dimension of the span of its factors in that mode. Hence the smallest of the three flattening ranks of the prefixes increases by zero or one at each step.

The first two assertions are the case of initial segments of Li's [1, Lemma 2.1], which is stated there over $\R$ and $\C$; the proof below works over any field.

*Proof.* A shorter decomposition of a prefix would shorten the whole list. In one mode, say the first, the products $b_\nu\otimes c_\nu$ of complementary factors are linearly independent in the full list; a dependence would let one eliminate a term by modifying first factors. They remain independent in every prefix, so the first flattening of the prefix has rank equal to $\dim\operatorname{span}\{a_\nu:\nu\le j\}$. Each span grows by at most one per step. $\square$

## 3. The shared-term identity

Use either line of the following table, with $k$ a growing positive integer.
$$
\begin{array}{c|r|r|r|c}
 &p&b&\lambda & a\\ \hline
 \text{cube line}&9&8&391/100& n\\
 \text{equal-ranks line}&11&9&489/100&kn
\end{array}
$$
and
$$
 h=k,\quad g=k^{p-2},\quad n=gh^2=k^p,\quad
 t=ng,\quad w=k^b,\quad N=n^2=th^2. \tag{6}
$$
Use bases $u_{js\alpha}$ and $v_{js\beta}$ of spaces $A,B$ of dimension $th$, where $j\in[n]$, $s\in[g]$, $\alpha,\beta\in[h]$, and $[q]=\{1,\ldots,q\}$. Put $C=K^w$. Index $i\in[n]$ by $(s,\alpha,\beta)$ and set
$$
 X=\sum_{j,i} x_{ji}\otimes b_i\otimes c_j,\qquad
 Y=\sum_{j,i} u_{js\alpha}\otimes v_{js\beta}\otimes z_{ji}, \tag{7}
$$
where $b_i,c_j$ are bases of two further spaces of dimension $n$, $x_{ji}\in K^a$ and $z_{ji}\in C$. Both lists are arbitrary, independently of each other.

**Lemma 9 (shared terms).** For either line of (6) and all lists $x_{ji},z_{ji}$,
$$
 R(X\oplus Y)\le N+(n+a)w+2th\le N+4N/k. \tag{8}
$$

*Proof.* Expand $\sum_{j,i}(x+u)\otimes(b_i+v)\otimes(c_j+z)$, suppressing the indices on $x,u,v,z$. Besides the two sums in (7) there are precisely the sums of
$$
 (x+u)\otimes b_i\otimes z,\quad x\otimes v\otimes z,\quad
 u\otimes(b_i+v)\otimes c_j,\quad x\otimes v\otimes c_j. \tag{9}
$$
The first two use at most $nw$ and $aw$ products, by expanding in bases of the two short factors indicated. In the third sum each $u_{js\alpha}$ fixes $j$, so grouping the terms with the same $u$ costs at most $th$ products. In the fourth sum $v$ fixes $j$, giving the same cost. Subtract these four sums from the $N$ products. For the bound $4N/k$: on the cube line $nw=aw=th=k^{17}=N/k$, and on the equal-ranks line $nw=k^{20}$ and $aw=th=k^{21}=N/k$. $\square$

## 4. A lower bound for the partner over the complex numbers

**Proposition 10 (assuming (P)).** Work over $\C$ and take all $Nw$ entries of the vectors $z_{ji}$ algebraically independent over $\Q$. For all sufficiently large $k$, on either line of (6),
$$
 R(Y)\ge N-N/k. \tag{10}
$$

The proof occupies this section. Denote by $V\subset A\otimes B\otimes C$ the space supported on the $t$ diagonal blocks, with both internal coordinates arbitrary and with the entire third factor. Its dimension is $M=th^2w=Nw$. Suppose
$$
 Y=\sum_{\nu=1}^r a_\nu\otimes b_\nu'\otimes c_\nu',\qquad r<N-N/k. \tag{11}
$$

**Lemma 11 (derivations).** There is a subspace $U\subset V$ with
$$
 \dim U\ge M-rw>M/k,\qquad U\subset A\otimes E+B\otimes F,\qquad
 \dim E,\dim F\le r, \tag{12}
$$
where $E\subset B\otimes C$ is spanned by the $b_\nu'\otimes c_\nu'$ and $F\subset A\otimes C$ by the $a_\nu\otimes c_\nu'$, with factors reordered as needed.

*Proof.* For each free entry take the derivation of $\C$ over $\Q$ that differentiates in this entry alone. To construct it, extend the free entries to a transcendence basis of $\C$ over $\Q$, take the formal partial derivative on the rational function field, and extend over the separable algebraic extension: for an algebraic element $\xi$ with minimal polynomial $f$, set its derivative to $-(Df)(\xi)/f'(\xi)$, with $D$ acting on the coefficients. This keeps the ideal of the defining relation stable, so it defines a derivation on the simple extension, and uniqueness makes successive finite extensions compatible.

Complex linear combinations of these derivations give every vector of $V$ as a derivative of $Y$, in a unique way, because the free entries are exactly the coordinates of $Y$ in $V$. Impose $Dc_\nu'=0$ for every $\nu$. This is a system of at most $rw$ linear equations in the combination coefficients. By the product rule the derivatives $DY=\sum_\nu(Da_\nu\otimes b_\nu'+a_\nu\otimes Db_\nu')\otimes c_\nu'$ of its solutions form the required subspace $U$. Finally $M-rw>M-(N-N/k)w=M/k$. $\square$

**Lemma 12 (averaging and two cuts).** Let $D$ be a further space with basis $d_{l\alpha\beta c}$ for $l\in[t]$, $\alpha,\beta\in[h]$, $c\in[w]$, and write $l=(j,s)$. Then
$$
 H=\sum_{l,\alpha,\beta,c}
 d_{l\alpha\beta c}\otimes u_{l\alpha}\otimes v_{l\beta}\otimes e_c \tag{13}
$$
is a sum of two four-tensors, one of matrix rank at most $S$ across the cut $DA\mid BC$ and the other of matrix rank at most $S$ across $DB\mid AC$, where
$$
 S=Jr,\qquad J=\lceil k\ln M\rceil+1,\qquad S\le JN=k^{2p+1+o(1)}. \tag{14}
$$

*Proof.* Consider the local signed permutations preserving $V$: independent signs on the three bases, simultaneous permutations of the blocks in $A$ and $B$, independent permutations inside each block on each side, and permutations of the basis of $C$. On $V$ the sign characters of distinct coordinates differ, even when two of the three coordinates agree. Hence the average over this group of the orthogonal projector onto a translate of $U$ is diagonal, and transitivity on the $M$ coordinates makes it $(\dim U/M)I$. If $W$ is the orthogonal complement in $V$ of the span obtained so far, the mean trace of the compression of the projector to $W$ is $(\dim U/M)\dim W$. This trace is at most the dimension gained by adjoining the translate, since the compressed projector has eigenvalues in $[0,1]$ and image inside the projection of the translate. So some translate reduces the unfilled dimension by a factor at most $1-1/k$, and after $J$ translates the unfilled dimension is less than one.

Each translate acts locally, so translating (12) and summing embeds $V$ in $A\otimes E'+B\otimes F'$ with both short spaces of dimension at most $S$. Expanding each basis vector of $V$ in the two covering spaces and grouping by bases of $E'$ and $F'$ gives the decomposition of $H$. The bound on $S$ follows from $r<N$ and $\ln M=O(\log k)$. $\square$

A graph with a positive integer on each edge represents a tensor with one party per vertex: an edge of dimension $q$ contributes $\sum_{i=1}^q e_i\otimes e_i$ on its two ends, distinct edges are tensored together, and at each party the incident indices are grouped. Equation (13) has three ordinary edges $DA,DB,DC$ of dimensions $h,h,w$, and a common label $l$ of size $t$ shared by $D,A,B$.

**Lemma 13 (retaining the internal coordinates).** Let $m=2^{\lfloor(\lambda/3)\log_2 k\rfloor}$. For all sufficiently large $k$ there are local linear maps at the four parties taking $H$ to a tensor whose edges, after combining parallel ones, are
$$
\begin{array}{c|c|c}
 \text{edge}&\text{dimension } q&\lim\log_k q\\\hline
 AB&m^9& x=3\lambda\\
 DC&w&y=b\\
 DB&hm^3&z=1+\lambda\\
 DA&hm^3&z=1+\lambda ,
\end{array} \tag{15}
$$
and these maps preserve the two cut-rank bounds of Lemma 12.

*Proof.* Let $G_7(m)$ be the complete graph on seven vertices with edge dimension $m$. By Khoruzhii [9, Theorem 3, (6)] the asymptotic rank of $G_7(2)$ is at most $2^{49/4}$. The tensor $G_7(2^j)$ is the $j$-fold Kronecker power of $G_7(2)$. The $j$-th roots of the ranks of these powers tend to their infimum by submultiplicativity (divide $j$ by any fixed power length and bound the remainder). Hence the ordinary rank of $G_7(m)$ is at most $k^{49\lambda/12+o(1)}<k^{2p-2}=t$ for sufficiently large $k$. The two comparisons, multiplied by $1200$, are $19159<19200$ and $23961<24000$.

Group three vertices into $A$, three into $B$ and the last into $D$, as in Figure 1(a). Fix both ends of every edge inside a group to its first coordinate by contraction. A decomposition of $G_7(m)$ of length at most $t$ gives a local image of the common label in (13): map the three copies of the $l$-th basis vector to the corresponding grouped factor of the $l$-th term, and send unused labels to zero. Leave the old edges $DA,DB,DC$ intact. This gives (15). The maps act locally at the four parties before any splitting of indices, so the two cut-rank bounds remain valid. $\square$

**Lemma 14 (price of the two cuts, assuming (P)).** For each line of (6),
$$
 \rho+z-\tfrac{\delta}{2}(x+y+2z)>2p+1,\qquad \rho=\sqrt{x^2+y^2},\quad \delta=1/1000, \tag{16}
$$
and consequently the tensor in (15) cannot be a sum of two tensors with matrix ranks at most $S$ across the cuts $DA\mid BC$ and $DB\mid AC$, for all sufficiently large $k$.

*Proof.* After moving $z$ to the right, (16) is equivalent to the square comparisons $11.73^2+8^2>(19+29.55/2000-4.91)^2$ and $14.67^2+9^2>(23+35.45/2000-5.89)^2$.

Here we use (P), the Euclidean price of OpenAI [8, Theorem 1.1 and (2.3)], following the displacement argument of Peng [7, Lemma A.1]. Indices are placed at points of a real Hilbert space. A shared index of dimension $q$ at two sites costs their distance times $\log_2 q$. Prices of independent products add. Local linear maps at the sites do not increase price, and a tensor supplied by a product through local maps and contractions costs at most the sum of the prices of the factors. The price of a sum of two tensors at fixed output sites is at most the larger price plus a constant depending only on these sites.

Split each party into its individual edge ends using the coordinate identifications in (15). For each row of (15) in order, place the first end at the unit vector
$$
 (1,0),\quad (0,1),\quad v_+=(x,y)/\rho,\quad v_-=(-x,y)/\rho
$$
respectively, and the second end at its negative (Figure 1(b)). The target price is $P_0=2\sum\log_2 q$. Take first the side $DA$ of the first cut and then the side $DB$ of the second. Sum the unit vectors at all ends on that side, each weighted by its limiting edge exponent. The two sums are $(x,y)+zv_+$ and $(-x,y)+zv_-$; edges lying wholly on one side cancel. Thus the sums are $(\rho+z)v_\pm$.

For the summand belonging to a cut take the corresponding $v=v_\pm$, put one auxiliary site at $\delta v$ on the chosen side and the other at $-\delta v$. A link of dimension $S$ between these sites prepares the two lists of factors of any matrix decomposition of length at most $S$ across the cut: connect each output end to its side's auxiliary point by a separate index of its prescribed dimension, and at each auxiliary site contract all incident indices against the array of factor coefficients indexed by the link label and the tuple of ends on that side. This produces the summand with no factorization assumption inside either side.

For unit vectors $u,v$, $\|u-\delta v\|\le1-\delta\langle u,v\rangle+\delta^2/2$ by the tangent bound for the square root; on the opposite side use $-v$. The total price of the links to the ends and the central link is therefore at most
$$
 P_0-2\delta(\rho+z)\log_2 k+
 \delta^2(x+y+2z)\log_2 k+2\delta\log_2 S+o(\log k).
$$
By (14) and (16), each summand costs less than $P_0$ by a positive constant times $\log k$ for large $k$, and the bounded cost of addition cannot offset this. But the tensor in (15), with its ends placed in this way, is a product of independent shared indices and has price exactly $P_0$. This is a contradiction. $\square$

*Proof of Proposition 10.* If (11) held, Lemmas 11--13 would give a decomposition excluded by Lemma 14. $\square$

## 5. Integer partners and the proof of Theorem 1

**Lemma 15 (integer partner, assuming (P)).** For each sufficiently large $k$ and each line of (6) there are integer vectors $z_{ji}$ such that the tensor $Y$ of (7) satisfies $R(Y)\ge N-N/k$ over every field of characteristic zero.

*Proof.* Put $s=\lceil N-N/k\rceil-1$. Write the coordinate equations for a decomposition of $Y$ with $s$ terms, allowing zero terms, over $\Q(Z)$ with $Z$ indeterminates for the free entries. The ideal they generate in the factor variables is the unit ideal. Otherwise a maximal ideal containing it gives a solution over a finitely generated field extension of $\Q(Z)$, which embeds into $\C$ over the chosen independent complex values of $Z$ by choosing finitely many further independent complex numbers and using algebraic closedness; this contradicts Proposition 10. Clear denominators in a polynomial identity expressing $1$ in the ideal. This expresses a nonzero integer polynomial in $Z$ alone as an integer polynomial combination of the equations. Choose integer values of $Z$ at which this polynomial is nonzero, possible by induction on the number of variables. A decomposition of length $s$ over any field of characteristic zero would make the nonzero integer value vanish, which is impossible. $\square$

*Proof of Theorem 1.* Take the cube line of (6) with $k=\lceil d^{1/9}\rceil$, so $d\le k^9=n$, and the integer partner $Y$ of Lemma 15, of format $th\times th\times w=k^{17}\times k^{17}\times k^8$. Pad any $X\in K^{d\times d\times d}$ by zeros to $K^{n\times n\times n}$; this changes neither $R(X)$ nor $R(X\oplus Y)$ (Lemma 6), and $X$ then has the form in (7) with $a=n$. By Lemma 9 and Lemma 15,
$$
 R(X\oplus Y)-R(Y)\le N+4N/k-(N-N/k)=5N/k=5k^{17},
$$
which is (1); the lower bound in (1) is Lemma 6. Since $R(Y)\le d(Y)w$ by expanding on the first and third supports, $d(Y)\ge(1-1/k)k^{10}>k^9\ge d$ for $k\ge3$. Take $X$ attaining $M_K(d)$; by Lemma 6 it has $d(X)=d$, so $\min(d(X),d(Y))=d$ and $\Delta(X,Y)=R(X)+R(Y)-R(X\oplus Y)\ge M_K(d)-5k^{17}$. The upper bound $G_K(d)\le M_K(d)$ and $M_K(d)\ge d^2/3$ are Lemmas 6 and 7. $\square$

*Proof of Corollary 2.* The upper bound is Lemma 6. In a cube of side $d=\lceil\sqrt{3r}\rceil$ a maximum-rank tensor has rank at least $d^2/3\ge r$ by Lemma 7. Take $r$ terms of one of its shortest decompositions. Their sum $X$ has rank $r$ by Lemma 8. Applying (1) to $X$ gives $\Delta(X,Y)\ge r-5\lceil d^{1/9}\rceil^{17}$. $\square$

## 6. Equal formats: proof of Theorem 3

Take the equal-ranks line of (6) with the $k$ of Theorem 3, put $L=k^{21}=N/k$, and choose the integer partner $Y$ of Lemma 15. By Lemma 7 there is an $X$ of the form (7), with $a=kn$, of rank at least $kN/(k+2)\ge N-2L$. Both tensors are written with $N$ terms in (7), so both have rank at most $N$, and every mode of each has dimension at most $L$, because $th=L$, $n\le L$, $w\le L$ and $a=kn\le L$. We also have
$$
 3L\le N-e\le 48L \tag{17}
$$
for large $k$. Indeed $(k-2)^{22}<e\le(k-1)^{22}$; the upper estimate follows from the mean value theorem with constant $44$, and the lower one from $1-(1-1/k)^{22}\ge1-(1-1/k)^4\ge3/k$ for $k\ge6$.

In shortest decompositions of $X$ and of $Y$ consider the prefixes. By Lemma 8 the prefix of length $j$ has rank $j$, and the smallest of its three flattening ranks grows by zero or one per step. Hence the difference between the prefix length and that smallest flattening rank starts at zero, grows by zero or one per step, and ends at least at $N-3L\ge e$ for both tensors, by (17). Stop each list the first time this difference equals $e$.

For either prefix denote its flattening ranks by $d_1,d_2,d_3$ and their minimum by $\ell$. It has rank $e+\ell$. The two discarded tails have lengths at most $N-e$ each, since each prefix has length at least $e$ and each tensor has rank at most $N$. The direct sum of the two prefixes is $X\oplus Y$ minus the two tails, so (8) bounds its rank by $N+4L+2(N-e)$. Restrict both prefixes to their own supports by local projections.

Pad a prefix in each mode by a disjoint new space of dimension $m_i=d-d_i$. Since $d\ge2L$ we have $d/2\le m_i\le d$. Let $m=\max_i m_i=d-\ell$ and, relabelling the three modes for this step only, $m=m_1$. There is a tensor of rank $m$ with exactly these new supports: pair $m$ independent first basis vectors with $m$ distinct matrix units that cover all $m_2$ rows and $m_3$ columns. To start, cycle simultaneously through row and column indices for $\max(m_2,m_3)$ steps, then fill unused cells up to $m$, possible since $m_2m_3\ge d^2/4\ge d$. All three supports are full by independence and coverage.

Adding this tensor disjointly raises rank by exactly $m$. In any decomposition of the sum, project the first factors to the new first space. They span it, so choose $m$ terms whose projections are independent. Their original first factors span a complement to the old first space. Project along this complement and onto the old second space. The added tensor disappears and the prefix remains, expressed with at most the original length minus $m$ terms. The reverse bound follows by concatenation. Thus the padded tensor has rank $d+e$ and every mode rank equal to $d$.

Do this on both sides to obtain $P$ and $Q$. The added ranks total at most $2d$, so by (17)
$$
 R(P\oplus Q)\le 2d+N+4L+2(N-e)\le 2d+e+148L .
$$
For the lower bound in (3), the same projection argument eliminates $d$ terms using the first support of the summand $P$ and preserves the whole of $Q$, of rank $d+e$. This proves (3).

Finally, given $r$ take $d=2(\lceil r^{1/22}\rceil+1)^{21}$ and $e=r-d$. As $r$ grows, $e\to\infty$ and $d\ge2(\lceil e^{1/22}\rceil+1)^{21}$. Substitution in (3) gives joint rank at most $r+d+148k^{21}=r+O(r^{21/22})$. $\square$

## 7. Cubic forms

### 7.1 Zero sums of cubes

Suppose $p_1,\ldots,p_r$ are complex linear forms in $a$ variables with
$$
 \sum_{\nu=1}^r p_\nu^3=0. \tag{18}
$$
Let $H\subseteq\C^r$ be the row space of their $a\times r$ coefficient matrix. For a subspace $L\subseteq\C^r$ let $L^{(2)}$ be the span of the coordinatewise products of two vectors of $L$, and use the bilinear dot product on $\C^r$, without conjugation. Polarizing (18) gives $\sum_\nu p_\nu(y)p_\nu(y')p_\nu(y'')=0$ for all $y,y',y''$, that is,
$$
 H\subseteq (H^{(2)})^\perp. \tag{19}
$$

**Lemma 16 (parameters of a zero sum of cubes).** If $B$ is a positive integer with $B(B+1)/2>r$, then the transcendence degree over $\Q$ of all entries of the coefficient matrix in (18) is at most
$$
 Br+a(r/2+B). \tag{20}
$$

*Proof.* Assume $H\ne0$, since otherwise the assertion is immediate. For $b\ge1$ let $D_b$ be the largest dimension of $L^{(2)}$ for $L$ spanned by $b$ vectors of $H$. There is $1\le b\le B$ with $D_{b+1}-D_b<b$, since otherwise $D_{B+1}\ge B(B+1)/2>r$.

Choose $b$ vectors in $H$ spanning $L$ with $d_0=\dim L^{(2)}=D_b$. We may assume that on every coordinate subset $I$ the projection of $L$ has dimension
$$
 \dim L|_I=\min(b,\dim H|_I). \tag{21}
$$
Indeed each maximum is witnessed by a nonzero polynomial minor on the space of $b$-tuples of vectors in $H$. Require one such minor for each positive maximum and one for the dimension $D_b$. Their finite product is a nonzero polynomial and has a nonvanishing value over the infinite field.

Let $E$ be the field generated over $\Q$ by the $br$ entries of these $b$ vectors. Bases of $L^{(2)}$ and of its annihilator can be taken over $E$. By (19) any row $v$ of the coefficient matrix lies in that annihilator, so its entries have transcendence degree at most $r-d_0$ over $E$.

There is a second description of $v$. If $\dim L<b$, then $L=H$ by (21) on the whole coordinate set, and $b$ scalars suffice. Otherwise the map
$$
 L\longrightarrow\C^r/L^{(2)},\qquad u\longmapsto uv\bmod L^{(2)}
$$
has rank at most $D_{b+1}-D_b<b$, since its lifted image lies in $(L+\C v)^{(2)}$. Choose a nonzero $u$ in its kernel. Specify $u$ by $b$ scalars and $uv$ by $d_0$ scalars. Away from the zero coordinates of $u$, division recovers $v$. On the zero set $I$ of $u$, the nonzero kernel vector $u$ of the projection $L\to L|_I$ shows $\dim L|_I<b$, so $L|_I=H|_I$ by (21), and at most $b$ further scalars give the missing entries of $v$.

The transcendence degree of each row over $E$ is therefore at most $\min(r-d_0,d_0+2b)\le r/2+b$. Summing over the $a$ rows and adding $br$ proves (20). The argument also covers zero columns and rank-deficient lists. $\square$

### 7.2 A cubic that is expensive in Waring rank

**Proposition 17.** Let $n\le a\le n^2=N$ and let $c_1,\ldots,c_n$ be variables outside a space of $a$ variables. There are linear forms $x_{ji}$, $j,i\in[n]$, in the $a$ variables, with integer coefficients, such that
$$
 F=\sum_{j,i=1}^n c_j x_{ji}^2,\qquad d(F)=a+n,\qquad
 s(F)\ge 2N-13nN/a-4n \tag{22}
$$
over every field of characteristic zero.

*Proof.* First work over $\C$. For each $j$ let $X_j$ be the $a\times n$ matrix of the $n$ coefficient columns of the forms $x_{ji}$, with its first $n$ rows lower triangular, and fill all the free positions of all matrices with numbers algebraically independent over $\Q$. The coefficients of $F$ give the matrices $X_jX_j^{\mathsf T}$, and these recover the free positions up to algebraic extension: in the leading square block determine the diagonal pivots successively by square roots and the lower entries by the off-diagonal equations (each pivot is nonzero), and obtain the remaining rows by multiplying by the inverse of the transpose of the leading triangular block. Thus the coefficients of $F$ have transcendence degree
$$
 aN-n^2(n-1)/2. \tag{23}
$$
The $n$ quadrics $\sum_ix_{ji}^2$ are linearly independent, as one sees from a nonzero minor after specializing each $X_j$ to a single unit entry at $(j,j)$. The columns of all the $X_j$ together span the $a$ variables; for the required minor take $X_1$ with identity leading block and specialize enough other columns to unit vectors on the remaining $a-n$ rows. These two conditions give $d(F)=a+n$: the derivatives in the $c$ directions are the independent quadrics, and a derivative in the original variables with direction $v$ vanishes only if $X_jX_j^{\mathsf T}v=0$ for each $j$, hence $X_j^{\mathsf T}v=0$ since $X_j$ has full column rank, so $v=0$. The two kinds of derivatives have different degrees in $c$.

Let $r=s(F)$. If $r>2N$ the lower bound holds. Otherwise express $F$ as a sum of $r$ cubes of linear forms. Setting $c=0$ gives a zero sum as in (18) of $r$ forms in $a$ variables, and $B=2n$ is admissible in Lemma 16 because $2n(2n+1)/2>2N\ge r$. To recover all coefficients of the full list add the $nr$ coefficients on the $c$ variables. The coefficients of $F$ are polynomials in those of the list, so comparing with (23),
$$
 aN-n^2(n-1)/2 \le 2nr+a(r/2+2n)+nr\le 6nN+ar/2+2an .
$$
Since $n^3=nN$, rearranging gives (22).

To choose integer entries let $s_0$ be the largest integer strictly below the right side of (22). For $s_0\ge0$ write the equations in the coefficients of $s_0$ linear forms expressing $F$ as the sum of their cubes. Over the rational function field in the free positions their ideal is the unit ideal; otherwise a maximal ideal supplies a solution over a finitely generated extension, which embeds into $\C$ over the chosen independent values by extending a transcendence basis and using algebraic closedness, contradicting the bound just proved. Clearing denominators in an expression for $1$ gives an identity with a nonzero integer polynomial in the free positions on one side and an integer polynomial combination of the equations on the other. Specialize to integers keeping this polynomial, the leading pivots and the two support minors nonzero; a finite product of nonzero polynomials does not vanish at every integer point. For $s_0<0$ only the support conditions are needed. These integer forms work over every field of characteristic zero, since weights can be absorbed over its algebraic closure. $\square$

### 7.3 The second cubic and the shared cubes

Use the equal-ranks line of (6) and Lemma 15, which assumes (P): for every sufficiently large integer $k$,
$$
 n=k^{11},\quad N=n^2,\quad g=w=k^9,\quad h=k,\quad
 t=ng,\quad L=th=k^{21}=N/k,
$$
and there are integer vectors $z_{ji}$, viewed as linear forms in $w$ variables, such that $Y=\sum_{j,i}u_{js\alpha}\otimes v_{js\beta}\otimes z_{ji}$ has
$$
 R(Y)\ge N-L \tag{24}
$$
over every field of characteristic zero. Regard $u_{js\alpha}$ and $v_{js\beta}$ as two disjoint sets of $L$ variables. Put $p_{ji}=u_{js\alpha}+v_{js\beta}$ and
$$
 G=\sum_{j,i} p_{ji}^2 z_{ji}. \tag{25}
$$
Sums without indices below run over $j,i$.

**Lemma 18.** Over every field of characteristic zero, with (P) assumed for the two lower bounds,
$$
 N-L\le s(G)\le N+14L,\qquad (N-L)/w\le d(G)\le 2L+w. \tag{26}
$$

*Proof.* The part of $G$ that is linear in each of the three groups of variables is $2\sum uvz$, which corresponds to the tensor $2Y$. A weighted cube $\lambda\ell^3$ contributes $6\lambda$ times one product to that part. Hence $s(G)\ge R(Y)\ge N-L$. The support of this trilinear part in the $u$ group has dimension at most $d(G)$, by projecting the essential space to that group; expanding on that support and on the $w$ variables gives $R(Y)\le d(G)w$, the lower bound on $d(G)$. The upper bound on $d(G)$ counts variables.

For the upper bound on $s(G)$ start with the $N$ cubes $(p+z)^3$, subtract $\sum p^3$ and $\sum z^2(3p+z)$, and divide by three. The last sum costs at most $4w^2$ cubes, by expanding the two factors $z$ in the basis of the $w$ variables and collecting the third factor, and using (27). For $\sum(u+v)^3$ the pure cubes cost at most $2L$, and each of $\sum u^2v$ and $\sum uv^2$ costs at most $4L$, by collecting the unsquared factor for each squared one. So $s(G)\le N+10L+4w^2\le N+14L$. $\square$

Now take $F$ from Proposition 17 with $n\le a\le kn$, in variables disjoint from those of $G$, and use the same indices $j,i$ for both. For three linear forms
$$
 \ell_1\ell_2\ell_3=\tfrac1{24}\sum_{\epsilon_1\epsilon_2\epsilon_3=1}(\epsilon_1\ell_1+\epsilon_2\ell_2+\epsilon_3\ell_3)^3, \tag{27}
$$
a sum of four weighted cubes, with signs $\epsilon_i\in\{\pm1\}$.

**Lemma 19 (shared cubes).** With $c=c_j$ in each summand,
$$
\begin{split}
 \sum\left[(x+p+c+z)^3-(x+p-c-z)^3\right]
  ={}&6(F+G)+2\sum(c+z)^3\\
     &+6\sum x(x+2p)z+6\sum p(2x+p)c, \end{split}\tag{28}
$$
and consequently, over every field of characteristic zero,
$$
 s(F+G)\le2N+n+4(nw+w^2+aw+2L)\le 2N+21L . \tag{29}
$$

*Proof.* The identity follows from $(A+B)^3-(A-B)^3=6A^2B+2B^3$ with $A=x+p$, $B=c+z$, and expanding $6(x+p)^2(c+z)$. The corrections cost as follows.

* In $\sum(c+z)^3$ the pure $c$ cubes cost $n$. Collect the other terms as $cz(3c+3z)+z^3$. Expanding on the first two factors of each costs at most $4nw+4w^2$ cubes by (27).
* In $\sum x(x+2p)z$ expand the first and last factors, using at most $4aw$ cubes.
* In $\sum p(2x+p)c$ split the first factor into its $u$ and $v$ parts. Each of these variables fixes $j$, hence fixes $c_j$. Collecting the middle factor uses at most $8L$ cubes.

All scalars are allowed in a weighted decomposition, so (28) gives the first inequality in (29). For the second, $aw\le k^{12}k^9=L$, $nw=k^{20}\le L$, $w^2\le L$ and $n\le L$. $\square$

The saving comes from the high cost of a zero sum of cubes (Lemma 16), together with the small correction spaces in (28).

### 7.4 Proofs of Theorems 4 and 5

*Proof of Theorem 4.* For a sufficiently large integer $d$ take
$$
 k=\left\lfloor(d/21)^{1/11}\right\rfloor,\qquad n=k^{11},\qquad a=d-n .
$$
Then $a\ge20n$, and $a\le kn$ for sufficiently large $k$ since $d<21(k+1)^{11}$. By (22), $d(F)=d$, and by (26), $d(G)\ge(1-1/k)k^{13}>d$. Combining (22), (26) and (29),
$$
 \Delta_s(F,G)\ge(2N-13nN/a-4n)+(N-L)-(2N+21L)\ge (7/20)N-4n-22L .
$$
Since $d<21(k+1)^{11}$, the lower limit of this bound divided by $d^2$ is at least $(7/20)/21^2=1/1260>1/1400$, so (4) holds for every sufficiently large $d$. No upper bound on the larger essential dimension is needed. $\square$

*Proof of Theorem 5.* Set $k=\lceil r^{1/22}\rceil+1$, $n=k^{11}$ and $a=kn$. Then
$$
 (k-2)^{22}<r\le(k-1)^{22},\qquad 5L\le N-r\le44L
$$
for large $k$; the upper bound follows from the mean value theorem and the lower one from $k(1-(1-1/k)^{22})\to22$. By (22), $s(F)\ge2N-17L$, so both the rank and the excess of $F$ exceed $r$ for large $k$. By (26), $e(G)\ge N-3L-w\ge N-4L>r$.

Fix the field and a shortest weighted cube list for $G$. The next two facts are the case of initial segments of Li's [1, Lemma 2.1], stated there over $\R$ and $\C$; we repeat the argument, which works over any field of characteristic zero. Every prefix has Waring rank equal to its length, since a shorter expression would shorten the whole list. Its essential space equals the span of its linear forms: it is contained in the span, and if a form of the prefix lay outside the essential space, a projection fixing the essential space and killing that form would give a shorter expression. So the essential dimension, and also the excess, increase by zero or one at each step, starting at zero.

Take the prefix of length $r$, or the first prefix of excess $r$, according to which quantity is prescribed, and write $G'$ for its cubic. In both cases the prefix has length at least $r$, and $\min(s(F),s(G'))=r$ or $\min(e(F),e(G'))=r$ respectively. Removing the discarded tail from a joint expression from (29), and using (26) and (22),
$$
 s(F+G')-s(F)\le 2N+21L+(N+14L-r)-(2N-17L)= N-r+52L\le 96L .
$$
Since $s(G')\ge r$, in either case $\Delta_s(F,G')\ge r-96L$. Unlike the integer witnesses of Theorem 4, the prefix may depend on the field. $\square$

## 8. Computational checks and how to verify

The theorems above are proved on paper, given (P). The programs in `verify/` check, in exact integer and rational arithmetic, the finite identities and integer estimates on which the proofs rely. They do not certify any rank lower bound or any asymptotic statement.

**Computational result 20 (ordinary identities and estimates).** For small parameters the shared-term identity of Lemma 9 holds as an identity of trilinear forms, the grouping of Lemma 13 gives the edge counts $3,3,9,3,3$, the price comparisons (16) hold for both lines, the group average in Lemma 12 is scalar for a model with two binary blocks, and the integer estimates in Section 6 hold at both endpoints for $6\le k<1300$ and $k=2^{100}$.

*Proof.* `verify/ordinary_check.py` expands the four correction sums symbolically for eight parameter sets, compares the graph identity for 78 entries and checks the four price gradients in exact rationals. `verify/ordinary_independent.py` evaluates the grouped circuit at 6,588 basis and dense points over the fields with $2$, $3$ and $17$ elements, using one fixed partner for six inputs, checks the sign-orbit average and the price inequalities in integers, and checks (17) and the padding construction. $\square$

**Computational result 21 (cubic identities and estimates).** For small parameters the cube identity (28) holds with the grouped corrections, the four-cube formula (27) holds, and the integer estimates used in the proofs of Theorems 4 and 5 hold on closed intervals at fixed $k$.

*Proof.* `verify/cubic_check.py` expands (28) symbolically for four parameter sets (812 monomials) and tests the row-recovery step of Lemma 16 on 111 rows of a cubic-moment code modulo a prime. `verify/cubic_independent.py` evaluates the grouped forms of Lemmas 18 and 19 at 56 integer points, including points with a whole group set to zero, checks 44 rational cases in which every multiplier for a chosen row must vanish at a prescribed coordinate (the case handled by (21)), and checks 1,191 parameter inequalities of Lemma 16. $\square$

**How to verify.** From the unpacked directory run, with Python 3.10 or later (standard library only) and assertions enabled,

    cd verify
    python3 ordinary_check.py --base
    python3 ordinary_check.py
    python3 ordinary_independent.py
    python3 cubic_check.py --base
    python3 cubic_check.py
    python3 cubic_independent.py
    python3 stress.py

On an Apple M5 Max the stress program took under two seconds (1.4–1.6 s in our replays; see logs/stress.log) and each other run under half a second; the timings are in `logs/`. The expected output of the main runs is

\begingroup\scriptsize

    Four price gradients, 78 graph entries, eight exact aggregations.
    6588 contractions, exact sign orbit, price inequalities and balancing tests passed.
    812 desired monomials and 111 row recoveries checked.
    56 grouped evaluations, 44 forced zeros, 1191 parameter inequalities.
    Integer screens passed. Rejected 15 mutations and checked 5 optimized-mode refusals.

\endgroup

The stress program `verify/stress.py` reruns the base cases, checks the integer screens for Theorems 1, 3, 4 and 5 and the computations for the posted and the Lean parameters of Xie in Section 1, checks that each of the five programs refuses to run under `python -O`, and rejects 15 mutations of the programs: altered graph groupings, a perturbed edge exponent, a dropped correction term, altered sign masks, a weakened interval, a wrong cube sign pattern and others. The two main programs and the two independent programs use different representations: symbolic expansion of monomials against numerical evaluation of grouped products.

## 9. Scope and limits

* All theorems and corollaries are conditional on (P), the Euclidean price of the OpenAI preprint [8, Theorem 1.1 and (2.3)], which has not been peer reviewed; the argument of Lemma 14 follows Peng [7, Lemma A.1], also not peer reviewed. The unconditional parts are listed in Section 1.
* All theorems are proved on paper, given (P). The proofs were checked by independent AI reviewers with no shared context, not by human referees, and the paper has not been peer reviewed. The programs check finite identities and integer estimates only.
* Proposition 10 relies on (P), Peng's displacement argument [7, Lemma A.1] and Khoruzhii's bound [9, Theorem 3], which is kernel-checked in Lean according to its repository but not peer reviewed. We read the statements and definitions of these sources at the cited versions and the Lean statement of [9] at the cited commit, without compiling it.
* The ordinary-rank construction is Xie's [5, 6]. The qualitative ordinary consequence over $\C$, with correction $O(d^{81/41})$, follows from his Lean proof [6]. His manuscript of 21 December 2026, referred to in [6], was not available to us; it may contain statements overlapping with Theorem 1, Corollary 2, Lemma 15 and Theorem 3. No priority is claimed for Theorems 1 and 3 or Corollary 2.
* Theorems 1, 3, 4 and 5 hold for all sufficiently large parameters; the proofs give no numerical threshold. The constants $5$, $148$, $1400$ and $96$ are not optimized, and the optimal leading coefficients in Theorem 4 and for the excess version of Theorem 5 are open.
* The two summands in Theorems 3 and 5 may be different tensors or forms. For identical cubics, savings of order $d^2$ are in the companion record [10], conditional on its Hypothesis (L). Nothing here concerns border rank or fields of positive characteristic.
* In Theorem 5 the prefix, and hence $G'$, may depend on the field; the integer witnesses of Theorems 1 and 4 do not.

## 10. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

\raggedright

1. Jianze Li. *Upper Bounds on the Strassen CP Rank Gap and Symmetric Rank Gap of Third-Order Tensors*. 3 November 2026. [arXiv:2611.04502v1](https://arxiv.org/abs/2611.04502v1).
2. Yaroslav Shitov. *Counterexamples to Strassen's direct sum conjecture*. Acta Mathematica 222 (2019), 363–379. [doi:10.4310/acta.2019.v222.n2.a3](https://doi.org/10.4310/acta.2019.v222.n2.a3). Preprint *A counterexample to Strassen's direct sum conjecture*, [arXiv:1712.08660v1](https://arxiv.org/abs/1712.08660v1); theorem and conjecture numbers as in the preprint.
3. Yaroslav Shitov. *Higher rank substitutions for tensor decompositions. I. Direct sum conjectures*. viXra:2307.0100v1, 2023. [PDF](https://rxiv.org/pdf/2307.0100v1.pdf).
4. Yaroslav Shitov. Answer 518543 to Nick Chen, *Is "weak" Strassen Conjecture true?*, MathOverflow question 444412, 9 December 2026. [Link](https://mathoverflow.net/a/518543).
5. Jin Xie. Answer 519681 to Nick Chen, *Is "weak" Strassen Conjecture true?*, MathOverflow question 444412, 14 December 2026. [Link](https://mathoverflow.net/a/519681).
6. Jin Xie. *WeakDirectSum* (Lean 4 formalization), GitHub, revision `0987a242` (15 December 2026), [TensorReduction.lean](https://github.com/DrJinXIE/WeakDirectSum/blob/0987a242132d2975d7021c5c48a265b45224520f/TensorReduction.lean); revision `d79e1709` (20 December 2026), [formalization.yaml](https://github.com/DrJinXIE/WeakDirectSum/blob/d79e17090b4572df0784660dafd0afc5ba662c80/formalization.yaml).
7. Xuyang Peng. *Restricted partition rank of products of diagonal tensors*. hexagon:2611.01470v1, 2026, Appendix A, Lemma A.1. [PDF](https://hexagonmath.org/pdf/2611.01470v1).
8. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors*. Preprint, 24 November 2026, Theorem 1.1 and (2.3). [PDF at revision 25d68c07](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf).
9. Kirill Khoruzhii. *A Square-Root Bound for Asymptotic Tensor Rank*. Lemmata Repository, 2026, Theorem 3, (6). [Web page](https://lemmata.iol.berlin/tensor-rank); Lean statement `completeGraphBounds` at [ZIB-IOL/lemmata revision d281f32b](https://github.com/ZIB-IOL/lemmata/blob/d281f32b5b689895ef38e9e627513d5062949db6/lean/Lemmata/TensorRank/Main.lean#L46-L49).
10. Aditya Reddy Pullagurla. *Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy*. Zenodo, v1, 2026. [doi:10.5281/zenodo.25555845](https://doi.org/10.5281/zenodo.25555845). Corollary 3.
11. Keewoo Lee. *Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication*. 2026. [arXiv:2612.07975v2](https://arxiv.org/abs/2612.07975v2). Cited as used in [10]; not read for this paper.
