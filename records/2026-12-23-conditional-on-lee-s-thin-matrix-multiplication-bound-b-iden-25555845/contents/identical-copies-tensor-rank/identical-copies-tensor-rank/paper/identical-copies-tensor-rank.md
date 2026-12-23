---
title: "Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy"
subtitle: "Over every field; the generic lower bounds and the exact leading terms at prescribed rank and rank excess are unconditional"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi: 10.5281/zenodo.25555845 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{3em}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\Q}{\mathbb Q}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\F}{\mathbb F}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\rank}{\operatorname{rank}}
 - \newcommand{\tr}{\operatorname{tr}}
 - \newcommand{\col}{\operatorname{col}}
 - \newcommand{\im}{\operatorname{im}}
---

## Abstract

Let $R(T)$ be the rank of a three-tensor $T$ over a field $K$, and let $T^{\oplus b}$ be the direct sum of $b$ copies of $T$ in disjoint coordinates. Strassen's direct sum conjecture fails for pairs of tensors (Shitov over infinite fields, Siyuan Li over the binary field), and Chen and Friedland state the conjecture $R(T^{\oplus b})=bR(T)$ for identical copies. Assuming Keewoo Lee's recent theorem that thin matrix multiplication $\langle N,N,\lfloor N^{1/10}\rfloor\rangle$ has rank $O(N^2)$ over every field (an unrefereed December 2026 preprint with a Lean formalization), we show that the ratio $R(T^{\oplus b})/(bR(T))$ can be as small as about $1/\sqrt b$: over every field, for every $B\ge2$ and $\delta>0$, there are tensors of arbitrarily large rank with $R(T^{\oplus b})\le(1+\delta)\sqrt b\,R(T)$ for all $1\le b\le B$. The same holds for symmetric tensors under ordinary rank and under weighted symmetric rank, where two identical concise inputs in dimension $d$ can save order $d^2$. For complex or real tensors whose entries are algebraically independent over $\Q$, with sorted dimensions $x\le y\le z$, we prove $R(T^{\oplus k})\ge\frac x{24}\min\{ky,\sqrt{kyz}\}$, and, under the same assumption, this order is attained once $x\ge k^{10}\binom{k}{\lfloor\sqrt k\rfloor}$. The following results do not use Lee's theorem. Over every field we also prescribe the rank exactly: every $r\ge 992\,000$ is the rank of a tensor with $R(T\oplus T)\le 2r-\max\{42,\lceil r/25\,000\rceil\}$. Writing $e$ for the rank minus the largest flattening rank, the largest two-copy saving at excess exactly $e$ is $e-O(e^{3/4})$, so its ratio to $e$ tends to one. The square-root upper bounds combine a subset identity with Lee's bound. The lower bounds differentiate a decomposition and balance three covering subspaces by simultaneous changes of basis. The prescribed-rank results modify a construction of Shitov. All proofs are written out in full. Eight exact programs check finite instances of the identities, counts and constants, and a ninth rejects 34 mutations. This preprint has not been peer reviewed.

## 1. Introduction and prior work

Throughout, $K$ is a field and a **product** is a tensor $u\otimes v\otimes w$. The **rank** $R(T)=R_K(T)$ of a three-tensor $T$ in finite-dimensional spaces over $K$ is the least number of products summing to $T$. In a direct sum $S\oplus T$ all three factor spaces split as direct sums, and $T^{\oplus b}$ denotes $b$ copies of $T$ placed in disjoint coordinates in every factor. A single product in a decomposition of $T^{\oplus b}$ may use coordinates from several copies. Always $R(T)\le R(T^{\oplus b})\le bR(T)$, the first inequality by projection onto one copy. We write
$$
 \Delta_b(T)=bR(T)-R(T^{\oplus b})
$$
for the **saving** on $b$ copies.

Strassen's direct sum conjecture, as stated by Chen and Friedland [1, (4)], asserts $R(S\oplus T)=R(S)+R(T)$. Shitov [2, Theorem 4] disproved it over every infinite field, with two different summands. Siyuan Li [3, Theorem] gave two binary tensors, built in [3, Sections 2 and 5] from two cores $U$ and $V$ that condition (3) of [3] forces to differ, each of rank $2\,960\,893$, whose direct sum has rank at most $5\,921\,784$. Chen and Friedland [1, (5)] state the **restricted Strassen $k$-direct sum conjecture** $R(T^{\oplus k})=kR(T)$ for complex tensors. Over $\C$ it holds for two copies of the $2\times2$ matrix multiplication tensor [9, Corollary 6.4.11]. On MathOverflow, Nick Chen [4] asked whether $R(T_1\oplus T_2)\ge(\frac12+\epsilon)(R(T_1)+R(T_2))$ for a uniform $\epsilon>0$. Shitov's answer [10] (not refereed) gives pairs of different four-tensors over every field for which the ratio tends to $\frac12$, and Jin Xie's answer [5] (not refereed) constructs pairs of *different* complex three-tensors for which the ratio tends to $\frac12$. Jianze Li [6, Theorem 3.1] bounds the saving for two summands over $\mathbb R$ and $\C$ by a function of the smaller **rank excess** $e(T)=R(T)-d(T)$, where $d(T)$ is the largest of the three flattening ranks. His bound is $e-\lceil(\sqrt{4e+1}-1)/2\rceil$ for $e\ge21$ [6, (3.2)], and [6, Open Problem 8.1] asks whether such bounds can be improved. The same bound holds over every field [7, Theorem 9(1)] (not refereed). In particular the case $b=2$ of the inequality $\Delta_b(T)\le(b-1)e(T)$ in (2.4) below already follows from [6, Theorem 3.1] and [7, Theorem 9(1)].

This paper studies identical copies. Our results are as follows.

* **Square-root savings over every field, conditional on Lee's theorem (Theorem 1, Corollaries 2 and 3).** Assuming [8, Theorem 1.1], for each $B$ and $\delta>0$ some tensor of arbitrarily large rank has $R(T^{\oplus b})\le(1+\delta)\sqrt b\,R(T)$ for all $b\le B$. So the infimum of $R(T^{\oplus b})/(bR(T))$ is at most $1/\sqrt b$ and tends to zero. For two copies it lies in $[\frac12,\frac1{\sqrt2}]$.
* **Generic tensors (Theorems 4 and 5).** For complex or real tensors with algebraically independent entries the rank of $k$ copies is at least of order $\min\{k,\sqrt{kz/y}\}$ times the rank of one copy (unconditionally), and has exactly this order in a range of formats if [8, Theorem 1.1] is assumed. A cheap tensor family needs few algebraically independent entries.
* **Prescribed rank and prescribed excess, unconditional (Theorems 6 and 7, Corollary 8).** Every rank $r\ge992\,000$ over every field is the rank of a tensor with a positive two-copy saving that grows linearly in $r$. At prescribed excess $e$ the largest two-copy saving is $e-O(e^{3/4})$, so the leading coefficient $1$ in the excess bounds of [6] cannot be lowered, even for identical inputs; this bears on [6, Open Problem 8.1].

Figure 1 shows the count behind the square-root bound. Table 1 compares the results with the earlier ones.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{The number of matrices in the subset identity of Lemma 14, per $p$-subset, minimized over $p$ (solid line, exact values for $1\le k\le 1024$, dots at powers of two). Assuming Hypothesis (L), each matrix costs a bounded number of products after enlarging the spaces (Lemma 15), so this count, up to a constant, bounds the cost of $k$ copies relative to one copy in Theorem 1. The grey line is the cost $k$ of separate decompositions, the dashed curve is $2\sqrt k$ from (4.2), and the dotted line is the projection bound $1$. Doubly logarithmic axes. Drawn by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

| Source | Summands and field | Statement |
|---|---|---|
| Shitov [2, Theorem 4] | Two different tensors, every infinite field | $R(T_1\oplus T_2)<R(T_1)+R(T_2)$ |
| Siyuan Li [3, Theorem] | Two tensors over $\F_2$ (from cores $U\ne V$) | Ranks $2\,960\,893$ each, joint rank $\le5\,921\,784$ |
| Shitov [10] (not refereed) | Different four-tensors, every field | Joint rank over sum of ranks tends to $\frac12$ |
| Xie [5] (not refereed) | Different three-tensors over $\C$ | Joint rank over sum of ranks tends to $\frac12$ |
| Rupniewski [9, Cor. 6.4.11] | Two copies of the $2\times2$ matrix multiplication tensor over $\C$ | Rank $14$, twice the rank of one copy |
| Jianze Li [6, Thm. 3.1]; all fields [7, Thm. 9(1)] | Any two tensors | Saving $\le e-\lceil(\sqrt{4e+1}-1)/2\rceil$ for smaller excess $e\ge21$ |
| This paper, Theorem 1 and Corollary 2, assuming [8, Thm. 1.1] | Identical copies, every field; also both symmetric models | $R(T^{\oplus b})\le(1+\delta)\sqrt b\,R(T)$ for $b\le B$ |
| This paper, Theorem 4 | Identical copies, generic complex or real entries | $R(T^{\oplus k})\ge\frac x{24}\min\{ky,\sqrt{kyz}\}$; order attained for large $x$ assuming [8, Thm. 1.1] |
| This paper, Theorem 6 | Identical copies, every field, rank exactly $r\ge992\,000$ | $\Delta_b\ge\lfloor b/2\rfloor\max\{42,\lceil r/25\,000\rceil\}$ |
| This paper, Theorem 7 and Corollary 8 | Identical copies, every field, excess exactly $e$ | Largest $\Delta_2$ is $e-O(e^{3/4})$ (upper bound $e$ for $b=2$ from [6], [7]) |

Table: Results on the rank of direct sums. Here $e$ is rank excess, $x\le y\le z$ are the sorted dimensions, and Theorems 1, 4, 6 and 7 assert existence of tensors as stated in Section 2. Rows marked "assuming [8, Thm. 1.1]" are conditional on that unrefereed theorem (Section 2.1).

**Methods and credit.** The square-root upper bound combines an identity over $p$-subsets of the copy labels (Lemma 14) with Keewoo Lee's theorem that $\langle N,N,\lfloor N^{\alpha}\rfloor\rangle$ has rank $O_\alpha(N^2)$ over every field [8, Theorem 1.1], which we assume (Section 2.1). The lower bounds differentiate a decomposition with respect to the entries of $T$, as in Xie's answer [5], and then balance three covering subspaces by changes of basis on quotients (Proposition 16). The prescribed-rank and prescribed-excess constructions use the strategy of eliminating and adjoining slices from Shitov [2, Lemma 3 and Claims 5–6] and the transposed grid of Siyuan Li [3, Sections 2–3]. The new ingredients there are a shifted grid that permits two copies of the same core, a rank bound for matrix polynomials, auxiliary matrices that replace matrix corrections by rank-one slices over every field (Lemmas 20 and 21), and a family of permutations with distinct shifts (Lemma 24).

**Prior-work search.** On 23 December 2026 we searched arXiv (by query and by author), OpenAlex (including works citing [1], [2], [6] and [8], with Semantic Scholar and Crossref fallbacks), TheoremSearch, Zenodo, GitHub (repositories, code, pull requests and issues, including google-deepmind/formal-conjectures), the Hexagon preprint server, MathOverflow and the web, for the restricted direct sum question, identical summands, rank excess and growth in the number of copies, both by name and by the objects in words. In the automated run, two arXiv queries timed out, every zbMATH Open query failed, and the OpenAlex lists of later works by Jianze Li and Keewoo Lee were rate limited. We reran the two arXiv queries and searched arXiv by author for both authors by hand on the same day; zbMATH Open still timed out and was not searched. The dated log, including these hand searches, is in the archive. Apart from the case $b=2$ of (2.4), which follows from [6, Theorem 3.1] and [7, Theorem 9(1)], we found no earlier proof of Theorems 1 and 4–7 or Corollaries 2, 3 and 8. Xie's answer links a Lean proof in the repository DrJinXIE/open-math-agents at commit a302fd9d. Jin Xie's later Lean repository [11] (created 15 December 2026; one commit on its main branch), whose README says that the earlier Lean proof uses a different argument, also states, at commit 0987a242 (lines 8–9), that "the comparison excludes the two additional corollaries in Section 5 of the accompanying manuscript"; we could not locate that manuscript. This is not a claim of priority.

## 2. Results

For symmetric three-tensors write $R_s$ for the **weighted symmetric rank**, the least number of terms $c\,u\otimes u\otimes u$ with $c\in K$ summing to the tensor, and $R_s=\infty$ if there is no such sum. A symmetric tensor in $(K^d)^{\otimes3}$ is **concise** if every flattening has rank $d$.

### 2.1 The conditional input

Several results use one outside theorem that has not been refereed. We state it as a hypothesis.

**Hypothesis (L).** There is a constant $C_0$ such that for every field $K$ and every integer $N\ge1$, the matrix multiplication tensor $\langle N,N,\lfloor N^{1/10}\rfloor\rangle$ has rank at most $C_0N^2$ over $K$.

* *Source.* This is the case $\alpha=1/10$ of Keewoo Lee [8, Theorem 1.1], read in arXiv:2612.07975v2 (December 2026), which covers every $\alpha<2/(5\log_25)\approx0.172$ with a constant depending only on $\alpha$.
* *Status.* The preprint has not been refereed. Its author provides a Lean 4 formalization [12]; at commit 631509f6 its file `ThinRectangularMM.lean` states the theorem `rank_mm_thin`, the two-sided bound $N^2\le\mathrm{rank}\le CN^2$ for every field and every $N\ge1$. Its README states that the formalization was written by an AI from the paper, that the author reviewed the statements, and that the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. We read the statement in the source; we did not rebuild the formalization.
* *Where it is used.* Lemma 15, hence (4.3), Theorem 1, Corollaries 2 and 3, Theorem 4(b) and the second sentence of Theorem 4(c). These are stated as conditional on (L).
* *Unconditional results.* Theorem 4(a) and the first sentence of 4(c), Theorem 5, Theorems 6 and 7, Corollary 8, the lower bound $1/b$ in Corollary 2, and Lemmas 11–14 and 16–24 do not use (L).

### 2.2 Statements

**Theorem 1.** Assume Hypothesis (L). For every field $K$, integer $B\ge2$ and real $\varepsilon>0$, there are nonzero three-tensors $T$ over $K$ of arbitrarily large rank with
$$
 R(T^{\oplus b})\le b^{1/2+\varepsilon}R(T)\qquad(1\le b\le B).
 \tag{2.1}
$$
The same assertion holds separately for symmetric three-tensors under ordinary rank and under $R_s$, with $R_s(T)$ finite.

**Corollary 2.** Assume Hypothesis (L). For every field, every $B\ge2$ and every $\delta>0$ there are tensors of arbitrarily large rank with $R(T^{\oplus b})\le(1+\delta)\sqrt b\,R(T)$ for $1\le b\le B$, and likewise in both symmetric models. Consequently, for each $b\ge2$,
$$
 \frac1b\le\inf_{T\ne0}\frac{R(T^{\oplus b})}{bR(T)}\le\frac1{\sqrt b},
$$
the infimum tends to zero as $b\to\infty$, and for two copies it lies in $[\frac12,\frac1{\sqrt2}]$. In particular, for every $\eta>0$ there are tensors of arbitrarily large rank with $R(T\oplus T)\le(\sqrt2+\eta)R(T)$.

**Corollary 3.** Assume Hypothesis (L). Fix one of the two symmetric rank models, $B\ge2$ and $\varepsilon>0$. For every sufficiently large $d$ there is a concise symmetric tensor $T$ in $(K^d)^{\otimes 3}$ satisfying (2.1) in that model, with rank at least $c_{B,\varepsilon}d^2$ for a constant $c_{B,\varepsilon}>0$. Consequently the largest two-copy saving of a concise symmetric tensor in dimension $d$ has order $d^2$ over every field, in either model (in the weighted model, among tensors with finite $R_s$).

For the next two theorems, a complex or real tensor is called **generic** if its entries are algebraically independent over $\Q$. For dimensions $n_1,n_2,n_3\ge1$ sorted as $x\le y\le z$ put
$$
 F_k(n_1,n_2,n_3)=\min\{kxy,\ x\sqrt{kyz}\}.
$$

**Theorem 4.** (a) For every integer $k\ge1$ and every generic complex or real tensor $T$ of format $n_1\times n_2\times n_3$,
$$
 R(T^{\oplus k})\ge\tfrac1{24}F_k(n_1,n_2,n_3).
 \tag{2.2}
$$
(b) Assume Hypothesis (L). There is a constant $C$, depending only on the constant $C_0$ in (L), such that for each $k\ge2$, if $x\ge k^{10}\binom{k}{\lfloor\sqrt k\rfloor}$, then every tensor of that format over every field satisfies $R(T^{\oplus k})\le C\,F_k(n_1,n_2,n_3)$. (c) For generic $T$ one has $xy/3\le R(T)\le xy$. Hence, assuming (L), in the range of (b) the ratio $R(T^{\oplus k})/R(T)$ of a generic tensor has order $\min\{k,\sqrt{kz/y}\}$; for cubes it has order $\sqrt k$.

**Theorem 5.** Let $T$ be a complex tensor of format $n_1\times n_2\times n_3$, let $N=n_1n_2n_3$, and let $\eta$ be the transcendence degree over $\Q$ of the field generated by its entries, divided by $N$. Put $u=24R(T^{\oplus k})/F_k(n_1,n_2,n_3)$. If $0<u\le1$ then
$$
 \eta\le 3u\big(1+\log(1/u)\big).
 \tag{2.3}
$$
In particular a sequence of nonzero tensors with $R(T^{\oplus k})\le k^{o(1)}R(T)$ as $k\to\infty$ has $\eta\le k^{-1/2+o(1)}$.

**Theorem 6.** For every field $K$ and every integer $r\ge 992\,000$ there is a tensor $T\in K^r\otimes K^r\otimes K^r$ with
$$
 R(T)=r,\qquad R(T^{\oplus b})\le br-\lfloor b/2\rfloor g\qquad(b\ge2),
$$
where $n$ is the largest even integer with $155n^2\le r$ and
$$
 g=\frac{n(n-78)}4+2\ \ge\ \max\{42,\lceil r/25\,000\rceil\}.
$$
In particular at $r=992\,000$ two copies have rank at most $1\,983\,958$. The tensor may depend on $K$ and $r$; no symmetry is asserted.

**Theorem 7.** For every tensor $T$ over every field and every $b\ge2$ (the case $b=2$ of the upper bound follows from [6, Theorem 3.1] and [7, Theorem 9(1)]),
$$
 0\le\Delta_b(T)\le(b-1)e(T).
 \tag{2.4}
$$
Moreover, over every field:

1. Let $B=2^t$ with an integer $t\ge8$. If $e\ge B^{24}$ and $r\ge600B^5e$, there is a single tensor $T$ with $R(T)=r$ and $e(T)=e$ such that
$$
 0\le(b-1)e-\Delta_b(T)\le73e/B\qquad(2\le b\le2B).
 \tag{2.5}
$$
In particular, if $e\ge2^{192}$ and $r\ge600e^{29/24}$, one tensor of rank $r$ and excess $e$ satisfies $b(r-e)+e\le R(T^{\oplus b})\le b(r-e)+e+146e^{23/24}$ for all integers $2\le b\le e^{1/24}$.
2. For each integer $b_0\ge2$ there are constants $C_{b_0},e_{b_0}$, independent of the field, such that for $e\ge e_{b_0}$ and $r\ge C_{b_0}e$ one tensor with $R(T)=r$ and $e(T)=e$ satisfies
$$
 0\le(b-1)e-\Delta_b(T)\le C_{b_0}\big(e^2/r+e^{3/4}\big)\qquad(2\le b\le b_0).
 \tag{2.6}
$$

**Corollary 8.** Over every field, the largest two-copy saving at excess exactly $e$ satisfies
$$
 e-O(e^{3/4})\le\max_{e(T)=e}\Delta_2(T)\le e,
$$
so its ratio to $e$ tends to one. The same limit holds for pairs of possibly different tensors whose smaller excess equals $e$. For $e\ge21$ the upper bound improves to $e-\lceil(\sqrt{4e+1}-1)/2\rceil$ by [6, Theorem 3.1] over $\mathbb R,\C$ and [7, Theorem 9(1)] over every field.

**Computational result 9.** The following identities hold exactly. The grid sum (6.1) reproduces the two cores and the two unwanted outputs as an integer identity in independent symbols for $n=2,\dots,6$ and $n=80$, and fails when its first correction is dropped. The subset identity (4.1) holds as an identity of integer coefficients for all $1\le k\le8$, $0\le p<k$ and auxiliary sizes $1,2,3$, and every tagged slice lies in the span of the two lists over $\Q$, $\F_2$, $\F_3$ and $\F_5$ for $k\le5$. The several-orderings sum of Lemma 23 reproduces $b$ copies of a core on a $16\times16$ grid and a truncated grid. The symmetrization (3.1) has integer coefficients.

**Computational result 10.** The numerical constants of Theorems 6 and 7 hold as stated: at $n=80$ the core count, the parameter deficit $4000$, the rank $992\,000$, the saving $42$ and the joint bound $1\,983\,958$; the inequalities of Section 6 at both ends of every interval of ranks for $n=80,82,\dots,4080$; the probability bounds (6.3)–(6.5) at the binary endpoint; and the size conditions of Section 7 for 24 choices with growing $B$ and 24 choices with fixed $b_0$.

## 3. Preliminaries

**Lemma 11 (elimination).** Suppose one factor of a tensor $T$ splits as $X\oplus U$ and the projection of $T$ onto $U$ in that factor has flattening rank $t$ there. Then any decomposition of $T$ into $R'$ products can be changed, by a linear map $X\oplus U\to X$ fixing $X$, into a decomposition of the projection of $T$ onto $X$ with at most $R'-t$ products. Inclusion of a tensor in larger spaces preserves its rank.

*Proof.* Write a decomposition as $\sum_\nu u_\nu\otimes v_\nu\otimes w_\nu$ with $u_\nu=x_\nu+y_\nu$, $x_\nu\in X$, $y_\nu\in U$. The flattening of the projection onto $U$ is $\sum_\nu y_\nu\otimes(v_\nu\otimes w_\nu)$, so the $y_\nu$ span a space of dimension at least $t$. Choose $t$ indices with independent $y_\nu$, extend them to a basis of $U$ and define the map on $U$ by $y_\nu\mapsto-x_\nu$ for these indices and arbitrarily elsewhere. It kills the chosen products and fixes $X$, so it sends $T$ to its projection onto $X$. For the last statement, projecting back onto the original spaces is a left inverse of inclusion. $\square$

**Lemma 12 (avoidance over infinite fields).** Let $K$ be infinite. Finitely many images of rational maps $K^{e}\dashrightarrow K^{d}$ with $e<d$, together with finitely many zero sets of nonzero polynomials, do not cover $K^{d}$.

*Proof.* Let $\varphi$ be one rational map, with coordinates $\varphi_i=P_i/Q$ where $P_i,Q$ are polynomials of degree at most $c$ in $e$ variables. For a polynomial $f$ of degree at most $D$ in $d$ variables, $Q^Df(\varphi)$ is a polynomial of degree at most $cD$ in $e$ variables, and it depends linearly on the coefficients of $f$. There are $\binom{D+d}d$ coefficients and the target space has dimension $\binom{cD+e}e$, which is smaller for large $D$ because $d>e$. So some nonzero $f$ vanishes on the image of $\varphi$ where $Q\ne0$. The product of these polynomials and the given nonzero polynomials is a nonzero polynomial. Over an infinite field a nonzero polynomial has a point where it does not vanish, by induction on the number of variables. $\square$

**Lemma 13 (high-rank inputs and symmetrization).** (a) For every field $K$ and every $d\ge1$ there is a tensor in $(K^d)^{\otimes3}$ of rank at least $d^2/3$. (b) Let $X$ be a tensor in $V_1\otimes V_2\otimes V_3$. Place $V_1,V_2,V_3$ as three disjoint summands of one space $V$ and let $S(X)$ be the sum of the six tensors obtained by placing the three factors of $X$ in the six orders. Then $S(X)$ is symmetric, $S(X)^{\oplus j}$ and $S(X^{\oplus j})$ agree up to reordering coordinates, and both $R(S(X)^{\oplus j})$ and $R_s(S(X)^{\oplus j})$ lie between $R(X^{\oplus j})$ and $7R(X^{\oplus j})$.

*Proof.* (a) Let $r$ be the largest integer strictly below $d^2/3$. The tensors of rank at most $r$ are the image of a polynomial map in $3dr<d^3$ parameters. Over a finite field of size $q$ there are at most $q^{3dr}<q^{d^3}$ of them. Over an infinite field use Lemma 12.

(b) Projection of $S(X)$ onto $V_1\otimes V_2\otimes V_3$ gives $X$, and projection preserves direct sums of copies, so both ranks are at least $R(X^{\oplus j})$. For a product $u_1\otimes u_2\otimes u_3$ with $u_i$ in the $i$th summand, the six placements equal
$$
 \sum_{\varnothing\ne I\subseteq\{1,2,3\}}(-1)^{3-|I|}\Big(\sum_{i\in I}u_i\Big)^{\otimes3}.
 \tag{3.1}
$$
Indeed a word in $u_1,u_2,u_3$ using a set $A$ of letters receives $\sum_{I\supseteq A}(-1)^{3-|I|}$, which is $1$ if $A=\{1,2,3\}$ and $0$ otherwise. The coefficients are integers, so (3.1) holds in every characteristic. Applying it to each product of a decomposition of $X^{\oplus j}$ gives at most $7R(X^{\oplus j})$ weighted cubes. $\square$

## 4. Square-root upper bounds

Fix $k\ge2$ and $0\le p<k$. Write $I$ for a $p$-subset of $[k]$ and $J$ for a $(p+1)$-subset, and write $I+j$, $J-i$ for adding or removing one element.

**Lemma 14 (subset identity).** For tagged vectors $a_i,b_i,c_{i,I}$ in three spaces, with juxtaposition denoting the product in the three slots,
$$
 \sum_{i=1}^k a_ib_ic_{i,I}
 =\sum_{i\in I}a_i\Big(b_ic_{i,I}-\sum_{j\notin I}b_jc_{i,I-i+j}\Big)
 +\sum_{j\notin I}b_j\Big(\sum_{\ell\in I+j}a_\ell c_{\ell,I+j-\ell}\Big).
 \tag{4.1}
$$
The bracketed matrices on the second and third slots are indexed by pairs $(I,i)$ with $i\in I$, and those on the first and third slots by $(p+1)$-subsets $J=I+j$. Each has matrix rank at most $k$, and their total number over all $I$ is
$$
 \binom kp\Big(p+\frac{k-p}{p+1}\Big)\le2\binom kp\sqrt k\qquad(p=\lfloor\sqrt k\rfloor).
 \tag{4.2}
$$

*Proof.* In the last sum, the terms with $\ell=j$ give $\sum_{j\notin I}a_jb_jc_{j,I}$, the missing diagonal terms. The terms with $\ell\in I$ give $\sum_{j\notin I}\sum_{\ell\in I}b_ja_\ell c_{\ell,I-\ell+j}$, which cancels the negative sum. The first list has $p\binom kp$ members and the second $\binom k{p+1}=\binom kp\frac{k-p}{p+1}$. For $p=\lfloor\sqrt k\rfloor$ we have $p\le\sqrt k$ and $(k-p)/(p+1)<k/\sqrt k$. $\square$

An extra index of length $g$ on the first slot, repeated independently, multiplies the number of matrices in the second list by $g$, and an extra index on the second slot does the same for the first list. The unpaired slot of each term can carry an arbitrary vector.

**Lemma 15 (thin products).** Assume Hypothesis (L) and let $C_0$ be its constant. Let $L\ge k^{10}$ and let $M=\sum_{q=1}^u v_q\otimes w_q$ be a matrix with $u\le k$. Then the $L^2$ matrices
$$
 M_{x,y}=\sum_{q=1}^u(v_q\otimes e_x)\otimes(w_q\otimes e_y),\qquad x,y\in[L],
$$
lie in the span of at most $C_0L^2$ rank-one matrices. Consequently $\sum_{x,y}M_{x,y}\otimes z_{x,y}$ has rank at most $C_0L^2$ for arbitrary vectors $z_{x,y}$ in a third space.

*Proof.* The matrix multiplication tensor $\langle L,u,L\rangle=\sum_{x,q,y}A_{xq}\otimes B_{qy}\otimes C_{yx}$ has slice $\sum_qA_{xq}\otimes B_{qy}$ at the output $(y,x)$. The linear maps $A_{xq}\mapsto v_q\otimes e_x$ and $B_{qy}\mapsto w_q\otimes e_y$ send it to $M_{x,y}$. Hence the $M_{x,y}$ lie in the span of the images of the first two factors of any decomposition of $\langle L,u,L\rangle$. By (L), $R(\langle L,L,\lfloor L^{1/10}\rfloor\rangle)\le C_0L^2$ over every field. A cyclic permutation of the factors gives $\langle L,\lfloor L^{1/10}\rfloor,L\rangle$, and restricting the inner dimension to $u\le k\le L^{1/10}$ cannot increase rank. For the last statement, group the terms by the rank-one matrices and sum the coefficient vectors. $\square$

Under (L), for cubes this gives the following bound with $C=8C_0$. For every $k\ge2$, every cube of side $d\ge\binom k{\lfloor\sqrt k\rfloor}k^{10}$ over every field satisfies
$$
 R(X^{\oplus k})\le C\sqrt k\,d^2.
 \tag{4.3}
$$

*Proof of (4.3).* Put $p=\lfloor\sqrt k\rfloor$, $n=\binom kp$, $L=\lceil d/n\rceil\ge k^{10}$ and pad $X$ with zeros to format $nL\times nL\times nL$, so $nL\le2d$. Index the first slot by $(\alpha,x)\in[n]\times[L]$, the second by $(\beta,y)$ and the third by $(I,c)$ with $I$ a $p$-subset. For each entry of the padded tensor apply (4.1) in the $k$ copies, with $a_i,b_i,c_{i,I}$ the tagged basis vectors at that entry. Collect all terms that use the same bracketed matrix of the first list with the same $\beta$, or the same matrix of the second list with the same $\alpha$. Each collection is of the form in Lemma 15 in the two $L$-coordinates on its matrix slots, with arbitrary vectors in the unpaired slot. By (4.2) there are at most $2n\sqrt k\cdot n$ collections, so the rank is at most $2C_0\sqrt k\,n^2L^2\le8C_0\sqrt k\,d^2$. Projection removes the padding. $\square$

*Proof of Theorem 1.* By Lemma 13(a) choose $X$ of format $d\times d\times d$ with $R(X)\ge d^2/3$. Let $F(j)$ denote $R(X^{\oplus j})$, or the rank of $S(X)^{\oplus j}$ in one of the two symmetric models. By (4.3) and Lemma 13(b), for every finite $K_0$ and every sufficiently large $d$,
$$
 F(j)\le C_1\sqrt j\,F(1)\qquad(1\le j\le K_0),\qquad C_1=\max(1,21C),
$$
with $C_1$ independent of $K_0$, $d$ and the field. Choose $K_0>BC_1^{1/\varepsilon}$ and let $j_*$ maximize $F(j)/j^{1/2+\varepsilon}$ over $1\le j\le K_0$. Comparison with $j=1$ gives $j_*^{\varepsilon}\le C_1$, so $bj_*\le K_0$ for $b\le B$. Comparing with $bj_*$ gives
$$
 F(bj_*)\le b^{1/2+\varepsilon}F(j_*)\qquad(1\le b\le B).
$$
This is (2.1) for $T=X^{\oplus j_*}$, or for the symmetric tensor $T=S(X)^{\oplus j_*}$, since $(T)^{\oplus b}$ is $X^{\oplus bj_*}$ (or $S(X)^{\oplus bj_*}$) up to reordering. Its rank is at least $d^2/3$ by projection. In the weighted model $R_s(T)$ is finite by (3.1). $\square$

*Proof of Corollary 2.* Given $\delta$, choose $\varepsilon$ with $B^\varepsilon\le1+\delta$; then $b^{1/2+\varepsilon}\le(1+\delta)\sqrt b$ for $b\le B$. Hence $\inf R(T^{\oplus b})/(bR(T))\le(1+\delta)/\sqrt b$ for every $\delta>0$. The lower bound $1/b$ is projection. Take $B=2$ and $\delta=\eta/\sqrt2$ for the last statement. $\square$

*Proof of Corollary 3.* Run the proof of Theorem 1 with $\varepsilon/2$, and let $J_0=\lceil C_1^{2/\varepsilon}\rceil$, a bound on $j_*$. Given large $d$, start from a cube of side $d_0=\lfloor d/(3J_0)\rfloor$. The tensor $S(X)^{\oplus j_*}$ then lives in dimension at most $3J_0d_0\le d$ and has rank $r\ge d_0^2/3$ in the chosen model. Restrict it to its common mode support, of dimension $d'$. The supports of the three flattenings coincide by symmetry, and in a basis extending this support every entry involving an outside coordinate vanishes. Inclusion and projection preserve the rank and all ranks of copies under this compression. Adjoin $d-d'$ scalar cubes $e\otimes e\otimes e$ on separate new coordinates. All flattenings now have rank $d$. The new rank is at least $r$ by projection, and $b$ copies cost at most $b^{1/2+\varepsilon/2}r+bd$, which is at most $b^{1/2+\varepsilon}r$ for $2\le b\le B$ once $d$ is large, because $r\ge c\,d^2$. The case $b=1$ holds trivially.

For the order of the largest saving, take $B=2$, $\varepsilon=1/4$: the saving $2R(T)-R(T\oplus T)\ge(2-2^{3/4})R(T)$ is at least a positive constant times $d^2$. Conversely the saving is at most $R(T)$. Ordinary rank in dimension $d$ is at most $d^2$. For $R_s$ of a symmetric tensor with finite $R_s$: for each pair $i<j$ apply (3.1) to $e_i$, $e_j$ and $\sum_{\ell>j}T_{ij\ell}e_\ell$, which reproduces all entries with three distinct indices using at most $7\binom d2$ cubes. The remainder is still a combination of cubes. For each pair $i<j$ its two mixed coordinates at $(i,i,j)$ and $(i,j,j)$ lie in the span of the vectors $(a^2b,ab^2)$, $a,b\in K$, as one sees by projecting a cube decomposition onto that pair of coordinates. A basis of this span has at most two members, and their weighted cubes on the two coordinates realize the pair. Then at most $d$ diagonal cubes remain. So $R_s(T)\le9\binom d2+d$. $\square$

## 5. Generic tensors: lower bounds

Work over $\C$. Let $E_i=\C^{n_i}$ and $U_i=\C^k\otimes E_i$ for $i=1,2,3$, and let $\mathcal D$ be the linear map
$$
 v_1\otimes v_2\otimes v_3\longmapsto\sum_{\ell=1}^k(e_\ell\otimes v_1)\otimes(e_\ell\otimes v_2)\otimes(e_\ell\otimes v_3),
$$
so that $\mathcal D(T)=T^{\oplus k}$. Indices $i,j,h$ always denote the three distinct sites, and we reorder tensor slots to match their names.

**Proposition 16 (three covering spaces).** Suppose $X_{ij}\subseteq U_i\otimes U_j$ for $i<j$, with
$$
 \im\mathcal D\subseteq\sum_{i<j}X_{ij}\otimes U_h,
$$
and $\dim X_{ij}\le s_{ij}n_in_j$ for positive numbers $s_{ij}$. Let $s_1\ge s_2$ be the two largest of the three numbers $s_{ij}$, counted with multiplicity. Then
$$
 \frac23\le\frac{3s_1}k+\sqrt{\frac{162\,s_1s_2}k}.
 \tag{5.1}
$$

The proof occupies the rest of this subsection.

**Quotients.** At each site put
$$
 W_i=\Big\{\sum_{\ell=1}^ke_\ell\otimes(e_\ell\otimes v):v\in E_i\Big\}\subseteq\C^k\otimes U_i .
$$
For positive-dimensional quotients $G_i$ of $U_i$ let $d_i=\dim G_i$, and let $m_i$, $x_{ij}$ be the dimensions of the images of $W_i$ and $X_{ij}$; the $\C^k$ slot of $W_i$ stays fixed. Then $d_i\le km_i$, since the $k$ coordinate maps on the image of $W_i$ together span $G_i$. Choose quotients minimizing
$$
 \Phi=\sum_{i<j}\frac{k^2x_{ij}}{s_{ij}d_id_j}+24\sum_i\Big(\frac{km_i}{d_i}-1\Big).
 \tag{5.2}
$$
Only finitely many dimension lists occur, and comparison with the identity quotients gives $0\le\Phi\le3$. From now on $X_{ij}$, $W_i$ denote their images in the chosen quotients. Set $c_{ij}=k^2/(s_{ij}d_id_j)$ and $b_i=24k/d_i$.

Consider further quotient maps of the $G_i$, including maps of rank zero, dropping a fraction $\delta_i$ of the dimension, and mark the new dimensions with primes. Then
$$
 \sum_{i<j}c_{ij}(x_{ij}-x'_{ij})+\sum_ib_i(m_i-m'_i)\le27\sum_i\delta_i .
 \tag{5.3}
$$
Indeed the initial weighted sum $\sum c_{ij}x_{ij}+\sum b_im_i$ equals $72+\Phi$. In the retained sum each site with positive quotient contributes $24(1-\delta_i)$ plus $1-\delta_i$ times its nonnegative excess term in the new objective, and each pair contributes $(1-\delta_i)(1-\delta_j)$ times its new pair term. So the retained sum is at least $24\sum_i(1-\delta_i)+(1-\sum_i\delta_i)_+\Phi$: when $\sum\delta_i<1$ this uses the minimality in (5.2), and when $\sum\delta_i\ge1$ it follows from the separate site terms, also for zero quotients. Subtract and use $\Phi\le3$.

**Simultaneous partial-trace bounds.** Choose Hermitian inner products on the $G_i$. For a subspace $Y$ of a tensor product write $\rho^i_Y$ for the partial trace onto $G_i$ of the orthogonal projector onto $Y$; for example $\tr\rho^i_{X_{ij}}=x_{ij}$. Partial traces preserve positivity. We claim there are sequences of invertible maps $g_i$ on $G_i$, acting simultaneously on all the spaces, such that in the limit the transformed projectors satisfy
$$
 b_i\rho^i_{W_i}+\tfrac12\sum_{j\ne i}c_{ij}\rho^i_{X_{ij}}\preceq\frac{27}{d_i}I_{G_i}
 \tag{5.4}
$$
in the positive semidefinite order. Here $X_{ji}=X_{ij}$ and $c_{ji}=c_{ij}$.

To prove (5.4), let $0<g_i^*g_i\preceq I$. For each space $Y$ let $V_Y$ be a matrix of orthonormal basis columns and $G_Y$ the product of the maps on its slots, with the identity on a private $\C^k$ slot. Put $a_{W_i}=b_i$, $a_{X_{ij}}=c_{ij}/2$ and
$$
 f(g)=\sum_Ya_Y\log\det(V_Y^*G_Y^*G_YV_Y)-\sum_i\frac{27}{d_i}\log\det(g_i^*g_i),
 \tag{5.5}
$$
with the empty determinant equal to one. First, $f$ is bounded below on invertible contractions. Otherwise take a sequence with $f\to-\infty$, write the singular values at site $i$ as $\exp(-z_{ip})$ with $z_{ip}\ge0$, and pass to a subsequence along which the right singular vector bases converge. Express each $V_Y$ in the limiting right bases. A row of $W_i$ costs $z_{ip}$ and a row of $X_{ij}$ costs $z_{ip}+z_{jq}$. At each member of the sequence order the rows of each limiting matrix by increasing cost and retain each row that increases the span of the preceding rows. These full minors stay bounded away from zero in the moving bases for all late members, since only finitely many nonzero limiting minors can be selected. By Cauchy–Binet each log determinant in (5.5) is at least a constant minus twice the sum of the retained costs. The cost sum is the integral over $t>0$ of the number of retained rows costing at least $t$, which equals the dimension minus the rank of the rows of cost below $t$. For $W_i$ this is the dimension loss on keeping the coordinates with $z_{ip}<t$. For $X_{ij}$ the loss at threshold $2t$ is at most the loss on keeping the rectangle $z_{ip}<t$, $z_{jq}<t$, since its rows cost less than $2t$; the change of variables from $2t$ to $t$ cancels the factor $\frac12$ in $a_{X_{ij}}$. Applying (5.3) at every $t$ and integrating gives
$$
 \sum_Ya_Y\cdot(\text{retained cost of }Y)\le\sum_i\frac{27}{d_i}\sum_pz_{ip},
$$
and the last term of (5.5) cancels this bound, a contradiction.

Now take a sequence approaching the infimum, with projectors converging along a subsequence by compactness. At one site replace $g_i$ by $\exp(-tP)g_i$, $t\ge0$, for an orthogonal projection $P$ onto a line; this stays in the domain. The derivative at $t=0$ is
$$
 -2\tr\Big[P\Big(\sum_{Y\ni i}a_Y\rho^i_Y-\frac{27}{d_i}I\Big)\Big]
$$
for the transformed spaces, as one sees by changing to orthonormal columns at the current point before differentiating each Gram determinant. In a basis diagonalizing $P$, Cauchy–Binet writes each Gram determinant as a positive sum of exponentials with slopes in $[-2\dim Y,0]$, so the second derivative of its logarithm is a variance, at most $4(\dim Y)^2$; the last term of (5.5) is affine along the path. A strictly negative limiting derivative would allow a fixed decrease of $f$ for a small step, contradicting the choice of the sequence. Testing all lines proves (5.4).

**The repeated image survives.** At each member of the sequence choose isometries $L_i:\C^{m_i}\to\C^k\otimes G_i$ onto the transformed $W_i$, converging after a subsequence. Write $L_iv=\sum_\ell e_\ell\otimes L_{i\ell}v$ and $H_i(e_\ell\otimes v)=\sqrt{8k/9}\,L_{i\ell}v$. In the limit $H_iH_i^*=(8k/9)\rho^i_{W_i}\preceq I$ by (5.4), and $\tr(H_i^*H_i)=\frac89km_i$ throughout. Let $D_0$ be the isometry on the three smaller inputs of dimensions $m_i$ that inserts equal tags as in $\mathcal D$ and divides by $\sqrt k$. Put $d=m_1m_2m_3$ and
$$
 \mathcal J=(H_1\otimes H_2\otimes H_3)D_0D_0^*(H_1\otimes H_2\otimes H_3)^*.
$$
At every finite step the range of $\mathcal J$ lies in the sum of the transformed covering spaces: each $L_iv$ lifts to an original vector of $W_i$, hence to the same untagged vector at that site for all tags, and the original inclusion applies to the three lifts, followed by the quotient maps and the $g_i$.

Let $P_{ij}$ be the transformed projector onto $X_{ij}\otimes G_h$ and $P=\sum P_{ij}$. At a finite step concatenate orthonormal bases of the three ranges in one matrix $\mathsf Q$, so $P=\mathsf Q\mathsf Q^*$. On $\im P$ the squared Frobenius norm of $I-P$ is at most $\|I-\mathsf Q^*\mathsf Q\|_F^2=2\sum_i\tr(P_{ij}P_{ih})$, each unordered pair once, because $\mathsf Q\mathsf Q^*$ and $\mathsf Q^*\mathsf Q$ have the same nonzero eigenvalues and the diagonal blocks of $\mathsf Q^*\mathsf Q$ are identities. By Frobenius Cauchy–Schwarz and the inclusion,
$$
 \tr\mathcal J\le\tr(\mathcal JP)+\|\mathcal J\|_F\Big(2\sum_i\tr(P_{ij}P_{ih})\Big)^{1/2}.
 \tag{5.6}
$$
We pass to the limit in (5.6) before estimating, so no inclusion in a sum of limiting spaces is needed.

In the limit $0\preceq\mathcal J\preceq I$ and $\rank\mathcal J\le d$, so $\|\mathcal J\|_F\le\sqrt d$. The partial trace of $D_0D_0^*$ onto each tagged slot is $dI/(km_i)$. With $B_i=H_i^*H_i\preceq I$, telescoping gives $I-\bigotimes_iB_i\preceq\sum_i(I-B_i)\otimes I$, and each defect costs $d/9$ in trace against $D_0D_0^*$, so $\tr\mathcal J\ge2d/3$. On two slots the partial trace of $D_0D_0^*$ is $m_h/k$ times the projector onto equal tags; replacing $B_h$ by $I$ under the partial trace gives an upper bound by positivity, and $H_i\otimes H_j$ is a contraction. Hence
$$
 \tr(\mathcal JP)\le\sum_{i<j}x_{ij}m_h/k\le3s_1d/k,
$$
using $\sum x_{ij}/(s_{ij}m_im_j)\le\sum c_{ij}x_{ij}\le3$, which follows from $d_i\le km_i$ and $\Phi\le3$. For the remaining term put $A_{ij}=\rho^i_{X_{ij}}/(s_{ij}m_j)$ for ordered pairs. Since $d_j\le km_j$, (5.4) gives $A_{ij}+A_{ih}\preceq(54/k)I$. Tracing over the other slots and using $\tr((A-B)^2)\ge0$ for Hermitian $A,B$ gives
$$
 \frac{\tr(P_{ij}P_{ih})}d=s_{ij}s_{ih}\frac{\tr(A_{ij}A_{ih})}{m_i}\le\frac{54s_1s_2}{4k}\Big(\frac{x_{ij}}{s_{ij}m_im_j}+\frac{x_{ih}}{s_{ih}m_im_h}\Big).
$$
Summing over $i$ gives at most $81s_1s_2/k$. Then (5.6) yields $2d/3\le3s_1d/k+\sqrt d\sqrt{162s_1s_2d/k}$, which is (5.1). This proves Proposition 16. $\square$

**Lemma 17 (differentiating a decomposition).** Let $T$ be a complex tensor, let $V$ be the span of the arrays $(\partial T_e)_e$ of derivatives of its entries over all derivations $\partial$ of $\C$ vanishing on $\Q$, and let $T^{\oplus k}=\sum_{\nu=1}^r u_{1\nu}\otimes u_{2\nu}\otimes u_{3\nu}$. With $X_{ij}=\Span\{u_{i\nu}\otimes u_{j\nu}\}$,
$$
 \mathcal D(V)\subseteq\sum_{i<j}X_{ij}\otimes U_h ,
 \tag{5.7}
$$
and $\dim V$ equals the transcendence degree over $\Q$ of the field generated by the entries.

*Proof.* Apply $\partial$ entrywise to the decomposition. Since $\partial(T^{\oplus k})=\mathcal D(\partial T)$, the product rule gives (5.7). A maximal algebraically independent subset of the entries extends to a transcendence basis of $\C/\Q$. On the rational function field, derivations can take arbitrary values on the selected entries and vanish on the other basis elements. They extend uniquely through algebraic extensions in characteristic zero: for a simple extension by a root $\theta$ of an irreducible $f$, put $\partial\theta=-(\partial f)(\theta)/f'(\theta)$, where $\partial f$ applies $\partial$ to the coefficients; the product rule descends because the defining relation has derivative zero, and uniqueness gives compatibility over the algebraic union. The other entries are algebraic over the selected ones, so their derivatives are determined by these values. $\square$

*Proof of Theorem 4.* (a) Let $r=R(T^{\oplus k})$ and take the spaces of Lemma 17. For generic $T$ the space $V$ is the full tensor space, so $\im\mathcal D\subseteq\sum X_{ij}\otimes U_h$ with $\dim X_{ij}\le r$. Apply Proposition 16 with $s_{ij}=r/(n_in_j)$. Then $s_1=r/(xy)$ and $s_2=r/(xz)$, and the right side of (5.1) is at most $(3+\sqrt{162})r/F_k$, using $F_k\le kxy$ and $F_k\le x\sqrt{kyz}$. Since $3+\sqrt{162}<16$, we get $r\ge\frac{2}{3\cdot16}F_k=F_k/24$. A real tensor with algebraically independent entries has real rank at least its complex rank.

(b) If $z\ge ky$, expand the two smaller factors in each copy: $kxy$ products, and $F_k=kxy$. Otherwise put
$$
 p=\big\lfloor\sqrt{ky/z}\big\rfloor,\qquad n=\binom kp,\qquad L=\lceil x/n\rceil .
$$
Then $1\le p\le\lfloor\sqrt k\rfloor\le k/2$, so $n\le\binom k{\lfloor\sqrt k\rfloor}$ and $L\ge k^{10}$. Put the dimensions $y,z,x$ in the slots $a,b,c$ of (4.1). Pad the last to $nL$ and the others to $g_aL$, $g_bL$ with $g_a=\lceil y/L\rceil$, $g_b=\lceil z/L\rceil$. The two lists of (4.1) now contain $pn\,g_b$ and $\binom k{p+1}g_a$ matrices, each costing at most $C_0L^2$ products by Lemma 15. Since $L\le x\le y\le z$ and $n\le x$, all padded lengths are at most twice the originals, so the rank is at most
$$
 4C_0x\Big(pz+\frac{k-p}{p+1}y\Big)\le8C_0x\sqrt{kyz}=8C_0F_k,
$$
because $pz\le\sqrt{kyz}$ and $(k-p)y/(p+1)<ky/\sqrt{ky/z}$. Projection removes the padding. So $C=8C_0$ works. (c) The upper bound $R(T)\le xy$ is expansion. For generic $T$, the parameter count gives $R(T)\ge N/(n_1+n_2+n_3)\ge xyz/(3z)$. The ratio statement follows from (a), (b) and $F_k/(xy)=\min\{k,\sqrt{kz/y}\}$. $\square$

**Lemma 18 (projection onto boxes).** For a subspace $V$ of $E_1\otimes E_2\otimes E_3$ there is a downward closed set $S\subseteq[n_1]\times[n_2]\times[n_3]$ with $|S|=\dim V$ such that for every $(a_1,a_2,a_3)\in S$ some local linear maps onto spaces of dimensions $a_1,a_2,a_3$ map $V$ onto the whole smaller product.

*Proof.* Order the coordinates lexicographically. Choose product changes of basis that simultaneously maximize the rank of the projection of $V$ onto every initial segment. Each maximum holds off the zero set of a polynomial minor, and the product of the finitely many such nonzero polynomials and the three determinants is nonzero, so such a choice exists. Take a basis of the moved space in row echelon form and let $S$ be the set of pivot coordinates. The coordinate span of $S$ is a limit of further product changes: give the coordinates positive integer weights strictly increasing in the lexicographic order, each a sum of one weight per slot (for instance mixed-radix place values plus a constant), multiply by powers of a parameter with these exponents and rescale each basis vector by the reciprocal of its pivot power. As the parameter tends to zero only the leading coordinate of each basis vector survives. After any invertible local change the resulting coordinate span still has initial-segment ranks at most the chosen maxima. If a pivot could be lowered in one slot to a missing coordinate, shear that basis vector in its slot by adding the lower basis vector. At the initial segment ending at the missing coordinate, the earlier pivot vectors still have independent projections by triangularity, and the offending pivot now projects to the missing basis vector alone, independently of them. This contradicts maximality. So $S$ is downward closed, every box below a pivot lies in $S$, and projecting the echelon basis onto the box gives full rank. $\square$

*Proof of Theorem 5.* Let $r=R(T^{\oplus k})$ and apply Lemma 18 to the space $V$ of Lemma 17, so $|S|=\eta N$. For each $(a_1,a_2,a_3)\in S$, apply the three local maps identically on all tags. The full smaller product of format $a_1\times a_2\times a_3$ is then covered as in Proposition 16 by three spaces of dimension at most $r$, so the proof of Theorem 4(a) gives $F_k(a_1,a_2,a_3)\le24r$. Put $\theta=\min_{i<j}(a_i/n_i)(a_j/n_j)$. Each pair product shrinks by a factor at least $\theta$, and so does the geometric mean of any two pair products. Since $F_k$ is the minimum of $k$ times a pair product and $\sqrt k$ times such a geometric mean over all choices, $\theta F_k(n_1,n_2,n_3)\le F_k(a_1,a_2,a_3)\le24r$. So some pair satisfies $(a_i/n_i)(a_j/n_j)\le u$. For $0<u\le1$ the fraction of grid points satisfying this for one pair is at most $u(1+\log(1/u))$: replace each grid point by the box of normalized coordinates just below it, and note that the area of $\{xy\le u\}$ in the unit square is $\int_0^1\min(1,u/x)\,dx$. A union bound over the three pairs gives (2.3). For the consequence, $R(T)\le xy$ and $F_k\ge\sqrt k\,xy$ in both regimes ($x\sqrt{kyz}\ge\sqrt k\,xy$ since $z\ge y$, and $kxy\ge\sqrt k\,xy$). So $R(T^{\oplus k})\le k^{o(1)}R(T)$ gives $0<u\le24k^{o(1)}/\sqrt k$, which is at most one for large $k$, and $u(1+\log(1/u))$ is increasing on $(0,1]$. $\square$

## 6. Prescribed rank over every field

In this section fix an even integer $n\ge80$ and put
$$
 m=n^2,\quad p=7n,\quad h=p/2,\quad q=5n(n-14)/8 .
$$
Here $q$ is an integer since $(n/2)(n/2-7)$ is even. Let $X=Y=K^n$, $Z=K^p$ and $V=X\otimes Y$, with matrix units $E_{ab}$ indexed modulo $n$. A **core** $C\in V\otimes Z$ is an $m\times p$ array whose rows $c_i$ lie in $Z$ and whose columns are matrices in $V$. Define
$$
 \pi(a,b)=(b,a+1),\qquad PE_i=E_{\pi i}.
$$
The permutation $\pi$ has $n/2$ cycles of length $2n$: $\pi^2$ adds one to both coordinates, and a fixed point of $\pi^{2j+1}$ would need $2j+1\equiv0$ modulo the even number $n$. For a subspace $W\subseteq V$ write
$$
 \mu(C,W)=\min_{U\in W\otimes Z}R(C+U).
$$

**The grid.** In two copies marked $L,R$ put $z_i=(c_i,c_{\pi i})\in Z_L\oplus Z_R$ and take the following $m+2n$ products, with the minus signs read in $K$:
$$
 \sum_{a,b}(e^L_a+e^R_b)\otimes(e^L_b+e^R_{a+1})\otimes z_{ab}
 -\sum_ae^L_a\otimes e^R_{a+1}\otimes\Big(\sum_bz_{ab}\Big)
 -\sum_be^R_b\otimes e^L_b\otimes\Big(\sum_az_{ab}\Big).
 \tag{6.1}
$$
Both mixed input blocks vanish. On the two left inputs the outputs are $(C,P^{-1}C)$, and on the two right inputs they are $(PC,C)$, since output row $i$ there comes from $\pi^{-1}i$. So the two unwanted outputs can be removed by corrections in $W=\col(PC)+\col(P^{-1}C)$, the span of the columns of $PC$ and $P^{-1}C$.

**Lemma 19 (a core resistant to both corrections).** There is a core $C$ with $\mu(C,W)>q$, where $W=\col(PC)+\col(P^{-1}C)$.

*Proof.* Every corrected array has the form $C+PCH+P^{-1}CG$ with $H,G\in K^{p\times p}$. Over the rational function field $K(z)$ the matrix $M(z)=G+zI+z^2H$ has rank at least $h$: $\rank G\le\rank M(z)$ by taking minors at $z=0$, while $M(z)-G=z(I+zH)$ has rank $p$ because $\det(I+zH)$ has constant term one. Choose $h$ columns, indexed by $J$, independent over $K(z)$. For fixed $J,H_J,G_J$ the linear map $L(C)=C_J+PCH_J+P^{-1}CG_J$ has rank at least $h(m-n)$. To see this, order the coordinate covectors along each cycle in the direction in which $P^{\mathsf T}$ shifts them, and select all output coordinates of $L$ except the last two sites per cycle in each of the $h$ columns. A relation among these coordinate forms is given by covectors $x_j$, $j\in J$, each zero on the omitted sites, with
$$
 \sum_{j\in J}\big(\delta_{kj}x_j+H_{kj}P^{\mathsf T}x_j+G_{kj}(P^{-1})^{\mathsf T}x_j\big)=0
$$
for every input column $k$. Apply $P^{\mathsf T}$. On a cycle identify the coordinates of $x_j$ with the coefficients of a polynomial of degree at most $2n-3$; the shifts by one and two act as multiplication by $z$ and $z^2$ without wraparound. This gives $M_J(z)x(z)=0$ on each cycle, and independence over $K(z)$ makes every $x_j$ zero. Two sites were omitted on each of the $n/2$ cycles.

If a corrected tensor has rank at most $q$, then $L(C)$ is a sum of $q$ products in $K^n\otimes K^n\otimes K^h$, allowing zero products. That sum together with $H_J,G_J$ uses at most $q(2n+h)+2ph$ parameters, and for a given image at most $mp-h(m-n)$ further parameters specify $C$. The deficit is
$$
 \Delta=h(m-n)-q(2n+h)-2ph=n^2(n-70)/16>p.
 \tag{6.2}
$$
Over a finite field of size $f$ the number of bad cores is at most $\binom ph f^{mp-\Delta}<f^{mp}$. Over an infinite field choose a nonsingular minor of size $h(m-n)$ of $L$; its equations express that many entries of $C$ rationally in the remaining entries and the parameters. There are finitely many choices of minor and $J$, so Lemma 12 gives a core outside all images. $\square$

The shift matters. With ordinary transposition one correction gives $C+C^{\mathsf T}$, whose columns are symmetric matrices, spanned by the $n(n+1)/2\le q$ symmetric products $e_i\otimes e_i$ and $(e_i+e_j)\otimes(e_i+e_j)$ (even in characteristic two, by subtracting diagonal terms).

**Auxiliary matrices.** Put $a=5n$ and $s=\lfloor7n/5\rfloor$. For an $a\times a$ matrix $A$ form $B=[\,I\ \ A\,]$ and $D=[\,-A^{\mathsf T}\ \ I\,]$, so $BD^{\mathsf T}=0$, and denote their columns by $b_i,d_i$, $1\le i\le2a$.

**Lemma 20 (auxiliary matrices).** There is $A$ with the following property. For vectors $w_i$ in any finite-dimensional space $Z$ over $K$, if the flattening on the $b$ factor of $\sum_ib_i\otimes d_i\otimes w_i$ has rank $t<n$, then some $w\in Z$ satisfies $\#\{i:w_i\ne w\}\le t$.

*Proof.* We impose three conditions on $A$:

1. in either $B$ or $D$, any at most $n+7$ columns are independent;
2. in either matrix, any $k\le2s$ columns have rank at least $k-4$;
3. for any two lists $u,v\in K^a$, if there are $s$ rows and $s$ columns with $u_i\ne v_j$ on their whole rectangle, then the full matrix $(A_{ij}(v_j-u_i))_{ij}$ has rank at least $n$.

Let $K$ be finite of size $f$ and choose the entries of $A$ independently and uniformly. For condition 1 a fixed nonzero relation has probability at most $f^{-a}$, since its coefficients on the random block form a nonzero vector and the $a$ equations are independent uniform tests. The failure probability for both matrices is at most
$$
 2f^{-a}\sum_{j=1}^{n+7}\binom{2a}j(f-1)^j\le2^{1-a}\sum_{j=0}^{n+7}\binom{2a}j<\frac14 ,
 \tag{6.3}
$$
using $f-1\le(f/2)^2$ and $2(n+7)\le a$ for the first inequality; for the second, the sum is at most $(9/8)^{10n}8^{n+7}$ by weighting the binomial expansion with $8^{-j}$, and since $n+7\le87n/80$ and $9^{800}<2^{2536}$ this is less than $2^{397n/80}\le2^{a-3}$. Failure of condition 2 gives five independent relations supported on one index set of size at most $2s$, whose restrictions to the random block are independent, since a relation supported on the identity block vanishes. Each such list has probability $f^{-5a}$, and there are at most $2^{2a}$ supports and $f^{10s}$ lists per support, so for both matrices
$$
 2\cdot2^{2a}f^{-5(a-2s)}\le2^{1-n}<\frac14 .
 \tag{6.4}
$$
For condition 3, fix the two lists and select one qualifying rectangle, if any, without looking at $A$. Its scaled entries are independent uniform scalars. Rank below $n$ gives an $\epsilon$-dimensional subspace of the right kernel, $\epsilon=s-n+1$, whose basis matrix can be normalized to the identity in $\epsilon$ pivot rows; there are at most $2^sf^{\epsilon(s-\epsilon)}$ choices, each imposing $s\epsilon$ independent equations. Including all labels, the failure probability is at most
$$
 2^sf^{2a-\epsilon^2}<\frac14 ,
 \tag{6.5}
$$
since $2a+s-\epsilon^2\le57n/5-4n^2/25\le-7n/5$ for $n\ge80$. The three bounds sum to less than one.

Over an infinite field choose $A$ with all square minors nonzero, finitely many nonzero polynomial conditions. Then any $a$ columns of either matrix have nonzero determinant, by expansion along the identity columns, which gives conditions 1 and 2. For condition 3, fix a rectangle and kernel pivot rows. If the scaled rectangle has rank below $n$ with all differences nonzero, the kernel equations determine its $s\epsilon$ entries in the pivot columns from the others and the normalized kernel basis, and division by the differences recovers those entries of $A$. With all $2a$ labels this uses at most $a^2-s\epsilon+\epsilon(s-\epsilon)+2a=a^2-\epsilon^2+2a<a^2$ parameters, so Lemma 12 gives a suitable $A$.

*Scalar labels.* The matrix of the flattening is $B\,\mathrm{diag}(u,v)D^{\mathsf T}=(A_{ij}(v_j-u_i))_{ij}$. If its rank is below $n$, condition 3 excludes a rectangle of unequal labels. Then some value occurs at least $s$ times on the left: otherwise take whole value classes on the left until at least $s$ entries are taken, using at most $2s-2$ entries and leaving at least $s$ others since $a\ge3s$; of the two disjoint sets of values so obtained, one occurs at most $a/2$ times on the right, giving a forbidden rectangle with the right indices outside it. A value occurring at least $s$ times on the left leaves at most $s-1$ exceptions on the right, hence at most $s-1$ on the left as well. Subtract that common value from all labels, which preserves the matrix since $BD^{\mathsf T}=0$. Let $I$ be the support of the differences and $k=|I|\le2s-2$. The rank of the product of $B_I$, a nonsingular diagonal and $D_I^{\mathsf T}$ is at least $\rank B_I+\rank D_I-k\ge k-8$. Since it is at most $n-1$, $k\le n+7$, and condition 1 gives rank exactly $k$.

*Vector labels.* Every functional $\ell\in Z^*$ gives scalar labels with flattening rank at most $t$, hence a unique majority value $c(\ell)$ with at most $t$ exceptions. For $\ell_1$, $\ell_2$ and $\ell_1+\ell_2$ there is a common non-exceptional index since $3t<2a$, so $c$ is additive, and homogeneous by scaling; thus $c(\ell)=\ell(w)$ for some $w\in Z$. Over a finite field a uniform functional detects each nonzero $w_i-w$ with probability at least $\frac12$, and over an infinite field one avoids the corresponding proper hyperplanes, so at most $2t$ of the $w_i$ differ from $w$. Subtract $w$ and let $I$ be the exceptional set, of size $k\le2t\le2s$. The flattening is $B_I$ times the transpose of the matrix with columns $d_i\otimes(w_i-w)$, $i\in I$, whose rank is at least $\rank D_I$. As before $t\ge k-8$ gives $k\le n+7$ and then $t\ge k$. $\square$

**Lemma 21 (rank-one replacement).** For every $W\subseteq X\otimes Y$ with $\dim X=\dim Y=n$ there are extensions of $X$ and $Y$ and a space $\mathcal J$ spanned by at most $11n\dim W$ rank-one matrices such that $W\subseteq\mathcal J$ after padding and $\mu(C,\mathcal J)=\mu(C,W)$ for every padded core $C$ and every output space $Z$.

*Proof.* For each basis matrix $M$ of $W$ take $M=\sum_{j=1}^lx_j\otimes y_j$ with $l\le n$. Give $M$ separate spaces $U_M,V_M$ of dimension $a$ in the two input factors, carrying the columns $b_i,d_i$ of Lemma 20. Take independent $r_j\in V_M$ and write $r_j=\sum_i\lambda_{ji}d_i$, possible since $D$ contains an identity block. Use the $l+2a$ products
$$
 x_j\otimes(y_j+r_j),\qquad\Big(b_i-\sum_j\lambda_{ji}x_j\Big)\otimes d_i .
 \tag{6.6}
$$
Their sum is $M$ because $\sum_ib_i\otimes d_i=0$. Let $\mathcal J$ be the span of all these products; this gives the size bound and $\mu(C,\mathcal J)\le\mu(C,W)$.

Take $C+U$ with $U\in\mathcal J\otimes Z$ of rank $R'$, and express $U$ using (6.6) with coefficients $\alpha_j,w_i\in Z$ for each $M$. Projecting the left input onto $U_M$ gives $\sum_ib_i\otimes d_i\otimes w_i$; let $t_M$ be its flattening rank there. The projection onto $\bigoplus_MU_M$ has flattening rank $\sum_Mt_M$, since the row spaces lie in the disjoint subspaces $V_M\otimes Z$. By Lemma 11 retract the left input onto $X$, leaving rank at most $R'-\sum_Mt_M$; the images $\tilde b_i$ of the $b_i$ still satisfy $\sum_i\tilde b_i\otimes d_i=0$. On the right input choose one map fixing $Y$, prescribed separately on each $V_M$. If $t_M\ge n$, send $V_M$ to zero; what remains from (6.6) for this $M$ is $\sum_jx_j\otimes y_j\otimes\alpha_j$, of rank at most $l\le t_M$. If $t_M<n$, send $r_j\mapsto-y_j$, which kills the products indexed by $j$. By Lemma 20 at most $t_M$ of the $w_i$ differ from a common $w$; the constant part of the products indexed by $i$ maps to $M\otimes w$, because the terms with $\tilde b_i$ sum to zero and $-\sum_jx_j\otimes r_j$ maps to $M$, and the differences contribute at most $t_M$ products. The two maps fix $C$. Removing the remainder terms gives $C$ plus a correction in $W\otimes Z$ at cost at most $R'-\sum t_M+\sum t_M=R'$. $\square$

**Lemma 22 (adjoining slices).** Let $\mathcal J'$ be a space of matrices with a rank-one basis $F_1,\dots,F_D$, let $C$ be a core, and form $T_D=C+\sum_{\nu=1}^DF_\nu\otimes f_\nu$ with independent output vectors $f_\nu$ in a new summand of the output space. Then $R(T_D)=D+\mu(C,\mathcal J')$. Adjoining a scalar product $e\otimes e\otimes e$ on new coordinates in all three factors increases the rank of a tensor by exactly one, and increases the rank of $b$ copies by exactly $b$.

*Proof.* Projection onto the span of the $f_\nu$ has flattening rank $D$ by independence of the $F_\nu$, so Lemma 11 kills $D$ products and leaves a correction of $C$ by $\mathcal J'$; hence $R(T_D)\ge D+\mu(C,\mathcal J')$. Conversely, write a minimizing correction as $\sum_\nu F_\nu\otimes z_\nu$, decompose the corrected core and add the $D$ products $F_\nu\otimes(f_\nu-z_\nu)$. For a scalar product, Lemma 11 on the new output coordinate kills one product and projection away from the new inputs recovers the tensor; repeating over the $b$ copies gives $b$. $\square$

*Proof of Theorem 6.* Take $C$ from Lemma 19. Since $W$ has at most $2p$ basis matrices, Lemma 21 gives $\dim\mathcal J\le22pn=154n^2$ and $\mu(C,\mathcal J)\ge q+1$. Add the $m$ matrix units to $\mathcal J$ one at a time in a fixed order. The minimum cannot increase and drops by at most one per step, since a contribution from one added unit has rank at most one and can be subtracted; it reaches zero when all units are present. Stop at a space $\mathcal J'$ where the minimum is exactly $q+1$. If $k$ units were added, the other $m-k$ suffice to express $C$ modulo the added units, one product each, so $q+1\le m-k$, and with $D=\dim\mathcal J'$,
$$
 D+q+1\le154n^2+k+q+1\le155n^2 .
 \tag{6.7}
$$
Choose a rank-one basis $F_1,\dots,F_D$ of $\mathcal J'$ from its generators and form $T_0=T_D$ as in Lemma 22, so $R(T_0)=D+q+1$. For two copies, (6.1) gives the two desired cores and two unwanted outputs. On each input block the unwanted output lies in $W\otimes Z_{\rm opposite}\subseteq\mathcal J'\otimes Z_{\rm opposite}$, hence equals $\sum_\nu F_\nu\otimes v_\nu$ there. Adding $F_\nu\otimes(f_\nu-v_\nu)$ in the corresponding copy for every $\nu$ cancels it and adjoins the intended slices, with $2D$ more products. So
$$
 R(T_0\oplus T_0)\le2D+m+2n=2R(T_0)-\big(2(q+1)-m-2n\big)=2R(T_0)-g .
$$
Now take $n$ as in the theorem and pad $T_0$ by $r-D-q-1\ge0$ scalar products on new coordinates (by (6.7)); by Lemma 22 the rank becomes $r$ and the saving on two copies is unchanged. Restrict to the spans of the factors of a decomposition of length $r$ and embed in $(K^r)^{\otimes3}$; inclusion and projection preserve the rank of the tensor and of its direct sums. Pairing copies gives the bound for every $b\ge2$. Finally $g\ge42$ and $g/n^2=\frac14-\frac{39}{2n}+\frac2{n^2}$ is increasing for $n\ge80$, so $g/n^2\ge42/6400$, whereas $r<155(n+2)^2\le(155\cdot82^2/6400)n^2$; since $155\cdot82^2=1\,042\,220<25\,000\cdot42$, we get $g\ge r/25\,000$. $\square$

## 7. Prescribed rank excess

*Proof of (2.4).* Let $d(T)$ be attained in some mode. In that mode, Lemma 11 applied to $b-1$ of the copies kills $(b-1)d(T)$ products of any decomposition of $T^{\oplus b}$, and projection onto the remaining copy in the other modes recovers $T$. So $R(T^{\oplus b})\ge(b-1)d(T)+R(T)$, which is $\Delta_b\le(b-1)e(T)$; subadditivity gives $\Delta_b\ge0$. For $b=2$ the upper bound is already contained in [6, Theorem 3.1] over $\mathbb R$ and $\C$ and [7, Theorem 9(1)] over every field, since their control function satisfies $c_{re}(e)\le e$; the elimination argument above is the elementary route for every $b$. For two different tensors the same argument in the maximizing mode of either summand bounds the saving by the smaller excess. $\square$

In the rest of this section $X=Y=K^n$ and $Z=K^p$ with $p\ge n$ and $n\ge80$, and $\mu(C,W)$ is as in Section 6. Lemmas 20 and 21 hold for every $n\ge80$, even or odd.

**Lemma 23 (several orderings of one product list).** Let $\Omega$ index $N$ distinct matrix units, write a core $C$ supported on $\Omega$ as an $N\times p$ array with rows $c_u$, and let $\pi_0,\dots,\pi_{b_0-1}$ be permutations of $\Omega$ with permutation matrices $P_i$. Write $\pi_iu=(x_i(u),y_i(u))$ and put
$$
 W=\sum_{i\ne j}\col(P_iP_j^{-1}C),\qquad s=b_0(b_0-1),\qquad m_{ij}=\#\{(x_i(u),y_j(u)):u\in\Omega\}.
$$
Suppose $\mu(C,W)>e+p$ and $\dim W\le sp$. Then there is a tensor $T$ of excess exactly $e$ with $R(T)\le11nsp+N$ such that for every $2\le b\le b_0$
$$
 (b-1)e-\Delta_b(T)\le N-e+\sum_{0\le i\ne j<b}m_{ij}.
 \tag{7.1}
$$
Padding by scalar products reaches every rank $r\ge R(T)$ with the same excess and savings.

*Proof.* Let $\mathcal J$ be the space of Lemma 21 for $W$, of dimension at most $11nsp$, and add the $N$ units one at a time, keeping a nested rank-one basis $F_1,\dots,F_D$ of the current space $\mathcal J'$ and appending a new matrix only when it is independent. Form $T_D$ as in Lemma 22. Then $R(T_D)=D+\mu(C,\mathcal J')$ and $D\le d(T_D)\le D+p$: the lower bound by independence of the $F_\nu$, the upper since each original mode has dimension at most $p$ and the $D$ products add at most $D$ directions. Each rank and flattening rank is nondecreasing by projection and increases by at most one per step, so the excess changes by at most one per step. Initially it exceeds $e$, since $\mu>e+p$; at the end $\mu=0$, so it is zero. Stop at excess exactly $e$. If $j$ units have been added, $\mu\le N-j$ and $D\le11nsp+j$, so $R(T_D)\le11nsp+N$.

For $2\le b\le b_0$, with $a_x$, $b_y$ the input bases and superscripts for copies, form the $N$ products
$$
 \sum_{u\in\Omega}\Big(\sum_{i<b}a^{\,i}_{x_i(u)}\Big)\otimes\Big(\sum_{j<b}b^{\,j}_{y_j(u)}\Big)\otimes\Big(\sum_{v<b}c^{\,v}_{\pi_vu}\Big).
$$
For each $i\ne j$ subtract the mixed input block, at cost at most $m_{ij}$ after collecting identical input pairs. For equal inputs $i$ the output in copy $v$ has array $P_iP_v^{-1}C$, by evaluating its row at $\pi_iu$; the desired output is $C$, and every unwanted output lies in $W\otimes Z^v$. Writing these unwanted outputs on inputs $i$ in the basis $F_\nu$ and subtracting their coefficients from the new vectors $f_\nu$ in that copy adjoins all slices of $T_D$ and cancels all unwanted outputs with $bD$ further products. Writing $\mu=\mu(C,\mathcal J')=e+\theta$ with $d(T_D)=D+\theta$, $\theta\ge0$, this gives
$$
 (b-1)e-\Delta_b(T_D)=R(T_D^{\oplus b})-bd(T_D)-e\le N-e-b\theta+\sum_{i\ne j}m_{ij},
$$
which implies (7.1). Padding uses Lemma 22. $\square$

**Lemma 24 (resistance to every allowed correction).** Suppose $\Omega$ is partitioned into $L$ classes of equal size, tagged by $\Z/L$, and $\pi_i$ increases the tag by $z_i\in[0,S]\cap\Z$, with arbitrary bijections inside the classes. Suppose $2S<L$, the $s$ differences $z_i-z_j$ ($i\ne j$) are distinct and nonzero, and for integers $q=e+p$ and $h\ge1$
$$
 (s+1)h\le p,\qquad\mathcal E=hN(1-2S/L)-(s+1)ph-q(2n+h)>0 .
 \tag{7.2}
$$
Then some core $C$ over $K$ has $\mu(C,W)>q$, and $\dim W\le sp$.

*Proof.* Index the relative permutations by the differences $v$, adding the identity for $v=0$, with permutation matrices $Q_v$. Every corrected array is $\sum_vQ_vCH_v$ with $H_0=I_p$. Read the $H_v$ for nonnegative $v$ in decreasing order on successive common kernels starting from $K^p$; the dimension lost at each step is the rank on the current domain, these losses sum to $p$ because the last matrix is $I_p$, and there are at most $s+1$ of them, so for some $v_*$ the rank there is at least $h$. Choose $h$ vectors in that domain with independent images under $H_{v_*}$, as the columns of $U$, and put $A(C)=\sum_vQ_vCD_v$ with $D_v=H_vU$. Then $D_v=0$ above $v_*$ and $D_{v_*}$ has independent columns; the $D_v$ take at most $(s+1)ph$ scalars, including $D_0=U$.

For fixed $D_v$ the linear map $A$ has rank at least $hN(1-2S/L)$: use all $h$ output coordinates at rows with tag $t\in[S,L-1-S]$. In a nonzero relation among these coordinate forms take the smallest tag $t$ with a nonzero coefficient. Inputs at tag $t-v_*$ see only contributions from $v_*$ and that tag among the nonzero coefficients, there is no wraparound in this range, and $Q_{v_*}$ pairs those output rows bijectively with the input rows at tag $t-v_*$. Column independence forces their coefficients to vanish, a contradiction.

If a corrected array has rank at most $q$, its projection is described by $q$ products of lengths $n,n,h$, at most $q(2n+h)$ scalars, and for fixed projected data and $D_v$ at most $Np-hN(1-2S/L)$ free scalars remain in $C$. Over a field of size $f$ each admissible list $D_v$ has a unique highest nonzero block, so the number of bad cores is at most $f^{Np-\mathcal E}<f^{Np}$. Over an infinite field use minors of $A$ and Lemma 12 as in Lemma 19. Finally $W$ is spanned by the columns of the $s$ arrays $P_iP_j^{-1}C$. $\square$

We use the shifts
$$
 z_i=2b_0^2i+i^2,\qquad S=z_{b_0-1}<2b_0^3 .
 \tag{7.3}
$$
For $i>j$ the quotient of $z_i-z_j$ by $2b_0^2$, rounded down, is $i-j$ since $0<i^2-j^2<b_0^2$, and the remainder gives $(i-j)(i+j)$, hence also $i+j$; so the positive differences are distinct, and negative differences follow by symmetry.

*Proof of Theorem 7(1).* Set $b_0=2B$, $m'=10t$ and $M=2^{m'}=B^{10}$. Choose $2B$ binary words of length $m'$ with pairwise Hamming distances at least $3t$: greedily choosing a word removes at most $\sum_{j\le3t}\binom{10t}j\le(10^{10}/(3^37^7))^t$ words (evaluate the binomial expansion at $3/7$), so at least $(2^{10}3^37^7/10^{10})^t>2^{9t/8}\ge2B$ words can be chosen, the strict inequality by taking eighth powers. Take
$$
 a=\Big\lceil\frac{\sqrt{(1+64/B)e}}M\Big\rceil,\quad n=aM,\quad L=a^2,\quad N=n^2,\quad p=8nB^3,\quad h=2nB .
$$
Since $M/\sqrt e\le B^{-2}$,
$$
 (1+64/B)e\le N\le(1+66/B)e,\qquad n\ge B^{12},\quad L\ge B^4 ,
 \tag{7.4}
$$
the upper bound on $N$ by squaring $\sqrt{1+64/B}+B^{-2}$ and using $B\ge256$. Index each input by one coordinate in $[a]$ and one $m'$-bit string, and let $\Omega$ be the whole square. The two $[a]$ coordinates form one tag, by a fixed bijection with $\Z/L$. For $\pi_i$ increase the tag by $z_i$ from (7.3), and swap the corresponding bits of the two strings wherever the $i$th word has a one. When two words differ at a position, the first bit read by one map and the second bit read by the other use the same original bit, so $m_{ij}\le a^22^{2m'-3t}=N/B^3$ for $i\ne j$. Here $s+1\le4B^2$ gives the first condition of (7.2), and $2S/L<32/B$. Dividing the second condition by $h$ and using $n\ge B^{12}$, $(s+2)p/N\le40/B^7$, $q=e+p<N$ and $2n/h=1/B$,
$$
 \mathcal E/h\ge N-e-N(33/B+40/B^7)>0,
$$
since $(N-e)/N\ge64/(B+64)$ by (7.4) and $64B/(B+64)>33+40/B^6$. Lemmas 24 and 23 apply, with $R(T)\le11nsp+N\le(352B^5+1)N<600B^5e$, and (7.1) and (7.4) give
$$
 (b-1)e-\Delta_b(T)\le66e/B+4N/B<73e/B .
$$
Padding gives (2.5). For the particular bound take the largest power of two $B\le e^{1/24}$, so $B>e^{1/24}/2$ and $73e/B<146e^{23/24}$, while $2B>e^{1/24}$ and $600B^5e\le600e^{29/24}$. $\square$

*Proof of Theorem 7(2).* Keep $b_0$ fixed and $s$, $S$ as above. Set $A_0=100(s+S+2)$ and $C_0'=352s+3$. For large $e$ let $u=\min\{e^{1/4},r/(C_0'e)\}\ge A_0$, which holds when $e\ge A_0^4$ and $r\ge A_0C_0'e$. Take a power of two $n=2^{m'}$ with $2\sqrt e\le n<4\sqrt e$ and put
$$
 L=\lceil(1+A_0/u)e/n\rceil,\quad N=nL,\quad p=\lceil nu\rceil,\quad h=\lfloor p/(s+1)\rfloor .
$$
This meets the first condition of (7.2) and gives $2n/h\le4(s+1)/u$ since $p\ge2(s+1)$. For large $e$, $n/16\le L\le n$. Use pairs $(x,y)$ of $m'$-bit strings whose bitwise exclusive-or, read as an integer, is a tag $t\in[0,L-1]$; each tag occurs $n$ times. Choose $b_0$ binary masks of length $m'$ with mutual distances at least $(1/2+\eta)m'-O_{b_0}(1)$ for some $\eta>0$: take $a'$ with $2^{a'}\ge b_0$, index words by distinct $w\in\F_2^{a'}$ and positions by nonzero $v\in\F_2^{a'}$, put $w\cdot v$ at that position, so each pair differs in $2^{a'-1}$ of $2^{a'}-1$ positions, and repeat and truncate to length $m'$. For $\pi_i$, first swap bits according to mask $i$, which preserves the tag, and then take the exclusive-or of the first string with $t\oplus((t+z_i)\bmod L)$; this carries the tag bijectively to the required tag and is invertible within each class. A mixed pair reads only one adjusted first string; before adjustment its image has size at most $2^{2m'-\mathrm{dist}(i,j)}$, and there are $O_{b_0}(m'+1)$ possible adjustment masks: at most $S$ starting tags wrap modulo $L$, and otherwise, writing the tag in high and low parts with a fixed number of low bits of capacity greater than $S$, the low part has boundedly many changes and the high part stays fixed or increases by one, with its exclusive-or change determined by the number of trailing ones. Hence $m_{ij}=O_{b_0}((m'+1)n^{3/2-\eta})=O_{b_0}(n^{3/2})$.

For large $e$ we have $q=e+p\le2e$ and $u^2\le n$, so
$$
 (s+2)p\le32(s+2)e/u,\qquad2SN/L=2Sn\le32Se/u,\qquad2nq/h\le8(s+1)e/u .
$$
Their sum is less than $A_0e/u\le N-e$, which gives (7.2), and $2S<L$ for large $e$. The rank bound of Lemma 23 is at most $352seu+3e\le C_0'eu\le r$. By (7.1) the deficit is at most $A_0e/u+n+O_{b_0}(n^{3/2})=O_{b_0}(e/u)$, and $e/u=\max\{e^{3/4},C_0'e^2/r\}$. Padding and enlarging the constant to cover the rank threshold prove (2.6). $\square$

*Proof of Corollary 8.* The possible savings at excess $e$ are integers in $[0,e]$ by (2.4), so the maximum exists. Theorem 7(2) with $b_0=2$ and $r$ a large multiple of $e^{5/4}$ gives a tensor with $\Delta_2\ge e-O(e^{3/4})$ for every large $e$. For two different tensors with smaller excess $e$, (2.4) still bounds the saving by $e$, and adding one scalar product to one copy turns two copies into two different tensors with the same excesses and saving: by Lemma 22 it raises the rank of that summand and of the sum by one, and it raises every flattening rank of that summand by one. The improved upper bound is [6, Theorem 3.1] and [7, Theorem 9(1)]. $\square$

## 8. Proof map

| Statement | Uses | Section |
|---|---|---|
| Theorem 1, Corollaries 2 and 3 (conditional on (L)) | Lemmas 13, 14, 15, (4.3), Hypothesis (L) | 4 |
| Theorem 4 | (a): Proposition 16, Lemma 17; (b) and second sentence of (c): Lemmas 14 and 15, Hypothesis (L) | 5 |
| Theorem 5 | Proposition 16, Lemmas 17 and 18 | 5 |
| Theorem 6 | Lemmas 11, 12, 19, 20, 21, 22 and (6.1) | 6 |
| Theorem 7, Corollary 8 | Lemmas 11, 12, 20, 21, 22, 23, 24 | 7 |
| Lemma 21 | Lemmas 11 and 20 | 6 |
| Lemmas 19, 24 and 13(a) | Lemma 12 | 3, 6, 7 |

Table: Which statement uses which. Lemmas 20 and 21 are shared by Theorems 6 and 7, and Lemmas 14 and 15 by Theorems 1 and 4.

## 9. Verification

The proofs above are complete without computation. The archive contains eight programs that check finite instances of the identities, counts and constants, and a stress program. They use only the Python standard library and exact integer or rational arithmetic.

*Proof of Computational result 9.* `verify/prescribed_rank_independent.py` expands (6.1) with one formal symbol per core entry for $n=2,\dots,6$ and $80$ and checks that dropping a correction breaks it. `verify/subset_identity.py` expands (4.1) with one formal symbol per input entry for $1\le k\le8$, $0\le p<k$, $h\in\{1,2,3\}$ and checks (3.1) as an integer identity. `verify/subset_independent.py` places every tagged slice in the span of the two lists by exact elimination over $\Q$, $\F_2$, $\F_3$ and $\F_5$. `verify/excess_independent.py` expands the several-orderings sum of Lemma 23 with formal labels on a full $16\times16$ grid and on a truncated grid. $\square$

*Proof of Computational result 10.* `verify/prescribed_rank.py` checks the constants at $n=80$, the cycle structure of $\pi$, the probability bounds at $f=2$ and the inequalities of Section 6 at both ends of each interval of ranks for $n=80,\dots,4080$. `verify/prescribed_rank_independent.py` recomputes the counts by Pascal's rule and forward differences. `verify/excess.py` and `verify/excess_independent.py` check the size conditions of Section 7 for $t\in\{8,9,12,16,22,47\}$ and four values of $e$ each, the 24 fixed-multiplicity choices, and the distinctness of the differences (7.3). $\square$

The programs also test small models of the arguments: binary restrictions of the cyclic operator of Lemma 19 (86,016 cases), ternary cyclic operators (6,561), a binary auxiliary pair for Lemma 20 (4,096 label assignments) with every retraction, all 2,304 binary extensions by one rank-one slice for Lemma 22, leading-shift independence for Lemma 24 (4,096 binary and 144 ternary cases), Gram-determinant losses and quotient inequalities for Proposition 16 (1,332 row systems and 320 determinant systems), 32 exact projector triples for (5.6), and 6,000 box inequalities for Theorem 5. These are tests of the arguments on small cases; they do not replace the proofs.

`verify/stress.py` runs every program under `python3 -O` and checks that each refuses; it applies 34 mutations (6 built-in negative controls and 28 source edits such as a wrong shift, a wrong constant or a dropped correction) and checks that each mutated program fails by assertion; and it checks boundary cases, including that the constant $2$ in (4.2) cannot be lowered to $1.99$, that the two regimes of $F_k$ meet at $z=ky$, and that $g(n)/(310n^2)=\frac1{1240}-\frac{39}{620n}+\frac1{155n^2}$ for every even $80\le n\le20\,000$ (this closed form, valid for every even $n$, shows that the supremum is $1/1240$ and is not attained), with a wrong constant $1/1241$ rejected. To reproduce, unpack the archive and run from its top directory, with Python 3.10 or later and assertions enabled:

    python3 verify/prescribed_rank.py
    python3 verify/prescribed_rank_independent.py
    python3 verify/excess.py
    python3 verify/excess_independent.py
    python3 verify/subset_identity.py
    python3 verify/subset_independent.py
    python3 verify/generic.py
    python3 verify/generic_independent.py
    python3 verify/stress.py

Each program took at most 10 seconds on an Apple M5 Max (single process). The last lines of output are

\begingroup\scriptsize

    Theorem 6 constants: rank 992000, saving 42, joint bound 1983958.
    Exhaustive slice extensions 2304
    24 size checks and the difference sets at two endpoints agree.
    Binary lists 4096
    108 exact tagged maps, 49700 target monomials, integral symmetry identity
    placed 1944 slices in the list span over Q and three prime fields, 4320 symmetry coordinates
    1332 filtered row systems, quotient inequalities, contraction constants
    320 determinant systems, 32 projector triples, 6000 ordered box inequalities
    Rejected 34 mutations (6 built-in controls, 28 source edits).
    Refused -O in all 9 programs; boundary cases and closed form (supremum 1/1240) checked.

\endgroup

The full logs are in `logs/`. No program reads saved results.

## 10. Scope and limits

* Theorem 1, Corollaries 2 and 3, Theorem 4(b) and the second sentence of Theorem 4(c) are conditional on Hypothesis (L), that is on Lee's theorem [8, Theorem 1.1], which has not been refereed; its Lean formalization [12] was not rebuilt by us (Section 2.1). All other results are unconditional.
* All theorems are existence statements or bounds proved on paper. Their proofs have been checked by AI referees and by the author, not by peer review, and are not formalized. The programs test finite cases only.
* Theorem 1 gives, for each finite range $b\le B$, a tensor depending on $B$, $\varepsilon$ and the field. We do not construct one tensor that works for all $b$. The constants $C_0$, $C$ and $C_1$ come from (L) and are not computed.
* Assuming (L), the infimum of $R(T\oplus T)/(2R(T))$ over nonzero tensors lies in $[\frac12,\frac1{\sqrt2}]$; we do not determine it. Without (L), Theorem 6 gives only the upper bound $1-\sup_n g(n)/(310n^2)=1-1/1240$, since at $r=155n^2$ the ratio is at most $1-g/(2r)$ and $g/(310n^2)$ increases to $1/1240$; so unconditionally the infimum lies in $[\frac12,1-\frac1{1240}]$. For different complex three-tensors the value $\frac12$ is approached by Xie's construction [5], and for different four-tensors over every field by Shitov's [10]; we have read both, and neither is refereed. We have not read the manuscript mentioned in [11].
* Theorem 4 assumes algebraically independent entries for the lower bound, and the matching upper bound needs $x\ge k^{10}\binom k{\lfloor\sqrt k\rfloor}$, a sufficient condition only. It is a statement about a generic regime, not about the infimum over all tensors.
* Theorem 6 gives no explicit tensor, does not determine the least rank of a tensor with $R(T\oplus T)<2R(T)$ over a given field, and does not compute $R(T\oplus T)$ exactly. Theorem 7 determines the leading term of the largest saving at excess $e$; the second-order term is between $\Omega(\sqrt e)$ (from [6], [7]) and $O(e^{3/4})$. The ratio $R(T\oplus T)/R(T)$ is a different question, since $R$ can be much larger than $e$.
* The weighted symmetric rank results concern tensors with finite $R_s$; over $\mathbb R$ and $\C$ these correspond to cubic forms under Waring rank.
* The prescribed-rank and excess constructions follow the method of Shitov [2] and use ideas of Siyuan Li [3]; the square-root bound depends on Lee's theorem [8, Theorem 1.1] through Hypothesis (L).
* The programs in `verify/` are original to this paper and released under the MIT license.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work.

## References

\raggedright

1. Lin Chen and Shmuel Friedland. *The tensor rank of tensor product of two three-qubit W states is eight*. 2017. [arXiv:1708.08578v2](https://arxiv.org/abs/1708.08578v2). Equations (4) and (5) on page 3.
2. Yaroslav Shitov. *A counterexample to Strassen's direct sum conjecture*. 2017. [arXiv:1712.08660v1](https://arxiv.org/abs/1712.08660v1). Journal version: *Counterexamples to Strassen's direct sum conjecture*, Acta Mathematica 222 (2019) 363–379, [doi:10.4310/ACTA.2019.v222.n2.a3](https://doi.org/10.4310/ACTA.2019.v222.n2.a3). Theorem numbers above refer to arXiv v1.
3. Siyuan Li. *A counterexample to Strassen's direct sum conjecture over the binary field*. Hexagon preprint 2612.04423v1, December 2026. <https://hexagonmath.org/pdf/2612.04423v1>.
4. Nick Chen. *Is 'weak' Strassen conjecture true?* MathOverflow question 444412. <https://mathoverflow.net/questions/444412>.
5. Jin Xie. Answer to [4], 14 December 2026. <https://mathoverflow.net/a/519681>.
6. Jianze Li. *Upper bounds on the Strassen CP rank gap and symmetric rank gap of third-order tensors*. 2026. [arXiv:2611.04502v1](https://arxiv.org/abs/2611.04502v1).
7. Aditya Reddy Pullagurla. *All-field Strassen rank additivity through excess 4 and rank 8, exact binary rank of $\F_2[x]/(x^4)\times\F_2[x]/(x^4)$, and sharp binary Waring thresholds*. Zenodo, 2026. [doi:10.5281/zenodo.25188925](https://doi.org/10.5281/zenodo.25188925). Not refereed.
8. Keewoo Lee. *Optimal bilinear complexity for thin rectangular matrix multiplication*. 2026. [arXiv:2612.07975v2](https://arxiv.org/abs/2612.07975v2).
9. Filip Rupniewski. *Tensor rank of the direct sum of two copies of $2\times2$ matrix multiplication tensor is 14*. 2022. [arXiv:2209.11040v1](https://arxiv.org/abs/2209.11040v1).
10. Yaroslav Shitov. Answer to [4], 9 December 2026. <https://mathoverflow.net/a/518543>.
11. Jin Xie. *WeakDirectSum* (a later Lean 4 repository, created 15 December 2026, one commit on its main branch, formalizing a different argument from the proof linked in [5]), README at commit 0987a242132d2975d7021c5c48a265b45224520f. <https://github.com/DrJinXIE/WeakDirectSum/blob/0987a242132d2975d7021c5c48a265b45224520f/README.md>.
12. Keewoo Lee. *thin-matmul-lean* (Lean 4 formalization of [8]), commit 631509f6dd76bbe17f6f0dda8bb62906bea3491f. <https://github.com/keewoolee/thin-matmul-lean>.
