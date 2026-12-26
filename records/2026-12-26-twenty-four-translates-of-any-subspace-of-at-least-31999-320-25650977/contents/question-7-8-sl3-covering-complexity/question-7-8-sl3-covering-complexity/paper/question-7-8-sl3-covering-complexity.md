---
title: "Twenty-four translates of any subspace of at least 31999/32000 of the full dimension span each irreducible $\\mathrm{SL}_3(\\mathbb{C})$ representation"
title-meta: "Twenty-four translates of any subspace of at least 31999/32000 of the full dimension span each irreducible SL₃(ℂ) representation"
subtitle: "A positive answer to Question 7.8 of Jezernik and Špenko, with covering complexity below 273 for every irreducible module $V(a,b)$"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "26 December 2026 · Preprint, not peer reviewed"
geometry: margin=0.9in
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype}
  - \setlength{\emergencystretch}{4em}
  - \sloppy
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.25}}
  - \let\origtextunderscore\textunderscore
  - \renewcommand{\textunderscore}{\origtextunderscore\allowbreak}
---

## Abstract

Let $G=\mathrm{SL}_3(\mathbb C)$ act on its irreducible module $V=V(a,b)$ of highest weight $a\omega_1+b\omega_2$, and let $d(V,U)$ be the least number of $G$-translates of a nonzero linear subspace $U\le V$ whose sum is $V$. We prove that for all integers $a,b\ge0$ every subspace with $\dim U\ge\frac{31999}{32000}\dim V$ satisfies $d(V,U)\le 24$, and that for subspaces stable under the upper triangular group one list of 24 translates, independent of the subspace, works. With the reduction of Jezernik and Špenko (arXiv:2609.03882v1, Proposition 7.1 and Lemma 7.2) this gives covering complexity $C(V(a,b))<273$ for every pair $(a,b)$. It answers their Question 7.8 positively, with $\theta=31999/32000$ and $C_0=24$. Their Theorem 7.6 and the paragraph after its proof [JŠ26, p. 29] give the better bound $C<16$ for the symmetric powers $V(k,0)$ and their duals; here both coefficients $a,b$ may grow at unrelated rates. The method: in a polynomial chart two commuting raising operators act as multiplications, and the dimension of a small Borel-stable subspace bounds the number of nonzero Taylor coefficients of a binary polynomial at two points. Intersecting the six coordinate orders leaves two cases, excluded by Hermite interpolation on binary forms and by a sum of squares over four mutually unbiased bases of $\mathbb C^3$. The proof is on paper. Three standard-library Python scripts check finite identities and exact arithmetic used in the proof; they do not check the proof. Preprint, not peer reviewed.

## Introduction

**The question.** Let a group $H$ act linearly on a finite-dimensional complex vector space $V$. Jezernik and Špenko [JŠ26] call the least number of translates of a nonzero subspace $U\le V$ whose sum is $V$ the group-additive diameter $\operatorname{diam}^H_+(V,U)$; below we write $d(V,U)$ for $H=\mathrm{SL}_3(\mathbb C)$. Counting dimensions, $d(V,U)\ge\lceil\dim V/\dim U\rceil$. For irreducible $V$, [JŠ26, Definition 3.6] defines the covering complexity
$$C(V)=\max_{0\ne U\le V}\frac{\operatorname{diam}^H_+(V,U)}{\lceil\dim V/\dim U\rceil}.$$
[JŠ26, Proposition 7.1] reduces a bound on $C(V)$ to large subspaces: if $\dim W\ge\theta\dim V$ implies $\operatorname{diam}^H_+(V,W)\le C_0$ for every nonzero $W\le V$, with $0\le\theta<1$ and $C_0\ge1$, then $C(V)\le C_0\max\{1,\ln\frac{1}{1-\theta}+\theta\}$. By [JŠ26, Lemma 7.2] this hypothesis needs to be checked only on subspaces stable under a Borel subgroup. [JŠ26, Theorem 7.6] proves $C(\mathrm{Sym}^k\mathbb C^3)<16$ for every $k\ge1$ (with $\theta=2/3$, $C_0=9$), and the outer automorphism gives the same bound for $V(0,k)$ [JŠ26, p. 29]. In [JŠ26, §7.4] the authors write that they could not extend the argument to the other irreducible modules $V(a,b)$, and their Question 7.8 [JŠ26, p. 29] asks: are there $\theta<1$ and $C_0$ such that for every pair $(a,b)$ and every Borel-stable subspace $W_0\le V(a,b)$ with $\dim W_0\ge\theta\dim V(a,b)$ one has $\operatorname{diam}^{\mathrm{SL}_3(\mathbb C)}_+(V(a,b),W_0)\le C_0$? Question 7.9 [JŠ26, p. 29] asks whether $C(V)$ is bounded over all irreducible rational representations of every connected reductive group $G$, and whether $\max(1,\dim G/B)$ is a bound.

**What is proved here.** Theorem 1 (§1) answers Question 7.8 positively with $\theta=31999/32000$ and $C_0=24$, and gives $C(V(a,b))<273$ for all $a,b\ge0$. Figure 1 shows the weights involved in the two cases of the proof, and Table 1 places the result among the known ones.

**What is not claimed.** We make no claim that $24$, $31999/32000$ or $273$ is best possible; the bound $C<16$ of [JŠ26, Theorem 7.6] for the symmetric powers is better than ours on that family. The proof is not formalized. For $G=\mathrm{SL}_3(\mathbb C)$, Theorem 1 contains the boundedness asked in the first sentence of Question 7.9; the proposed bound $\max(1,\dim G/B)$, which equals 3 for $\mathrm{SL}_3$, and all other groups are not addressed. No claim of priority is made.

**Earlier work.** The diameters were introduced in [JŠ25], which shows among other things that every irreducible representation of $\mathrm{SL}_2(\mathbb C)$ has optimal additive diameters and studies the conjugation representation of $\mathrm{SL}_n(\mathbb C)$. Ingrosso [Ing26] corrects Proposition 5.3 of the first arXiv version of [JŠ25] and proves $\operatorname{diam}^G_+(V,U)\le\operatorname{diam}^{\mathfrak g}_+(V,U)$ for complex algebraic groups. Inequality (3) of §3 is related to the uniqueness of sparsest shifts of polynomials, a theorem of Lakshman and Saunders that Giesbrecht and Roche quote as [GR10, Fact 2.2] with counts of nonzero nonconstant terms; we need a count of all terms at two centres and prove it directly. The nonvanishing of admissible Pascal minors used in §3 is formalized in Google DeepMind's `formal-papers` repository [GDM], and the Fourier and first phase matrices of §7 appear in OpenAI's `math` repository [OAI] (links at the points of use). We claim no novelty for Pascal minors, the two-centre inequality, Hermite interpolation or the mutually unbiased bases.

**Search.** We found no earlier answer to Question 7.8. We searched on 26 December 2026: arXiv (the question's label, "additive diameter", "covering complexity", both authors), OpenAlex with works citing [JŠ26] and [JŠ25] and later works of their first author, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub code, issues and pull requests, and the public formal-mathematics repositories of OpenAI, Google DeepMind and Anthropic. On that date the one work citing [JŠ26] indexed by OpenAlex was [Ing26]; a public GitHub repository treats a case of Question 8.5 of [JŠ26] (monomial diameters in the Lie algebra), a different question. Index coverage limits what such a search can show; this is not a claim of priority.

![Computed weights (exact integer vectors $\lambda=\alpha-\beta$ over all monomials $x^\alpha y^\beta$ of bidegree $(a,b)$) of $V(20,8)$ (left) and $V(20,18)$ (right), in orthonormal coordinates on the plane $\lambda_1+\lambda_2+\lambda_3=a-b$. The three lines $\lambda_i=a/20$ bound the "high coordinate" half-planes of §5. Left: when $a-b\ge3a/20$ every weight has a high coordinate, the case of §6. Right: when $a-b<3a/20$, inequality (7) of §7 confines every weight of the intersection $K$ to the bold hexagon $|\lambda_i|\le4a/20$ (black squares). The regions are drawn exactly from the inequalities; the figure does not show $K$ itself, which the proof shows is zero.](figures/fig1_weights.pdf){width=92%}

| Source | Modules | Large subspaces ($\theta$, $C_0$) | Covering complexity |
|:----------|:-----------|:-----------|:--------------|
| [JŠ26, Theorem 7.6 and p. 29] | $\mathrm{Sym}^k\mathbb C^3=V(k,0)$ and $V(0,k)$, $k\ge1$ | $2/3$, $9$ | $C<16$; at least $2(k+1)/(k+3)$ [JŠ26, p. 29] |
| [JŠ26, Question 7.8] | all $V(a,b)$ | asks for some $\theta<1$ and $C_0$ (Borel-stable) | — |
| This paper, Theorem 1 | all $V(a,b)$, $a,b\ge0$ | $31999/32000$, $24$ (all subspaces) | $C<273$ |
| [JŠ26, Question 7.9] | every connected reductive $G$ | — | bounded? at most $\max(1,\dim G/B)$? Open; bound 3 for $\mathrm{SL}_3$ not reached here |

: Known bounds on covering complexity for $\mathrm{SL}_3(\mathbb C)$ and the questions of [JŠ26, §7.4]. $C_0$ bounds the number of translates needed for subspaces of dimension at least $\theta\dim V$.

**Plan of the proof.** Table 2 lists the statements of §§1–8 and how they depend on each other.

| Statement | Section | Content | Uses |
|:-----------|:----|:--------------------|:-----------|
| Proposition 1 | §1 | small Borel-stable $W$: 24 fixed unitary translates meet in $0$; duality gives Theorem 1 for large $B$-stable $U$ | Lemmas 4–6, §8 |
| Lemma 1 (Chart lemma) | §2 | $\Phi_p$ is an isomorphism preserving the order of divisibility by $L$ | formulas (1), (2) |
| Lemma 2 (Two-point count) | §3 | $r+s\ge t+2$ for nonzero coefficients at $0$ and at $1$ | Pascal minors |
| Lemma 3 (Dimension count) | §4 | $\dim W\ge r\binom{A+2}{2}$, hence (5) | Lemmas 1, 2; formula (4) |
| Lemma 4 (One high coordinate) | §5 | weight vectors of $K=\bigcap_\sigma\sigma W$: at most one high coordinate, divisibility by $y_i^{b-t}$ and $x_i^{a-h}$ | Lemmas 1, 3; inequality (6) |
| Lemma 5 (Degrees far apart) | §6 | $a-b\ge3a/20$: $K\cap gK=0$ | Lemma 4; Hermite interpolation |
| Lemma 6 (Degrees close together) | §7 | $a-b<3a/20$: $\bigcap_{g\in\mathcal B}gK=0$ | Lemma 4; inequality (7); Casimir operator |
| Theorem 1 | §8 | 24 translates; $C(V)<273$ | Proposition 1; [JŠ26, Proposition 7.1, Lemma 7.2] |

: Statements of the proof (§§1–8) and their dependencies.

The sections below are the proof. Notation is fixed in §1.

## 1. Mixed tensors and a small subspace

Let $G=\mathrm{SL}_3(\mathbb C)$, let $V(a,b)$ be the irreducible module of highest weight $a\omega_1+b\omega_2$, and let $d(V,U)$ be the least number of $G$-translates of a nonzero linear subspace $U$ whose sum is $V$. Write
$$
 C(V)=\max_{0\ne U\le V}
 \frac{d(V,U)}{\lceil\dim V/\dim U\rceil}.
$$

**Theorem 1.** For every $a,b\in\mathbb Z_{\ge0}$, putting $V=V(a,b)$ and $N=\dim V$, we have
$$
 \dim U\ge\frac{31999}{32000}N
 \quad\Longrightarrow\quad d(V,U)\le24,
 \qquad C(V)<273.
$$
For $U$ stable under the upper triangular group the 24 translates can be chosen independently of $U$.

This answers Question 7.8 of [JŠ26, p. 29]. Their Theorem 7.6 gives the better bound $C<16$ on the pure symmetric powers. Here the two highest weight coefficients can grow at unrelated rates. We make no claim that the constants are best possible.

Use the ring
$$
 R=\mathbb C[x_1,x_2,x_3,y_1,y_2,y_3]/(x_1y_1+x_2y_2+x_3y_3)
$$
with $x_i$ the standard basis, $y_i$ the dual basis, and take the piece $R_{a,b}$ homogeneous of degrees $a,b$ respectively. The relation is irreducible by primitivity and linearity in the $x$ variables. Thus $R$ is a domain. Each $y_i$ generates a prime ideal by the same argument with two pairs left, and no $y_i$ divides another $y_j$ for $j\ne i$. The monomials avoiding $x_3y_3$ form a basis by division with this leading monomial. Subtraction of the multiples of the relation gives
$$
 N=\binom{a+2}{2}\binom{b+2}{2}-\binom{a+1}{2}\binom{b+1}{2}
  =\tfrac12(a+1)(b+1)(a+b+2).
$$
A monomial has diagonal weight $\lambda_i=\deg_{x_i}-\deg_{y_i}$. These three integers are determined by the restricted weight because they sum to $a-b$.

The infinitesimal action of a matrix unit above the diagonal is
$$
 E_{ij}=x_i\partial_{x_j}-y_j\partial_{y_i},\qquad i<j.
$$
The upper unipotent fixed line is spanned by $x_1^ay_3^b$. In fact, at any point of the incidence hypersurface where $x_1y_3\ne0$, the substitutions for $E_{12},E_{23},E_{13}$ successively clear $x_2,y_2,x_3$, preserving the previous zeros. The relation then clears $y_1$. Invariance and homogeneity determine a polynomial there, hence everywhere. Every nonzero submodule contains a weight vector of lexicographically maximal weight, fixed by the upper unipotents. The representation is completely reducible since the tensor inner product gives a unitary action of $\mathrm{SU}_3$ on the quotient and the complexification of its Lie algebra is $\mathfrak{sl}_3$. Consequently this unique fixed line proves irreducibility, and its weight identifies the module with $V(a,b)$. The induced product also gives $\rho(g)^*=\rho(g^*)$ for the representation $\rho$ on the quotient, as this holds on both tensor factors and the relation space is invariant under both operators.

Let $B$ be upper triangular, and put $\delta=1/32000$.

**Proposition 1 (Small Borel-stable subspaces).** If $W$ is $B$-stable and $\dim W\le\delta N$, then 24 fixed unitary translates of $W$ have zero intersection.

Proposition 1 is proved in §§2–8. For a large $B$-stable $U$ take $W=w_0U^\perp$, with $w_0$ a unitary reversal of the coordinates. Indeed $U^\perp$ is lower triangular stable by the adjoint formula. Taking orthogonal complements then gives the required sum of translates of $U$. Permutations and other unitary matrices here and below are multiplied by unit scalars to have determinant one. This changes their actions on subspaces by no more than a scalar on the vectors.

We can assume $a\ge b$. Swapping the two variable families and reversing the indices exchanges $a,b$ and intertwines the action with $g\mapsto w_0g^{-T}w_0^{-1}$, preserving both $B$ and the unitary group. If $a=0$ then $N=1$ and the small space is zero. In what follows $a>0$.

## 2. Two raising operators as multiplications

Fix $0\le p\le a$. The space with third weight coordinate $A=a-p$ consists precisely of the normal forms
$$
 x_3^{a-p}P(x_1,x_2,y_1,y_2),\qquad \deg P=(p,b).
$$
Use an auxiliary pair $u_1,u_2$ and the linear map
$$
 \Phi_p\big(u_1^i u_2^{p-i} f(y_1,y_2)\big)
    = E_{13}^i E_{23}^{p-i}(x_3^a f(y_1,y_2)),\qquad \deg f=b.
$$
The two operators commute. Up to the limit $p=a$, multiplication by $u_i$ corresponds exactly to $E_{i3}$ in the next space. Changes of the first two coordinates act equivariantly on $u$ as on $x$ and on $y$ by the dual action. This follows by conjugating the column of matrix units and acting on the starting vector $x_3^af$. In particular $E_{12}$ on the source is $u_1\partial_{u_2}-y_2\partial_{y_1}$.

**Lemma 1 (Chart lemma).** The map $\Phi_p$ is an isomorphism. Identifying $u$ with $(x_1,x_2)$ on the source, the largest power of $L=x_1y_1+x_2y_2$ dividing any nonzero input equals the largest power dividing its normal coefficient $P$.

Write $D=\partial_{x_1}\partial_{y_1}+\partial_{x_2}\partial_{y_2}$, and $(m)_j=m(m-1)\cdots(m-j+1)$, with $(m)_0=1$. The coefficient $P$ of $\Phi_p(F)$ is
$$
 P=\sum_{j=0}^{\min(p,b)} \frac{(a)_{p-j}}{j!}L^jD^j F. \tag{1}
$$
Indeed the joint exponential on $x_3^af$ gives
$$
 (x_3+t_1x_1+t_2x_2)^a f(y_1-t_1y_3,y_2-t_2y_3).
$$
Extract $t_1^it_2^{p-i}$ and multiply by $i!(p-i)!$. Taking $j$ derivatives of $f$ uses $(-y_3)^j$, paired with $x_3^j$ to give $L^j$. For $h$ of these derivatives in direction 1 the factor from the two input exponents is $(i)_h(p-i)_{j-h}/(h!(j-h)!)$. This gives (1).

For $L^qH$ of bidegree $(p,b)$, the product rule gives
$$
 D(L^qH)=L^qDH+q(p+b-q+1)L^{q-1}H
$$
with the second term absent at $q=0$. Hence (1) preserves the filtration by $L$-divisibility, and on the quotient for order $q$ acts by the scalar
$$
 \sum_{j=0}^{q}\frac{(a)_{p-j}(q)_j(p+b-q+1)_j}{j!}.
 \tag{2}
$$
For $j\le q$ only the terms reducing the order on every differentiation can contribute, and for $j>q$ the external power $L^j$ suffices. The scalar is positive, already by $j=0$ and $p\le a$. This proves the lemma by the finite filtration.

## 3. Counting nonzero coefficients at two points

**Lemma 2 (Two-point count).** A complex polynomial $f$ of degree $t\ge0$ has $r$ nonzero coefficients in the powers of $X$ and $s$ in the powers of $1-X$. Then
$$
 r+s\ge t+2. \tag{3}
$$

Suppose $r+s\le t+1$. Let $d_1<\dots<d_r=t$ be its support at zero and choose $r$ missing exponents $e_1<\dots<e_r$ at one from $0,\ldots,t$. The coefficients $c_{d_j}$ satisfy $\sum_j\binom{d_j}{e_i}c_{d_j}=0$ for each $i$, after removing a row sign. Take $h$ to be the last index with $e_h>d_h$, or zero if none. Since $h<r$, the rows $i>h$ see only columns $j>h$, and this last square submatrix is nonsingular because $e_i\le d_i$ on the suffix. This would force $c_t=0$.

The nonsingularity used here is exactly the transpose of the admissible Pascal minor in Google DeepMind's `formal-papers` repository, theorem `Matrix.det_submatrix_lowerPascal_ne_zero` in [PaperLib/Analysis/TotalPositivity/PascalMatrix.lean, lines 758–777, commit a83cc06f](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Analysis/TotalPositivity/PascalMatrix.lean#L758-L777), with both index lists strictly increasing, matrix size $t+1$ and field $\mathbb C$. For completeness, the entry $\binom{d_i}{e_j}$ counts paths from $(-d_i,0)$ to $(0,e_j)$ with steps east or northeast. In the determinant, families meeting at a vertex cancel by swapping two tails at the first meeting in increasing horizontal position, breaking ties by height and source indices. A disjoint family must preserve order, since the path from farther left must be strictly above the other at their first common horizontal position and cannot cross without meeting. The ordered paths taking their northeast steps first have heights $\min(e_i,x+d_i)$ on the common range, strictly increasing with $i$. Hence at least one disjoint family contributes and all survivors have positive sign.

## 4. A weight in two orders costs dimension

**Lemma 3 (Dimension count).** Let $v=\Phi_p(F)$ be a nonzero weight vector in the $B$-stable subspace $W$ with $\lambda_3=A\ge0$, and let $r$, $s$ and $t$ be defined from $F$ by (4) below. Then $\dim W\ge r\binom{A+2}{2}$, and if the swap of $v$ is also in $W$, inequality (5) holds.

Let $v=\Phi_p(F)$ be a nonzero weight vector in $W$ with $\lambda_3=A\ge0$. In the source use $L=u_1y_1+u_2y_2$ and set $q=\operatorname{ord}_L F$. Over $K_0=\mathbb C(u_1,u_2)$ take $L,y_2$ as coordinates in the $y$ variables. By the weight and bidegree, the expansion is
$$
 F=\sum_{j=0}^b c_j u_1^{\lambda_1}u_2^{\lambda_2+j}L^{b-j}y_2^j
   = u_1^{\lambda_1}u_2^{\lambda_2}L^b f(X),
 \qquad X=u_2y_2/L,\quad f(X)=\sum_jc_jX^j. \tag{4}
$$
Indeed one substitutes $y_1=(L-u_2y_2)/u_1$, and each resulting coefficient of $L^{b-j}y_2^j$ has $u_1$-exponent $\lambda_1=p-b-\lambda_2$ since $L,y_2$ both have first weight coordinate zero. The $u_2$-exponent is $\lambda_2+j$. The last expression is an identity of rational functions. Since $L$ is prime and divides no nonzero polynomial in $u$ alone, localization leaves its order unchanged. Thus $t=\deg f=b-q$. Switching indices 1 and 2 takes $X$ to $1-X$ and switches the prefactors.

For the $r$ nonzero terms at zero, the first $r$ vectors
$$
 F,\ E_{12}F,\ \ldots,\ E_{12}^{r-1}F
$$
are linearly independent over $K_0$ in $K_0[L,y_2]_b$. In these coordinates $E_{12}=u_1\partial_{u_2}$ with $L,y_2,u_1$ fixed. After removing nonzero column factors and row factors $(u_1/u_2)^m$, the coefficient matrix is $((\lambda_2+j)_m)_{0\le m<r,\ c_j\ne0}$. Its determinant is a Vandermonde determinant at distinct integers, since the falling factorials are monic of successive degrees.

Multiply these $r$ vectors by every $u_1^i u_2^j$ with $i+j\le A$. Their images under $\Phi_{p+i+j}$ belong to $W$ by stability under the three upper root operators. They are linearly independent over $\mathbb C$. Different total degrees have different third weight coordinates, and at each degree a relation would pull back through the chart lemma to a relation over $K_0$, with polynomial coefficients whose individual monomials must then have zero coefficients. We have proved
$$
 \dim W\ge r\binom{A+2}{2}.
$$
If the swap of $v$ is also in $W$, the same estimate holds with $s$ in place of $r$. Therefore
$$
 t+2\le\frac{2\dim W}{\binom{A+2}{2}}. \tag{5}
$$

## 5. Intersect the six coordinate orders

Put $K=\bigcap_{\sigma\in S_3}\sigma W$. This intersection is stable under the diagonal torus and permutations. It splits into weight spaces, and each vector of $K$ remains in $W$ in all six coordinate orders.

Call a coordinate high if $\lambda_i\ge a/20$.

**Lemma 4 (One high coordinate).** Let $W$ be as in Proposition 1. A nonzero weight vector $v\in K$ has at most one high coordinate. If $\lambda_i$ is high, then (6) holds, the other two coordinates are at least $-t$, and $v$ has a representative divisible by $y_i^{b-t}$ and by $x_i^{a-h}$, where $h=\lfloor 3a/20\rfloor-1$; in particular no such vector exists if $h<0$ or if (6) admits no $t\ge0$.

For a nonzero weight vector $v\in K$ with a high coordinate, move that coordinate to position 3. In particular $A=\lambda_i\le a$ and $p=a-A$ is in the chart. Both orders of the other two coordinates are in $W$. By (5),
$$
 t+2\le 2\delta \frac{(a+1)(b+1)(a+b+2)}{(A+1)(A+2)}
 \le1600\delta(b+1)=\frac{b+1}{20}. \tag{6}
$$
Here $(a+1)/(A+1)\le20$ and $(a+b+2)/(A+2)\le40$. In particular $t<b/20-1$. If this is impossible there is no such vector.

The chart lemma implies that the normal coefficient is divisible by $L^{b-t}$. Replace this factor by $(-x_i y_i)^{b-t}$ using the relation in the original order. This gives a representative of $v$ divisible by $y_i^{b-t}$, with just $t$ further units of $y$-degree. We can and do take this representative of pure weight since $L$ is weight zero. Hence each other coordinate is at least $-t$.

There is at most one high coordinate. Otherwise the two resulting divisibilities by distinct prime elements $y_i,y_j$ in $R$ would force divisibility by their product with the prescribed powers. The resulting $y$-degree exceeds $b$, impossible for $v\ne0$. In the representative just obtained the sum of the two other $x$-exponents in any monomial is therefore less than
$$
 2a/20+t<3a/20-1.
$$
With $h=\lfloor 3a/20\rfloor-1$, this means the vector has a representative divisible by $x_i^{a-h}$. A negative $h$ excludes such a vector altogether.

## 6. Degrees far apart

**Lemma 5 (Degrees far apart).** If $a-b\ge3a/20$ and $g$ is the normalized three-dimensional Fourier matrix, adjusted to determinant one, then $K\cap gK=0$.

Suppose $a-b\ge3a/20$. Some coordinate of every weight is high by its sum. Thus $K$ is represented by sums of three spaces of polynomials, the $i$th divisible by $x_i^{a-h}$. If $h<0$ we are finished. Otherwise take $g$ to be the normalized three-dimensional Fourier matrix, adjusted to determinant one. The three $x_i$ and their three images under $g$ are six pairwise nonproportional forms.

We claim $K\cap gK=0$. Equate the two representatives of a vector in this intersection on the incidence hypersurface. Fix a generic value of $y$ and restrict $x$ to the plane $y\cdot x=0$. The six forms are still nonzero and pairwise nonproportional on that plane. It suffices to exclude from $y$ the spans of all pairs of their coefficient vectors. In two coordinates $X,Y$ on the plane the forms, after rescaling, can be written $X+t_iY$ with distinct finite $t_i$.

The six spaces $(X+t_iY)^{a-h}\mathbb C[X,Y]_h$ are in direct sum. Each is spanned by the derivatives in $t$ of $(X+tY)^a$ of orders $0,\ldots,h$ at $t_i$. Applying linear functionals to $(X+tY)^a$ gives all polynomials of degree at most $a$ in $t$. The six lists of derivatives can be prescribed independently by polynomial remainders modulo the coprime powers $(t-t_i)^{h+1}$, because
$$
 6(h+1)=6\lfloor 3a/20\rfloor\le 9a/10\le a+1.
$$
Thus both representatives vanish on each such plane. The points used form a dense open subset of the irreducible incidence hypersurface, so the class in $R$ is zero.

## 7. Degrees close together

**Lemma 6 (Degrees close together).** If $a-b<3a/20$ and $\mathcal B$ is the set of four unitary matrices defined below, then $\bigcap_{g\in\mathcal B}gK=0$.

Suppose $a-b<3a/20$. Each weight occurring in $K$ satisfies
$$
 |\lambda_i|\le4a/20\qquad (1\le i\le3). \tag{7}
$$
With no high coordinate each is greater than $-2a/20$ by the nonnegative sum. With a high coordinate the other two are at least $-t$ and less than $a/20$. Their sum is at least $-t$ as their **combined** $y$-degree is at most $t$ in the representative from §5. The high coordinate is at most $a-b+t<4a/20$.

Let $\omega=\exp(2\pi i/3)$. Take the four unitary bases given by the columns of
$$
 \mathcal B=\{I,B_0,B_1,B_2\},\qquad
 (B_s)_{ij}=3^{-1/2}\omega^{si^2+ij},\quad i,j\in\{0,1,2\}.
$$
As before we adjust determinants. The Fourier and first phase matrices occur as the normalizations of `H3`, `G3` in OpenAI's `math` repository, [lean/OAI/Analysis/MutuallyUnbiased/Bases/SmallMatrices.lean, lines 14–26, commit 25d68c07](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/MutuallyUnbiased/Bases/SmallMatrices.lean#L14-L26). We include the second phase and check the entire family here. Orthogonality within a basis follows by the geometric sum. Between two distinct bases all squared overlaps are $1/3$. For the non-coordinate pairs use
$$
 \left|\sum_{i\bmod3}\omega^{ci^2+di}\right|^2
 =\sum_{h\bmod3}\omega^{ch^2+dh}\sum_{j\bmod3}\omega^{2chj}=3
 \qquad(c\ne0\bmod3).
$$

Use the real space of traceless Hermitian $3$ by $3$ matrices with product $\operatorname{tr}(H H')$. The four planes of traceless diagonal matrices in these four bases are mutually orthogonal since the trace product of two rank-one coordinate projectors from distinct bases is $1/3$. Their dimensions sum to eight, the full dimension.

Take an orthonormal pair from each plane. For a unit vector $z$ in $\bigcap_{g\in\mathcal B}gK$, each pair contributes at most $3(4a/20)^2$ to the sum of $\|d\rho(H)z\|^2$. Indeed conjugate to the standard diagonal plane by $g^{-1}$ and decompose $\rho(g)^{-1}z\in K$ into orthogonal weights. The contribution at a weight is its squared length after projecting to the trace-zero plane, bounded by (7), weighted by the squared norm of that component.

On the other hand, for any trace-orthonormal basis of all eight matrices the sum of $d\rho(H)^2$ is independent of the basis by real orthogonality. It commutes with $\mathrm{SU}_3$ by conjugation and hence is scalar by irreducibility. Each $d\rho(H)$ is self-adjoint, so the total on a unit vector is this scalar. Evaluate on a normalized highest vector and keep just the standard diagonal pair to bound the scalar below by
$$
 a^2+b^2-(a-b)^2/3=\tfrac23(a^2+ab+b^2)\ge\tfrac23a^2.
$$
This contradicts the upper bound $12(4a/20)^2=12a^2/25$ for $a>0$. This proves the intersection is zero.

## 8. Uniformity and arbitrary subspaces

The four bases include both changes used in §6. In all cases the intersection of the 24 spaces $g\sigma W$ is zero. Section 1 now gives the spanning assertion for large $B$-stable subspaces. Conjugacy of Borel subgroups handles every choice of Borel.

[JŠ26, Lemma 7.2 and Proposition 7.1, pp. 25–26] apply because $G$ is connected complex reductive and $V$ is rational and irreducible. Their lemma degenerates any subspace to a Borel-stable one of the same dimension and at least the original diameter. Their proposition therefore gives
$$
 C(V)\le24\max\{1,\ln(32000)+31999/32000\}<273.
$$
For the strict numerical bound, $\sum_{j=0}^{30}(83/8)^j/j!>32000$, so $\ln(32000)<83/8$. This completes the proof.

## Verification

The proof above is complete on paper; the computer checks below support it and do not replace it. The archive's `verify/` folder holds three Python scripts that use only the standard library and exact integer or rational arithmetic. Each script refuses to run under `python3 -O`, which would remove its assertions, and prints its final line only after all its assertions hold.

- `check.py` applies the operators $E_{13}$, $E_{23}$ to integral polynomials after each reduction by the relation and checks by long division that the image of each basis element of order $q$ has order exactly $q$ with the scalar (2) on the leading class (Lemma 1), for $0\le p\le a\le8$, $0\le b\le6$ (4620 images; the option `--base` runs the 20 images with $b=0$).
- `independent.py` works with coefficients of finite shears in the full six-variable ring and exact rational elimination. It checks invertibility of the charts $\Phi_p$ for $0\le p\le a\le7$, $0\le b\le5$ (216 cases), the scalar value of the operator of §7 on 1911 basis monomials, the Pascal systems behind (3) through degree eight (33098 cases), and the dimension count of Lemma 3 on 784 families.
- `stress.py` expands the corrected formula (4) back into monomials and compares it and its derivatives with the root action ($0\le p,b\le9$, 15104 expansions), checks the 81 squared overlaps of §7, the independence of the jet lists of §6 modulo the prime 1009 (348 rows), the integer roundings of §§5–7 for 125777 pairs $(a,b)$, and the numerical inequalities of §§5–8 in exact rational arithmetic.

Five deliberately false variants are rejected: the `--mutate` runs of `check.py` (dropping the $y$-part of the operator) and `independent.py` (a corrupted Pascal system), and inside `stress.py` a wrong exponent in (4), a repeated phase in $\mathcal B$ and a repeated interpolation node. `stress.py` also confirms that all three scripts refuse `-O`.

Commands, run inside `verify/` with Python 3.9 or later:

```
python3 -B check.py --base && python3 -B check.py
python3 -B independent.py
python3 -B stress.py
```

Expected final lines:

- “all assertions held: 20 integral basis images, order and diagonal action”
- “all assertions held: 4620 integral basis images, order and diagonal action”
- “all assertions held: 33098 Taylor support systems, 216 root charts, 1911 Casimir columns, 784 orbit tests”
- “all assertions held: 81 overlaps, 348 jet rows, 125777 degree pairs, 106974 with an admissible high vector, 15104 Laurent expansions; 5 mutations rejected, 3 optimization refusals”

Runtime: under 10 seconds per script and under 30 seconds in total on Apple Silicon (Python 3.15.3, single thread; observed 0.02 to 0.9 s per script and under 2 s in total, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

The scripts test finite ranges of $a$, $b$ and $p$; no step of the proof is inferred from them. They do not check the prose of §§1–8, the representation-theoretic facts in §1, or the cited results of [JŠ26].

## Scope and limits

- The proof is on paper only. It was checked in an internal review, which is not peer review, and is not formalized in Lean or any other proof assistant.
- Theorem 1 uses [JŠ26, Proposition 7.1 and Lemma 7.2] as stated in arXiv:2609.03882v1 (read in that version, pp. 25–26); Question 7.8 and Theorem 7.6 are cited from the same version (pp. 28–29).
- The two repository links in §§3 and 7 credit where the Pascal minor theorem and the matrices `H3`, `G3` appear; the proof does not depend on them. We read the cited lines at the stated commits (Google DeepMind `formal-papers` at `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, OpenAI `math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`) and did not build either repository.
- The constants $\delta=1/32000$, $24$ and $273$ come from the proof and are not optimized. The symmetric powers have the better bound $C<16$ [JŠ26, Theorem 7.6].
- Only $\mathrm{SL}_3(\mathbb C)$ is treated. The bound $\max(1,\dim G/B)$ proposed in [JŠ26, Question 7.9] is not addressed.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

[GR10] M. Giesbrecht and D. S. Roche, *Interpolation of shifted-lacunary polynomials*, Computational Complexity 19 (2010), no. 3, 333–354, doi:10.1007/s00037-010-0294-0; arXiv:0810.5685v6.

[Ing26] E. Ingrosso, *A Note on Additive Diameter*, arXiv:2609.06023v1 (2026).

[JŠ25] U. Jezernik and Š. Špenko, *Additive diameters of group representations*, arXiv:2504.07573v2 (v1 2025, v2 2026).

[JŠ26] U. Jezernik and Š. Špenko, *Additive diameters and covering complexity of irreducible representations*, arXiv:2609.03882v1 (3 September 2026).

[GDM] Google DeepMind, `formal-papers`, file `PaperLib/Analysis/TotalPositivity/PascalMatrix.lean` at commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, https://github.com/google-deepmind/formal-papers.

[OAI] OpenAI, `math`, file `lean/OAI/Analysis/MutuallyUnbiased/Bases/SmallMatrices.lean` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, https://github.com/openai/math.
