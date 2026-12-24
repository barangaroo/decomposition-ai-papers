---
title: "A disjoint power can leave both border ranks unchanged in every order at least four (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "14 December 2026 · DOI 10.5281/zenodo.25573116 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Q}{\mathbb Q}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\bs}{\underline{\mathrm R}_{\mathrm s}}
 - \newcommand{\rk}{\mathrm R}
 - \newcommand{\srk}{\mathrm R_{\mathrm s}}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\diag}{\operatorname{diag}}
 - \newcommand{\one}{\mathbf 1}
 - \newcommand{\Sym}{\operatorname{Sym}}
 - \newcommand{\bk}{\mathcal K}
 - \newcommand{\cD}{\mathcal D}
 - \newcommand{\cU}{\mathcal U}
 - \newcommand{\cR}{\mathcal R}
---

## Abstract

For each $d\ge4$ we give a symmetric zero-one tensor in $2^{d+1}-2$ variables. Its ordinary and symmetric border ranks both equal $2^{d+1}-1$ and both stay the same on adding the $d$th power of a new variable. This holds over $\R$ and $\C$, with real weights allowed over $\R$. Earlier examples of Christandl, Gesmundo, Michałek and Zuiddam give strict subadditivity in higher orders. Here a summand of rank one suffices, and both summands are symmetric. The construction uses the sets of letters in words. Inclusion-exclusion gives the upper bound. At the flattening bound, looking at every omitted slot would force the products to have independent limits on entries where the tensor vanishes. Lean 4 checks the result for all $d\ge4$. We also give proofs on paper for a cubic with zero-one tensor entries, integer examples with quadratically many variables, an equivalence criterion and exact formulas for sums of several tensors. This preprint has not been peer reviewed.

## 1. The question

For a tensor of order $d$, let $\br$ denote the least number of products whose sums approximate it arbitrarily closely. Products have one independent vector per slot. For a symmetric tensor let $\bs$ be the corresponding number for weighted powers $\lambda u^{\otimes d}$. In both cases use the usual topology on the entries, over either $\C$ or $\R$. Complex weights can be absorbed by taking roots. We keep real scalar weights of either sign in even order. Write $\rk,\srk$ for the ranks with exact sums. All spaces are finite dimensional. The direct sum uses disjoint spaces in every slot. We use powers for symmetric tensors and also write forms as polynomials.

If $s$ is a new variable then
$$
 \br(F)\le \br(F+s^d)\le \br(F)+1.
$$
The same holds for $\bs$. Can equality hold on the left? In order three, Buczyński, Postinghel and Rupniewski [1, Problem 2] attribute the question of strict increase for ordinary complex border rank to Landsberg. They ask about an arbitrary three-tensor with a nonzero summand on three complex lines. Li [2, Open Problem 11.1] asks in every order at least three about ordinary complex border rank additivity with a Hankel summand. He proves additivity for two complex Hankel tensors in [2, Theorem 2.4] and for certain order-three partners in [2, Theorem 2.7].

Strict subadditivity for two larger summands goes back to Schönhage in order three, as reviewed by Christandl, Gesmundo, Michałek and Zuiddam [3, §2.4]. Those authors construct higher order examples [3, §3]. They also explain why just appending one-dimensional factors to a three-tensor construction does not give the corresponding direct sum in higher order. The author's preprints [4, Theorem 1] and [5, Theorems 1 and 2] treat a summand of border rank one in order three. In [5] the examples are symmetric cubics in 28 variables, one complex and one defined by a real deformation. The latter is smaller than the rational cubic given here.

The upper bound develops the common moment construction of [5, §3]. The passage to spaces of slices is related to [6, Theorem 2.5]. Here we use every slot and a unique relation on powers of degree $d$. This gives a short proof for one tensor. For several tensors we give a version of the argument of [5, §8] with different spaces on the two sides of a matrix. The proof of exact rank uses the substitution method, as in Shitov [7, Lemma 5] for order three. In particular the cubic ordinary rank calculation follows from that lemma. Guo et al. [10, §J.4] report a Waring lower bound of $d\rho$ for degree-$d$ forms $\sum X_i Q_i(Y)+G(Y)$ with $\rho=\dim\Span\{Q_i\}$. They flag the need for further verification of that argument. This includes the symmetric lower bound in (5). Our proof below gives the lower bound directly for ordinary products and includes the partner.

Searches on 14 and 23 December 2026 included arXiv, Zenodo, GitHub and the web, using the question labels and phrases about direct sums, disjoint powers, higher order tensors, Hankel summands and symmetric border rank. OpenAlex rate limited the initial citation searches. We make no claim of priority.

Figure 1 shows the variables of formula (1) in Section 2 for $d=4$ and one of its terms. Table 1 places the results next to the direct-sum results cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{The variables of formula (1) for $d=4$, drawn by \texttt{paper/figures/make\_fig1.py}, which also checks the counts. Bottom row: the $5$ letters. Upper rows: the $25$ nonempty subsets $A$ with $|A|\le3$, one variable $z_A$ each, joined by inclusion. The arrows show the word $(2,2,4)$, which contributes $x_2x_2x_4z_{\{2,4\}}$. Adding $s^4$ gives $31$ variables, the common value of the four ranks in (2).}
\end{figure}

| Source | Order and field | Summands | Border rank of the sum |
|:-------------|:------|:----------------|:--------------|
| Schönhage, as reviewed in [3, §2.4] | $3$, $\C$ | two summands of border rank at least two | strictly subadditive |
| Christandl–Gesmundo–Michałek–Zuiddam [3, §3] | $\ge4$, $\C$ | analogues of Schönhage's construction | strictly subadditive |
| Li [2, Theorem 2.4] | $\ge3$, $\C$ | two Hankel tensors | additive |
| Li [2, Theorem 2.7] | $3$, $\C$ | a Hankel tensor and certain partners | additive |
| Author [4, Theorem 1] | $3$, $\C$ | $27\times12\times12$; one product | unchanged |
| Author [5, Theorems 1 and 2] | $3$, $\C$; $\R$ and $\C$ | symmetric cubics in $28$ variables; one cube | $\br=\bs=29$, unchanged |
| Theorem 1 | every $d\ge4$, $\R$ and $\C$ | zero-one symmetric $F$ in $2^{d+1}-2$ variables; $s^d$ | $\br=\bs=2^{d+1}-1$, unchanged |
| Theorem 2 | $d\ge3$ (Section 4); $d=6$ or $d\ge8$ (Section 5); $\R$ and $\C$ | the constructions of Sections 4 and 5; $s^d$ | $\br=\bs=r$, unchanged |
| Corollary 3 | as for the blocks | blocks $F_1,\dots,F_b$; any nonzero $S$ | at most $D+\br(S)<\sum_\ell\br(F_\ell)+\br(S)$ |
| Theorem 4 | as for the blocks | blocks $F_1,\dots,F_b$, no partner | $\br=\bs=D+1$ under the stated grid condition; $\rk=\srk=d\sum_\ell h_\ell$ |

Table: Direct sums of tensors. "Unchanged" means that the border rank of the sum equals that of the larger summand. The rows for [4] and [5] are the author's earlier order-three examples; the last four rows are proved here.

## 2. Statements

Put $k=d-1$. When $d\ge4$, take an alphabet $B$ of $d+1$ letters. Use one variable $x_i$ per letter and a separate variable $z_A$ for each nonempty subset of $B$ of size at most $k$. Define
$$
 F=d\sum_{(i_1,\ldots,i_k)\in B^k}
      x_{i_1}\cdots x_{i_k}z_{\{i_1,\ldots,i_k\}}.
 \tag{1}
$$
The sum is over ordered words. The associated symmetric tensor has entry one if exactly one slot is a subset and the other slots are letters with precisely that set of values. Every other entry is zero. The zero-one assertion concerns tensor entries.

**Theorem 1.** For every $d\ge4$, put $r=2^{d+1}-1$. Formula (1) has $r-1$ variables. Over either field,
$$
 \br(F)=\bs(F)=\br(F+s^d)=\bs(F+s^d)=r .
 \tag{2}
$$
The theorem includes arbitrary, possibly nonsymmetric products in the ordinary lower bound.

For instance in order four there are $5$ letters and $25$ subset variables. All four ranks are $31$. The next statements are proved on paper.

**Theorem 2.** The following other tensors on $r-1$ variables satisfy (2).

* In every order $d\ge3$ the construction with binary and ternary coordinates in Section 4 gives zero-one entries over both fields. In order three the choice of capacities $(2,2,2,1)$ gives $r=53$ with $52$ variables. The approximating weighted powers in these examples and in (1) can use rational coefficients and rational vectors.
* Take $m+1\le n\le 2m-2$, $d=m+n-1$. Section 5 gives integer examples over both fields with $r=2m(3n-1)-1$. One can also obtain zero-one entries over $\C$ with these dimensions. This covers $d=6$ and every $d\ge8$. Choosing $m=\lceil(d+3)/3\rceil$ gives $r-1=\frac43 d^2+O(d)$ as $d$ grows.

Here and below a block means one of these tensors, including (1). For a list of $b\ge1$ blocks of the same order over a common field put
$$
 G=F_1\oplus\cdots\oplus F_b,\qquad D=\sum_{\ell=1}^b(r_\ell-1).
$$
In each block let $h_\ell$ be its number of $z$ variables, namely $25$ in the stated quartic, $39$ in the stated cubic and $r_\ell-6$ in the grid construction of Section 5.

**Corollary 3.** For every nonzero partner $S$ of order $d$,
$$
 \br(G\oplus S)\le D+\br(S)<\sum_{\ell=1}^b\br(F_\ell)+\br(S).
 \tag{3}
$$
For symmetric $S$ the same holds with $\bs$. The weak inequality is equality if the first flattening of $S$ attains its border rank in use. When all blocks are from Section 4 it suffices that any nontrivial flattening of $S$ attains it. In particular, for the latter blocks in even order and any nonzero complex Hankel tensor $H$,
$$
 \br(G\oplus H)=\bs(G\oplus H)=D+\br(H).
 \tag{4}
$$
In every order $d\ge3$, every nonzero complex Hankel tensor admits a symmetric partner giving strict subadditivity in both ranks.

**Theorem 4.** For every such list of blocks, with an arbitrary partner $S$ including zero,
$$
 \rk(G)=\srk(G)=d\sum_{\ell=1}^b h_\ell,\qquad
 \rk(G\oplus S)=\rk(G)+\rk(S).
 \tag{5}
$$
If each grid block in the list satisfies $m+2\le n\le2m-3$, then
$$
 \br(G)=\bs(G)=D+1.
 \tag{6}
$$
There is no additional restriction in (6) on the blocks of Section 4. A single block always satisfies (6) by (2).

**Theorem 5.** For tensors in this construction, equivalence by independent changes of basis in the $d$ slots is equivalent to equivalence by a common change of basis. In a direct sum the blocks must match up individually. For the grids of Section 5 the parameters $m,n$ must agree, and the two sets of nodes $X,Y$ must agree up to independent nonzero scalings. These conditions suffice. In particular there are infinitely many inequivalent integer examples for each permitted pair $m,n$.

We prove the one-block criterion in Section 3, the constructions in Sections 4 and 5 and the partner and equivalence statements in Section 6. The only assertion needing Sections 7 and 8 is (6) for several blocks.

## 3. A criterion for one block

Let $p_1,\ldots,p_r$ be nonzero vectors spanning a space $V$ of dimension $v\ge2$, with distinct projective classes. Use nonzero weights such that
$$
 \sum_i\omega_i=1,\qquad \sum_i\omega_i p_i^j=0\quad (1\le j\le d).
 \tag{7}
$$
Here $p_i^j$ means the tensor power. Put $C_j\subseteq\mathbb K^r$ for the span of its coordinate rows as $i$ varies, over the ground field $\mathbb K$, and $c_j=\dim C_j$. Require
$$
 \bk=\Span\{p_i^k\},\qquad
 h=\dim\bk=c_k=r-1-v,\qquad c_d=r-1.
 \tag{8}
$$
Finally require the following two conditions, over $\C$ even for real input.

1. The only lines of powers in $\bk$ are the $\C p_i^k$.
2. At each $p_i^k$ the tangent space of the affine cone of powers intersects $\bk$ just in $\C p_i^k$.

These conditions can be checked by finding the common projective zeros of the homogeneous equations of degree $k$ through the points and checking that their differentials have zero common kernel in a projective chart. Indeed those equations are the annihilator of $\bk$ evaluated on a power. The derivative of $u\mapsto u^k$ at $p$ sends $w$ to the sum of the $k$ placements of $w$ against $p^{k-1}$.

Choose a basis $M_1,\ldots,M_h$ of $\bk$ and an $h$-space $Z$ with basis $z_1,\ldots,z_h$. On $V\oplus Z$ use
$$
 F=\sum_{a=1}^h\operatorname{place}(z_a,M_a),
 \tag{9}
$$
where each term sums the $d$ placements of $z_a$ against $M_a$. A different basis of $\bk$ is absorbed by an invertible map on $Z$.

**Lemma 6.** Under these hypotheses (2) holds. The flattening separating $j$ slots from $d-j$ slots has rank $c_j+c_{d-j}$ for $1\le j<d$. In particular the one-slot flattening has rank $r-1$.

*Proof.* Choose $q_i\in Z$ with $\sum_i \omega_i p_i^k\otimes q_i=\sum_a M_a\otimes z_a$. Then
$$
 t^{-d}\sum_i\omega_i(p_i+t s+t^d q_i)^d\ \longrightarrow\ F+s^d .
 \tag{10}
$$
The negative powers vanish by (7). Weight $d$ comes from one $q_i$ or from $d$ copies of $s$. Projection also gives the upper bound for $F$.

The flattening has two nonzero blocks, according to the side with the single $Z$ slot. In the block with only old letters on the $j$ side the image there is $\Span\{p_i^j\}$. Indeed contract a $Z$ slot to obtain any $p_i^k$, then contract the remaining $k-j$ slots with a linear form taking value one on $p_i$. The reverse inclusion follows by expanding each $M_a$ in powers. Interchanging the sides gives the other rank. The two blocks have disjoint row and column positions, as claimed. The scalar summand increases the one-slot rank by one.

### Products and tangent vectors in a slice space

Write $W$ for the space of $k$-slot slices obtained by leaving out one slot of $F$. It is the direct sum of the pure old part $\bk$ and the mixed slices parametrized by $x\in V^*$. In a mixed slice the component with $Z$ in the last slot is the matrix
$$
 D(x)=\sum_a M_a(x)\otimes z_a,\qquad
 M_a(x)=(1^{\otimes(k-1)}\otimes x)M_a .
 \tag{11}
$$
Its image under contraction on $Z$ contains all $x(p_i)p_i^{k-1}$. For $x\ne0$ at least two $x(p_i)$ are nonzero by spanning and the vanishing first moment. Thus $D(x)$ has rank at least two.

Regard a $k$-slot tensor as a matrix with the first $k-1$ factors on the left. Every rank-one matrix in $W$ is a multiple of a $k$th power. Indeed symmetry and the fixed line in the last factor force this line in every factor. The vector giving the power has no $Z$ component since the tensor has no entries with two $Z$ slots. Condition 1 gives exactly our labels.

Even the tangent space of the matrix rank-one cone at $p_i^k$ meets $W$ only in its scaling line. To see this, put $p=p_i$. The tangent has the form
$$
 u\otimes p+p^{k-1}\otimes w .
$$
Its last-$Z$ matrix has rank at most one, so by (11) the tangent in $W$ must be pure old. Symmetry makes it a tangent to powers. In a basis starting at $p$, any entry with two or more indices off that line is zero, by putting one of them last. Entries with a single such index are symmetric. This is precisely the stated derivative form, so condition 2 applies.

### Using all omitted slots

It suffices to prove the lower bound for $F$ over $\C$. Suppose $r-1$ products approximate it. For any omitted slot the corresponding slice spaces of the approximations tend to $W$ and have dimension $r-1$ eventually. Indeed a nonzero minor of size $r-1$ persists. The $r-1$ partial products in the remaining slots form a basis. In particular limits of convergent vectors from the moving spaces belong to $W$, by the inverse of the same minor.

Take projective limits of all factors on a subsequence. By the description of products in $W$, the factors other than the omitted one all have the same projective limit $[p_i]$ for a given term. Changing the omitted slot makes that true of the full term, since $d\ge3$. The labels for the $r-1$ terms are distinct. If two coincide, take their partial products in the same slots and normalize both at a shared nonzero entry. Divide the difference by its norm and pass to a subsequential limit. The difference is nonzero before division by independence. The limit lies in $W$, has norm one and vanishes in the normalizing entry. It belongs to the matrix tangent space, by subtracting the two-by-two minor equations and taking the limit. This contradicts the preceding paragraph.

Normalize the full products to converge to the corresponding $p_i^d$, with scalar coefficients outside the products. These limits are independent on the old coordinates alone. Indeed by (8) there is just one relation up to scale on all $r$ powers, and (7) uses every label. The target is zero on the old entries. An invertible minor there forces all coefficients to tend to zero. Hence the whole tensor would be zero, contradicting the flattening rank. This proves the lemma. $\square$

### Exact rank

We prove (5) under the same one-block hypotheses. Write $H=\sum_\ell h_\ell$. Choose bases among the powers $p_i^k$. Each resulting summand is represented by $d x^{d-1}z$ in two variables. Its weighted real rank is at most $d$ by the binary monomial formula of Boij, Carlini and Geramita as stated in [8, Proposition 2.4]. Here is a direct construction. Take $d$ distinct nonzero real nodes $t_i$ with $\sum_i1/t_i=0$, for instance with reciprocals $1,2,\ldots,d-1$ and $-d(d-1)/2$. Differentiation at zero kills $\prod_i(t-t_i)$ and hence on polynomials of degree at most $d$ is a linear combination of these $d$ evaluations. Apply it to $(x+t z)^d$. This gives the upper bound $dH$ over both fields.

From any expression for $G\oplus S$ in products, eliminate $H$ products in one slot as follows. The factors project onto a spanning set in the sum of the $Z$ spaces, since the corresponding slices are independent. Choose a projected basis and project the entire slot along the original chosen factors onto the old and partner spaces. All terms of (9) that change have old coordinates in all other slots. Thus the $Z$ slices of the remaining slots are unchanged. Repeat in each slot, eliminating at least $H$ further products each time. Projection onto the partner gives $S$, since each term originally from (9) still has its $d-1$ old factors. Thus at least $dH+\rk(S)$ products were used. This proves (5), including the symmetric equality by the power construction.

## 4. Binary and ternary coordinates

Use capacities $s_i$ on a finite set of coordinates, and a parameter $a$. Take either

* $a=1$, $d\ge4$, and $d+1$ coordinates of capacity one, or
* $a=2$, $d\ge3$, and capacities one or two with $\sum_i s_i=2d+1$.

In both cases $\sum_i s_i=ad+1$. A coordinate of capacity one uses the nodes $0,1$, and one of capacity two uses $0,-1,1$. Write $N=\prod_i(1+s_i)$. Delete the origin from the grid, leaving $r=N-1$ labels. At a point $x$ take
$$
 p_x=(x^\alpha)_{0<|\alpha|\le a,\ 0\le\alpha_i\le s_i}.
 \tag{12}
$$
An exponent within the coordinate bounds will be called reduced. Reduction of products uses $X_i^{s_i+1}=X_i$. In particular a positive exponent stays positive and is reduced into $\{1,\ldots,s_i\}$.

The reduced monomials are independent on the full grid by interpolation. The nonconstant ones remain independent after the deletion, since they vanish at zero. For $j\ge1$ the entries of $p_x^j$ as functions of $x$ consist of exactly the nonconstant reduced monomials of degree at most $aj$. For the reverse inclusion, divide the multiset of indices of the monomial into at most $j$ nonempty groups of size at most $a$. If fewer than $j$ are used, multiply by copies of $X_i^{s_i}$ at an active index $i$, without changing the value. Thus $c_j$ counts these monomials. Complementing exponents in the capacity vector gives
$$
 c_j+c_{d-j}=N-2\quad(1\le j<d),\qquad c_d=N-2.
 \tag{13}
$$
In particular (8) holds.

For a univariate node set $E$ use the functional with weights
$$
 \lambda_E(t)=\left(\prod_{u\in E,\ u\ne t}(t-u)\right)^{-1}.
 \tag{14}
$$
By Lagrange interpolation it vanishes on degrees below $|E|-1$. Take products of the weights and divide by the negative of the weight at the deleted origin. The resulting weights off the origin have sum one and satisfy (7) because every monomial in question misses some top exponent. Each basis element $M_\alpha$ in (9) can be the indicator of the ordered $k$-tuples of coordinates of (12) whose product reduces to $x^\alpha$. These masks form a basis by the row independence just proved. This gives zero-one tensor entries. The linear system for the $q_i$ in (10) has rational coefficients and right side and is consistent, so rational solutions exist. Take rational $t$ tending to zero.

### The Boolean case

In case $a=1$ these are exactly the nonempty subsets of the alphabet with their incidence vectors. Their weights are $(-1)^{|S|+1}$. Products have the same value precisely when they use the same set of letters, as functions on the labels. Hence (9) becomes (1). Concretely one can use
$$
 q_S=\sum_{A\supseteq S}(-1)^{|A|+1}z_A,
$$
with $A$ ranging over the subset indices in (1). In the coefficient of a word of support $C$ against $z_A$ one sums over $C\subseteq S\subseteq A$. The signed sum gives one for $A=C$ and zero otherwise.

To check the projective and tangent conditions, let $u^k\in\bk$ with $u\ne0$. The cubics $u_i^2u_j-u_i u_j^2$ vanish, since they vanish on all labels and can be multiplied by the $(k-3)$rd power of an active coordinate. This multiplication also preserves the derivative condition at a zero. In the chart $u_i=1$ these equations are $u_j-u_j^2=0$, simple at both roots. This proves both conditions and completes Theorem 1.

### The case of width two

For $a=2$ write $A_i,B_i,C_{ij}$ for the coordinates of degrees one, two on one index, and two on distinct indices. Set $B_i=A_i$ for a binary index and $C_{ij}=C_{ji}$. Products with the same reduction give equations
$$
 \begin{gathered}
 B_i^2=A_i^2,\qquad C_{ij}^2=B_iB_j,\qquad
 A_i C_{ij}=B_i A_j,\\
 B_i C_{ij}=A_i A_j,\qquad A_i C_{jl}=A_j C_{il}.
 \end{gathered}
 \tag{15}
$$
Use distinct indices where indicated by a cross term and three distinct ones in the last equation. The quadrics apply to any nonzero vector whose $k$th power lies in $\bk$, by multiplying them by an active coordinate to degree $k$ as before.

Some $A_i$ must be nonzero by the first two equations, so $B_i\ne0$. In the chart $B_i=1$ we have $A_i^2=1$. Then $C_{ij}=A_i A_j$ and $B_j=A_j^2$. The identity $B_j C_{ij}=A_j A_i$ gives $A_j^3=A_j$, and for a binary coordinate we also have $A_j^2=A_j$. All permitted roots are simple. The last equation determines every $C_{jl}=A_j A_l$. Thus the points are exactly (12), with no nonzero tangent in the chart. They are distinct projectively, since the active $B_i$ already equals one in the given representatives. This proves the first part of Theorem 2.

For $d=3$ take capacities $2,2,2,1$. Formula (12) uses four singletons, three squares and six crosses, hence $v=13$. There are $r=3^3\cdot2-1=53$ labels and $h=39$ masks. The two exact ranks are $117$ by (5).

## 5. A grid with five old coordinates

Suppose $m+1\le n\le2m-2$, so $m\ge3$. Take
$$
 \begin{gathered}
 d=m+n-1,\quad k=m+n-2,\quad N=2m(3n-1),\\
 |X|=2m,\qquad |Y|=3n-1,\qquad 0\in X\cap Y .
 \end{gathered}
$$
The node sets can be arbitrary sets of distinct scalars of the indicated sizes. On the grid $X\times Y$ with the origin deleted, take
$$
 p_{x,y}=(x,x^2,y,y^2,y^3).
 \tag{16}
$$
These $r=N-1$ vectors span by interpolation. On each nonzero coordinate block the first two entries recover the corresponding nonzero parameter by their ratio, so the projective classes are distinct. For integer examples take the two sets of consecutive integers starting at zero and a basis of $\bk$ among the powers in (9).

### Counting rows

A homogeneous monomial of degree $l$ in the five coordinates evaluates to $x^i y^j$. The possible pairs are exactly those with
$$
 c(i,j):=\left\lceil\frac{i}{2}\right\rceil+
          \left\lceil\frac{j}{3}\right\rceil\le l\le i+j .
 \tag{17}
$$
Indeed the exponents can be split into parts of sizes one to two and one to three respectively, attaining every intermediate number of parts. For $l\le d$, at least one of $i<2m-1$ and $j<3n-2$ holds, since reaching both thresholds costs $m+n$. Hence the products of (14), normalized after deleting the origin, give (7).

Put $s_X=2m-1$, $s_Y=3n-2$. The rectangular monomials with $i\le s_X,j\le s_Y$ are independent on the grid, and the nonconstant ones stay independent off the origin. We claim that if
$$
 l\ge2m-1,\qquad 2l\ge3n-3,
 \tag{18}
$$
then $c_l$ counts all nonconstant rectangular monomials with $c(i,j)\le l$. The upper bound follows by reducing powers by the monic node polynomials. Exponents only decrease and no constant arises, since zero is a node in both sets.

For the lower bound, allow arbitrary nonnegative exponents with $c(i,j)\le l$, $i+j>0$. Use descending induction on $i+j$ when $i+j<l$. If $i>0$, the node polynomial on $X$ multiplied by $x^{i-1}$ expresses $x^i$ using powers $x^{i+1},\ldots,x^{i+2m-1}$, since the coefficient of its linear term before multiplication is nonzero. When $i$ is even the cost rises by at most $m$ and $c(i,j)\le\lfloor l/2\rfloor$. When $i$ is odd the rise is at most $m-1$ and $c(i,j)\le\lfloor(l+1)/2\rfloor$. In each case (18) gives final cost at most $l$. If $i=0$, use the node polynomial on $Y$ to replace $y^j$ by powers through $y^{j+3n-2}$. The last cost is at most $\lceil(l+3n-3)/3\rceil\le l$. This proves the claim using (17) for the starting cases.

Both $l=k$ and $l=d$ satisfy (18). There is one rectangular monomial of cost $m+n$ and $2+3=5$ of cost $m+n-1$. Thus $c_k=N-7$ and $c_d=N-2$, proving (8). When $m+2\le n\le2m-3$, condition (18) also holds for $l=d-2$. The next layer has $2+2\cdot3+3=11$ monomials. Consequently
$$
 c_{d-2}=N-18,\qquad \dim(C_1+C_2)=16 .
 \tag{19}
$$
The second count uses all nonconstant monomials of cost at most two, inside the rectangle.

### Common zeros and the two axes

Use variables $U_1,U_2,V_1,V_2,V_3$ in (16). Consider the common projective zeros of all degree-$k$ equations through these points. Lower-degree equations that vanish there may again be multiplied by powers of an active coordinate. If $U\ne0$, its direction must be $[1:x]$ for $x\in X\mathbin{\backslash}\{0\}$. Indeed the product of the $2m-1$ factors $U_2-xU_1$ has degree at most $k$ and simple roots. For $V\ne0$ use $V_1 V_3=V_2^2$. On this smooth conic the degree-$k$ forms give all binary forms of degree $2k$ via $[a:b]\mapsto[a^2:ab:b^2]$. We have $2k\ge3n-2$. Thus the forms impose exactly the simple directions $[1:y:y^2]$ for nonzero $y\in Y$. To see this, multiply the product of the factors $b-ya$ by all binary monomials of the remaining degree. The extra factors have no common zero on the projective line.

If both blocks are nonzero, the equation
$$
 U_2 V_1^2-U_1^2 V_2=0
 \tag{20}
$$
sets the two scales in (16) equal, with nonzero derivative in their relative scale. This accounts for all points. To exclude tangents at a point on an axis we also need conditions on the block which vanishes.

At $U=0$, equation (20) kills the $U_2$ variation. Multiply the node polynomial on $X$ by $y^{k-1}$. Every resulting $x^i y^{k-1}$, $1\le i\le 2m$, has a degree-$k$ representative by (17), since $k-1\le3(n-2)$. Use $U_1 V_1^{k-1}$ for $i=1$ and $U_2 V_1^{k-1}$ for $i=2$. For $i\ge3$ there are at least two $U$ factors. The resulting equation therefore kills the $U_1$ variation as well.

At $V=0$, equation (20) and $U_2 V_1 V_2-U_1^2 V_3=0$ kill the $V_2,V_3$ variations. Put $q=2(m-2)>0$. Multiply the node polynomial on $Y$ by $x^q$. For $k\le j\le3n-1$ use $x^q y^j$ itself in (17). For $1\le j<k$ all exponents $i$ in the interval
$$
 k-j\le i\le2(k-\lceil j/3\rceil)
$$
work in (17). These are at least $k\ge 2m-1$ consecutive positive exponents. Their powers span every function on the nonzero $X$ nodes by a Vandermonde matrix. Use a linear combination representing $x^q$ there, which also gives zero at zero. This gives a homogeneous equation of degree $k$ through the whole grid. Only the terms for $j=1$ can detect the $V_1$ variation once the other two variations vanish. At the representative in (16) the coefficient is $x^q$ times the nonzero linear coefficient of the node polynomial. This kills the last variation.

Lemma 6 now applies. For zero-one examples over $\C$, take $X$ to consist of zero and all solutions of $x^{s_X}=1$. Take $Y$ to consist of zero and all solutions of $y^{s_Y}=1$. Reduction by $x^{2m}=x$ and $y^{3n-1}=y$ sends each old word to one rectangular monomial. As in Section 4, take the indicators of these classes as the basis of $\bk$. The size assertions in Theorem 2 follow by substitution of $m=\lceil(d+3)/3\rceil$, $n=d+1-m$, which meet the inequalities exactly in the stated range of orders, $d=6$ and $d\ge8$. This finishes its proof.

## 6. Partners and changes of basis

*Proof of Corollary 3.* Consider first one block. If $P$ is a nonzero product, send $s$ to the respective factor of $P$ by a linear map in each slot, fixing the original spaces. It follows from (2) that $\br(F\oplus P)\le r$. If $P$ is a weighted power, send $s$ to its vector in every slot and in (10) replace $t s$ by $u t s$ for an appropriate scalar $u$ when a $d$th root is available.

For a negative coefficient in even order over $\R$, first use $-F$ in place of $F$, obtained by changing the signs of the $Z$ coordinates. Negating the entire approximation to $-F+s^d$ gives $F-s^d$ with the same number of real weighted powers. This handles every sign after positive rescaling.

Approximate $S$ by sums of $\br(S)$ products. At each stage pair the block with one nonzero term and keep the remaining products. This puts the stage with the block in the closed set of border rank at most $r-1+\br(S)$. Passage to the limit needs no uniform bound on the individual products or on the linear maps. The argument with weighted powers gives the symmetric case. Iterate, since every enlarged partner remains nonzero.

Matrix rank is additive on direct sums of nontrivial flattenings and gives a lower bound for either border rank. Lemma 6 and (13) give the equalities claimed in (3). In even order a complex Hankel tensor with $l$ coordinates per slot has entries $a_{i_1+\cdots+i_d}$ for $0\le i_j<l$. The middle flattening reduces by deleting repeated rows and columns to
$$
 (a_{u+v})_{0\le u,v\le d(l-1)/2}.
$$
Every index in this interval occurs. By [2, Corollary 2.5] the rank of this matrix is both border ranks of $H$. This proves (4). Strict subadditivity in every order follows already from (3), using the cubic when $d=3$. This answers [2, Open Problem 11.1] negatively for each nonzero complex Hankel summand. The zero summand is additive. $\square$

For any list, use (3) with $S=s^d$ and project away that coordinate. This proves the upper bound $D+1$ in (6). The same argument with $q\ge1$ disjoint powers in separate variables, using also the first flattening, gives both ranks exactly $D+q$ for that enlargement.

### Recovering the points

*Proof of Theorem 5.* The equivalence of the two notions of change of basis over $\C$ holds for symmetric multilinear forms in general by Belitskii and Sergeichuk [9, Corollary 8]. Their Theorem 2(b) over $\R$ allows individual signs on indecomposable summands. Our blocks admit sign reversal by negating $Z$. We give a direct argument that also recovers the point sets and the grid parameters.

For a single block the projective products in $W$ recover the configuration $\{[p_i]\}$ by taking any one of the factors. An independent invertible map in each slot sends slice spaces to slice spaces by the maps in the remaining slots and preserves these products. The configuration spans $V$. Conversely a linear isomorphism on $V$ carrying one projective configuration onto another sends $\bk$ onto the other such space. Use the inverse transpose of this induced map on the $Z$ coordinates in the chosen bases of $\bk$. The paired sum in (9) is then carried to its counterpart in every placement.

For several blocks the slice space is a direct sum with disjoint slots, and any product in it belongs to one block. Otherwise there would be a nonzero mixed entry. The configuration in any one factor therefore gives the union of the point sets in their separate spaces. Take its $d$th powers. By (7) and (8), the minimal dependent subsets of these powers are exactly the complete sets of individual blocks. This recovers the matching, also for repeated blocks, without supposing that the original linear maps preserve the displayed decomposition.

### Recovering two sets of nodes

In the grid configuration write $u(x)=(x,x^2)$ and $w(y)=(y,y^2,y^3)$. The projective line of the first two coordinates contains $2m-1\ge5$ points. Every other line contains at most three. Indeed, if the projection of its vector space onto the last three coordinates has rank two, it is injective and the projected line meets the conic in at most two points. If it has rank one, all off-axis points of the line use the same nonzero $y$. Normalize their last block to $w(y)$. Their first blocks are on both an affine line and a parabola, giving at most two points in addition to the possible axis point. This characterizes the line intrinsically, and recovers $m$, hence $n$.

A linear equivalence of configurations must now have blocks
$\left(\begin{smallmatrix} A&B\\0&C\end{smallmatrix}\right)$.
For each nonzero $y$, write $Cw(y)=\gamma_y w(f(y))$ with $f$ a bijection of nonzero node sets and $\gamma_y\ne0$. All $x\in X$, including zero, occur in the fiber. The two components of
$$
 t_y(x)=\gamma_y^{-1}(Au(x)+Bw(y))
$$
satisfy $t_{y,2}=t_{y,1}^2$. This identity of degree at most four holds on at least six nodes, hence identically. The first component must be $a_y x+c_y$ with $a_y\ne0$ by invertibility. It follows that
$$
 A=\gamma_y\begin{pmatrix}a_y&0\\2a_y c_y&a_y^2\end{pmatrix},
 \qquad B w(y)=\gamma_y u(c_y).
$$
The two diagonal entries and the lower left entry of $A$ determine $a_y,c_y,\gamma_y$, so they are constant in $y$. Since there are at least ten nonzero $y$ nodes, interpolation extends the equation for $B$ to $y=0$, giving $c_y=0$ and then $B=0$. The first entry of $Cw(y)/\gamma_y$ is a polynomial without constant term of degree at most three. Its square agrees with the second entry on those nodes, hence identically by degree at most six. Thus the first entry is $b y$ with $b\ne0$. This gives the asserted scalings, which conversely act by diagonal maps in (16). Keeping all positive integer nodes but the largest fixed and increasing that largest node gives infinitely many inequivalent examples, since the least positive node fixes the scale. $\square$

## 7. A linear obstruction for a block with at most one missing label

For (6) we work over $\C$ and impose in addition to Section 3 the condition
$$
 c_{k-1}+\dim(C_1+C_2)=r-1.
 \tag{21}
$$
This holds in Section 4 by (13) and $C_1\subseteq C_2$, and in the stated range of Section 5 by (19). We give the proof for mixed sizes and rectangular matrices. Its structure follows [5, §§4 and 8]. The use of the relation in degree $d$ below avoids an extra inequality on the codimension of the space of squares.

Write $u_i=p_i^{k-1}$ and $U=\Span\{u_i\}$. View $M\in\bk$ as a map $V^*\to U$ since $\bk=\Span\{u_i\otimes p_i\}$. Take a set $I$ of all labels or all but one. On $I$ let $B,C,J$ be the restrictions of $C_{k-1},C_1,C_k$ respectively. Thus $J$ is the span of the pointwise products $BC$. With the ordinary bilinear pairing put $\cD=J^\perp$ and
$$
 \cU(f)(z)=\sum_{i\in I} z_i f_i u_i\qquad(z\in\cD).
 \tag{22}
$$

**Lemma 7.** Restriction preserves the dimensions of $B,C,J$. We have $B,C\subseteq J$, $1\notin J$, and every coordinate occurs in the support of $\cD$. The multipliers satisfy
$$
 \{f:f B\subseteq J\}=C+\C1,\qquad
 \{f:f C\subseteq J\}=B+\C1.
 \tag{23}
$$
If $A:\cD\to V^*$ is linear and for a subspace $\bk'\subseteq\bk$ of codimension at most one
$$
 \big(z\mapsto M A(z)\big)\in\im\cU\qquad(M\in\bk'),
 \tag{24}
$$
then $A=0$.

*Proof.* On all labels, $C_k$ is the weighted annihilator of $C_1+\C1$ by (7) and (8), using weights $\omega_i$. Indeed $1\notin C_1$ by (7). For each $1\le j\le k$, $C_j$ is contained in this annihilator by (7). None of these spaces contains a point mass by pairing with $1$. Thus deletion preserves dimensions. The constant is outside even the restricted $J$. Otherwise a function in $C_k$ equal to one except possibly at the deleted label would have to be one there too by pairing with $C_1$, and then could not have weighted sum zero.

For all labels, $\cD$ consists of $\omega_i(c+x(p_i))$ for $x\in V^*$ and $c\in\C$. On deleting the point $p$, extend by zero at that label to obtain the parametrization
$$
 z_i(x)=\omega_i x(p_i-p).
 \tag{25}
$$
The differences span $V$ by (7) and spanning. Both descriptions give the support assertion.

The kernel of (22) is the first space in (23). On all labels its image has dimension $h$ since it is spanned, in the indicated parameters, by the pairs $(p_i\otimes u_i,u_i)$, and $C_{k-1}\subseteq C_k$. Write $\rho:\bk\to U$ for the map $p_i^k\mapsto u_i$ given by that inclusion. With one deletion the image becomes
$$
 \cR=\{M-p\otimes\rho(M):M\in\bk\}\subseteq V\otimes U ,
 \tag{26}
$$
writing the input index first. This follows by using the generators $(p_i-p)\otimes u_i$, with the missing generator zero. The kernel in (26) is $\C p^k$ since $M$ is symmetric. For the same reason $\cR\cap(p\otimes U)=0$. Thus the rank drops by one. In either case the kernel of (22) is $C+\C1$ by dimensions and inclusion.

For the second multiplier space replace $u_i$ by $p_i$ in (22). On all labels the image is spanned by $(p_i^2,p_i)$ with dimension $\dim(C_1+C_2)$. On deletion apply $(M,y)\mapsto M-p\otimes y$. Its kernel on this span is exactly the line through $(p^2,p)$ by symmetry. Condition (21) now gives the second equality by the same dimension argument.

### The missing point

Under (25) write $A$ as the transpose of $L:V\to V$. Condition (24) means that the classes of $Lp_i\otimes u_i$ modulo $\cR$, including the missing label, span at most a line. Let $\pi:V\to V/\C p$ be the quotient. Project the first two factors and alternate them. This kills (26), so the tensors
$$
 (\pi Lp_i\wedge\pi p_i)\otimes p_i^{k-2}
 \tag{27}
$$
span at most a line. For $k\ge3$ at most one can be nonzero, by distinct projective classes of the last powers. Their weighted sum is zero by (7), so they all vanish.

For $k=2$ we spell out the plane argument of [5, Lemma 7]. All nonzero wedges have the same two-dimensional support. The corresponding points together with $p$ therefore lie in a vector space of dimension at most three. At most two of our projective points lie on any line, since quadrics cutting out the set would vanish on the line if it contained three. At most four lie in a projective plane. Five with no three collinear impose five independent conditions on conics, by separating each from the other four with a product of two lines. At most one independent conic could vanish at all five, giving infinitely many common zeros in that plane. Hence (27), already zero at $p$, is supported on at most three other labels. Each coordinate belongs to $C_k$ and has weighted pairing zero with $C_1$. Any set of at most three such points is linearly independent, so all the wedges vanish.

For $p_i\ne p$ write $Lp_i=\lambda_i p_i+\mu_i p$. Modulo $\cR$ its tensor $Lp_i\otimes u_i$ is represented by $(\lambda_i+\mu_i)p\otimes u_i$. Since $p\otimes U$ injects into the quotient, at most one of these classes is nonzero off $p$. Including $p$ gives at most two. Again the class coordinates belong to $C_k$, and pairing with $C_1$ kills them. Hence $\mu_i=-\lambda_i$ and
$$
 Lp\otimes p^{k-1}=M-p\otimes\rho(M)
$$
for some $M\in\bk$. By symmetry $M$ is tangent to powers at $p^k$ as in Section 3. Thus $M$ is a multiple of $p^k$ and $Lp=0$.

All $p_i-p$ for $p_i\ne p$ are now eigenvectors and span $V$. Suppose $L$ has an eigenspace $E$ of nonzero eigenvalue. Let $I_E$ be the nonempty set of labels with $0\ne p_i-p\in E$. Write $V=E\oplus U'$ using the other eigenspaces, so $p\in U'$. At least one other label off $p$ lies in $U'$. Otherwise projection to $U'$ in the mean in (7) gives $p=0$. Put $H_E=\sum_{i\in I_E}\omega_i p_i^d$. Projecting any slot of $H_E$ to $E$ gives zero by (7), since all other labels are in $U'$. Thus $H_E$ lies in $(U')^{\otimes d}$. Projecting all slots to $U'$ then gives
$$
 H_E=\left(\sum_{i\in I_E}\omega_i\right)p^d.
$$
This relation omits a label and has a nonzero coefficient, contrary to (8) and (7). Therefore $L=0$. For the full set restrict (24) to the hyperplane of $\cD$ vanishing at a given label. The calculation just made applies. Two different such hyperplanes span $\cD$ by its explicit parametrization. This proves the lemma. $\square$

## 8. Sums without a partner

Suppose $\br(G)=D$. This is the only value to exclude by the first flattening and (3). Omit one slot and group the other $k$ slots into $k-1$ and one. As in Section 3 there are moving spaces $W_\nu$ with bases of $D$ products $x_l\otimes y_l$, converging as spaces to the direct sum $W_*$ of the block slice spaces. We allow arbitrary matrices of rank one in these bases. The left and right spaces may be restricted to the sums of the respective factor supports of $W_*$, by projection. A nonzero minor survives, so the projected products are still bases eventually. For each block the two spaces have the form
$$
 U\oplus L,\qquad V\oplus Z,
$$
where $U,V$ are as in Section 7 and $L$ comes from terms with one $Z$ on the left. The only nonzero matrix blocks of a slice are the $U,V$ block from $\bk$ and the two mixed blocks. In $U,Z$ the mixed block is (11), determining the other mixed block.

Every rank-one point comes from one block. The matrix tangent assertion of Section 3 still holds, since the cross-block entries of $W_*$ vanish. After rescaling factors and taking subsequences, each product has limits $u_i,p_i$ for a label of one block, and the labels are distinct within each block. Here a block may receive all its $r$ labels. The argument with independent $d$th powers then no longer applies.

We prove that a collection of all or all but one of a block's labels must supply a label at another block. The proof must permit iteration while forbidding a duplicate. We keep the products giving rise to each later label and the two sets of scales on those products. This is the use of the tree argument in [5, Lemmas 13–15]. We detail it here because the two row spaces in (23) can differ.

### Rows at several scales

Each ordinary node $b$ uses a distinct block with all or all but one of its labels. Each label has one child, a single original product or the root of an earlier tree. The leaf sets of the children are disjoint. To test for a duplicate at one block allow a special root with two children for the same label. At such a root use just the lines of $u_i,p_i$ as internal spaces, with those basis vectors, so the limiting coordinates are both one. Its spaces $B_b,C_b,J_b$ are all the constants on two children and its $\cD_b$ is the zero-sum line. The multiplier identities (23) and the support assertion hold there too.

Write $I$ for the leaves of the tree, $I_b$ for those below $b$. On each side the internal spaces are $U_b,V_b$ at ordinary nodes and the specified lines at a special root. Use the term exterior for every remaining coordinate. In particular all $Z_b$ are exterior. Give each leaf $l$ two nonzero bounded weights $a_l,b_l$ and each node $c$ two nonzero bounded weights $\alpha_c,\beta_c$, all varying with $\nu$. Root weights are one. Use left and right columns $x_l/a_l,y_l/b_l$. Their internal rows at $c$ give arrays $X_c,Y_c$, and all their exterior rows give arrays $X,Y$. Require the following.

1. If $b$ is a strict descendant of $c$ then $\alpha_b/\alpha_c,\beta_b/\beta_c\to0$.
2. The columns of $\alpha_b X_b,\beta_bY_b$ tend on each child to $u_i,p_i$ at its label, repeated on all its leaves, and tend to zero outside $I_b$. At a special root use the unit coordinates just specified. Also $X,Y\to0$.
3. For $b$ strictly below $c$, on all leaves outside the child of $c$ containing $b$, entries of $X_b,Y_b$ are respectively $O(1/|\alpha_c|),O(1/|\beta_c|)$.

A single node with original labels uses unit weights. The third requirement controls terms on other branches in later combinations.

**Lemma 8.** Let $\widetilde B,\widetilde C$ be the spans of the limiting scaled internal rows on the left and right. Let $\widetilde J$ be the span of their products. These are the respective direct sums of $B_b,C_b,J_b$ repeated on children and extended by zero outside $I_b$. The internal rows on each side are independent in the limit. We have
$$
 \{f:f\widetilde B\subseteq\widetilde J\}=\widetilde C+\C1,\qquad
 \{f:f\widetilde C\subseteq\widetilde J\}=\widetilde B+\C1 .
 \tag{28}
$$
The constant is outside $\widetilde J$ at an ordinary root and belongs to both row spaces at a special root. The map $r_b$ summing over the leaves of each child at $b$ carries $\widetilde{\cD}=\widetilde J^\perp$ onto $\cD_b$.

*Proof.* Products across disjoint subtrees vanish. Products across two nested nodes are multiples of the deeper row, which belongs to the product space at that node. On an ordinary subtree no nonzero constant belongs to its product space. Indeed work upwards from the leaves. No child product space can cancel a nonzero constant on that child. A constant on the whole subtree would therefore have to occur at its root, contradicting Lemma 7. This also proves the direct sum and independence assertions.

No local $J_b$ contains a point mass by full support of its annihilator. Hence an element of $\widetilde J$ supported on a single child subtree of the root lies in that child's product space. To check the first identity of (28), multiply by rows on each child separately. Induction allows subtraction of right rows supported there to make $f$ constant on each child. These subtractions preserve the multiplier property. The root now gives the result by (23), or by the description on two labels. The reverse inclusion uses $\widetilde B\subseteq\widetilde J$. Interchange sides for the second identity.

The direct sum description says $z\in\widetilde{\cD}$ precisely when $r_b z\in\cD_b$ at every node. Given a prescribed value of $r_b z$, propagate its total upwards. At each ancestor we can choose a vector of the local annihilator with any prescribed coordinate, by full support. Complete the assignment downwards, since on every ordinary subtree the constant is outside its product space, allowing any prescribed total. This proves surjectivity. $\square$

### Mixed entries

Choose $h_b$ entries giving coordinates on the pure old block $\bk_b$ at each ordinary node, and the single line entry at a special root. The corresponding products of scaled rows limit to a basis of $\widetilde J$ by Lemma 8. Use a fixed invertible minor to lift $z\in\widetilde{\cD}$ linearly to $z_\nu\to z$ annihilating these moving products. For example, keep the nonpivot coordinates of $z$ and determine the pivot coordinates by inverting that minor. Put
$$
 P_\nu(z)=\sum_{l\in I}\frac{z_{\nu,l}}{a_l b_l}\,x_l\otimes y_l,
 \qquad \delta=\|P_\nu\|.
 \tag{29}
$$
The chosen entries vanish since the scaling $\alpha_b\beta_b$ at each node is common and nonzero. By independence, $\delta>0$ eventually. Here $\widetilde{\cD}\ne0$ by the local annihilators and surjectivity. Use fixed Euclidean norms and their operator norms. Let $P_{\nu,\mathrm{out}}$ denote the projection to the exterior rows and columns together.

**Lemma 9.** For any such tree,
$$
 \delta=O(\|P_{\nu,\mathrm{out}}\|).
 \tag{30}
$$

*Proof.* Otherwise take a subsequence with $P_{\nu,\mathrm{out}}=o(\delta)$ and $P_\nu/\delta$ tending to a norm-one map $P$ into $W_*$. At ordinary nodes the selected entries force the pure block to vanish. Write the $U_b,Z_b$ block as $D_b(A_b z)$ with $A_b:\widetilde{\cD}\to V_b^*$. All other parts are zero except for the paired mixed block at each ordinary node. Indeed unused blocks are exterior. At a special root the zero projection off both lines puts its block in the matrix tangent space, and the selected entry kills the scaling direction.

Use the following moving basis of functions on the leaves for the right rows.

* Include the scaled internal rows $\beta_cY_c$ and, at an ordinary root, the single constant $1$.
* At each node $c$ fix a complement $F_c$ to $C_c+\C1$ on its children. For each basis function $f$ there, use a row supported on $I_c$. On each child multiply the value of $f$ by a fixed linear combination of the rows of $\beta_cY_c$ tending to one on that child. This is possible since its right point is nonzero. The combination may depend on the child.

The limiting rows form a basis. Inductively split the functions on each ordinary subtree into its internal rows, its complementary rows and one constant. At the next node the constants of the children split into $C_c,F_c$ and one constant, with the last already in $C_c$ for a special root. Thus the moving basis has a bounded inverse.

All coefficients of $Y$ in this basis tend to zero. For an ordinary root take a Hermitian projection $Q_\nu$ of corank one in the right exterior space killing the coefficient column of the constant. If this column vanishes choose any such projection. For a special root take the identity. Take a subsequential limit $Q$ of the same rank. Write $G_c$ for the coefficient matrix of $Q_\nu Y$ on $F_c$. Set
$$
 \gamma=\max\left(\delta,\max_c\|G_c\|/|\alpha_c|\right),
 \qquad a=\lim\delta/\gamma,\qquad g_c=\lim G_c/(\alpha_c\gamma),
$$
taking subsequences. At least one of $a,g_c$ is nonzero. We compute the limit of
$$
 \gamma^{-1}X_b\diag(z_\nu)(Q_\nu Y)^t .
 \tag{31}
$$
This is a block of $P_\nu(z)/\gamma$ with a right projection. When expanding the right rows in the moving basis, pairing $X_b$ with an internal row using $z_\nu$ gives a column of (29) times a bounded $\beta_c$. The coefficients are $o(1)$, so after division by $\gamma$ this contribution vanishes.

For a complementary row at $c$ consider its pairing with $X_b$ before multiplying by its coefficient and dividing by $\gamma$.

* If $c=b$, multiplication of the pairing by $\alpha_b$ gives in the limit $\cU_b(f)(r_b z)$ by condition 2.
* For $c$ strictly below $b$ the pairing is $O(1/|\alpha_b|)$ by condition 2. For disjoint subtrees with lowest common ancestor $l$ it is $O(1/|\alpha_l|)$ by condition 3. The contribution vanishes by condition 1 in each case.
* If $c$ is a strict ancestor of $b$, the complementary row agrees on the child containing $b$ with a fixed combination of internal rows at $c$. Subtract that combination on **all leaves**, using the internal row estimate. The remaining row is bounded and zero on that child. Its pairing is $O(1/|\alpha_c|)$ by condition 3. Thus its contribution vanishes whenever $g_c=0$.

Proceed from the root downwards. Assume the strict ancestors have $g_c=0$. Contract (31) on the right by an arbitrary column $\xi$ acting by transpose. For an ordinary node we obtain
$$
 a\,M_b(Q^t\xi)A_b z=\cU_b(f_\xi)(r_b z).
 \tag{32}
$$
Here $M_b(\eta)=\sum_j\eta_{b,j}M_{b,j}$ uses the $Z_b$ coordinates of $\eta$, and $f_\xi$ has coefficient row $\xi^tg_b$ in $F_b$. The matrices on the left range over a subspace of $\bk_b$ of codimension at most one, because the map without $Q^t$ is onto. For $r_b z=0$ the rank-two observation in (11) gives $a A_b z=0$. Thus $a A_b$ factors through $r_b$. By surjectivity the induced map satisfies (24), so it vanishes. By (23) and the choice of complement, $g_b=0$ too. At a special root the limiting left side is zero and the multiplier kernel consists only of constants, giving the same conclusion for $g_b$.

All $g_b$ vanish. Hence $a\ne0$, and all $A_b$ vanish. This contradicts the norm of $P$ and proves (30). $\square$

### Extracting a label

**Lemma 10.** A special root is impossible. A tree with an ordinary root can supply a label of a block outside the tree. More precisely, after changes of coordinates tending to the identity and a common rescaling of the weights on each side, the exterior columns after leaf division converge on all leaves to the same pair $u_i,p_i$ there, zero in all other exterior blocks. The root weights then tend to zero, ready for attachment to a new root.

*Proof.* Subtract from the exterior rows their Hermitian orthogonal projections onto the respective moving internal row spans. Use the scaled internal bases of condition 2. The coefficients tend to zero by independence in the limit and $X,Y\to0$. In actual coordinates they are multiplied by bounded node weights, giving shears tending to the identity. Apply them to all products. They preserve the limiting space and the three conditions.

For the new exterior arrays set $\epsilon=\|X\|$, $\eta=\|Y\|$. We have $\delta=O(\epsilon\eta)$ by Lemma 9, since the exterior part is $X\diag(z_\nu)Y^t$. Thus both norms are eventually positive. Take limits of $X/\epsilon,Y/\eta$ of norm one. Their rows are Hermitian orthogonal to $\widetilde B,\widetilde C$ respectively. The bilinear pairings of a normalized exterior row with a scaled internal row on the other side, using $z_\nu$, tend to zero. Indeed (29) bounds these by constants times $\delta/\epsilon$ or $\delta/\eta$. By double annihilation the limiting left exterior rows multiply $\widetilde C$ into $\widetilde J$ and the right ones multiply $\widetilde B$ into $\widetilde J$.

At a special root (28) contradicts norm one. At an ordinary root the two limiting arrays are $u1^t,v1^t$ modulo their respective internal rows, with $u,v\ne0$ by orthogonality. Choose $z\in\widetilde{\cD}$ with sum one by Lemma 8. The matrices $P_\nu(z)/(\epsilon\eta)$ are bounded. In a subsequential limit their exterior part equals $uv^t$ since $z$ kills all other products of the limiting rows. The projection of $W_*$ onto both exterior sides consists solely of the unused slice spaces extended by zeros. This follows because every component in an ordinary used block has an internal side. Thus $u=\lambda u_i,v=\mu p_i$ at a common unused label by Section 3.

Subtract the internal parts of the normalized limits by further shears with coefficients of order $\epsilon,\eta$ in the scaled bases. Multiply all left leaf and node weights by $\lambda\epsilon$ and the right ones by $\mu\eta$. The scaled internal rows are unchanged and the exterior columns after division have the claimed limits. $\square$

### Joining and counting

At a block with all or all but one of its labels, each supplied by a tree or a single product, join them at a new ordinary root with unit weights. The inputs must have disjoint leaves and disjoint internal blocks, with destination outside them. For a duplicate test join just the two occurrences of a proposed common label at a special root.

The incoming root weights tend to zero. The supplied labels give the new root rows. On leaves of a different incoming tree a previously internal coordinate is exterior to that tree and therefore bounded after the leaf divisions. Its scaled contribution tends to zero. These facts give conditions 1 and 2, and condition 3 for the new root. Earlier bounds within any one subtree persist, since all weights on the same side received a common multiplier. Outside that subtree boundedness suffices for condition 3 at earlier nodes as their weights stay bounded.

For a duplicate test we also retain earlier constituents after they supply their labels. To check this, a shear on a disjoint set of internal blocks uses coordinates exterior to the retained tree, so changes its columns after the earlier leaf divisions by $o(1)$. If the shear is on a larger tree containing it, the earlier internal rows stay fixed. After division by earlier leaf weights, the exterior changes still tend to zero. Indeed the currently scaled source rows are bounded after division by current leaf weights, the coefficients in those rows tend to zero, and the ratios of current to earlier leaf weights remain bounded. This includes the last shears in Lemma 10. The same estimates preserve condition 3 since node weights are bounded. The original leaves are kept as well. Only finitely many steps and subsequences are needed.

Start with all blocks active and $D$ labels. While a block has all $r_\ell$ labels, combine them to give one new label by Lemma 10 and remove that block from the active set. The destination must be active. An internal destination is impossible. Any previously removed exterior block had every label when processed. A matching label there comes from a disjoint branch and would give an impossible special root. Indeed the consumed inputs are kept together in a single tree ever after, so if a removed block is exterior, its earlier inputs are disjoint from the current tree. The new label must likewise differ from all labels at its active destination.

This removes $r_\ell-1$ active labels in total at the step for block $\ell$. The last block cannot be processed for lack of a destination. Thus a nonempty list remains with exactly $r_\ell-1$ labels per block by counting. Process one of them. Its destination now has all labels. Process that block including the incoming tree and continue. Every block on this chain is internal to the growing tree, and blocks removed before the chain remain excluded whenever exterior by the duplicate test. Each step needs a further unused block, a contradiction. This proves (6) over $\C$. For real data the complex lower bound and the real upper bound give the same conclusion. $\square$

## 9. Verification

### The formal proof

Lean checks Theorem 1 as stated. In `lean/Challenge.lean` the main declarations `main_result`, `original` and `enlarged` are checked against the two rank statements, including a second formulation with the closures written out. The statements use the ordinary topology on complex or real arrays, $d$ arbitrary factors per product for both lower bounds, literal powers over $\C$ and scalar-weighted real powers over $\R$. The challenge also checks dimensions, symmetry, the zero-one condition and the entries of the direct sum. The internal lemmas are implementation steps outside this statement comparison.

The formal proof uses a fixed free ultrafilter on sequences and its field of complex germs to implement the limit argument. Each factor can be normalized at a largest entry to have a nonzero limit. The omitted-slot spaces are controlled by literal unit minors. A product limit is invariant under swapping any two coordinates, by choosing a third slot to omit. In a chart with old letter $b$ set to one in each factor, use one and then two occurrences of a letter $c$ against $b$ elsewhere. After omitting a third slot, a fourth position still contains $b$. The two words agree in the resulting slice tests and force the same zero-one equations as in Section 4. For duplicate labels the normalized coordinate differences give a tangent. The formal proof tests the new coordinates of this tangent with singleton and two-letter masks. Finally the formula for the sum over a subset interval proves independence after any deletion. The upper bound uses (10) and a real specialization.

Use Lean 4.34.1 in a built checkout of mathlib at commit

    d13f23b723b8a846827a245b89c10fc7d3f11612

Set `PACKAGE` to the absolute path to the unpacked directory. Run from that mathlib checkout

    lake env sh "$PACKAGE/lean/check.sh"

The script builds in a temporary directory with three threads per invocation. A local compile took about 26 seconds on an Apple M5 Max. Compare standard output to `lean/axioms.log`. All 13 reports from `#print axioms` list only `propext`, `Classical.choice` and `Quot.sound`. The proof uses no extra axioms, placeholders or `native_decide`. Set `CHECK_FRESH=1` for a further kernel replay including imported declarations. This takes several more minutes.

### Finite checks

The proof on paper is independent of these calculations. Both programs generate all coordinates they need from the parameters. No search records or stored ranks are used as evidence.

**Computational result 11.** For the cubic with capacities $2,2,2,1$ and the quartic in (1), the numbers of ordered old words through degree $d$ are $2379,780$. The counts of entries equal to one after including the disjoint power are $508,501$. At the $53$ and $31$ labels respectively the linearized equal-product equations in degree $k$ have ranks $12$ and $4$ modulo both $1009$ and $103$.

*Verification.* The first program groups old words by reduced exponent, checks the signed moments and the coefficients of the masks by a product of univariate interpolation matrices. There are $d v^{d-1}$ ordered entries with one mask, plus the scalar entry. The second program groups by tuples of actual values, checks their independence modulo $103$ after removing repetitions and calculates the weights from (14). The derivative matrices are computed by exact centered differences at steps one and two in the first program and by deleting each factor in turn in the second.

**Computational result 12.** For consecutive integer nodes starting at zero the values of $c_1,\ldots,c_d$ computed over the two prime fields of orders $1009$ and $103$ are
$$
 \begin{array}{c|l}
 (m,n)&\text{ranks}\\ \hline
 (3,4)&5,14,28,46,59,64\\
 (5,7)&5,14,28,47,71,100,133,163,182,193,198
 \end{array}
$$

*Verification.* The first program enumerates products of the five coordinate functions, checks the moments with binomial weights over the integers and eliminates evaluation rows modulo $1009$. The second uses intervals of exponents in (17), reduces powers by the two node polynomials modulo $103$ and eliminates sparse coefficient vectors starting at the opposite end. Evaluation in the rectangular basis is invertible on the full grid over each field. These checks make no assertion that every intermediate rank must be the same for other node choices.

From the unpacked directory use Python 3.8 or later with assertions enabled. Only the standard library is needed.

    python3 verify/check.py
    python3 verify/stress.py

The expected output is

\begingroup\scriptsize

    Old words 2379 and 780. Constant entries with value one 508 and 501.
    Integer grid moments vanish. All tabulated ranks agree modulo 1009.
    Independent counts agree. Tangent ranks 12 at 53 labels and 4 at 31 labels modulo 103.
    Polynomial remainders confirm the grid ranks modulo 103.
    Rejected 17 mutations and refused optimized execution and import.

\endgroup

Each run used one process for the arithmetic and took under two seconds locally on an Apple M5 Max. The second program includes 17 negative controls with altered columns, dimensions, capacities, label coverage and moduli. It tests refusal of optimized execution and import. See `logs/` for the individual timings.

## 10. Scope and limits

Theorem 1 is the formal result. The separate families in Theorem 2, the extensions in Corollary 3 and Theorems 4 and 5, and the general criterion are proved on paper. In particular the comparisons at several scales in Lemmas 8–10 need independent mathematical review. Formula (6) for mixtures only uses grids satisfying the extra restriction there. The exact partner formula (5) concerns ordinary rank. Neither minimality in the number of variables nor a general equality of ordinary and symmetric border ranks is asserted.

We use the accounts of Schönhage in [3] and of the real binary monomial calculation in [8]. We did not consult the original papers for those two historical comparisons. The Python files are supplied here under the MIT license. Parts of `Limits.lean`, `Moving.lean` and `Slices.lean` adapt the author's code accompanying [4, 5], also MIT licensed. The remaining formal proof was written for this construction. Lean and mathlib are separate dependencies.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex was used in finding the constructions, developing and testing the arguments, writing the formal proof and preparing the manuscript.

## References

\raggedright

1. Jarosław Buczyński, Elisa Postinghel and Filip Rupniewski. *On Strassen's rank additivity for small three-way tensors*. 2019. [arXiv:1902.06582v2](https://arxiv.org/abs/1902.06582v2).
2. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. 2026. [arXiv:2610.24982v1](https://arxiv.org/abs/2610.24982v1).
3. Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek and Jeroen Zuiddam. *Border rank non-additivity for higher order tensors*. 2021. [arXiv:2007.05458v2](https://arxiv.org/abs/2007.05458v2).
4. Aditya Reddy Pullagurla. *Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)*. 2026. [doi:10.5281/zenodo.25544784](https://doi.org/10.5281/zenodo.25544784).
5. Aditya Reddy Pullagurla. *Adding a disjoint cube can leave both border ranks unchanged (computer-assisted)*. Zenodo, 2026. [doi:10.5281/zenodo.25573112](https://doi.org/10.5281/zenodo.25573112).
6. Jarosław Buczyński and J. M. Landsberg. *Ranks of tensors and a generalization of secant varieties*. 2012. [arXiv:0909.4262v5](https://arxiv.org/abs/0909.4262v5).
7. Yaroslav Shitov. *A counterexample to Comon's conjecture*. 2017. [arXiv:1705.08740v2](https://arxiv.org/abs/1705.08740v2).
8. Enrico Carlini, Mario Kummer, Alessandro Oneto and Emanuele Ventura. *On the real rank of monomials*. 2016. [arXiv:1602.01151v3](https://arxiv.org/abs/1602.01151v3).
9. Genrich R. Belitskii and Vladimir V. Sergeichuk. *Congruence of multilinear forms*. 2007. [arXiv:0710.0834v1](https://arxiv.org/abs/0710.0834v1).
10. Binjie Guo, Aisheng Mo, Ruitong Li, Xinle Deng, Yuxuan Li, Yue Fei and Guowei Su. *EPOCH: Reliable Discovery through Evidence-Governed Search*. 2026. [arXiv:2610.06986v2](https://arxiv.org/abs/2610.06986v2).
