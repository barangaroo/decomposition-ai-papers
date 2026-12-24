---
title: "Components and border ranks of the fourteenth cactus variety (computer-assisted)"
subtitle: "A smoothable cover and a classification for Veronese embeddings"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "13 December 2026 · doi:10.5281/zenodo.25544782 · Preprint, not peer reviewed"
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
 - \newcommand{\PP}{\mathbb P}
 - \newcommand{\Sym}{\operatorname{Sym}}
 - \newcommand{\Ann}{\operatorname{Ann}}
 - \newcommand{\Spec}{\operatorname{Spec}}
 - \newcommand{\rk}{\operatorname{rank}}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\sbr}{\underline{\mathrm R}_{\mathrm{sym}}}
 - \newcommand{\Hom}{\operatorname{Hom}}
 - \newcommand{\End}{\operatorname{End}}
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\mm}{\mathfrak m}
---

## Abstract

We determine the irreducible components of the fourteenth cactus variety of every Veronese embedding of $\PP^n$ over $\C$. It differs from the fourteenth secant variety exactly for cubics with $n\ge8$ and for degrees at least four with $n\ge6$. In those cases there are two components. In degree at least four every point of the difference has ordinary and symmetric border rank 15. For cubics both conclusions hold at a general point of the second component. At the nine-variable threshold we exclude ordinary border rank fourteen using a single space of matrices and two orders of a deformation. The upper bound comes from a statement for every smooth projective variety. Each Gorenstein scheme of length 14 lies in a smoothable scheme of length at most 15. We give a quintic showing that a higher-degree membership algorithm fails when applied unchanged in degree five. We also exhibit separating equations of degree $414$ on quintics and sextics. Gałązka, Mańdziuk and Rupniewski had determined the components in degrees at least five for $n\ge6$. Independent exact programs check the finite rank and lifting calculations.

## 1. Results and context

Let $X\subset\PP E$ be a complex projective variety. Write $\sigma_r(X)$ for the closure of the union of the spans of at most $r$ points of $X$. Allowing finite subschemes of length at most $r$ in place of points gives the cactus variety $\kappa_r(X)$, again with closure. The least $r$ for membership in these two varieties gives border rank and border cactus rank respectively. Cactus rank uses the actual scheme spans before closure. We work over $\C$ throughout. The closures of the constructible sets used here agree in the Zariski and complex topologies.

For $F\in\Sym^d E$ we use $\sbr(F)$ for border rank with respect to the Veronese variety $X_d=\nu_d(\PP E)$ and $\br(F)$ for ordinary border rank with respect to the Segre variety in $\PP E^{\otimes d}$. Thus the latter allows limits of sums of tensors with $d$ independent factors. We identify symmetric tensors with their diagonal polynomials using polarization.

**Theorem 1.** If $X$ is smooth, then
$$
\kappa_{14}(X)\ \subseteq\ \sigma_{15}(X).
$$
More precisely, each finite Gorenstein subscheme of $X$ of length at most 14 is contained in a smoothable subscheme of length at most 15. In particular the inclusion holds for all Segre–Veronese embeddings, with the indicated partial symmetry.

**Theorem 2.** Let $n=\dim E-1\ge6$ and $d\ge4$. Then $\kappa_{14}(X_d)$ has exactly two irreducible components, $\sigma_{14}(X_d)$ and the variety $Y_d$ described below. For every $[F]\in\kappa_{14}(X_d)$,
$$
 [F]\notin\sigma_{14}(X_d)
 \quad\Longleftrightarrow\quad
 \br(F)>14.
$$
When these conditions hold,
$$
 \br(F)=\sbr(F)=15.
$$
Both cactus ranks and both border cactus ranks, with respect to the Segre and Veronese varieties, then equal $14$.

Here is a test within $\kappa_{14}(X_d)$. Try each linear factor $t$ of multiplicity at least $d-3$. Choose a complement $E'$ to $\C t$ and write
$$
 F=t^{d-3}(f+tQ+t^2 L+t^3 c),\qquad
 (f,Q,L,c)\in\Sym^3 E'\oplus\Sym^2 E'\oplus E'\oplus\C .
 \tag{1}
$$
The variety $Y_d$ consists of the forms admitting (1) with a six-dimensional $U\subset E'$ such that $f\in\Sym^3 U$ and $Q\in U E'$. It has dimension $14n+5$. For $n=6$ the divisibility alone describes $Y_d$. The test returns **outside** the secant variety exactly when some such presentation has $f$ concise on $U$ and
$$
 \Sym^2 I_2(f)\longrightarrow\Sym^4 U^*,\qquad
 I_2(f)=\ker\big(\Sym^2 U^*\longrightarrow U,\ p\mapsto p\mathbin{\lrcorner} f\big)
 \tag{2}
$$
injective under multiplication. Concise means that no proper subspace supports the form. When $f$ is concise in six variables its space $U$ is determined by second derivatives. In changing the complement, the quadratic term changes, after identification, only by a first derivative of $f$. Thus one complement per factor suffices.

In particular, for all $n,d\ge1$ the complete list of components is
$$
\begin{array}{c|c}
\text{range} &\text{irreducible components of }\kappa_{14}(X_d)\\ \hline
 d\ge4,\ n\ge6 & \sigma_{14}(X_d),\ Y_d\\
 d=3,\ n\ge8 & \sigma_{14}(X_d),\ Y_d\\
 \text{otherwise}&\sigma_{14}(X_d).
\end{array}
$$
For cubics the same incidence defines $Y_3$, with $t$ an auxiliary variable direction in (1). We prove in Theorem 15 that $\kappa_{14}(X_3)$ has exactly the two components $\sigma_{14}(X_3)$ and $Y_3$ for $n\ge9$. Both border ranks are fifteen at a general point of $Y_3$. Theorems 16 and 19 give both conclusions also for $n=8$. Theorem 18 proves containment in eight variables by interpolation with two prescribed tangents. In degree three we give no criterion covering every point of the second component.

**Earlier results.** Casnati, Jelisiejew and Notari [1, Theorem 6.17] locate the first possible failure of smoothability for finite Gorenstein algebras at length $14$. Through length $13$ one obtains $\kappa_r=\sigma_r$ on smooth varieties by the same passage to schemes used below. Jelisiejew [2, Theorem 1.1 and Proposition 3.8] identifies the smoothable locus among algebras of Hilbert function $(1,6,6,1)$. Test (2) is his multiplication test.

Gałązka, Mańdziuk and Rupniewski [3, Theorem 1.3, Corollary 1.4 and Lemma 5.3] describe the two components for $n\ge6$ and $d\ge5$. Their Proposition 5.7 gives symmetric exclusion from the secant for a presentation with nonsmoothable dehomogenization of the specified Hilbert function from degree five. Their Lemma 5.9 and Theorem 1.6 give an equivalence and an algorithm for $n\ge6$ and $d\ge6$. Remark 5.10 records the open case of applying the algorithm in degree five and the question of an explicit separating equation on sextics. We extend the component calculation to degree four and to cubics. In degrees at least four we determine both border ranks on the difference. The degree-five example concerns applying the steps of [3] unchanged below the stated range.

Bernardi, Jelisiejew, Macias Marques and Ranestad [7, proof of Proposition 39 and the formula preceding Corollary 44] study the cubic family used here. Their dimension formula gives $14n+5$ for $Y_3$ when $n\ge7$. At length fourteen this is below the expected secant dimension, so a dimension comparison alone does not establish a second component. Section 10 describes the degree of the support map in their even-length parameterization.

Doležálek and Michałek [4, Theorem 1.1, Lemma 3.10 and Example 5.7] give determinantal equations and study minor flattenings. Doležálek, Jagiełła, Oszer, Seynnaeve and Stastny [5, Section 4 and Corollary 7.9] relate flattening ranks to tangent spaces. We explain in Section 8 how the existing three-minor construction gives equations of degree $1095$ for $G_d$ with $d\ge5$. We use the tangent-space calculation for a pair of matrices of linear forms and use the double exterior product from Mańdziuk [6, Lemma 4.6 and Remark 4.7] for smaller separating equations and the cubic examples. The proof in Sections 4–6 constrains simultaneous limits of evaluation spaces, in the spirit of border apolarity. No equations from the later sections are needed for that argument.

On 13 December 2026 we searched arXiv, Zenodo, GitHub and the web for cubic components, smoothable covers and equations. OpenAlex returned individual records but rate limited the initial citation queries. No priority is claimed. Figure 1 displays the complete $(n,d)$ component classification of $\kappa_{14}(\nu_d(\PP^n))$, and Table 1 compares our theorems with the prior works cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[x=0.82cm,y=0.72cm,>=stealth,font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact component classification of $\kappa_{14}(\nu_d(\PP^n))$ for $1\le n\le 10$ and $2\le d\le 7$ (generated by \texttt{paper/figures/make\_fig1.py} from Theorems 2, 15, 16, 18 and 19). Open circles: single component $\sigma_{14}(X_d)$. Filled triangles: two components $\sigma_{14}(X_d), Y_d$ established here ($d=4, n\ge6$; $d=3, n\ge8$). Filled circles: $d\ge5, n\ge6$, where components were determined in [3] and $\br=\sbr=15$ on the difference is proved here.}
\end{figure}

| Source | Setting and hypotheses | Result |
|---|---|---|
| Casnati–Jelisiejew–Notari [1, Thm. 6.17, Rem. 6.18] | Finite Gorenstein algebras over $\C$ | Smoothable up to length $13$; at length $14$ smoothable or local with Hilbert fn. $(1,6,6,1)$ (Thm. 6.17); a general such local algebra is nonsmoothable (Rem. 6.18, via Iarrobino–Kanev's tangent-space count) |
| Jelisiejew [2, Thm. 1.1, Prop. 3.8] | Length-14 Gorenstein algebras, Hilbert fn. $(1,6,6,1)$ | Smoothability criterion via multiplication test (2) |
| Gałązka–Mańdziuk–Rupniewski [3, Thm. 1.3, 1.6] | Veronese $\nu_d(\PP^n)$, $n\ge 6$, $d\ge 5$ (alg. $d\ge 6$) | Two components $\sigma_{14}, Y_d$; $d\ge6$ membership algorithm |
| Bernardi–Jelisiejew–Macias Marques–Ranestad [7, proof of Prop. 39 and formula before Cor. 44] | Cubics ($d=3$), $n\ge 7$ | Dimension formula $\dim Y_3 = 14n+5$ |
| This paper (Theorem 1) | Any smooth projective variety $X$ over $\C$ | $\kappa_{14}(X)\subseteq\sigma_{15}(X)$ (smoothable length-15 cover) |
| This paper (Theorems 2, 15, 16, 18, 19; Cor. 13, Lem. 14) | Veronese $\nu_d(\PP^n)$, all $n,d\ge 1$ | Complete components; $\br=\sbr=15$ on $\kappa_{14} \backslash \sigma_{14}$ ($d\ge4, n\ge6$) and at general points of $Y_3$ ($d=3, n\ge8$); deg-$414$ separating equations on $G_d$ ($d\ge5$) and $F_{11}$ ($d=3, n=10$) |

Table: Summary of prior results on length-14 cactus varieties alongside the main theorems of this paper.

## 2. A cover by fifteen points in the limit

A finite algebra is **smoothable** if its multiplication is a limit, up to changes of basis, of products of copies of $\C$ of the same dimension. This agrees with the definition by a flat limit of reduced schemes. For clarity, an embedded smoothing gives such products by choosing a basis in the finite flat family. Conversely, generators of the limit algebra still generate under small perturbations of multiplication, by testing a basis of monomials. Their evaluation kernels give an embedded smoothing. The same argument with a cyclic vector will be useful in Section 6.

For a finite Gorenstein algebra $A$ one can take a linear functional $\lambda$ with $\lambda(ab)$ a perfect pairing. In the local case choose it nonzero on the one-dimensional socle, since every nonzero ideal meets the socle. Conversely such a pairing characterizes the finite Gorenstein condition, by duality with the regular module. We use the following facts from [1, Theorem 6.17] and [2, Theorem 1.1, Lemma 3.5 and Proposition 3.8].

**Proposition 3.** A nonsmoothable Gorenstein algebra of length at most $14$ is local with Hilbert function $(1,6,6,1)$. For the graded apolar algebra $A_f$ of a concise six-variable cubic $f$, nonsmoothability is equivalent to injectivity in (2). In that case the tangent dimension at $\Spec A_f$ in the Hilbert scheme of fourteen points of affine six-space is $76$.

In [2], the degree-four quotient by the square of the apolar ideal has dimension six exactly when the $120$ quadratic products in (2) are independent, since $\dim\Sym^4\C^6=126$. Lemma 3.5 there gives the tangent dimension in that case. The degeneracy divisor is identified with the intersection with the smoothable component in Proposition 3.8. We will use this criterion even at special concise cubics.

Here is the algebra in coordinates. For a local $A$ with that Hilbert function, let $s$ generate $\mm^3$ with $\lambda(s)=1$. The multiplication pairing between $\mm/\mm^2$ and $\mm^2/\mm^3$ with values in $\C s$ is perfect. Indeed its right kernel is zero by the socle condition, and the dimensions agree. Lift dual bases to $e_i,v_i$, $1\le i\le6$, with $\lambda(v_i)=0$. Subtracting $\frac12\sum_j\lambda(e_i e_j)v_j$ from each $e_i$ kills all the $\lambda(e_i e_j)$. The products in the resulting basis, apart from the unit, are
$$
 e_i e_j=\sum_k f_{ijk}v_k,\qquad e_i v_j=\delta_{ij}s,\qquad
 f_{ijk}=\lambda(e_i e_j e_k),
 \tag{3}
$$
with other products zero. The tensor $f$ is symmetric and concise since $\mm^2/\mm^3$ is generated by the products in (3). This presents $A_f=\Sym V/\Ann(f)$ with $V=\mm/\mm^2$ and $f\in\Sym^3 V^*$. Indeed the kernels of products of generators in degrees one through three are exactly the contraction kernels, and higher products vanish. We take contractions of the multilinear tensor, so uniform factors from differentiation do not affect a homogeneous annihilator.

**Lemma 4.** For each concise $f\in\Sym^3(\C^6)^*$ the origin-supported $\Spec A_f$ in affine six-space is contained in the flat limit of fifteen distinct points.

*Proof.* Start with the seven coordinate vectors of $\C^7$ and the rows of
$$
 R=\begin{pmatrix}
 1&1&0&0&0&-1&0\\
 0&1&1&0&-1&1&0\\
 0&1&0&0&1&0&1\\
 0&0&1&1&1&0&-1\\
 -1&0&0&1&0&0&1\\
 1&0&-1&1&0&1&0\\
 1&-1&1&0&0&0&1\\
 0&0&0&-1&1&1&0
 \end{pmatrix}.
$$
We have $R^\top R=4I$. If $l$ is the sum of coordinates, each of these vectors $v$ has $l(v)\ne0$. In coordinates $(l,v_1,\dots,v_6)$ write the normalized vector as $(1,u_i)$. Give it weight $w_i=4l(v)^2$ on the coordinate vectors and $w_i=-l(v)^2$ on the rows. Thus
$$
 \sum_{i=1}^{15}w_i(1,u_i)^{\otimes2}=0.
 \tag{4}
$$

The map $(w,u)\mapsto\sum_i w_i(1,u_i)^{\otimes3}$ into an $84$-space has surjective differential here. A cubic annihilating the differential must vanish with its affine derivatives at the points since the weights are nonzero. By homogeneity this means singularity in the original coordinates. The coordinate points leave only the $35$ squarefree monomials. On these, use the indicated partial derivatives in increasing order at each row of $R$,
$$
 13457,\quad1234567,\quad12346,\quad1234567,\quad12356,\quad12345,\quad4,\quad\varnothing .
$$
In lexicographic order of triples $a<b<c$, the entry of derivative $j$ is zero off the triple and the product of the other two coordinates on it. This square matrix has determinant $2304$ by integer elimination. Section 12 gives two checks.

The submersion theorem now permits an open set of cubic moments $f=\sum_i w_i u_i^{\otimes3}$ with *all* moments through degree two fixed at zero. The original points are distinct, so they remain distinct locally. This gives a Zariski dense family of $f$. For each, take the limit of the points $z u_i$ as $z\to0$ in the Hilbert scheme of projective six-space. The limit has length $15$ and is supported at the origin. Its ideal is contained in $\Ann(f)$. Indeed, for polynomials $P$ of bounded degree the functionals
$$
 P\longmapsto z^{-3}\sum_i w_i P(z u_i)
$$
converge to pairing the cubic part with $f$. A limit equation lifts locally to equations of the moving points with convergent coefficients. To see this, use an affine monomial basis of the limit algebra. In the nearby algebras subtract the representative in that basis, whose coefficients converge to zero for a limit equation. Applying the functionals to each lifted equation times an arbitrary monomial proves the asserted inclusion in every degree.

Finally punctual length-$15$ ideals at the origin contain $\mm^{15}$ for the ambient maximal ideal. They form a projective set in a Grassmannian of the truncated ring, cut out by stability under multiplication. Being in the closure of reduced schemes is a closed condition there. Inclusion in $\Ann(f)$ is also closed in the pair of the ideal and $f$, by the monomial pairings above. Projection with the punctual ideal as projective parameter gives the conclusion for every concise $f$. $\square$

*Proof of Theorem 1.* A vector in the span of a finite scheme comes from a functional on its coordinate algebra after trivializing the hyperplane bundle, for example in an affine patch containing the support. Quotient the algebra by $\{a:\lambda(ab)=0\text{ for all } b\}$. This ideal lies in $\ker\lambda$, so the vector lies in the span of the resulting Gorenstein subscheme. A smoothable scheme of length $r$ contributes only points of $\sigma_r(X)$, by deforming the functional in a local basis. By Proposition 3 it remains to handle an embedded local scheme with algebra (3).

Use local coordinates at its support on the smooth variety. Lift their images along the surjection $B\to A_f$ of Lemma 4. The local algebra $B$ has embedding dimension six, since it is a quotient in six variables and maps onto $A_f$. Thus the map on cotangent spaces is an isomorphism. The lifted coordinates generate $B$ and embed its spectrum in $X$ extending the original embedding. This argument uses only finite Taylor expansions in smooth local coordinates, or equivalently the completed local ring.

For detail on embedded smoothability here, in a small complex coordinate chart take the same coordinate elements in a family of algebra structures tending to $B$, using the locally trivialized vector space. The generating condition is open. Their joint values at reduced fibers tend to the support since the eigenvalues of each centered multiplication matrix tend to zero. These tuples give distinct points in the chart. Evaluation of any holomorphic coordinate function of the projective embedding converges in the algebras to its value on $B$. Indeed the commuting limit matrices for centered coordinates are strictly triangular in a basis adapted to powers of the maximal ideal. A fixed rescaling of this basis makes their norms small enough for absolute convergence of the Taylor series in a common neighborhood. This also proves embedded smoothability in a smooth ambient variety for the earlier local smoothable cases. For disjoint supports use disjoint charts. We obtain the inclusion on actual spans and then on their closure. $\square$

## 3. From schemes to padded cubics

**Lemma 5.** For $d\ge4$ and $n\ge6$, we have $\kappa_{14}(X_d)=\sigma_{14}(X_d)\cup Y_d$. The set $Y_d$ is closed and irreducible of dimension $14n+5$. All points in it admit actual scheme presentations of length at most fourteen. A presentation (1) satisfying the subspace conditions gives a point of $\sigma_{14}(X_d)$ unless $f$ is concise on $U$ and (2) is injective.

*Proof.* Fix $t$ and a complement $E'$. Put $V'=(E')^*$ and $S=\Sym V'$. Define a functional $\lambda$ on $S$ by the moments of (1). More explicitly, for $x\in V'$ and $0\le j\le d$ take
$$
 \lambda(x^j)=F_j(x)/\binom dj,\qquad
 (F_0,F_1,F_2,F_3)=(c,L,Q,f),\quad F_j=0\ (j>3),
$$
and take all higher moments zero. Then $F$ on $(a,x)$ is $\lambda((a+x)^d)$. This is the same factorial adjustment, up to a common factor in differential notation, as [3, Definition 1.2]. Divide out the radical of the product pairing on $S$ to get a local Gorenstein algebra. Its length is the rank of that pairing. The presentation by a functional gives an actual span on $X_d$ by mapping linear coordinates to $1$ and the generators of the algebra.

When $f\ne0$, let $m$ be its number of essential variables and let $N=\{x\in V':f(x,-,-)=0\}$. The length is
$$
 2+2m+\rk(Q|_N).
 \tag{5}
$$
Indeed the unit pairs with a cubic giving one invertible two-dimensional block. After removing it, the degree-one by degree-two block has rank $m$ and the only further contribution is the quadratic pairing on its left kernel $N$. This follows by choosing complementary bases for the nondegenerate part of the rectangular block. The linear moments against the unit can be cleared using the chosen cubic. If $f=0$, the length is at most $2+\rk Q$ by the same block calculation.

Now $Q\in U E'$ implies that $Q$ vanishes on $U^\perp\times U^\perp$. The codimension of $U^\perp$ in $N$ is $6-m$, so $\rk(Q|_N)\le 2(6-m)$, and $\rk Q\le12$ when $f=0$. The length is therefore at most fourteen. In the cubic case the dimension of the square of the maximal ideal modulo its cube is $m$, by the degree-two pairing with linear forms, and the cube is the socle. Proposition 3 shows that nonsmoothability requires $m=6$, in which case the algebra is isomorphic to $A_f$ by (3). In fact the images of the six essential input directions give a basis modulo the square, and the triple products are the cubic moments up to a common nonzero scalar. This proves the last assertion.

Conversely, an actual span outside $\sigma_{14}$ gives a nonsmoothable local Gorenstein quotient by the argument of Theorem 1. Take $t$ to be its support. The linear coordinates complementary to the unit map into $\mm$, so terms of affine degree above three vanish. The map $V'\to\mm/\mm^2$ is onto. Its dual image is a six-space $U$ supporting $f$. Since $(\mm^2)^2=0$, $Q$ vanishes on $U^\perp\times U^\perp$, giving exactly $Q\in U E'$.

The incidence described by (1), with $[t]$ and a six-space in $E/\C t$ specified, is a projective bundle over a Grassmann bundle. The subspace conditions are linear of constant dimension in each fiber and invariant under changing the splitting. Its image $Y_d$ is closed and irreducible. Hence the preceding containments on actual spans give equality on closures as well. The incidence dimension is
$$
 n+6(n-6)+\big(56+(6n-15)+n+1\big)-1=14n+5.
$$
Here $\dim U E'=6n-15$. A general $f$ is concise on $U$, which then determines $U$ once $t$ is fixed. There are only finitely many choices of $[t]$ since $d-3>0$. This proves the dimension claim. $\square$

If $f$ is concise and (2) is injective, scale the variables of $E'$ by $b$ and divide (1) by $b^3$. As $b\to\infty$ the limit is $t^{d-3}f$. Contracting $d-4$ times against the unit direction and restricting to the seven variables gives a nonzero multiple of $t f$. None of these operations increases ordinary border rank. The task is therefore to rule out ordinary border rank fourteen for this quartic. This is where we must allow independent evaluations in different tensor slots.

## 4. Polar spaces and two-dimensional enlargements

Until Section 7, let $V$ be six-dimensional and let $f\in\Sym^3 V^*$ be concise with (2) injective. Write
$$
 R=\{f_a=f(a,-,-):a\in V\},\qquad I=R^\perp\subset\Sym^2 V.
$$
The same pairing of monomials and symmetric tensors is used on every pair of slots. The minimum rank property below is needed to distinguish an extra matrix from a polar.

**Lemma 6.** Every nonzero polar in $R$ has rank at least three. For a fixed three-space $K\subset V$, the space of $a$ with $K\subseteq\ker f_a$ has dimension at most one.

*Proof.* Suppose $a\ne0$ and $U\subseteq\ker f_a$ has dimension four. Then $aU\subset I$. Also $D=I\cap\Sym^2 U$ has dimension at least five since $\Sym^2 U$ maps into the annihilator of $a$ under contraction. If $a\in U$, choose $q\in D$ outside $aU$. The product $a^2 q$ is a sum of products from $aU$, by expanding $q$ in $U$. This relation is nonzero in $\Sym^2 I$, since $a^2\in aU$ and $q\notin aU$.

If $a\notin U$, the map $U\otimes D\to\Sym^3 U$ has a nonzero kernel. The source has dimension at least $20$ and the target has dimension $20$. If $f|_U\ne0$, it annihilates the image. If $f|_U=0$, the contraction of $\Sym^2 U$ lands in the annihilator of $U$, so $\dim D\ge8$. Multiply a nonzero kernel relation by $a$. This is nonzero in $\Sym^2 I$ because $aU$ and $D$ are disjoint. Either case contradicts (2). Finally a pencil of quadratic forms on $V/K$ contains a singular member over $\C$, which proves the second claim. $\square$

**Lemma 7.** Suppose $U\subset V$ has dimension at least four and $A:U\to V$ satisfies
$$
 r(x,y)=(Ax)y-(Ay)x\ \in I \qquad(x,y\in U).
$$
Then $A$ agrees with a scalar multiple of inclusion on a hyperplane in $U$.

*Proof.* The quadrics $r(x,y)$ are two-row minors. Hence
$$
 r(x,y)r(z,w)-r(x,z)r(y,w)+r(x,w)r(y,z)=0
$$
in $\Sym^4 V$. By (2) the identity holds already in $\Sym^2 I$. Evaluating at any functional on $I$ gives the Plücker relations for an alternating form on $U$. Thus the subspace of such forms consists of forms of rank at most two. The two-planes supporting the nonzero forms meet pairwise, since each sum is again decomposable. They either contain a common line or are all in a three-space. Indeed take two distinct planes, with intersection a line and sum a three-space. A plane missing the line must be in the three-space. Its presence excludes every plane containing the line but extending outside the three-space. A family with at most one plane already has a common line if nonempty.

In the first case $r$ vanishes on the hyperplane annihilating the common line. In the second, some nonzero $x\in U$ satisfies $r(x,y)=0$ for all $y\in U$. If all forms vanish we have that conclusion as well. For independent $x,y$, the polynomial identity $(Ax)y=x(Ay)$ makes $Ax$ and $Ay$ the same scalar multiples of $x,y$ respectively. This gives the assertion in both cases. $\square$

### Three ordered slots

Let $P_{ij}\subset V^*\otimes V^*$ be a space on each of the pairs $12,13,23$, containing $R$ with $\dim(P_{ij}/R)=k_{ij}\le2$. Define $L$ as the space of tensors $g$ in three ordered slots whose slices on each pair belong to the specified $P_{ij}$. We use mode rank to mean the rank of contraction in one slot into the tensor product of the other slots.

**Lemma 8.** With $a\le b\le c$ the sorted values of $k_{ij}$, we have
$$
 \dim L\ \le\
 \begin{cases}
 1 & a=0,\\
 1+b & a=1,\\
 5 & a=2 .
 \end{cases} \tag{6}
$$
When all three values are one, $L$ is contained in the span of $f$ and at most one decomposable tensor.

*Proof.* For a fixed $g\in L$, let $U_i$ be the kernel of the slice map in slot $i$ modulo $R$ on the complementary pair $jk$. Its codimension is at most $k_{jk}$. By concision there is a unique $A_i:U_i\to V$ such that $g$ restricted in slot $i$ is $f$ with $A_i$ applied to that slot. In particular
$$
 f(A_i x,y,-)=f(x,A_j y,-)
 \quad (x\in U_i,\ y\in U_j,\ i\ne j).
 \tag{7}
$$
The maps agree on intersections. For $x\in U_i\cap U_j$, the polar of $(A_i-A_j)x$ annihilates $U_k$ by (7), hence is zero by Lemma 6.

We first justify applying Lemma 7 to at least one $A_i$. If no two $U_i$ sum to $V$, any pair intersects in codimension at most one in each of its members. On $U_i$ the alternating expression of Lemma 7 belongs to $I$ whenever one input is in $U_i\cap U_j$, by (7). This suffices by alternation. If $U_j+U_k=V$, use $A_i$ on the remaining space. For example for $i=1$ and $x,y\in U_1$ the difference
$$
 g(x,y,z)-g(y,x,z)
$$
vanishes for $z\in U_3$. For $z\in U_2$ we can first interchange the last two inputs separately in each term because $x,y\in U_1$, then use symmetry in slots one and three. Thus the same difference vanishes for all $z$. This proves the required condition.

Subtract $c_0 f$ using the scalar from Lemma 7 and shift each map by the same scalar, replacing it by $x\mapsto A_i x-c_0 x$. Denote the resulting tensor by $h$. One map now vanishes on a three-space $K$. By (7) the other two have image in a common space of dimension at most one by Lemma 6. If one map vanishes entirely then all do, by (7) and the minimum polar rank. In this case $h$ has mode ranks bounded by $k_{jk}$ in the respective complementary slots.

Otherwise each of the other two maps has rank one, so applying the same reasoning to the kernel of either gives a common image line for all three. Write $A_i x=\ell_i(x)v$ for the shifted maps. Equation (7) becomes
$$
 \ell_i(x) f_v(y,-)=\ell_j(y) f_v(x,-).
$$
The restrictions of $f_v$ to the $U_i$ have one-dimensional image in the same line. Hence $f_v$ has rank three and each $U_i$ is the same four-space, the preimage of that line. Each $\ker\ell_i$ in this four-space equals $N=\ker f_v$. Now $h$ vanishes on $N$ in each slot and has the nonsingular ternary slice $f_v$ in each mode up to scale. In each mode its rank is three. Indeed on the complementary pair a rank-three slice forces rank at least three in both slots. This case needs all $k_{ij}=2$.

### Linearity and the smaller cases

In every case $g$ differs from a scalar multiple of $f$ by a tensor of mode ranks at most three. This scalar is unique. Otherwise $f$ would be a sum of two tensors of mode ranks at most three. Concision makes the two mode supports complementary three-spaces in each slot. Contracting in the first slot to isolate one summand would give a three-space of polars supported in a fixed three-space in the second slot. By symmetry these have a common kernel of dimension at least three, contrary to Lemma 6.

These remainders form a linear complement $H$ to $\C f$ in $L$. Here are details of the linearity argument. Unless $L=\C f$, project the reduced projective locus of mode ranks at most three in $\PP L$ from $[f]$ onto $\PP(L/\C f)$. It is a morphism, bijective on closed points by existence and uniqueness. It is finite by properness and finite fibers. A component dominating the target already exhausts the source by uniqueness. The induced field extension has degree one by generic separability in characteristic zero. A finite birational map to a normal variety is an isomorphism, by integral closedness on affine opens. The pullback of $\mathcal O(1)$ is $\mathcal O(1)$ since the projection has no base point on the locus. Thus the inverse followed by inclusion into $\PP L$ is given by linear forms. This proves the claim.

If some $k$ is zero the remainders vanish. Suppose $k_{12}=1$. Every nonzero remainder is $B\otimes\ell$ with $\ell$ in slot three. In a linear space of such tensors either the first factor or the second is fixed up to scale, by testing sums of pairs. If $\ell$ is fixed then all first-slot supports of $B$ lie in a space of dimension at most $k_{13}$, since $P_{13}\cap(V^*\otimes\C\ell)$ injects into $P_{13}/R$ by Lemma 6. The $B$'s therefore inject into $P_{12}/R$ and $\dim H\le1$. If $B$ is fixed, projecting onto each of the other two pair quotients gives
$$
 \rk(B)\dim H\le\min(k_{13},k_{23}).
 \tag{8}
$$
Indeed the tensor product of a support of $B$ with the varying $\ell$-space lies in the corresponding pair space, and every matrix of that product has rank at most two. This proves (6) for $a\le1$, including the decomposable assertion. It also shows that if $a=1$ and $\dim H=2$, the remainders vary in only the slot opposite the specified edge with $k=1$ and have fixed rank-one factor on that edge.

### Two extra directions on every pair

It remains to prove $\dim H\le4$ when all three $k$'s are two. Take $h$ general in $H$, so all mode ranks are maximal there. We may assume $H\ne0$. For each slot write $N_i$ for its kernel on $h$ and $P_i=N_i^\perp$ for its support. For $k\in H$ and $n_i\in N_i$, lift this kernel vector for $h+t k$ to
$$
 n_i-t a_i+O(t^2).
$$
Such lifts exist locally by an invertible minor and maximality. The vector $a_i$ modulo $N_i$ is specified by
$$
 k(n_i,-,-)=h(a_i,-,-)
 \tag{9}
$$
in that slot. In particular it is bilinear in $k,n_i$. For two different slots we have
$$
 h(a_i,a_j,-)=0.
 \tag{10}
$$
Indeed evaluate the lifted kernel equation with $n_j$ fixed in slot $j$. In degree two in $t$ this gives $k(a_i,n_j,-)=0$, which is (10) by (9).

For a nonzero functional on $P_{jk}/R$, applying it to all complementary slices gives a linear map from $H$ to $V^*$ in slot $i$. The kernel has dimension at most two by the case $a=1$, restricting $P_{jk}$ to the preimage of the functional's kernel. In using that case, its small remainders are exactly the intersection with $H$ by uniqueness.

First suppose $h$ has all three mode ranks equal to three. The spaces $N_i$ are the same $N$ by the preceding analysis, also at nearby general members. We can lift the same $n\in N$ in all slots using the common kernel. Then all $a_i$ have the same class $a$ modulo $N$. Contract (10) against a vector giving the nonsingular ternary slice in the third slot. Thus $a$ is isotropic for a fixed nonsingular quadratic form on $V/N$. All these $a$ lie in one line, or all vanish. In fact for fixed $k$ their span as $n$ varies is totally isotropic, of dimension at most one. If two nonzero such maps had different image lines, evaluate both at one $n$ avoiding both kernels and vary the linear combination of the maps. This would give an isotropic plane.

In each mode choose a nonzero functional on $P_{jk}/R$ killing the image of this line under slicing $h$ and projecting. By (9) the resulting map $H\to V^*$ takes values in $N^\perp$ of dimension three. If $\dim H\ge5$, each of these three maps must have two-dimensional kernel. By (8) the kernel for slot one consists of tensors with a fixed rank-one factor on slots two and three, varying in a two-space in slot one. Likewise there is a family varying in slot two. On slots one and two we get two spaces of rank-one matrices, each of dimension two and each mapping onto $P_{12}/R$. A rank-one representative of any class is unique if it exists, by the rank-three minimum. These two spaces must be identical, which is impossible since one has a fixed second factor and the other has a fixed first factor. This gives the desired bound.

In the remaining case all mode ranks are at most two on $H$. If one maximal rank is one, the same common-factor argument as above gives $\dim H\le2$, now using two as the bound on every $k_{ij}$. Suppose all three maximal ranks are two. If the variation $a_i$ vanishes identically in one slot, (9) gives fixed support $P_i$ for that slot throughout $H$. Slicing there and reducing modulo $R$ embeds $H$ in $P_i\otimes(P_{jk}/R)$, of dimension four. Indeed a tensor in the kernel would have all these slices in $R$ and of rank at most two.

Otherwise for general $k$ each variation map is nonzero. By (10) its values give singular matrix slices of the concise $2\times2\times2$ tensor on the supports of $h$. To see this, take a nonzero $a_j$ in another slot. The matrix belonging to $a_i$ has $a_j$ in its kernel on the relevant quotient. In the two-dimensional slice pencil there are at most two singular lines. A pencil entirely of rank at most one would have a common factor and reduce one of the other mode ranks. Since $(k,n_i)\mapsto a_i$ is bilinear, its image lies in one fixed line by irreducibility. Choose a nonzero functional on $P_{jk}/R$ killing the projected slices of that line. By (9) the resulting map takes values in the two-space $P_i$ and has kernel of dimension at most two. This finishes the proof of Lemma 8. $\square$

## 5. Four ordered slots

Write $W=\C e\oplus V$ and $t\in W^*$ for the projection to the first coordinate. Let $T$ be the symmetric tensor with polynomial $4t f$. Thus $T(e,x,y,z)=f(x,y,z)$ on $V$, with the other homogeneous parts zero.

Suppose $\br(T)\le14$. For each approximating sum of fourteen products on four ordered slots, consider on every subset $S$ of at least two slots the span of the fourteen products restricted to $S$. We may perturb the factors to make all these dimensions fourteen, an open condition simultaneously attainable since each pair space has dimension $49$. Concretely, independence is nonempty for each subset by using basis tensors and the finite intersection of the dense open conditions is dense. Take a simultaneous limit in the product of Grassmannians. We get spaces $D_S\subseteq (W^*)^{\otimes S}$ of dimension $14$, with $T\in D_{1234}$ and contractions taking a space into the corresponding smaller space whenever at least two slots remain.

We may take the $D_S$ graded by the number of slots in $V^*$, calling this the degree. Act on each $V^*$ by the same scalar, fixing $t$, and take the limit at zero. The property of coming from a simultaneous limit is preserved since that closed family is invariant. The contraction inclusions are closed, and the line of $T$ is fixed. The limit exists, for example by taking lowest powers in Plücker coordinates, and is invariant under the grading action. In particular these spaces can still be approached by spans of products with matched term indices across the slots.

For a pair $ij$ the degree-one space contains all pairs $(x,x)$ with $x\in V^*$, representing $x\otimes t+t\otimes x$, by contracting $T$ in the other two slots. Its degree-two space contains $R$ for the same reason. Denote its three dimensions by
$$
 \delta_{ij},\quad 6+u_{ij},\quad 6+k_{ij},
 \qquad \delta_{ij}\in\{0,1\},\quad \delta_{ij}+u_{ij}+k_{ij}=2 .
 \tag{11}
$$
Write $U_{ij}\subset V^*$ for the possible differences of the degree-one pair, of dimension $u_{ij}$, and $P_{ij}$ for the degree-two space, of dimension $6+k_{ij}$. In larger subsets, specifying the slots in $V^*$ gives the components of a homogeneous tensor. For instance a degree-two tensor has one matrix for every pair. Comparing components with one occupied slot moved from $i$ to $j$ gives a difference supported in $U_{ij}$ in the moved slot. This follows by fixing all the other slots and using the degree-one pair constraint. The remaining occupied slots keep their labels. In particular the components agree under this identification whenever $u_{ij}=0$.

**Lemma 9.** Every pair has $\delta_{ij}=1$.

*Proof.* Consider a triple with a missing constant, say $\delta_{12}=0$. Its degree-zero space vanishes. In degree one a missing pair kills the coordinate in the opposite slot. With just the one missing pair the dimension is at most
$$
 \min\{u_{13}+u_{23},\ u_{12}+\min(u_{13},u_{23})\}.
$$
Indeed the two possible nonzero coordinates are in $U_{13},U_{23}$ and their difference is in $U_{12}$. With two missing pairs the bound is the smaller of their two $u$'s. With three it is zero.

For degree two label the three edges $i,j,l$ in any order, using $u_i,k_i$ as edge values. Project to the matrix on edge $i$. When it vanishes, the matrix on $j$ has one support in $U_l$, so has rank at most two and projects injectively modulo $R$ on that space of matrices. It vanishes if $u_l=0$. The analogous restriction applies to $l$. Hence the degree-two dimension is at most
$$
 6+\min_{i,j,l}\big(k_i+\mathbf1_{u_l>0}k_j+\mathbf1_{u_j>0}k_l\big).
$$
Degree three is bounded by (6). Adding the three bounds gives at most thirteen. Here is the finite enumeration by number of missing edges. An edge type is one of
$(0,0,2)$, $(0,1,1)$, $(0,2,0)$, $(1,0,1)$, $(1,1,0)$
in the order of (11). For each multiset of three types, add the linear bound, the quadratic bound and (6).

| Missing edges | Multisets | Maximum sum |
|:--:|:--:|:--:|
| 1 | 9 | 10 |
| 2 | 12 | 11 |
| 3 | 10 | 13 |

This calculation is repeated for every labelling in Section 12. A triple of dimension fourteen is therefore impossible with a missing constant. $\square$

**Lemma 10.** Every triple space $D_{ijk}$ consists of the constant, all diagonal linear forms, all diagonal copies of $R$ in degree two, and the line of $f$ in degree three. Here diagonal means the same tensor on every subset of the indicated size, with $t$ in the other slots.

*Proof.* Each triple already contains the diagonal $R$ and $f$ by contraction of $T$. We show it contains the other seven dimensions. For brevity call an edge of type $(1,0,1)$ a $D$ edge and one of type $(1,1,0)$ an $E$ edge. By Lemma 9 these are the only types. Along a $D$ edge a move of one occupied slot to an empty slot gives identical components. Along an $E$ edge the difference uses a fixed line in that slot. Let $h_j$ denote the degree-$j$ dimension of $D_{1234}$, so that $\sum h_j=14$.

We will use one simple way of forcing the six linear directions on every triple. If the diagonal copies of some four-dimensional subspace of $R$ belong to the degree-two space on four slots, contract any one slot against $V$. The outputs span all diagonal linear directions on the remaining triple. Otherwise some nonzero $y\in V$ kills all these outputs and $\ker f_y$ has dimension at least four, contradicting Lemma 6.

*All edges of type $D$.* The degree-one components coincide. In degree two all components are the same symmetric matrix. Indeed we can move either occupied slot through an empty slot and we can exchange their places using an empty position. Thus $h_1\le6$ and $h_2\le7$. Similarly a degree-three tensor is determined by its component on any one triple, so $h_3\le2$ by Lemma 8.

We also have $h_4\le1$. On slots $123$ a pure degree-four tensor slices into the span of $f$ and at most one fixed decomposable tensor. The same holds on $124$. If the coefficient of $f$ is nonzero for some input in slot four, fix that input and choose a nonzero input in slot three killing the coefficient of $f$ in the other description. A nonzero polar of $f$ on $12$ would then be a difference of two matrices of rank at most one. Hence both $f$ coefficients vanish. What remains is the intersection of a fixed product line in $123$ tensored with the free fourth factor and the corresponding space for $124$, of dimension at most one.

It follows that $h_1\ge3$, so each triple gets a constant by contraction. If $h_1<6$, we have $h_2\ge5$ because $h_0\le1$, $h_3\le2$ and $h_4\le1$. At least four dimensions of the common matrices then belong to $R$, giving the required linear directions. If $h_1=6$ these directions already follow by fixing the remaining slot at $e$.

*At least one $E$ edge.* The two triples containing it admit only $f$ in degree three by Lemma 8. Hence $h_4=0$, since a nonzero $f$ tensored with one linear form has mode rank six in each slot of $f$ and rank one in the remaining slot. We next show that
$$
 h_3\le2,\qquad h_2\le8,\qquad h_2+h_3\le9.
 \tag{12}
$$

For degree three index each component by the empty slot. A move along $D$ identifies components, and a triple containing $E$ has only a scalar multiple of $f$. All such multiples agree, since moving the empty slot changes a component by a tensor of mode rank at most one in the moving slot. A triple consisting only of $D$ edges can contribute one extra dimension by Lemma 8. If there are two such triples there is at most one $E$ edge and the graph of $D$ edges is connected. All components are then determined by a single multiple of $f$. If there is just one such triple, its component is also determined if any $D$ edge joins its vertices to the remaining vertex. Thus $h_3>1$ is possible only for a $D$ triangle with all three cross edges of type $E$.

In degree two the matrices on $E$ edges belong to $R$. Two adjacent ones agree by the rank-three minimum, since their difference has rank at most one. For disjoint ones compare via a connecting edge. The resulting difference has rank at most two, so they also agree. Transposing a matrix when changing the common slot does not affect the rank estimates, and matrices in $R$ are symmetric.

To bound the kernel of projection to this common value, take the matrices on all $E$ edges to be zero. If the $D$ graph is connected all components must vanish. Indeed transpositions along the edges of a connected graph generate all permutations. On two-element subsets they act by moving an occupied vertex to an empty one or leaving the subset fixed. Vanishing propagates along these moves.

For a disconnected $D$ graph all cross edges are $E$. An internal matrix in a component of size at least two has each of its two supports constrained to a fixed line, by moving either occupied slot to an outside vertex. Thus it has at most one parameter. Within a component of size three its internal matrices are determined by one of them by the same moves. With component sizes $3+1,2+2,2+1+1,1+1+1+1$ we therefore have at most $1,2,1,0$ parameters respectively. This proves (12). It also bounds the dimension lost in degree two upon intersecting with the diagonal $R$, since subtracting the common value from each matrix gives exactly such a residual configuration satisfying the pair constraints. We make this subtraction in the full space of configurations obeying the constraints, without presuming that $D_{1234}$ contains all diagonal matrices from $R$.

By (12), $h_1\ge4$. If the projection to any single slot were zero the other three coordinates would each lie in at most a line, impossible. Every triple therefore gets a constant and has degree-one dimension at most six, since its last two degrees already use seven dimensions. When some $D$ edge exists, forgetting one endpoint is injective on the degree-one quadruple, so $h_1\le6$. With all edges of type $E$ this operation loses at most one dimension, giving $h_1\le7$.

When $D$ occurs and $h_3=1$ we have $h_2\ge6$, with at most two residual dimensions. If $h_3=2$ then $h_2\ge5$, with at most one residual dimension. For all $E$ we have $h_2\ge5$ with no residual. In all cases the diagonal part in $R$ has dimension at least four. Its contractions supply all six linear directions. This finishes the proof. $\square$

## 6. The quartic obstruction

**Theorem 11.** If $f$ is concise on six variables and (2) is injective, then
$$
 \br(t f)=\sbr(t f)=15
$$
for one additional variable $t$.

*Proof.* The upper bound follows from Theorem 1, by taking the unit and six degree-one inputs in (3) with $\lambda$ extracting the socle. Suppose the ordinary border rank is at most fourteen and take the simultaneous limit above. By Lemma 10 the triple spaces are precisely the transposed images of multiplication
$$
 W^{\otimes3}\longrightarrow A_f,\qquad
 W=\langle 1,e_1,\dots,e_6\rangle\subset A_f.
$$
This follows directly in the four graded degrees of (3). The quadruple space must be the corresponding transposed image in degree four. To see this, every triple is symmetric, so the quadruple is symmetric by fixing any fourth input. Each pair of $V$ slots obeys the relations $I$. A symmetric cubic with every slice in $R$ is proportional to $f$ by Lemma 8 with $k=0$. A fourth-order tensor with each triple slice proportional to $f$ is zero, by comparing mode ranks in two different slots. The dimensions allowed in degrees zero through four are thus at most $1,6,6,1,0$, whose sum is fourteen. This proves the description.

We spell out why these limit spaces recover a smoothing. Choose fourteen triple inputs $b_j\in W^{\otimes3}$ whose products form a basis of $A_f$. On the approaching product spans in four slots, restrict all functionals to the fourteen vectors $b_j\otimes e$. This map to $\C^{14}$ is invertible in the limit, hence eventually. Compose its inverse with restriction to $b_j\otimes x$ for $x\in W$. These matrices depend continuously on the approaching spaces. In the product basis of the approaching span, the two restrictions have the same columns up to the ratios of the last factors evaluated on $x$ and $e$. No denominator vanishes by invertibility. Thus the resulting matrices, for all $x$, are simultaneously diagonalizable. At the limit they are transposes of multiplication by $x$ in the chosen algebra basis.

Transpose the matrices and use the vector of the unit as a cyclic vector. The six limit operators generate the regular algebra. Choose fourteen monomials in the operators, including the constant, whose values on that vector are a basis. They still give a basis nearby. The approaching diagonalizable algebras have dimension at most fourteen by simultaneous diagonalization and at least fourteen by this basis. They are therefore copies of $\C^{14}$ with coordinatewise product. Transporting multiplication via the cyclic vector gives products converging to (3), since the monomial basis matrices and their inverses converge. This contradicts Proposition 3. $\square$

*Proof of Theorem 2.* Lemma 5 and the degeneration at the end of Section 3 reduce every presentation with the stated nondegeneracy to Theorem 11. Thus the membership test works, and both border ranks are fifteen outside the fourteenth secant by Theorem 1. A form passing (2) exists by the example below, so $Y_d$ is not contained in $\sigma_{14}(X_d)$. Conversely $\sigma_{14}(X_d)$ contains a sum of three powers on independent variables with no linear factor. For instance the corresponding Fermat plane curve is smooth, hence irreducible by intersection of plane components. Thus Lemma 5 gives exactly two components. Outside the secant an actual length-fourteen scheme works for the Veronese and hence for the Segre via the diagonal embedding. Any border cactus rank at most thirteen would give the corresponding border rank at most thirteen by Proposition 3 and the proof of Theorem 1. This proves all assertions. $\square$

## 7. A matrix of linear forms

The quartic argument used only limits of subspaces. We now give a separate test by explicit equations in a different format. It will apply to quintics by grouping slots. We work with seven matrices $B_0,\ldots,B_6$ of size $r$ representing slices of a tensor of format $7\times r\times r$. On pairs of six-tuples of $r\times r$ matrices $U_i,V_i$ put $U_0=V_0=0$ and use the linear map
$$
 \Phi_B(U,V)_{ij}=U_i B_j+B_i V_j-U_j B_i-B_j V_i
 \qquad(0\le i<j\le6).
 \tag{13}
$$
Use also the smaller map
$$
 \Psi_B(V)_{ij}=\operatorname{skew}(V_i^\top B_j-V_j^\top B_i),\qquad
 \operatorname{skew}(M)=M-M^\top .
$$
We keep only the strict upper triangles. For symmetric slices this map is $\Phi_B(V^\top,V)$ with componentwise transpose.

**Theorem 12.** On the tensors of ordinary border rank at most $r$,
$$
 \rk\Phi_B\le 6r^2+5r(r-1),
 \tag{14}
$$
$$
 \rk\Psi_B\le 11r(r-1)/2 .
 \tag{15}
$$
For every $r\ge14$, there exist tensors with symmetric slices of cactus rank $r$ in both formats where both bounds are exceeded by exactly eight. For these tensors the ordinary and partially symmetric border ranks equal $r+1$.

*Proof of the bounds.* On the dense set of the indicated sums with $B_0$ invertible, $X_i=B_0^{-1}B_i$ are simultaneously diagonalizable. Indeed on a parametrized general sum the left and right factors give invertible matrices and the first slice has no zero coefficient. The equations with index zero in the kernel of (13) give $U_i=B_0 V_i B_0^{-1}$. The rest become
$$
 [V_i,X_j]+[X_i,V_j]=0,\qquad 1\le i<j\le6 .
 \tag{16}
$$
These are the linearized commuting equations, see [5, Lemma 4.2]. In a diagonal basis, at each ordered off-diagonal entry the six parameters are restricted by exterior multiplication with a vector of six eigenvalue differences, of rank at most five. Diagonal entries are free. This proves (14).

For the second map under $B'_i=P B_i Q$ take $V'_i=P^{-\top} V_i Q$. The output changes by congruence with $Q$. Hence we can take all slices diagonal with $B_0=I$ on the same dense set. Here $\Psi_B$ is the transpose restriction of $\Phi_B$. Equations with index zero make each $V_i$ symmetric, costing $6\binom r2$ conditions. In (16) it now suffices to count one ordered entry per unordered off-diagonal pair, costing at most $5\binom r2$. The bounds extend by closedness of the minor conditions. In particular (14) is a bound for limits of sums as a whole. For example the rank of $\Phi$ at $B_i$ all equal to the matrix unit $E_{11}$ is $6(2r-1)$, by the six independent equations $U_i E_{11}=E_{11}V_i$. Multiplying that rank by $r$ would give a weaker estimate.

### Ranks at an algebra

We give the tangent calculation explicitly to explain both the size of the matrices and the change under the transpose restriction. Let $S=\C[z_1,\ldots,z_6]$, $A=S/J$ have dimension $r$ and a perfect associative pairing $G(a,b)=\lambda(ab)$. Let $X_i$ be multiplication by $z_i$ and set $B_0=G$, $B_i=G X_i$ in matrix notation. Write
$$
 \tau=\dim\Hom_S(J,A).
$$
This is the embedded Hilbert tangent dimension. The kernel in (16) has dimension $r(r-1)+\tau$. Its part with $G$-self-adjoint $V_i$ has dimension $\binom r2+\tau$.

For the first assertion, $X_i+\epsilon V_i$ with $\epsilon^2=0$ commute precisely under (16). Evaluating each relation in $J$ on the cyclic unit and taking the coefficient of $\epsilon$ gives an $S$-linear map $J\to A$. It is onto as a construction of such maps. In detail, given $\phi:J\to A$, the polynomials
$$
 p+\epsilon q,\qquad p\in J,\quad \bar q=-\phi(p)
$$
form an ideal over the dual numbers. In the quotient, a monomial basis of $A$ containing $1$ still gives a free basis. Reduce the constant part first and then the $\epsilon$ part to see spanning, and reduce a relation in the same order to see independence. The resulting multiplication gives the prescribed variation. This also describes the Hilbert tangent space by first-order ideals. Variations inducing zero are exactly changes of basis fixing the unit, since the moving cyclic monomial basis then identifies the algebra with the constant quotient. Their dimension is $r(r-1)$, since the only operator commuting with all multiplications and killing the unit is zero.

For the second assertion, every such deformation admits a lift of $\lambda$. Its Gram matrix $G+\epsilon D$ is invertible, and the basis change $I-\epsilon G^{-1}D/2$ makes it constant. Conjugating the multiplication tuple in this way changes none of the induced maps on relations since $p(X)=0$ for $p\in J$. Thus every $\phi$ is obtained in the self-adjoint subspace too. Among changes of basis with infinitesimal generator $Z$, the commutators with all $X_i$ are self-adjoint exactly when $Z+Z^*$ centralizes all $X_i$, where $*$ is the adjoint for $G$. The centralizer is the regular algebra of multiplications and consists of self-adjoint operators. Subtracting the self-adjoint part of $Z$ leaves a skew-adjoint generator with unchanged commutators. All skew-adjoint generators give kernel variations and none but zero commute with every $X_i$. This accounts for the dimension $\binom r2$.

Consequently at this tuple the ranks of (13) and its transpose restriction are the right sides of (14) and (15) respectively **plus** $6r-\tau$. Take $A$ to be a nonsmoothable $A_f$ as above together with $r-14$ distinct reduced points of affine six-space away from the origin, using direct product of the algebras. Tangent dimensions add by localization of $\Hom_S(J,A)$ at the disjoint supports. Each reduced point contributes six, so $\tau=76+6(r-14)=6r-8$. This proves the claimed excess.

These slices are the form $(w,a,b)\mapsto\lambda(wab)$, with $w$ ranging over the unit and six generators and $a,b$ over $A$. They give a scheme span of length $r$ by evaluation. More explicitly use the two systems of coordinates in the algebra given by the seven elements and by a vector space basis, repeating the second system in the last slot. They include the unit, and the full basis gives a closed embedding of $\Spec A$ in the corresponding affine patch. The two-factor symmetric version uses its second Veronese in the last system. The invertible slice forces even border cactus rank at least $r$, since a slice coming from a length-$m$ scheme factors through an algebra of dimension $m$, and the matrix rank condition is closed. Theorem 1 on the length-fourteen part and separate products for the extra points give the upper bound $r+1$. The minors give the lower bound in both formats. $\square$

In particular the same algebras give symmetric tensors $\lambda(a_1\cdots a_d)$ on $r$ variables of ordinary and symmetric border rank $r+1$ for every $d\ge3$. For the lower bound contract extra slots with the unit and restrict the first slot as in (13). For the upper bound use the length-fifteen cover and the remaining points with the full basis in every slot.

## 8. The quintic test and a separating equation

Take $f$ with the following symmetric tensor entries, listing one representative per permutation orbit and setting all other entries zero,
$$
 f_{124}=1,\quad f_{155}=-1,\quad f_{233}=1,\quad f_{356}=1,\quad f_{466}=1.
 \tag{17}
$$
This is the example of Jelisiejew [2, Lemma 3.6 and Remark 3.7] in tensor coordinates, shifting the indices by one. Our ordinary diagonal polynomial is
$$
 f(x)=6x_1x_2x_4-3x_1x_5^2+3x_2x_3^2+6x_3x_5x_6+3x_4x_6^2 .
$$
The factors account for the use of contraction in [2]. The six pairs $24,14,23,12,36,35$ contract to the six coordinate forms in order. Section 12 checks that multiplication (2) has rank $120$.

**Corollary 13.** Put
$$
 G_d=\binom d3 t^{d-3}f(x)+\binom d2 t^{d-2}x_1^2\qquad (d\ge4).
 \tag{18}
$$
These forms have ordinary and symmetric border rank $15$ and both cactus ranks $14$. In particular $G_5$ gives an incorrect output if the algorithm of [3, Theorem 1.6] is applied unchanged at degree five. For $d\ge5$, ordinary secant equations nonzero on $G_d$ are given by minors of sizes $2087$ and $1002$ from Theorem 12. Section 9 reduces the degree to $414$. These equations also work for the symmetric secant variety.

*Proof.* The ranks follow from Theorem 2. For the algorithm consider any degree-two differential operator annihilating $G_5$. Its coefficient of $\partial_t^2$ is zero by the cubic part in the $x$ variables. Next the coefficients of $\partial_t\partial_{x_i}$ vanish by concision of $f$, from the terms of degree two in $x$. The remaining operator must separately kill $f$ and $x_1^2$. Thus all annihilating quadrics vanish on the projective line with coordinates $t,x_1$. Linear annihilators do too, for their products with any linear form are annihilating quadrics. The degree-one part of the radical of the ideal generated through degree $5-3$ has dimension at most five. Step 2 in [3] would stop and declare membership in $\sigma_{14}$ because that dimension is different from six. This concerns only the case asked about in their Remark 5.10.

For the equations we give a direct construction on a tensor with seven-dimensional slots. Contract $d-5$ slots at $e$, the unit input labelled $0$. In each of the ordered pairs of the first four remaining slots use the following list of fourteen basis inputs,
$$
 00,\ 01,\ 02,\ 03,\ 04,\ 05,\ 06,\ 24,\ 14,\ 23,\ 12,\ 36,\ 35,\ 11.
 \tag{19}
$$
Use the last slot for the slices $B_0,\ldots,B_6$. An ordinary product remains a product under this operation. A symmetric power gives the same vector on the two pairs. Thus both tests of Theorem 12 apply even to ordinary border rank.

For (18) the unit contraction gives $G_5$ in multilinear convention. In (3) use the seven inputs $1,w_1,\ldots,w_6$ with $w_i=e_i+\delta_{i1}v_1/2$, and let $\lambda$ extract the socle coefficient. Then $\lambda((t+\sum x_i w_i)^d)=G_d$ by expansion. The products in (19) are $1,w_1,\dots,w_6,v_1,\dots,v_6,s$ in that order. The matrices are precisely the ones for the algebra in Theorem 12, since the $w_i$ generate. The ranks of the two maps are $2094$ and $1009$, exceeding $2086$ and $1001$. This argument independently excludes border rank fourteen for this family from degree five on.

For specificity the following rule chooses individual polynomials, using only the fixed example to select indices. Order output rows by $(i,j,k,l)$ in lexicographic order, where $k,l$ are matrix row and column, retaining $k<l$ for the smaller map. Order columns by the entries of $U$ then $V$, with tuple index first and matrix entries in row order, using only $V$ in the second test. At (18) reduce successive rows modulo $101$ using the leftmost remaining nonzero column as pivot. Take the first $2087$ independent rows and their pivot columns, or $1002$ for the second test. The determinant on these fixed indices at the variable tensor is the asserted polynomial. Its nonzero value modulo $101$ on (18) shows nonvanishing over $\C$. For $d=6$ this gives explicit equations vanishing on the fourteenth secant and nonzero on the fourteenth Veronese cactus variety. Extra variables can be projected away to give examples in every larger dimension. $\square$

**Comparison with the three-minor flattening.** Regard the same grouped tensor as the $7\times14$ matrix of linear forms with entries $\sum_k B_i[j,k] z_k$. The map in [4, Lemma 3.10] measures the dimension of the span of its three-rowed minors. Pad the seven rows to fourteen with zeros. At ordinary border rank at most fourteen this dimension is at most $\binom{14}{3}=364$, as is also clear by expanding on sums of products. On our example the dimension is $372$ by Section 12. Thus this earlier construction gives degree $3\cdot365=1095$ for $G_5$ and hence also for $G_6$. Alternatively, three pairs for $G_6$ with (19) give the full multiplication tensor, where the same rank follows from [5, Corollary 7.9] and $\tau=76$. See also [4, Example 5.7]. This comparison motivates the further compression below.

## 9. Exterior products and the cubic components

Let $A,B,C$ be vector spaces of dimensions $a,b,c$, let $T\in A\otimes B\otimes C$ and write $L=T(C^*)\subseteq H=A\otimes B$. The double exterior product
$$
 \omega\colon H\times H\longrightarrow \Lambda^2 A\otimes\Lambda^2 B,\qquad
 \omega(u\otimes v,x\otimes y)=(u\wedge x)\otimes(v\wedge y)
$$
is symmetric. Write $\Omega_T$ for the linear map $C^*\otimes H\to\Lambda^2 A\otimes\Lambda^2 B$ with $\Omega_T(z\otimes h)=\omega(T(z),h)$. This is the map underlying the partial $(220)$ square test in [6, Lemma 4.6], precomposed with the slice map. In the notation of Section 7, take $a=7$, $b=c=r$ and write $T_{ilj}=B_i[j,l]$. Using input entries $V_i[j,l]$ in slots $(j,i,l)$ gives $\Psi_B$ upon setting $V_0=0$.

Let $D(L)$ be the subspace of $(\Lambda^2 A\otimes\Lambda^2 B)^*$ annihilating $\omega(L,H)$. In matrix coordinates an element of $D(L)$ represents a quadric on $H$ which is a linear combination of two-rowed minors and has $L$ in the radical of its associated symmetric bilinear form.

**Lemma 14.** Suppose $r-1\le (a-1)(b-1)$ and $\br(T)\le r$. There exists an $r$-dimensional space $E_0\subseteq H$ containing $L$ with
$$
 \rk\Omega_T\le\dim\omega(E_0,H)
 \le r(a-1)(b-1)-\binom r2 ,
 \tag{20}
$$
where $\omega(E_0,H)$ denotes the linear span of all such products. In particular for $a=b=7$ and $r=14$ this gives rank at most $413$. Moreover $D(L)$ contains a space of dimension at least $28$ of quadrics sharing a radical of dimension at least $14$.

*Proof.* For a general sum of $r$ products take $E_0$ spanned by the $r$ rank-one matrices $h_i=u_i\otimes v_i$ from the first two factors. These are independent since $r\le ab$ and the rank-one matrices span. Each $\omega(h_i,H)$ has dimension $(a-1)(b-1)$. The $i-1$ vectors $\omega(h_i,h_j)$ with $j<i$ also lie in the sum of the previous images. They are independent for general choices. Indeed the images of $u_j,v_j$ in $A/\langle u_i\rangle,B/\langle v_i\rangle$ can be chosen to give distinct members of a product basis for each fixed $i$. The finitely many nonempty open conditions thus hold together. Summation gives (20). Take limits in the Grassmannian, using closedness of containment of the slices and of the rank bound on $\omega(E_0,H)$. In the specified format $D(E_0)\subseteq D(L)$ has dimension at least $441-413=28$. $\square$

We now give all coordinates of the smaller equations for $G_d$. Let $b_0,\ldots,b_{13}$ be the ordered inputs in (19). In the grouped quintic take the single slot first, then one paired slot on $b_0,\ldots,b_6$ with $b_{11},b_9,b_7$ added at indices $4,2,6$ respectively. Take all fourteen inputs on the remaining pair. The resulting $\Omega_T$ has rank $421$ modulo $101$ by Section 12. Use the first $414$ independent rows and their pivot columns as in Section 8, in lexicographic order of pairs of increasing pairs for the output and of $(k,i,j)$ for the input with $k$ the slice index. Lemma 14 proves the remaining assertion of Corollary 13.

### An obstruction using a three-dimensional space of quadrics

With $f$ from (17) define
$$
\begin{aligned}
 F_{10}&=f+6t\big((x_1+x_4)y_1+(x_2-x_5)y_2+x_3 y_3\big),\\
 F_{11}&=f+6t\sum_{i=1}^4 x_i y_i .
\end{aligned}
\tag{21}
$$

**Theorem 15.** For $n\ge9$, the fourteenth cactus variety of $\nu_3(\PP^n)$ has exactly two irreducible components, the fourteenth secant variety and $Y_3$ from (1). Their dimensions are $14n+13$ and $14n+5$. A general point of $Y_3$, and each form in (21), has ordinary and symmetric border ranks $15$, both cactus ranks $14$ and both border cactus ranks $14$.

*Proof.* The union and scheme assertions of Lemma 5 hold without change at degree three. For the dimension of the incidence image take a concise $f$ satisfying (2) and a quadratic $Q$ with nonzero mixed term $\sum y_j l_j(x)$, where $E'=U\oplus\langle y_j\rangle$ and $l_j\in U$. In a tangent vector to a fiber of the presentation, let $z\in E'$ be the variation of the line of $t$. Reducing modulo $t$, the variation of the cubic term, including movement of its six-space, must cancel $zQ$ up to a multiple of $f$. The cubic variation lies in
$$
 \Sym^3 U+\sum_j y_j R,\qquad R=\{f_a:a\in U^*\}.
$$
The terms with two $y$'s in $zQ$ therefore vanish, forcing $z\in U$ by the nonzero mixed term. Then $z l_j\in R$ for every $j$. Lemma 6 forces $z=0$ since each product has rank at most two. With $t$ fixed infinitesimally, concision forces the variation of the six-space to vanish, by the independence of the six polars. The remaining fiber in the projective linear space of coefficients is a point. Thus the generically finite incidence has the stated dimension.

For the secant dimension we give a direct check. Write $m=n+1$. In a ten-space label ten basis vectors by the four vertices and six edges of a tetrahedron. Take these vectors together with four more, each the sum over a vertex and its three incident edges. For these fourteen vectors $u$, the spaces $u^2 E$ are independent in $\Sym^3 E$. Indeed the coordinate vectors supply the monomials with a repeated index in that ten-space. Reduce modulo them. In each four-element support the four within-support images on squarefree triples give twice the all-ones matrix minus twice the identity, after indexing a triple by the omitted element. Different supports meet in one element. For an index outside the support but in the ten-space, choose two elements of the support avoiding every other support containing that index. This is possible since at most two other supports contain it. The resulting triple detects just the one coefficient with that outside index. This proves independence in ten variables. The fourteen squares are then independent, so extra variables preserve the assertion. The differential of summation of fourteen cubes has rank $14m$ here, which equals the source dimension. This proves the projective dimension $14m-1$.

Both forms (21) are in $Y_3$. For $F_{11}$ keep the seven inputs $t,x_1,\ldots,x_6$ in the first two slots, in the second adding $y_1,y_2,y_3,y_4$ at $x_2,x_3,x_4,x_5$, respectively. Here and below a variable name in an input list denotes its dual coordinate vector. Leave the last slot unchanged. The rank of $\Omega_T$ is $417$ modulo $101$, giving the same type of separating $414$-minor as for $G_5$.

For $F_{10}$ keep the seven inputs in the first two slots with the following additions,
$$
\begin{array}{c|ccc}
 \text{slot one} & x_5\gets x_5+y_2 &&\\
 \text{slot two} & x_2\gets x_2-y_1 & x_5\gets x_5-y_3 & x_6\gets x_6-y_2 .
\end{array}
$$
Leave the last slot unchanged. Now $\rk\Omega_T=411$, which by itself does not exclude border rank fourteen. Consider the $441$ coefficients of a quadric as in Lemma 14. Take $411$ independent equations from $\Omega_T^\top$ as specified below and call their solution space $D_0$. It has dimension $30$ and contains $D(L)$. If $\br(F_{10})\le14$, then by Lemma 14 every three-dimensional subspace of $D_0$ meets $D(E_0)$ nontrivially since $3+28>30$. It must therefore contain a nonzero quadric of matrix rank at most $49-14=35$.

Here are exact instructions for a subspace violating that consequence. Use lexicographic row and column orders as in the construction for $G_d$, transposed. Work modulo $101$, retaining the first $411$ independent equations and using the leftmost available pivots. For $z=2,3,5$ prescribe the thirty free coordinates in increasing order as $(1,z,\ldots,z^{29})$ and recover the pivot entries by back substitution. These prescriptions are independent by Vandermonde. Let $Q_z$ denote the symmetric matrix of the resulting bilinear form. A coefficient on row pair $i<j$ and column pair $k<l$ contributes that coefficient at $((i,k),(j,l))$ and its transpose, and its negative at $((i,l),(j,k))$ and its transpose.

Use the compression $V_{ij}=i^j$ with $1\le i\le49$ and $0\le j\le36$, numbering the matrix coordinates in lexicographic order starting at one. Form
$$
 M(\alpha,\beta,\gamma)=V^\top(\alpha Q_2+\beta Q_3+\gamma Q_5)V .
$$
The $703$ upper triangular entries including the diagonal of $\operatorname{adj} M$ span all ternary forms of degree $36$. Indeed evaluate on triples
$$
 (1,a,a^5+b),\qquad 0\le a<101,\quad 0\le b<12 .
$$
At nonsingular values use the inverse, which rescales the entire evaluation vector by one nonzero scalar. Section 12 checks that the span has dimension $703=\binom{38}{2}$ modulo $101$.

To pass to $\C$, retain the same equations, pivots and integer free coordinates. The pivot minor is a unit in the localization of $\mathbb Z$ at $101$. The resulting rational solutions therefore reduce to the prescribed solutions. The evaluation rank for the adjugates lifts by a nonzero minor. Thus the cofactor polynomials span also over $\C$. They have no simultaneous nonzero projective zero, so every nonzero combination has matrix rank at least $36$ even after compression. This contradicts the necessary condition. In particular there is no need to infer an upper bound on a characteristic-zero rank from reduction.

Both examples therefore have ordinary border rank greater than fourteen. Extension by unused variables preserves this by projection. Since $Y_3$ is irreducible, its general point has the same exclusion, and the dimension calculation shows that the secant variety is not contained in $Y_3$. Theorem 1 and the scheme arguments at the end of Section 6 now give all stated ranks. $\square$

**Second calculation.** The program checking the last step independently uses $103$ in place of $101$. It processes the $441$ columns of the constraint matrix in reverse order with the last available pivot. Each dependent column gives a relation with its dependent column carrying coefficient one. In order of discovery, combine the relations by starting from zero, multiplying the current vector by $z$ and adding the next relation, for $z=9,11,13$. The same pivot argument lifts this basis of relations for the independent rows, since the selected square submatrix is nonsingular after reduction. The compression uses $(3i+1)^{j+3}$ for $0\le i<49$, $0\le j<38$. The evaluation triples are $(1,k^7+b,k)$ with $0\le k<103$ and $0\le b<30$. Symmetric elimination skips any evaluation needing a pivot exchange. The $741$ distinct positions of the symmetric adjugate span the degree-$37$ forms, which gives the stronger rank threshold $37$ on this alternative space.

## 10. The threshold for cubics

For the nine-variable calculation write $z=(t,x_1,\ldots,x_6,y_1,y_2)$, indexed from $0$ to $8$, and $S=\C[d_0,\ldots,d_8]$ for the algebra of contractions. Denote a quadratic monomial $d_i d_j$ by $ij$. Use $f$ from (17). Put
$$
 F_0=f+6t(x_1 y_1+x_5 y_2),\qquad
 G=3x_2 x_5^2,\qquad F_9=F_0+G .
 \tag{22}
$$

**Theorem 16.** For $n=8$ the fourteenth cactus variety of the cubic Veronese has exactly the two components $\sigma_{14}(X_3)$ and $Y_3$, of dimensions $125$ and $117$. At a general point of $Y_3$ and at $[F_9]$ the symmetric border rank is $15$, and the Veronese cactus rank and border cactus rank are $14$.

*Proof.* The incidence and dimension arguments of Theorem 15 still apply to $Y_3$. For the secant dimension we use the nine coordinate vectors and five further vectors. We give each by its nine coordinates in $\{0,1,-1\}$, denoting $1,-1$ by the two signs,
$$
\begin{array}{ccccccccc}
 -&-&+&0&+&0&-&+&-\\
 +&+&-&0&+&-&+&+&-\\
 +&0&0&+&+&-&0&-&-\\
 0&0&-&-&+&0&+&-&-\\
 +&0&0&+&-&0&+&-&+
\end{array}
$$
After the coordinate vectors account for the repeated indices, the remaining $45$ tangent columns on squarefree triples are independent modulo $101$. The column for a vector $u$ and direction $i$ has entry $u_j u_k$ at the triple $\{i,j,k\}$ and zero at triples missing $i$, up to a common factor. Hence the fourteen affine tangent spaces to the cone of cubes are independent on a nonempty open set. The corresponding assertion for fourth powers follows by duality. Cubics interpolate all first jets at these points, and multiplication by a fixed linear form nonzero at the points gives the same property in degree four.

Suppose $\sbr(F_9)\le14$. We use a necessary condition on a $31$-dimensional space $I\subset S_2$. For a limit of sums of fourteen cubes take limiting quadrics vanishing at the fourteen points. One may approximate using general points, at which evaluation in degree two is onto by independence of the fourteen squares. Then
$$
 I\subset\Ann(F_9)_2,\qquad
 \dim(S_1 I)\le151,\qquad \dim(I^2)_4\le369 .
 \tag{23}
$$
Indeed the cubics in $S_1 I$ vanish at the points, and products of two quadrics from $I$ vanish there with their first derivatives. Subtract $14$ from $165$ and $126$ from $495$ respectively. Both rank bounds persist in the limit. Here $(I^2)_4$ denotes the span of pairwise products. This is the square test in the Veronese setting, cf. [6, Section 7.1].

### Taking a weighted limit

Give the nine variables the respective weights
$$
 (10000,-202,-200,100,402,101,-201,-9798,-10101).
$$
Then $F_0$ has weight zero and $G$ weight two. Scale each variable of weight $w$ by $s^w$. The resulting form is $F_0+s^2G$. We label contraction monomials by the sums of the same weights, so that the action on a contraction of label $b$ is by $s^{-b}$. Apply it to $I$ and take the Grassmannian limit $I_0$ at zero. It is a direct sum of weight spaces and satisfies (23) with $F_0$. The moving space is regular at zero in a Grassmannian chart, for its Plücker coordinates are Laurent monomials times constants with a common lowest power removable.

The following finite calculation leaves very few possibilities. We give the details so the calculation can be reproduced without searching for complex parameters. Group the $45$ quadratic monomials by weight. At a weight equal to the negative of a variable weight, contraction with $F_0$ gives one nonzero equation. Its coefficients on pairs $ij$ are the tensor entries $(F_0)_{ijk}$ for the corresponding $k$. At other weights there is no equation. This gives $34$ nonzero blocks in $\Ann(F_0)_2$, thirty-two of dimension one and two of dimension two. The latter have bases
$$
 A=(24-07,\ 55+07),\qquad B=(15+08,\ 36-08).
$$
Five one-dimensional blocks are binomial,
$$
 66-12,\quad 33-14,\quad 58-17,\quad 56-23,\quad 46-35 .
$$
The others are the monomials absent from all contractions. A space $I_0$ omits a total of five dimensions among the blocks. The number of dimension choices is the coefficient of $u^5$ in $(1+u)^{32}(1+u+u^2)^2$, namely $289200$. A line retained in $A$ or $B$ uses a projective parameter $[a:b]$ in its indicated basis.

For each dimension choice take the compulsory full blocks $J$. Discard the choice if $S_1J$ already exceeds dimension $151$. Reduction modulo two for this lower bound leaves $351$ choices. Recompute the compulsory products over $\mathbb Q$ and reduce the products of each possible retained line with the variables modulo $S_1 J$. Each remaining entry of such a column is a linear form in one parameter pair. Record its projective root if the form is nonzero. For each parameter use the finite set of recorded roots and one additional case for their complement. In each resulting cell add to $\dim S_1 J$ one for each weight with any nonzero residual entry. This is a lower bound by the direct sum of the weight spaces.

Exactly four cases have lower bound at most $151$. None involves a complement of a root set. Here a dash in a line column means the whole block is retained. In the omission column a single pair means its monomial, and a difference means the entire indicated binomial.
$$
\begin{array}{c|cc|rr}
 \text{omissions outside }A,B & A & B & \dim S_1 I_0 & \dim(I_0^2)_4\\ \hline
 00,02,03,04,06 & - & - &151&377\\
 00,11,58-17 &[1:0]&[0:1]&152&384\\
 00,11,66-12,33-14 & - &[1:0]&151&369\\
 00,11,13,16 & - &[1:-1]&151&369
\end{array}
$$
Section 12 provides two calculations. The second uses the graph on cubic monomials whose edges come from the binomial relations multiplied by variables. Each component gives a single class up to signs, or zero in case of a sign conflict or a monomial forced to zero. Thus the graph computes the compulsory quotient exactly. The rank bounds in (23) leave only the last two rows.

### Two orders of the deformation

Choose a monomial complement $K$ to $I_0$ in $S_2$ by ordinary elimination within the weight spaces. The unique graph representatives of $q\in I_0$ in the moving space have the form
$$
 q+sH_1(q)+s^2 H_2(q)+O(s^3),\qquad H_j:I_0\longrightarrow K .
$$
By equivariance $H_j$ lowers the weight label by $j$. Indeed scaling $s$ by $b$ acts on a graph entry from label $c$ to label $d$ by $b^{c-d}$. At order $j=1$, and also at $j=2$ once $H_1=0$, the necessary linear equations for $H=H_j$ are
$$
\begin{aligned}
 H(q)\mathbin{\lrcorner} F_0
   +\mathbf 1_{j=2} q\mathbin{\lrcorner}G&=0,\\
 \sum_i l_i H(q_i)&=0\pmod {S_1 I_0}
 \quad\text{if }\ \sum_i l_i q_i=0,\quad l_i\in S_1 .
\end{aligned}
\tag{24}
$$
The first equation is apolarity. For the second use the rank bound on cubic products. The moving product space has dimension exactly $151$ near zero by a nonzero minor at zero and the upper bound. Divide the moving linear combination by $s^j$ and take its limit in this space.

The table gives the number of graph entries allowed by the weights, the rank of the equations on them and the augmented rank. Use a basis $q_i$ of the indicated row, enumerate all $q_i d_k$, and retain the relations among these products by elimination. This suffices by linearity in (24).
$$
\begin{array}{c|ccc|ccc}
 &\multicolumn{3}{c|}{j=1}&\multicolumn{3}{c}{j=2}\\
 \text{row}&\text{entries}&\text{rank}&\text{augmented}&
 \text{entries}&\text{rank}&\text{augmented}\\ \hline
 3&12&12&12&10&10&11\\
 4&11&11&11&10&10&11
\end{array}
$$
Thus $H_1=0$ in both cases, and neither admits $H_2$. This excludes (23) for $F_9$. By (1) the form lies in $Y_3$, so Theorem 1 gives equality of its symmetric border rank with $15$. The two-component and cactus assertions follow as in Theorem 15, now using only symmetric secants. $\square$

### Recovering the support of an even-length presentation

For $3\le m\le n$, put $k=n+1-m$. Consider the incidence of triples $([t],H,[F])$, with $H\subset E$ of dimension $m$, $[t]\in\PP H$ and
$$
 F=g+t\sum_{i=1}^{k} y_i l_i,\qquad g\in\Sym^3 H,\quad l_i\in H .
 \tag{25}
$$
Here the $y_i$ lift a basis of $E/H$. This condition is independent of the lifts. It is the even-length family in the proof of [7, Proposition 39]. Indeed, modulo $t$ the cubic depends on at most $m-1$ variables, and the coefficient of $t$ in a splitting vanishes on pairs annihilating those variables. Conversely those two conditions give (25), just as in (1). The general local Hilbert function is $(1,m-1,m-1,1)$ by the pairing in (5). For $m=7$ the image is exactly $Y_3$.

**Proposition 17.** The projection of this incidence to forms has generic degree two for $n=m$ and one for $n>m$. The image has dimension
$$
 \binom{m+2}{3}+2m(n-m)+3m-2 .
$$

*Proof.* Every presentation has $\PP(H^\perp)$ in the singular locus of the cubic hypersurface in $\PP E^*$. For general data this is the entire set of singular points. In fact, write a point as $(a,b)$ in the splitting dual to (25). Vanishing of the $y$ derivatives implies $t(a)l_i(a)=0$ for every $i$. If $t(a)=0$, vanishing of the other derivatives gives a zero of the gradient of $g$ restricted to $\ker t$ at $a$. If $t(a)\ne0$, it gives a zero of the gradient of $g$ restricted to $\bigcap_i\ker l_i$ there. Neither restriction has a nonzero such point for general $g$, since each is a general cubic on its subspace. The assertion is automatic on a zero subspace.

Consequently every possible $H$ is the annihilator of the same vector space. The directional derivatives of $F$ along $H^\perp$ span the intrinsic space of quadrics $t\langle l_1,\ldots,l_k\rangle$. The possible lines $[t]$ are precisely the common linear factors of this space. Indeed if the quadrics admit a common factor, dividing them by it in (25) gives the other linear forms. For $k\ge2$ two general $l_i$ are independent, so there is just one common factor. For $k=1$ the two factors of $t l_1$ give two distinct lines. The incidence is a projective bundle over a flag variety. In characteristic zero these finite general fiber counts give the degrees. Its dimension is $mk+(m-1)+\binom{m+2}{3}+mk-1$, as claimed. $\square$

This gives the dimension in [7, Proposition 39] by a direct argument. For $n=m$ the uniqueness assertion in the proof there (version 6, pp. 21–23) needs a qualification. As in [7, Lemma 40], the general cubic here has a unique singular point. Its tangent quadric factors in two ways with a *marked* linear factor. Both choices give the required local Hilbert function since the two restrictions of a general $g$ modulo the factors are concise. The dimension formula is unaffected.

### The last case of the component calculation

**Theorem 18.** In eight variables, $Y_3\subseteq\sigma_{14}(X_3)$. A general member of $Y_3$ has symmetric border rank, Veronese cactus rank and Veronese border cactus rank equal to fourteen. It has two distinct nonsmoothable local presentations of length fourteen, and also lies in the span of a smoothable scheme of length fourteen. In at most seven variables all cubics have symmetric border rank at most twelve.

*Proof.* In a seven-space $H$ take the coordinate vectors and five additional vectors given by
$$
\begin{array}{ccccccc}
 -&-&-&-&+&+&-\\
 0&+&-&-&0&-&-\\
 +&0&-&0&+&+&+\\
 -&0&0&+&0&-&-\\
 -&-&+&-&+&-&+
\end{array}
$$
The twelve spaces $w^2H$ for these vectors $w$ span $\Sym^3 H$. The coordinate vectors account for all repeated indices. On squarefree triples divide the remaining coefficients by two. For rows indexed by lexicographically ordered triples and columns by the five vectors in order and then by coordinate $i$, the entry is zero off triples containing $i$ and otherwise the product of the two other coordinates of the vector. This $35$ by $35$ matrix has determinant $127401984$ by Section 12. Thus summation of twelve cubes has surjective differential at this configuration. Dominance and closure give the assertion in seven variables, and projection gives it in smaller spaces.

In eight variables write $F=g+y t l$ as in (25) with $m=7$. Assume $t,l$ independent. Over $\C$ write $t l=p^2+q^2$ with $p,q$ independent, for example $p=(t+l)/2$, $q=(t-l)/(2\sqrt{-1})$. The map to $\Sym^3 H$ given by
$$
 (u,v,w_1,\ldots,w_{10})\longmapsto
 p^2u+q^2v+\sum_{i=1}^{10} w_i^3
$$
has surjective differential somewhere. Apply a change of coordinates taking the two initial coordinate vectors above to $p,q$ and use the remaining ten transformed vectors. In particular, for general $g$ we have
$$
 F=p^2(u+y)+q^2(v+y)+\sum_{i=1}^{10} w_i^3 .
$$
Each tangent term $p^2 a$ is the limit of $((p+\epsilon a)^3-p^3)/(3\epsilon)$. The ten points can be chosen distinct and disjoint from $[p],[q]$ by openness and dominance. Together with two tangent vectors, viewed as length-two schemes, they give the smoothable presentation. Closedness of the secant includes every $g$ and dependent $t,l$ as well.

By Proposition 17 the two factors in a general presentation both yield local schemes of length fourteen. The restrictions of $g$ modulo each factor are general six-variable cubics, so (2) is injective for both by openness and the example (17). Proposition 3 and Lemma 5's pairing calculation give nonsmoothability. Finally $\dim Y_3=103$ while $\dim\sigma_{13}(X_3)\le13\cdot8-1=103$. The latter variety is irreducible and contains the smooth Fermat cubic. Every member of $Y_3$ is singular. Hence $Y_3$ cannot lie in $\sigma_{13}(X_3)$. Since $\kappa_{13}=\sigma_{13}$, the three ranks have the stated values. $\square$

This completes the classification for all $n,d\ge1$. Degrees one and two follow from linear algebra, since every quadratic in a length-fourteen span has matrix rank at most fourteen by the factorization through the coordinate algebra. In dimension $n<6$ no scheme in Proposition 3 with embedding dimension six embeds in $\PP^n$. The remaining cases follow from Theorems 2, 15, 16 and 18.

## 11. Ordinary border rank in nine variables

We now allow unrelated factors in a border decomposition. In fact it suffices to consider the products in just two of the tensor slots.

**Theorem 19.** The cubic $F_9$ in (22) has ordinary border rank fifteen. For every $n\ge8$, a general point of the cubic component $Y_3$ has ordinary and symmetric border rank fifteen, and cactus rank and border cactus rank fourteen in both settings.

### Three necessary conditions on one space

*Proof.* Take nine-spaces $A,B,C$ with the ordered bases of (22), and put $H=A\otimes B$. Write $L(T)\subset H$ for the image of the slice map from $C^*$. For $a\in A$ and $b\in B$ let $\alpha_a,\beta_b$ be the linear maps on $H$ given by
$$
 \alpha_a(u\otimes v)=(a\wedge u)\otimes v,\qquad
 \beta_b(u\otimes v)=u\otimes(b\wedge v).
$$
For $E\subset H$ set $R_A(E)=\sum_a\alpha_a(E)$ and $R_B(E)=\sum_b\beta_b(E)$. Let $R_2(E)=\omega(E,H)$ as in (20), taking spans.

If $\br(T)\le14$, then a fourteen-space $E\supset L(T)$ satisfies
$$
 \dim R_A(E)\le112,\qquad \dim R_B(E)\le112,\qquad \dim R_2(E)\le805 .
 \tag{26}
$$
Indeed take the limiting space of fourteen products as in Lemma 14. Each of the fourteen products contributes at most eight dimensions to each of the first two images. For the last bound use $14\cdot64-91$. These are the two degree-$(2,1)$ tests in dual form and a square test, cf. [6, Sections 2.4 and 4]. For instance the kernel for $R_A$ is $(A\otimes E)\cap(\Sym^2 A\otimes B)$. Its dimension must be at least fourteen.

We use the following specialization argument. For the integral tensor $F_9$ the three rank inequalities and slice containment are closed conditions in the Grassmannian over $\mathbb Z$. All maps are defined by integral formulas on its universal subbundle. The Grassmannian is projective, so the image of this closed locus in $\Spec\mathbb Z$ is closed. A complex point would put the generic point in the image. Hence for **every** prime $p$ the conditions would have a solution over $\overline{\mathbb F}_p$. It suffices to exclude solutions for one prime. We do this separately at $p=103$ and $p=101$. There is no assumption about specializing an approximation by products.

Suppose such an $E$ exists over one of these algebraic closures. Act by the weights of Section 10 on the vectors of $A,B,C$. As in that section, $T(s)=F_0+s^2 G$. The transformed space $E(s)$ contains $L(T(s))$ and satisfies (26). It extends at $s=0$ to a graded space $E_0\supset L=L(F_0)$ of dimension fourteen. This follows by the same argument with Plücker coordinates, valid in either characteristic. The weights of basis vectors $ij$ of $H$ are $w_i+w_j$. In this section $ij$ denotes an **ordered** pair.

### Enumeration over the algebraic closure

Here are the details of the finite calculation. First compute the ranks for $L$. In the order of (26) they are $80,80,665$. The quotient spaces of the targets by these three images have dimensions $244,244,631$. Thus adjoining five vectors to $L$ has budgets
$$
 32,\qquad 32,\qquad 140.
 \tag{27}
$$
Take the ordered pairs in each weight space. When it contains a nonzero slice of $F_0$, omit one pair with nonzero coefficient in that slice. No weight carries two slices. The remaining basis of $H/L$ has $72$ coordinates in $36$ blocks. Their sizes $1,2,3,4,5$ have multiplicities $8,23,3,1,1$ respectively.

We seek five independent rows in the quotient, each supported on one weight. In every test, use the quotient target just described. For the first two tests, apply the operation to each row and each of the nine basis vectors in the indicated slot. For the last test, apply $\omega$ to each row and every basis vector of $H/L$. The latter suffices by symmetry of $\omega$ and reduction modulo $R_2(L)$. The matrix in each output weight has columns given by these vectors. The ranks sum over output weights. It is enough to have lower bounds on individual ranks whose sum exceeds the appropriate number in (27).

For each row fix a coefficient known to be nonzero and set it to one. Any subset of rows may be used in a lower bound. The matrix in an output weight for such a selection is affine linear,
$$
 M=C_0+\sum_i z_i D_i.
$$
We give two ways to obtain a rank bound valid for all parameters, even over a field extension. Write $\mathcal D(U)=\sum_i D_i U$ and $\mathcal D^{-1}(V)=\bigcap_i D_i^{-1}(V)$. The iterations below are the generalized Wong sequences of [8, Definition 4], for the spaces spanned by the $D_i$ and by $C_0$, respectively.

- Start with $V=0$ in the target and iterate $V\gets C_0(\mathcal D^{-1}(V))$. Each $V$ lies in the image of every $M$. If the $D_i x$ all lie in $V$, then $C_0 x=Mx-\sum_i z_iD_i x$ is also in the image. Use the dimension of the stationary space.
- Start with $U$ the full source and iterate $U\gets C_0^{-1}(\mathcal D(U))$. Each $U$ contains the kernel of every $M$, since $Mx=0$ gives $C_0 x=-\sum_i z_iD_i x$. Use the codimension of the stationary space.

Both iterations are monotone by inclusion, the former increasing and the latter decreasing. They use kernels and images of fixed matrices and hence commute with field extension. In either approach use also the transpose and retain the larger bound. Different choices of subsets and normalizations can be combined by taking the largest lower bound in each output weight. In restricting the possibilities for a row we retain all bounds proved for the larger family.

In characteristic $103$ omit the last available pair for each slice in lexicographic order. Enumerate the $\binom{72}{5}=13991544$ sets of pivots for reduced row echelon form inside the weight blocks. For each chosen pivot, entries earlier in that block and at the other pivots are zero. Initially allow all other entries in its block to vary freely. Use the image iteration for all subsets of at most three pivots, ignoring other pivots in making this test. This leaves $429$ sets. Using all five rows together leaves $391$. Now split each undecided entry into the two cases zero and nonzero, using all subsets and all normalizations at known nonzero coordinates. A failed bound prunes every subsequent choice in the branch.

In characteristic $101$ omit the earliest available pair for each slice. Enumerate nonempty exact supports directly. In a block of size $b$ there are $2^b-1$ such supports for a row, giving $144$ across the blocks. The earliest entry of each support is its pivot and must be absent from every other support. For every pair of rows use the kernel iteration, testing also each row separately and allowing normalization at any entry of the support. Discard prefixes of a selection as soon as a budget is exceeded. There are $695$ compatible five-row selections left. Apply the remaining subset tests to these.

The two computations both leave three support patterns. In the table each parenthesis lists the support of one row. The only coordinate change needed to compare the patterns uses the slice $12+21+66$. Thus a row on $(66)$ in the second computation corresponds, up to scaling, to $12+21$ in the first.
$$
\begin{array}{c|l|c}
 &\text{row supports at }p=103 & \text{ranks added after equality}\\ \hline
 X &(00),(11),(33),(12,21),(36,63)&32,32,140\\
 Y &(00),(11),(13,31),(16,61),(15,36,51,63)&32,32,140\\
 Z &(00),(02,20),(03,30),(04,40),(06,60)&32,32,148
\end{array}
$$

In every surviving pattern the coefficients on a given support must be equal. To test this for two entries $a,b$ on that support, suppose their coefficients differ. Replace the basis vector at $b$ by the sum of the basis vectors at $b$ and $a$. The new coefficient at $a$ is the difference, so all entries are still nonzero. Repeat the lower bounds in this basis. At least one of the two budgets $32$ is exceeded for each required comparison. It suffices to compare against the initial entry of the support, as in the computation at $103$, or compare successive entries, as at $101$. There is just one row per occupied block at this stage. Setting the equal coefficients to one gives the ranks in the table. This leaves exactly $X,Y$.

### Lifting the two spaces

The order calculation now needs only $R_A$. On either remaining space the map
$$
 M_0:A\otimes E_0\longrightarrow\Lambda^2 A\otimes B
$$
has rank $112$. Write $\pi$ for the quotient by its image. In any basis of the moving space consider the corresponding map $M(s)$. If the coefficients of positive order below $j$ vanish, its coefficient $M_j$ must satisfy
$$
 \pi M_j(\ker M_0)=0 .
 \tag{28}
$$
Indeed the rank is locally constant by (26) and a nonzero minor, so each kernel vector lifts over the local ring at zero. Reading the coefficient of $s^j$ gives (28).

Use the nine actual slices of $T(s)$ as the initial nine basis vectors. Lift the five other rows by a graph over $E_0$ using a homogeneous monomial complement. At order $j$ a row of weight $w$ has unknown correction only at coordinates of weight $w+j$, by equivariance as in (24), now on vectors instead of contractions. At order one there are no slice corrections. Once this order is zero, at order two the slice corrections are the prescribed slices of $G$. The linear systems (28) in characteristic $103$ give
$$
\begin{array}{c|ccc|ccc}
 &\multicolumn{3}{c|}{j=1}&\multicolumn{3}{c}{j=2}\\
 &\text{entries}&\text{rank}&\text{augmented}&
   \text{entries}&\text{rank}&\text{augmented}\\ \hline
 X&10&10&10&8&8&9\\
 Y&10&10&10&9&9&10
\end{array}
$$
Thus the order-one corrections vanish and neither space lifts through order two.

The check at $101$ uses a graph for all fourteen rows. Write $K$ for a complement, $D:E_0\to K$ for the unknown correction of weight shift $j$. Impose the slice conditions by reduction modulo $E_0$. Independently lift each vector of a basis of $(A\otimes E_0)\cap(\Sym^2 A\otimes B)$. For a basis tensor $v$ of weight $b$ introduce a correction $v'$ of weight $b+j$ in $\Sym^2 A\otimes B$. Require its slices in the first slot to equal $D$ on the corresponding slices of $v$, modulo $E_0$. This is the kernel-lifting condition above. After eliminating the $v'$ variables, both order-one systems have $28$ entries and rank $28$. At order two the two systems have ranks $19$ and $20$ with augmented ranks $20$ and $21$ respectively. With $G$ deleted all order-two systems become consistent.

We have excluded (26) in both characteristics, hence also over $\C$. This proves the ordinary exclusion for $F_9$. Theorem 1 gives the matching upper bound. Including the example in any larger space preserves the exclusion by projection. Since $Y_3$ is irreducible, Theorem 19 follows by the same argument as Theorem 15. $\square$


## 12. Verification and limits

**Computational result 20.** Integer elimination gives determinant $2304$ in Lemma 4. The $120$ products in (2) for (17) are independent modulo $101$. The $31$ edge patterns with a missing constant give the maxima of Lemma 9. The two matrices in Section 8 have ranks $2094$ and $1009$ modulo $101$, with nonzero selected minors of the stated sizes. The three-minor comparison in Section 8 gives rank $372$ modulo $101$.

**Computational result 21.** Rational elimination on the full affine moment Jacobian gives rank $84$. The independent product and matrix computations over $\mathbb Q$ give ranks $120$, $2094$ and $1009$. The matrix ranks at $r=15$ also exceed the diagonal values by eight. The three-minor comparison gives rank $372$ over $\mathbb Q$.

**Computational result 22.** The double exterior product on the three specified projections, in order $G_5$, $F_{11}$, $F_{10}$, has ranks $421,417,411$ modulo $101$. The two specified $414$-minors are nonzero. The $37$-row compression gives cofactor span dimension $703$ modulo $101$.

**Computational result 23.** The three exterior ranks over $\mathbb Q$ are $421,417,411$ and the two fixed $414$-minors are nonzero. The alternative $38$-row compression gives cofactor span dimension $741$ modulo $103$.

**Computational result 24.** The squarefree tangent ranks are $45$ and $35$ in nine and seven variables. The latter determinant is $127401984$. Among $289200$ dimension assignments in Section 10, $351$ pass the binary filter. The weight test leaves the four indicated rows and the ranks over $\mathbb Q$ of the linear systems are as in (24) and its table.

**Computational result 25.** The full tangent matrix in seven variables has rank $84$, with normalized squarefree determinant $127401984$. The signed graph independently gives the same four cases. The two product dimensions in each are as in the table of Section 10 over $\mathbb Q$. The dual systems modulo $103$ force zero at order one and inconsistency at order two for the remaining two cases.

**Computational result 26.** Modulo $103$, the tests of Section 11 for $L$ have ranks $80,80,665$. Of $13991544$ pivot selections, $429$ pass the triple checks and $391$ the next checks. The subsequent support calculation gives $X,Y$ after coefficient equalities and (27). The ranks of the four linear systems and their augmentations are as in the table after (28).

**Computational result 27.** Modulo $101$ the same three initial ranks hold. The enumeration by exact supports gives $695$ selections after the pair tests and the same two spaces at the end. In the lifting calculation the variables for $v'$ have ranks $90,85$ at order one and $76,82$ at order two, for $X,Y$ in that order. The ranks after elimination are as stated in Section 11.

**How to verify.** In the unzipped directory, with Python 3.9 or later and no third-party Python packages, run the following commands. The final two require a GCC- or Clang-compatible C++17 compiler called $\mathtt{c{+}{+}}$ or set by the environment variable $\mathtt{CXX}$.


    python3 verify/check.py
    python3 verify/stress.py
    python3 verify/net.py
    python3 verify/stress_net.py
    python3 verify/nine.py
    python3 verify/stress_nine.py
    python3 verify/ordinary.py
    python3 verify/stress_ordinary.py

The first program constructs the matrices from tensor entries and eliminates sparse rows. It checks the chosen minors separately. The second builds the algebra and its pairing from multiplication rules and eliminates integer columns over the rationals. It checks all $117$ labelled triangle patterns, the Fermat cubic as an excluded case, diagonal examples and a single product. It rejects $11$ mutations and tests refusal of optimized Python. The next two programs check the exterior maps and compressed quadrics. The second construction uses the algebra multiplication table, a different generating set of solutions and symmetric elimination in a different characteristic. The fifth and sixth programs handle Section 10. The independent check lifts each cubic in a basis of $(S_1 I_0)^\perp$ by an unknown correction of weight increased by $j$. Requiring annihilation by the moving quadrics and eliminating those corrections is dual to the second equation of (24). The pivot ranks $31$ and $151$ are the same over $\mathbb Q$ and modulo $103$, so the required bases lift by the unit-minor argument of Section 9. Full column rank at order one and full augmented column rank after elimination at order two suffice. The rational calculation in the other program needs no reduction for either order.

The final two programs compile into temporary directories. One builds the three quotient targets directly in C++ and tests (28) by reducing columns. The other constructs the dual spaces by signed equations in Python, checks exact supports in C++, then computes corrections to partially symmetric tensors. The code rejects disabled assertions. Each program took under 30 seconds in a single-process run on an Apple M5 Max. Expected output includes the determinant $2304$, exterior ranks $421,417,411$, two remaining spaces in each characteristic and an increase in each augmented rank at order two. The README gives the full output and the logs give individual timings.

## 13. Scope and limits

The results are over $\C$. The quartic lower bound uses the full nonsmoothability criterion (2). We do not classify the border ranks inside $\sigma_{14}$ or treat singular ambient varieties. We do not classify the exceptional cubics on the second component. The equations separate examples and are not claimed to define the secant variety. The finite computations support the specific steps indicated above. The arguments for arbitrary tensors are proofs on paper. The finite checks do not certify those arguments. The manuscript has been checked by AI referees and has not been peer reviewed. The original code is MIT licensed.

## 14. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex assisted with the constructions, proofs, writing and verification programs.

## References

1. Gianfranco Casnati, Joachim Jelisiejew and Roberto Notari. *Irreducibility of the Gorenstein loci of Hilbert schemes via ray families*. 2014. [arXiv:1405.7678v4](https://arxiv.org/abs/1405.7678v4).
2. Joachim Jelisiejew. *VSPs of cubic fourfolds and the Gorenstein locus of the Hilbert scheme of 14 points on $\mathbb A^6$*. 2016. [arXiv:1611.04345v2](https://arxiv.org/abs/1611.04345v2).
3. Maciej Gałązka, Tomasz Mańdziuk and Filip Rupniewski. *Distinguishing secant from cactus varieties*. 2020. [arXiv:2007.16203v3](https://arxiv.org/abs/2007.16203v3).
4. Matěj Doležálek and Mateusz Michałek. *Nonlinear methods for tensors: determinantal equations for secant varieties beyond cactus*. 2026. [arXiv:2602.12762v1](https://arxiv.org/abs/2602.12762v1).
5. Matěj Doležálek, Jakub Jagiełła, Piotr Oszer, Tim Seynnaeve and Colin Stastny. *Geometric and homological interpretations of tensor flattenings*. 2026. [arXiv:2610.17875v1](https://arxiv.org/abs/2610.17875v1).
6. Tomasz Mańdziuk. *Border rank lower bounds beyond weak border apolarity*. 2026. [arXiv:2609.12121v1](https://arxiv.org/abs/2609.12121v1).
7. Alessandra Bernardi, Joachim Jelisiejew, Pedro Macias Marques and Kristian Ranestad. *On polynomials with given Hilbert function and applications*. 2012. [arXiv:1211.7306v6](https://arxiv.org/abs/1211.7306v6).
8. Gábor Ivanyos, Marek Karpinski, Youming Qiao and Miklos Santha. *Generalized Wong sequences and their applications to Edmonds' problems*. 2013. [arXiv:1307.6429v2](https://arxiv.org/abs/1307.6429v2).
