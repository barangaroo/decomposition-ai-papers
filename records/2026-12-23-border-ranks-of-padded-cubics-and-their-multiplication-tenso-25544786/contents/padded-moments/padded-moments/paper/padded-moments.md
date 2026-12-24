---
title: "Border ranks of padded cubics and their multiplication tensors (computer-assisted)"
subtitle: "A formula in every dimension and a test by smoothable schemes"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "13 December 2026 · doi:10.5281/zenodo.25544786 · Preprint, not peer reviewed"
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
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\Span}{\operatorname{span}}
---

## Abstract

Let $f$ be a general complex cubic in $n$ variables and let $t$ be a new variable. For every $n\ge7$ and $d\ge4$ we obtain
$$
 \sbr(t^{d-3}f)=1+\left\lceil\frac{(n+2)(n+3)}6\right\rceil .
$$
We give the values in smaller dimensions as well. From degree six the symmetric border rank is constant in $d$ for **every** concise cubic. It equals the minimum length of a smoothable scheme containing the affine scheme of its apolar algebra. The same number is the symmetric border rank of two cubics built from the multiplication of that algebra. We give a degree range in which ordinary border rank also has this value. The construction uses cubic interpolation at points whose squares satisfy a prescribed dependence. A lower bound at degree four uses a limiting space of tangents and a relation involving fifth moments. Gałązka, Mańdziuk and Rupniewski gave the symmetric cactus ranks in degrees at least five for concise cubics in at least two variables. We compute symmetric border ranks, which can be larger. Two exact computations check the finite interpolation and product ranks.

## 1. Results

All vector spaces are over $\C$. For a symmetric $d$-tensor $F$, write $\br(F)$ for the least length of a limiting sum of simple tensors in the full tensor product, and $\sbr(F)$ for the least length of a limiting sum of $d$th powers. We identify forms and symmetric tensors by polarization. Unless otherwise indicated, a general tensor belongs to a nonempty Zariski open subset. We use that the complex and Zariski closures of constructible sets agree.

Take $\dim V=n\ge1$, $E=\C t\oplus V$, $N=n+1$, and $f\in\Sym^3 V$. Put
$$
 P_d(f)=\binom d3 t^{d-3}f,\qquad
 B_n=\begin{cases}
 15 & n=6,\\
 \max\left\{2n+2,\,1+\left\lceil (n+2)(n+3)/6\right\rceil\right\}
       & n\ne6 .
 \end{cases}
 \tag{1}
$$
The binomial factor makes the entry with three $V$ slots equal to $f$. We use $h=2N$.

**Theorem 1.** For every $d\ge4$ the table gives the symmetric border rank of $P_d(f)$ for general $f$. The last column gives the value at a general point of the whole linear space $t^{d-3}\Sym^3 E$, the affine cone over the third osculating space of the Veronese variety at $[t^d]$.
$$
\begin{array}{c|c|c|c}
n & d & \sbr(P_d(f)) & \text{whole space, general point}\\\hline
1&4&2&3\\
1&5&3&3\\
2&4&4&6\\
\text{all other pairs}&&B_n&B_n
\end{array}
$$
The same table holds for ordinary border rank for $n\le7$, and for $n\ge8$ if $d\ge B_n-h+4$. In each specified case the general value is also the maximum on the indicated space.

The table treats a fixed factor $t$, independent of the variables of $f$. For instance, with eight variables in $f$ the formula gives twenty for $tf$ in symmetric border rank and twenty for $t^3f$ in both border ranks. The analogous values for nine variables are twenty-three, with both ranks determined from degree seven.

The following construction gives a pointwise description of stabilization. A form is concise on $V$ if $f\in\Sym^3 V$ uses all $n$ variables, or equivalently its first polar map is injective. Write
$$
 A_f=\Sym V^*/\Ann(f),\qquad
 C(f)=\min\{\operatorname{length}(Z):\ \Spec A_f\subset Z\subset V,\quad
                     Z\text{ smoothable}\}.
 \tag{2}
$$
Here $V$ in the inclusion is affine space, $\Ann(f)$ is the contraction ideal, and a smoothable scheme of length $r$ is a flat limit of $r$ distinct points. The number exists, for instance by using a sufficiently large rectangular grid degenerating to an ideal of pure powers. Define cubics on $\C\oplus V^*\oplus V$ and on this space with one more coordinate $z$ by
$$
 G_f(u,x,y)=f(x)+6u\,x(y),\qquad
 H_f(u,x,y,z)=G_f(u,x,y)+3u^2z.
 \tag{3}
$$

**Theorem 2.** For every concise cubic $f$ and $d\ge6$,
$$
 \sbr(G_f)=\sbr(H_f)=\sbr(P_d(f))=C(f).
 \tag{4}
$$
The same symmetric border rank holds for the tensor of any order at least three given by taking products in $A_f$ and reading off the socle coefficient. The ordinary and symmetric cactus ranks and their border versions for $G_f,H_f$ and $P_d(f)$ in (4) are all $h$.

For example, $C(f)$ for a general cubic is $B_n$. Thus the ratio of symmetric border rank to cactus rank in (3) is asymptotic to $n/12$, with an exact value in every dimension. The discrepancy is visible in cubic degree itself.

**Theorem 3.** For every concise $f$ with $n\ge2$,
$$
 \br(P_d(f))=C(f)\qquad
 \text{if }\quad d\ge\max\{6,C(f)-h+5\}.
 \tag{5}
$$
If the only endomorphisms $M$ of $V^*$ satisfying
$f(Mx,y,-)=f(x,My,-)$ are scalar, one may replace $5$ in (5) by $4$. In each range, existence of an ordinary border decomposition of length at most $r$ is equivalent to existence of a smoothable cover in (2) of length at most $r$.

### Context and scope

Casnati, Jelisiejew and Notari [1, Theorem 6.17] and Jelisiejew [2, Theorem 1.1 and Proposition 3.8] study smoothability at the exceptional Hilbert function $(1,6,6,1)$. Bertone, Cioffi and Roggero [3, Theorem 3.7] prove smoothability at $(1,7,7,1)$. Our interpolation construction also gives that seven-variable case for graded apolar algebras. We use the residual interpolation statement of Brambilla and Ottaviani [4, Proposition 5.3] in an induction that maintains a relation among the squares.

For $n\ge2$, $d\ge5$ and concise $f$, the symmetric cactus and border cactus ranks of $P_d(f)$ already follow from Gałązka, Mańdziuk and Rupniewski [5, Theorems 1.8 and 4.3]. For homogeneous $f$, their divided-power homogenization here agrees up to a nonzero scalar with $P_d(f)$. In particular when $A_f$ is smoothable the upper bound by the same length gives the symmetric border rank in this range. They also describe a second component of the fourteenth cactus variety for $n\ge6$ in degrees at least five and establish a symmetric exclusion for the nonsmoothable six-variable case [5, Theorem 1.3 and Proposition 5.7]. The six-variable calculation overlaps the author's companion paper [11], which treats a larger family. Here the general case in six variables is proved independently using a wedge map.

For multiplication, Bläser and Lysikov [7, Corollary 3.3] characterize the minimal ordinary border rank case by smoothability. Flavi, Obcowska and Seynnaeve [8, Theorem 3.11] describe minimal symmetric cactus rank by Gorenstein algebras. Doležálek and Michałek [9, Theorem 5.6 and Example 5.7] give obstructions to minimal border rank for the structure tensors of the apolar algebras of general cubics in six and eight variables. The Frobenius pairing identifies those structure tensors with $H_f$ up to a change of basis. In (4) we identify the value of the symmetric border rank even when smoothability fails.

Mańdziuk and Ventura [6, Conjecture 1.1 and Theorem 5.3] study equality of the two border ranks in the minimal case. The inherited equations in Buczyński, Ginensky and Landsberg [10, Example 4.2.5] give cases with $d\ge 2r-1$ for ordinary border rank $r$, including projective dimension at most three or $r\le10$. Formula (5) uses the particular algebra of a padded cubic. We leave open the ordinary border rank calculation for $n\ge8$ below the range of Theorem 1 except where the separate arguments below apply.

Searches on 13 December 2026 included arXiv, GitHub, Zenodo and the web for padded cubics, osculating spaces, smoothable covers and multiplication tensors. OpenAlex supplied individual records but rate limited the initial citation queries. No priority is claimed. Figure 1 compares $B_n$ from (1) with the cactus rank $h=2n+2$ across $1\le n\le 12$, and Table 1 summarizes how Theorems 1–3 sit alongside the prior results cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[x=0.82cm,y=0.145cm,>=stealth,font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact values of $B_n$ from equation (1) versus cactus rank $h=2n+2$ for $1\le n\le 12$ (generated by \texttt{paper/figures/make\_fig1.py}). Solid curve with filled circles: general symmetric border rank $B_n$ (Theorem 1, for all pairs $(n,d)$ with $d\ge 4$ except $(1,4),(1,5),(2,4)$ where $\sbr(P_d(f))=2,3,4$), with the isolated jump $B_6=15>14$ highlighted by a larger shaded circle and quadratic growth starting at $n=8$ ($B_8=20, B_9=23, B_{10}=27$). Dashed curve with open squares: cactus rank $h=2n+2$ (Theorem 2).}
\end{figure}

| Source | Setting and hypotheses | Result |
|---|---|---|
| Casnati–Jelisiejew–Notari [1, Thm. 6.17]; Jelisiejew [2, Thm. 1.1] | Length-14 Gorenstein algebras over $\C$ | Nonsmoothability threshold at Hilbert function $(1,6,6,1)$ |
| Bertone–Cioffi–Roggero [3, Thm. 3.7] | Gorenstein algebras of Hilbert function $(1,7,7,1)$ | Smoothability in seven variables |
| Gałązka–Mańdziuk–Rupniewski [5, Thm. 1.8, Thm. 4.3, Prop. 5.7] | Concise cubics $f$, $n\ge 2$, $d\ge 5$ | Symmetric cactus and border cactus ranks of $P_d(f)$; $n=6$ exclusion |
| Bläser–Lysikov [7, Cor. 3.3]; Doležálek–Michałek [9, Thm. 5.6, Ex. 5.7] | Multiplication tensors of apolar algebras | Minimal border rank via smoothability; obstructions at $n=6,8$ |
| This paper (Theorem 1) | General $f\in\Sym^3\C^n$, $n\ge 1, d\ge 4$ | $\sbr(P_d(f))=B_n$ outside $(1,4),(1,5),(2,4)$ (values $2,3,4$); same for $\br$ when $n\le 7$ or $d\ge B_n-h+4$ |
| This paper (Theorems 2–3) | Every concise cubic $f$, $d\ge 6$ ($n\ge 2$ in Thm. 3) | $\sbr(G_f)=\sbr(H_f)=\sbr(P_d(f))=C(f)$; ordinary equality for $d\ge\max\{6,C(f)-h+5\}$ |

Table: Summary of prior results on padded cubics, smoothability and apolar multiplication tensors cited in Section 1 alongside Theorems 1–3.

## 2. Products, points and moments

Use the grading
$$
 A_f=\C\,1\oplus V^*\oplus V\oplus\C\,s .
$$
For $a,b\in V^*$ the product $ab$ in degree two is $f(a,b,-)$, and for $y\in V$ we have $ay=a(y)s$. All products of degree greater than three are zero. These are precisely the contraction quotients since concision makes the degree-two map onto. Let $\lambda$ take the coefficient of $s$. The pairing $\lambda(ab)$ on $A_f$ is nondegenerate, that is, $\lambda$ is a Frobenius functional. The cubic $\lambda(a^3)$ is $H_f$. Restricting it to the kernel of $\lambda$ gives $G_f$. On $\C\,1+V^*$ the degree-$d$ product gives $P_d(f)$.

We will transfer the following relation between affine points and powers to cubics.

**Lemma 4.** Suppose $f$ is concise. Any cover of length $r$ in (2) gives symmetric border rank at most $r$ for all the product tensors just described. Conversely, $C(f)\le r$ if $f$ is a limit of cubic moments of the form
$$
 f'=\sum_{i=1}^r w_i u_i^3,\qquad
 \sum_{i=1}^r w_i(1,u_i)^2=0,\qquad u_i\in V .
 \tag{6}
$$
The same upper bound $r$ then holds on $t^{d-3}\Sym^3 E$ with leading cubic $f$ and arbitrary lower terms.

*Proof.* Lift the input vectors in $A_f$ linearly to the algebra of the cover and use the functional induced by $\lambda$. In a local vector space basis of a smoothing, products and the functional converge. At the reduced fibers the same expression is a weighted sum of powers given by evaluation at the points. The same argument works for any functional factoring through $A_f$.

For (6), fix a concise $f'$ occurring there. Combine repeated points and discard zero weights. Degenerate the resulting $b\le r$ distinct points to the origin by taking $\epsilon u_i$. Their flat limit exists in the Hilbert scheme of projective space, is supported at the origin and has length $b$. Its ideal is contained in $\Ann(f')$. Indeed the functionals
$$
 q\longmapsto \epsilon^{-3}\sum_i w_i q(\epsilon u_i)
$$
converge on each polynomial to pairing its cubic part with $f'$. An equation of the limiting scheme lifts to equations of bounded degree with convergent coefficients. To see this, use monomials giving a basis of the limiting coordinate ring. On nearby fibers subtract the representative in that basis, whose coefficients converge to zero for a limit equation. Apply the displayed formula to such a lift times every monomial. This proves containment of ideals in all degrees.

Take the limit as $f'\to f$, on a subsequence with fixed $b$. Ideals of length $b$ supported at zero contain the $b$th power of the maximal ideal. They form a projective locus of subspaces in the truncated ring, cut out by invariance under the variables. Smoothability is closed there. The containment just proved is closed in the pair of the ideal and the cubic by the monomial pairings. Hence a cover remains at the limit.

For the last assertion the lower terms correspond to a functional on polynomials with moments prescribed arbitrarily in degrees zero, one and two, moment $f$ in degree three and zero thereafter, with binomial factors absorbed in the moments. This need not factor through the original $A_f$. Instead change the lifts of the linear variables from $a\in V^*$ to
$$
 a+L(a)+c(a)s,\quad L(a)\in V,
$$
and prescribe the functional's value at $1$. The quadratic moments change by $a(L(b))+b(L(a))$ and the linear moments by $c(a)$. This realizes all lower terms with the same algebra. $\square$

### Correcting the lower moments

We next prove Theorem 2. The following obstruction will also yield lower bounds for scheme ranks. For a cubic $F$ with a nonsingular polar $B=F(c,-,-)$, the normalized slices are the operators $B^{-1}F(x,-,-)$. If a cubic on an $m$-space has ordinary border rank at most $m$, these operators commute. Each approximating sum has invertible polar for large indices. Its second and third factor matrices are then invertible, and normalizing the diagonal coefficients by evaluation at $c$ gives simultaneously diagonalizable operators. Commutation persists in the limit.

**Lemma 5.** For $G_f$ the ordinary border rank is at least $h$. The same bound holds for ordinary border cactus rank.

*Proof.* Use $W=\ker\lambda\subset A_f$, of dimension $h-1$. Choose $c=1+a$ with $a\in V^*$ and $f(a)\ne0$. The pairing $(x,y)\mapsto\lambda(cxy)$ on the algebra has $W^\perp=\C c^{-1}$, and $\lambda(c^{-1})=-f(a)$. Its restriction to $W$ is nonsingular. The normalized slices on $W$ are the compressions of the commuting multiplications by $x/c$, $x\in W$, along this orthogonal line. The off-diagonal columns on $c^{-1}$ are the projections of $x/c^2$ to $W$. Their common map has kernel $\C c$, so two columns $p,q$ can be chosen independent. The corresponding rows are the pairing duals divided by the squared length of $c^{-1}$. The commutator of the two compressed operators is therefore a nonzero scalar times $p q^\flat-q p^\flat$, where the flats denote the pairing duals. The preceding observation gives the claim for ordinary border rank.

Cactus rank allows the span of a finite scheme of the specified length on the relevant projective variety, and border cactus rank takes the closure of this condition. For the Segre variety a length-$m$ scheme gives a trilinear form $\mu(Xx\,Yy\,Zz)$ in its coordinate algebra of dimension $m$. Here the three maps into the algebra are the restrictions of linear inputs after trivializing each line bundle on the finite scheme. An invertible polar in the last two slots of size $m$ forces $Y,Z$ to be isomorphisms and $Xc$ to be a unit, since multiplication by it is injective. The normalized operators are conjugate to multiplication by $Xx/(Xc)$, so they commute. Smaller schemes cannot give that polar rank. The same obstruction applies to limits, proving the lemma. $\square$

**Lemma 6.** Write $Y_i=(b_i,x_i)\in\C\oplus V$ and let $r\ge2N$. Consider the equations
$$
 \sum_{i=1}^r b_iY_i^2=0 .
 \tag{7}
$$
If the vectors with $b_i\ne0$ span a space of dimension at least $N-1$, the tuple is a limit of solutions in which every $b_i$ is nonzero.

*Proof.* Put $s(k)=\binom{k+1}{2}$. Every component of (7) has dimension at least $rN-s(N)$. In a neighborhood of the given point, the indicated rank stays at least $N-1$. On a stratum with $q>0$ prescribed zero entries and active span of dimension $m=N-k$, $k=0$ or $1$, the dimension is at most
$$
 q(N-1)+m k+(r-q)m-s(m).
$$
Indeed, choose the active span in a Grassmannian. In this span the equations have differential of rank $s(m)$ since the active vectors span it. More explicitly, the local change $Y_i\mapsto \sqrt{b_i}\,Y_i$ is invertible when $b_i\ne0$, and the derivative of $D\mapsto DD^\top$ is onto symmetric matrices at a matrix of full row rank. For $k=0$ the dimension deficit relative to $rN-s(N)$ is $q$. For $k=1$ it is $r-2N+1$. Both are positive, so the finite union of these strata contains no component through the point. $\square$

**Proposition 7.** We have $C(f)\le \sbr(G_f)$.

*Proof.* Put $r=\sbr(G_f)$ and approximate $G_f$ by cubics $F$ that are sums of $r$ cubes. We seek a vector $b=(1,a,y)$ and a linear map $X(x)=(0,x,Zx)$, with $Z:V^*\to V$ symmetric, such that
$$
 F(b,X,X)=0,\qquad F(b,b,X)=0,\qquad F(b,b,b)=0.
 \tag{8}
$$
At $F=G_f$ the first two expressions on inputs $x,x'$ are respectively
$$
 f(a,x,x')+x(Zx')+x'(Zx),\qquad
 f(a,a,x)+2x(y)+2a(Zx).
$$
Their solution is $Z=-f(a,-,-)/2$, $y=0$. The derivative in $(Z,y)$ is block triangular with invertible diagonal. Near $F=G_f,a=0$ the implicit function theorem gives holomorphic choices of $Z,y$ satisfying both equations. At the limiting form the remaining equation reads $f(a)=0$. Take $a$ along a line on which this is a nonzero multiple of a cube. By persistence of complex roots on arbitrarily small circles about zero, all three equations hold for suitable inputs at nearby forms with $a,y,Z\to0$, passing to a subsequence if needed.

The factors of $F$ restricted to $(b,X)$ now give a tuple satisfying (7). On the original space the polar $F(b,-,-)$ has rank at least $2n$ near the limit, by the rank of $G_f((1,0,0),-,-)$. The factors nonzero at $b$ span a space containing the polar image. Restricting those factors to the $(n+1)$-space of $(b,X)$ loses at most $n$ dimensions. Thus the active span has dimension at least $n=N-1$. Lemma 5 gives $r\ge2N$, and Lemma 6 permits an arbitrarily small perturbation inside (7) making all $b_i$ nonzero. Use $w_i=b_i^3$, $u_i=x_i/b_i$ in (6). The cubic output tends to $f$ since $F(X,X,X)\to f$ and the perturbations can tend to zero. Apply Lemma 4. $\square$

*Proof of Theorem 2.* Lemma 4 gives all the upper bounds. The full cubic restricts to $G_f$, and higher multiplication tensors contract to the full cubic using units. Contract $P_d(f)$ to $P_6(f)$ using $t^*$, the input dual to $t$ and zero on $V$. Group its slots into three pairs. The multiplication map on a pair of inputs has image $\C\,1+V^*+V$. Restrict each pair by the same linear section onto this image. The resulting cubic is $G_f$. A sixth power becomes a cube under this operation, so Proposition 7 proves (4).

For $P_d(f)$ the flattening on three inputs has rank $h$ when $d\ge6$, since products on both sides span the algebra and the pairing is nonsingular. The full cubic has an invertible polar of size $h$. Flattening rank bounds border cactus rank from below for the Segre variety, since contraction through a scheme factors through its coordinate algebra. Lemma 5 covers the remaining cubic. The common upper bound $h$ for symmetric cactus rank is supplied by $\Spec A_f$ itself. Indeed the input systems include the unit and generate the algebra, so they give closed embeddings in affine charts. The diagonal embedding then gives the same upper bound on the Segre side. $\square$

## 3. Cubic interpolation with a dependence of squares

For $N\ge2$ put $r_N=B_{N-1}$ and $D(N)=\binom{N+2}{3}$. In an $N$-space $E$ consider $r_N$ nonzero vectors $p_i$ spanning it and nonzero scalars $w_i$ with
$$
 \sum_i w_i p_i^2=0 .
 \tag{9}
$$
We will arrange two conditions.

* (A) No nonzero cubic on $E$ is singular at all the $p_i$.
* (B) On $E\oplus\C^3$ there is no nonzero cubic vanishing identically on $E$ and singular at the $p_i$ and at $N+3$ further general points.

We use the following residual case of the Alexander–Hirschowitz interpolation argument.

**Proposition 8 (Brambilla–Ottaviani [4, Proposition 5.3]).** In projective dimension $m\ge5$, take two general subspaces of codimension three, $m-2$ general points on each, and three more general points of the ambient space. No nonzero cubic vanishes on the two subspaces and is singular at all these points.

**Lemma 9.** Configurations satisfying (9) and (A) exist in every $N\ge2$. For $N\ge8$ one can include (B).

*Proof.* The bases for $2\le N\le10$ are described in Section 8. In particular (A) for $N=8,9,10$ is checked by ranks $120,165,220$ and (B) by ranks $166,199,235$. The configurations consist of the coordinate points and the rows of a rational matrix $Q$ satisfying $Q^\top Q=I$. Use the signs $+1$ and $-1$, respectively.

We advance from $N\ge8$ to $N+3$. The increase $r_{N+3}-r_N$ is $N+3$. Write $U$ for a three-space and put $E'=E\oplus U$. Initially use the old points in $E$ and $N+3$ general points $(b_j,c_j)$ in $E'$. The restriction of any cubic as in (A) to $E$ is zero by the old (A), and then the old (B) makes it zero on $E'$.

For the new (B), take another three-space $W$ and specialize $N+3$ of its $N+6$ additional points to general points in $E\oplus W$, leaving three free. The restriction to $E\oplus W$ vanishes by the old (B). Apply Proposition 8 in projective dimension $N+5$ with the two subspaces given by $E'$ and $E\oplus W$. The requisite generality conditions hold simultaneously, being nonempty open conditions on the indicated points. Any transverse pair of the subspaces is equivalent to the displayed pair by a linear transformation.

It remains to arrange (9) while retaining these open conditions. The squares of any six of the general $c_j$ are independent. Thus choose a relation $\sum_j a_j c_j^2=0$ with all $a_j\ne0$. Use weights $w_i$ on $(p'_i,\epsilon z_i)$, and $\epsilon a_j$ on $(b_j,c'_j)$. The three blocks of (9), after canceling common factors of $\epsilon$, become
$$
 \sum_i w_i(p'_i)^2+\epsilon\sum_j a_j b_j^2=0,\qquad
 \sum_i w_i p'_i\otimes z_i+\sum_j a_j b_j\otimes c'_j=0,
$$
$$
 \epsilon\sum_i w_i z_i^2+\sum_j a_j(c'_j)^2=0 .
$$
At zero set $p'_i=p_i$, $c'_j=c_j$ and choose the $z_i$ by the spanning property. The derivative is onto. The outside equations are onto in $p'_i$ and $c'_j$ separately, and varying $z_i$ then covers the middle block. The implicit function theorem supplies the required configurations for small nonzero $\epsilon$. In (B) existence for one choice of the free points gives existence for general choices by openness of the rank. $\square$

**Proposition 10.** For all concise $f$, $C(f)\le B_n$. The whole space $t^{d-3}\Sym^3 E$ has symmetric border rank at most $B_n$ for $d\ge4$.

*Proof.* Choose the configuration from Lemma 9 and a linear function nonzero on all its points. Normalize the points in that affine chart, adjusting the weights in (9). Identify the chart with $V$. The map
$$
 (w_i,u_i)_i\longmapsto\sum_i w_i(1,u_i)^3
$$
has surjective derivative. Indeed a cubic annihilating the derivative vanishes with all affine partials at these points, and so is zero by (A) and homogeneity. The submersion gives a nonempty open set in the complex topology of cubic moments with the lower three moments held at zero. They are exactly (6). This gives a Zariski dense family and hence, by the projective incidence in Lemma 4, the asserted cover for every concise cubic. The final assertion follows from the lower-term construction of that lemma and closure. $\square$

## 4. A restriction on general cubics

Set $R=\{f(a,-,-):a\in V^*\}\subset\Sym^2 V$. We will need control when some derivatives of a different cubic lie in $R$.

**Lemma 11.** For general $f$ in $n\ge5$ variables, every nonzero polar has corank at most the largest $b$ with $b(b+1)/2\le n-1$. For every hyperplane $J\subset V^*$ and every linear map $A:J\to V^*$ satisfying
$$
 f(Ax,y,-)=f(x,Ay,-)\qquad (x,y\in J),
 \tag{10}
$$
$A$ is a scalar multiple of inclusion.

*Proof.* For fixed nonzero $a$ the polar can be an arbitrary symmetric matrix. Corank at least $k$ has codimension $k(k+1)/2$, by choosing its kernel. Vary $[a]$ in dimension $n-1$. This gives the corank statement and concision.

If $A-cI$ has nonzero kernel and image for some $c$, those two spaces annihilate each other under $f$. Each then has dimension at most $b$. For $n\ge8$ and $n=6$ we have $2b<n-1$. In dimensions $5,7$ the only possibility is two $b$-spaces, $n=2b+1$. Here are details excluding it by incidence. If they meet in dimension $j$, let $p=b-j$. Choose their intersection, then the two quotient spaces. This gives
$$
 j(n-j)+2p(n-b)
$$
parameters. In coordinates adapted to the intersection and the two complements, the number of independent cubic coefficients forced to vanish is
$$
 D(n)-2D(n-b)+D(n-2b+j)-j\,s(n-2b+j).
 \tag{11}
$$
Indeed count monomials meeting each space and discard those meeting the union in just one occurrence from the intersection. For $b=2$ the parameter counts are $12,10,6$ and for $b=3$ they are $24,22,18,12$. In every case (11) is strictly larger.

In the remaining case $A-cI$ is injective for every $c$. Extend $A$ to an endomorphism $L$ of $V^*$ and write $J=\ker a$. The rows $aL^i$ for $0\le i<n$ are independent. Otherwise their common kernel would be a nonzero invariant space inside $J$ by Cayley–Hamilton, containing an eigenvector. Choose $v$ killed by the first $n-1$ rows and detected by the last. Testing by the rows shows that $v,Lv,\ldots,L^{n-1}v$ is a basis with its initial $n-1$ elements spanning $J$. Equation (10) now forces $f_{ijk}$ to depend only on $i+j+k$. Indeed a unit can be transferred between any two indices within their bounds.

There are $3n-2$ parameters for such arrays. This family in a fixed basis is preserved by a four-dimensional group. Identify the basis with monomials of degree $n-1$ in two letters, in order. The arrays are exactly the trilinear functionals given by multiplying three such polynomials and applying a linear functional in degree $3n-3$. The action of $\operatorname{GL}_2$ preserves the family and has finite kernel. Thus varying bases gives dimension at most $n^2+3n-2-4<D(n)$ for $n\ge5$. This excludes the last case. $\square$

In particular the endomorphisms in Theorem 3 are scalar, by restricting to hyperplanes. A cubic $g$ with $g(J,-,-)\subset R$ for $J=\ker\ell$ must have the form
$$
 g=c f+b'\ell^3 .
 \tag{12}
$$
Indeed the polar correspondence defines $A$ in (10), and after subtracting the multiple of $f$ all derivatives along $J$ vanish. When every derivative belongs to $R$, $g$ is proportional to $f$ since the minimum polar rank is at least three.

## 5. A lower bound before stabilization

We give the lower bound for general $f$ in $n\ge8$ variables at degree four. Contracting with $t^*$ then gives it for every higher degree. Merely counting parameters of arbitrary quartics would give a different problem. The issue is that the subspace $t\Sym^3V$ is special.

**Lemma 12.** If $W\subset\Sym^3 V$ has dimension $w\le n$, then
$$
 \dim(VW)\ge nw-\binom w2.
$$
For $w=n+q$, $1\le q\le3$ and $n\ge8$, the bound $s(n)+qn-s(q)$ holds.

*Proof.* Use the distinct leading monomials of an echelon basis. Their degree-four multiples are leading monomials in $VW$. Two distinct cubics among the monomials have at most one common multiple of degree four. This proves the first bound.

Here are details of the elementary compression for the second bound. For indices $i<j$, in each group of monomials with all other exponents fixed, move the chosen monomials to have the largest possible exponents of $x_i$, keeping the count. This cannot increase the number of degree-four multiples. In a fixed group in degree four, multiplication by $x_i,x_j$ from a nonempty group of size $a$ gives at least $a+1$ monomials and now gives exactly that many. Each other variable contributes a group of unchanged size. After compression all contributing groups are nested initial intervals. Continue until no move is possible, which terminates by decreasing the sum of indices.

The resulting set is closed under replacing any variable by one with smaller index. For each monomial $m$ let $j(m)$ be its largest index. The number of multiples is now $\sum_m(n+1-j(m))$. Indeed deleting a largest variable from a multiple recovers a chosen monomial. If the largest index anywhere is $a$, we have all $x_1^2 x_i$ for $i\le a$. Compared to the sum $s(n)$ from all $n$ such monomials, these lack $s(n-a)$. Order the other monomials by increasing largest index. The $j$th has largest index at most $j+1$. In fact a monomial off the list with largest index $i$ forces $x_1 x_2 x_k$ for $2\le k<i$ off the list as well. The first $q$ therefore contribute at least $qn-s(q)$. Each of the remaining $n-a$ contributes at least $n+1-a$, covering the deficit. $\square$

**Proposition 13.** For $n\ge8$ and general $f$, $\sbr(tf)\ge 1+\lceil D(N)/N\rceil$.

*Proof.* Work with the generic cubic $f$, with its $D(n)$ entries algebraically independent over $\C$. Suppose $P_4(f)$ has symmetric border rank at most $r$. We describe a limiting tangent space that contains all variations of the cubic.

Take an arc of sums of $r$ fourth powers tending to $P_4(f)$, with coefficients Laurent series over the algebraic closure of the function field of the entries. Here and below the limit of a regular series means its constant coefficient. For clarity, take the graph of the polynomial sum map on the open set with all evaluations at $t^*$ nonzero, compactify its parameter factor projectively and take the graph closure. Its projection is closed and contains the generic target under the assumption. Take a curve through a point over the target meeting the open graph, normalize and complete at a preimage of the point. This gives the required arc over the indicated algebraically closed field. The open condition is harmless by density. This argument applies if the whole family is in the secant variety, which is what one must exclude for the generic lower bound.

Write the terms as $\lambda_i(1,u_i)^4$ on the punctured arc and put $M_j=\sum_i\lambda_i u_i^j$. In particular
$$
 M_0,M_1,M_2,M_4\to0,\qquad M_3\to f.
$$
Let $T$ be the Grassmann limit of the spans of $(1,u_i)^3 E$ for all $i$, so $\dim T\le rN$. We use graded coordinates $M_j$ with the binomial factors removed. Regular vectors in the moving span specialize into $T$, by a basis over the local ring. We have
$$
 T\supset \Sym^3 V\quad\text{in degree three},\qquad
 T\supset V f\quad\text{in degree four}.
 \tag{13}
$$
For the former inclusion differentiate the arc of sums in each independent entry of $f$, keeping the curve parameter fixed. Each derivation extends uniquely to the algebraic coefficient field in characteristic zero and acts coefficientwise on the series. The derivative is in the moving span and is regular because the sum is regular. The latter inclusion follows by translating every $u_i$ by the same infinitesimal vector.

The fifth moment may have poles. Take the limiting graph of the linear map
$$
 \Sym^2 V^*\longrightarrow\Sym^3 V,\qquad Q\longmapsto M_5\mathbin{\lrcorner} Q .
$$
Denote the projection of this graph to the domain by $P$ and the subspace of values paired with zero by $W$. Then
$$
 w=\dim W=\operatorname{codim} P,\quad
 U=f\mathbin{\lrcorner}P,\quad k=\operatorname{codim}_V U\le w.
$$
For $B=P^\perp\subset\Sym^2V$ we have $\dim B=w$ and $\dim(B\cap R)=k$ by duality. Every derivative of every cubic in $W$ belongs to $B$. Indeed lift $(0,g)$ and $(Q,g')$ to regular pairs in the moving graph. Contracting the fifth moment by the two lifted quadrics in either order and taking limits gives $Q\mathbin{\lrcorner}g=0$.

For each such lift with initial pair $(Q,g')$, vary the homogeneous vector $(1,u_i)$ infinitesimally by the lifted quadratic evaluated at $u_i$ times a fixed vector $v\in V$. In degree $j$ the result uses $j$ times the contraction of $M_{j+1}$ by that quadratic, multiplied by $v$. Thus the limiting degree-two component ranges over products of $v$ with $f\mathbin{\lrcorner}Q$, degree four gives $4v g'$, and the other degrees vanish. Using $t$ instead of $v$ gives in degree $j$ the factor $4-j$ times the contraction of $M_{j+2}$, with degree four identically zero. This supplies $U$ in degree one up to a degree-three component. In particular taking $Q=0$ in the variation by $v$ gives $VW$ entirely in degree four. Using (13) and counting by successive projections yields
$$
\begin{aligned}
 rN&\ge D(n)+n-k+s(n)-s(k)+\dim(VW+Vf)\\
   &=D(N)-1-k-s(k)+\dim(VW+Vf).
\end{aligned}
\tag{14}
$$

We bound the possible loss $k+s(k)$. If $k=0$, use $\dim Vf=n$. For $k>0$, the possibility $w=k$ would put all derivatives of $W$ in $R$, so $W\subset\C f$ by (12), and then $B$ contains $R$ of dimension $n$. This is impossible. For $1\le k\le n-2$ apply Lemma 12 to $k+1$ independent elements of $W$. This gives
$$
 \dim VW-k-s(k)\ \ge\ n+k(n-k-2)\ \ge\ n.
$$

For $k=n-1$ or $n$ consider the derivative map
$$
 W\longrightarrow V\otimes(B/(B\cap R)).
 \tag{15}
$$
Its kernel has dimension at most one. A nonzero image supported in a line of the second factor is represented, by (12), by a nonzero multiple of a cube $\ell^3$ modulo $f$. The specified line is spanned by $\ell^2$ modulo $R$. In particular, if $w=k+1$, all such squares must be proportional already before projection, since $R$ contains no nonzero form of rank at most two. The map then has rank at most one, impossible. For $k=n-1$ apply Lemma 12 with $n+1$ elements to obtain $\dim VW-k-s(k)\ge n$.

If $k=n,w=n+2$, the image in (15) has dimension at least $n+1$ in $V\otimes\C^2$. Hence it meets $V\otimes L$ nontrivially for every line $L$. Choose three distinct lines. The corresponding three squares are dependent modulo $R$. This is impossible since $R$ has minimum rank greater than three, and any three projectively distinct squares are independent. For the latter assertion, separate one of the three points from the other two by a product of two linear forms. Thus $w\ge n+3$, giving $\dim VW-k-s(k)\ge2n-6\ge n$.

Equation (14) now yields $rN\ge D(N)+n-1$. The fractional part of $D(N)/N=(N+1)(N+2)/6$ is zero or $1/3$. Since $n-1>2N/3$, the proposition follows. $\square$

## 6. Ordinary decompositions in high degree

Here a simple tensor may have unrelated factors in its slots. For a limiting decomposition with $r$ terms let $D_I$ denote a simultaneous limit of the $r$-dimensional spaces spanned by the restricted products on slot sets $I$. Only sets with ambient dimension at least $r$ are used. Before taking the limit, independence may be arranged by arbitrarily small perturbations. Indeed it is a nonempty open condition for each set separately, by using basis tensors there. The finitely many conditions can thus hold together. These spaces contain the derivatives of the target on the indicated slots, and contractions take one to the corresponding smaller space when defined.

Write $Z_j$ for the transposed image of multiplication on $j$ inputs in $\C\,1+V^*$. For $j\ge3$ and for $j=2$ these spaces are, respectively,
$$
 Z_j=\langle t^j,t^{j-1}V,t^{j-2}R,t^{j-3}f\rangle,\qquad
 Z_2=\langle t^2,t V,R\rangle .
 \tag{16}
$$
The dimensions are $h,h-1$. For $j\ge4$, contraction by an input representing a unit maps $Z_j$ isomorphically to $Z_{j-1}$. If all triple restrictions of a tensor lie in $Z_3$ then the tensor belongs to $Z_j$, for $n\ge2$. In fact it is symmetric since every pair occurs within a triple. Its degree-two and degree-three components have the indicated restrictions, and a quartic on $V$ whose slices are all proportional to $f$ must vanish. Otherwise it is a symmetric tensor of first flattening rank one, forcing $f$ to be a cube. This excludes higher components as well. If the scalar endomorphism hypothesis of Theorem 3 holds, already the pair restrictions to $Z_2$ imply the triple restriction. A cubic all of whose derivatives belong to $R$ gives just such an endomorphism by symmetry.

Call a slot of a tensor subspace **injective** if specializing that slot at some single input gives an injective map on the subspace. This then holds at a general input.

**Lemma 14.** If $D_I$ for $|I|=m\ge4$ contains $Z_m$ and has an injective slot, $C(f)\le r$.

*Proof.* Choose the specializing input $c$ to represent a unit, write $p_x$ for specialization at $x$ in this slot and consider $p_c^{-1}p_x$ on $D_I$. These operators are well-defined and are limits of simultaneously diagonalizable operators. Indeed on the approaching product spans, injectivity persists, and $p_x$ takes values in the image of $p_c$ by evaluating each term. In the product bases the eigenvalues are the corresponding ratios of factor evaluations. The image and the inverse on that image vary continuously by the fixed rank. In particular on $Z_m$, identified with $A_f^*$, the limit actions are the transposes of multiplication by $x/c$.

Normalize $c=1+a$ with $a\in V^*$. The joint eigenvalues on the $n$ inputs of $V^*$ are bounded since the operators converge. They can be taken distinct as tuples at each approaching stage by the initial perturbation, choosing the projective factors in the designated slot distinct. Take a flat limit of these $r$ points in affine $n$-space. One may first take a limit in the projective Hilbert scheme. The support remains affine by boundedness. Every equation of the limit lifts to equations on the approaching points as in Lemma 4. Evaluate the latter on the diagonalizable operators, then pass to the limit on $Z_m$. Thus the ideal of the limit is contained in the kernel of the map given by $x\mapsto x/(1+a)$ into $A_f$.

This is a change of coordinates at the origin with inverse given by dividing by $1-a$ in the new coordinates. To recover the original embedding retain the component over the origin and apply the inverse change there. Such a component of a smoothable finite scheme is smoothable. For instance, separate its support from the other supports by a linear function and split the nearby algebras by the spectral projection onto this cluster of eigenvalues. The projection is continuous by the contour formula for the resolvent, has constant rank and on distinct points simply selects that many points. This gives a smoothing of the component. The inverse coordinate change is defined throughout a neighborhood of the cluster. This produces a cover in (2). $\square$

**Lemma 15.** If no slot of a space of dimension $r$ is injective, successive specializations at independent general inputs in distinct slots lower the dimension by at least one each. In the specialized space every remaining slot still fails to be injective.

*Proof.* At a general input in any one remaining slot take a nonzero kernel tensor in the original space. General evaluations in the earlier slots do not kill it, since products of evaluations span the dual. It therefore supplies a kernel vector after these evaluations. More formally, take a rational section of the nonzero kernel over the open set of maximum rank. Its contraction against the other independently varying inputs is nonzero on a nonempty open set. This applies to any prescribed order and proves both claims. $\square$

**Lemma 16.** Take $n\ge2$ and assume the scalar endomorphism condition of Theorem 3. Let $U\subset E^{\otimes4}$. It is impossible to have both
$$
 \dim U/(U\cap Z_4)=2
$$
and rank at most one for every single-slot contraction from $U$ modulo $Z_3$.

*Proof.* Set $L=U/(U\cap Z_4)$. In slot $i$ the maps $L\to E^{\otimes3}/Z_3$ form a linear space of rank at most one. They either have a nonzero common kernel or their images are contained in one line. This follows by adding two rank-one matrices with independent left and right factors.

Suppose one slot has no common kernel. Let $R_i$ represent its nonzero image line modulo $Z_3$. At any input in another slot choose a nonzero class of $L$ killed by that contraction modulo $Z_3$. Choose an input in slot $i$ sending that class to $R_i$ modulo $Z_3$. Comparing the two orders of contraction, the specified slice of $R_i$ belongs to $Z_2$. This holds in every remaining slot at all inputs, so $R_i\in Z_3$ by (16), a contradiction.

Thus in each slot there is a nonzero class represented by a tensor whose slices there lie in $Z_3$. Any three of these classes are independent. Indeed in a relation modulo $Z_4$ transpose one of the three slots with the omitted slot. This fixes the other two representatives and the element of $Z_4$. If the chosen coefficient is nonzero, its representative is fixed too. It was already symmetric on the three other slots, so is symmetric everywhere and belongs to $Z_4$ by its triple slices. This contradicts the choice of class. $\square$

*Proof of Theorem 3.* Suppose $r=\br(P_d(f))<C(f)$, so $r\ge h$ by the third flattening. We can take all the required $D_I$ since $r<B_n\le N^3$. If $r=h$, the triple spaces are $Z_3$, so the four-slot spaces are $Z_4$ by (16), contradicting Lemma 14.

For $d\ge7$ put $m=d-3$. On any $m$ slots $D_I$ contains $Z_m$ by contraction on the other three. Assume it has no injective slot. General specialization to three slots gives an image containing $Z_3$ of dimension at most $r-(m-3)$ by Lemma 15. Under (5), $r-h\le d-6=m-3$. Thus the image equals $Z_3$. This is true on each triple, so by closure all triple slices lie in $Z_3$, forcing $D_I=Z_m$, a contradiction.

Under the scalar endomorphism condition, it remains to handle $r-h=m-2$ for $d\ge7$. Specialize instead to four slots. The space contains $Z_4$, has dimension at most $h+2$ and has no injective slot. Each general contraction has rank at most one modulo $Z_3$ since it maps $Z_4$ onto $Z_3$ and has a kernel. The same upper bound holds at every input by closedness. Quotient dimension two is impossible by Lemma 16. With quotient dimension at most one each general contraction has image precisely $Z_3$, again forcing the four-slot space to equal $Z_4$.

Finally if $d=6$, the only further case under either claimed threshold is $r=h+1$ with the scalar condition. A four-slot limit contains $t^3 V,t^2R,tf$ by contraction on two slots, missing at most $t^4$ from $Z_4$. Each contraction belongs to a triple space of dimension $h+1$ containing $Z_3$. Lemma 16 forces the four-slot space to contain $Z_4$. As above, absence of an injective slot would imply equality with $Z_4$, again impossible. Lemma 14 gives the contradiction in each remaining case. $\square$

## 7. The quartic in small dimensions

We give the ordinary lower bounds for $3\le n\le7$. The argument in dimension six needs one additional direction. We separate that part.

For $n=5,6,7$ take general $f$ as in Lemma 11. For $n=3,4$ take the example
$$
 f=\sum_{i=1}^n x_i^3+(\sum_i x_i)^3
 \tag{17}
$$
in a basis of $V$. In all cases $R$ has dimension $n$, contains no rank-one matrix and the endomorphism condition in Theorem 3 holds. For (17) the matrices in $R$ are $\operatorname{diag}(a)+(\sum a_i)J$ with $J$ all ones. A nonzero one has rank at least two. If the sum vanishes this follows by counting nonzero entries, and otherwise a zero coordinate and a nonzero coordinate give a nonsingular two-row principal submatrix, or the diagonal is invertible before the rank-one update. For the scalar condition, a cubic whose slices are in $R$ has a common off-diagonal value in each slice. Symmetry on three different indices makes these values equal across slices, and comparing entries with two equal indices kills all off-diagonal entries of the matrix of the polar correspondence. Its diagonal is then constant. This proves the assertion since any endomorphism satisfying (10) on the full space defines such a cubic.

Take the simultaneous spaces on pairs, triples and four slots for $P_4(f)$. We may arrange that all are graded by number of slots in $V$, called degree here. Scale $V$ simultaneously, fixing $t$, and take the limit at zero in the product of Grassmannians. The limit is graded by the lowest terms in Plücker coordinates. It retains the contraction inclusions and the line of $P_4(f)$. The condition of being a limit of the matched product spans is closed and invariant, so it persists.

Each pair contains
$$
 B=t V+R\subset\Sym^2 E,\qquad \dim B=2n.
$$
In particular $t V$ uses the same vector in the two placements. We use the map
$$
 \Delta:E\otimes(E\otimes E)\longrightarrow\bigwedge^2 E\otimes E,
 \qquad a\otimes u\otimes v\longmapsto(a\wedge u)\otimes v .
$$
On $E\otimes D_{ij}$ its rank is at most $rn$, since each product in the approximating space contributes at most $n$. On $E\otimes B$ the kernel consists of tensors symmetric on the initial two slots and on the last two. It is $tR+\C f$, by (16) and the absence of $t^2$ on any pair. The rank there is
$$
 2n(n+1)-(n+1)=2n^2+n-1.
 \tag{18}
$$
We record two ways an extra dimension can increase it.

* An extra degree-one direction can be represented by $v\otimes t$ with $v\in V$. Its wedges with $V$ cost $n-1$ new dimensions in degree two. Indeed, on the old image, the projection to $\bigwedge^2 V\otimes t$ is determined by the alternating part of the component in $(t\wedge V)\otimes V$. This follows by wedging $u$ with $v\otimes t+t\otimes v$, and the other old contribution there, from $t$ with $R$, is symmetric after removing $t\wedge$.
* For a nonsymmetric new matrix $Q$ in degree two, wedging with $t$ contributes a new dimension by the same description. Wedging with $V$ contributes another in degree three, since total alternation kills the old image in that degree but $u\wedge\operatorname{Alt}(Q)$ is nonzero for some $u$.

### At most one extra pair direction

**Proposition 17.** For the indicated cubics in $3\le n\le7$, $\br(P_4(f))\ge2n+2$.

*Proof.* Suppose $r=2n+1$ terms suffice in the limit. Only one more dimension than (18) is allowed. Thus every pair is symmetric, hence so are the spaces on three and four slots. The latter contains a nonzero product, by taking a projective limit of one term. It must be a fourth power. The square on each pair lies outside $B$, since $B$ contains no square. Hence all pairs are equal. Grading implies the common extra direction is $t^2$ or $a^2$ with $a\in V$ nonzero. Indeed a mixed square with both parts nonzero would require two extra directions.

For $t^2$, all pairs are $Z_2$ and the four-slot space lies in $Z_4$ by (16). Contraction at $t^*$ is injective, so the operators of Lemma 14 preserve the four-slot space. As restrictions of the operators on $Z_4$ they are transposed multiplications by the inputs. They generate from $P_4(f)$ all of $Z_4$, because $\lambda$ corresponds to that tensor and the pairing on $A_f$ is nonsingular. This contradicts the dimension $2n+1$.

For $a^2$, put $P=R+\C a^2$. Every triple lies in $tP+P^{(1)}$, where $P^{(1)}$ consists of the cubics in $\Sym^3 V$ with derivatives in $P$. Thus $\dim P^{(1)}\ge n$. For $n\ge5$, (12) shows $P^{(1)}=\langle f,a^3\rangle$. In fact the derivatives modulo $R$ take values in one line, and squares proportional modulo $R$ must be proportional by the minimum polar rank. This is impossible.

For $n=4$, write the slices of a cubic in $P^{(1)}$ as polars plus $u_i a^2$. The space of $u$ has dimension at least three since the kernel is $\C f$. For different $i,j,k,l$ compare entries on $i,j,k$ and $i,j,l$ to obtain
$$
 (a_k-a_l)(u_i a_j-u_j a_i)=0 .
$$
If $a$ has two nonzero coordinates this kills both other entries of $u$. If there are three it equates the three ratios on those coordinates. If all four are nonzero but not all equal, at least two distinct edges $kl$ have unequal entries, giving two independent ratio equations on the complementary pairs. Thus $a$ is a coordinate vector or the all-ones vector up to scale. The space $P$ is the span of the five squares in (17). Its higher symmetric prolongations are the spans of the same five powers. To check this, the entries on any tuple that is not constant must coincide. For triples each slice has constant off-diagonal entry. Comparing slices by symmetry, using an index distinct from both slice indices, makes that value independent of the slice. The same reasoning works inductively in higher degrees, taking one index fixed and using the preceding degree on the remaining indices.

For $n=3$, the two independent quadrics in $P^\perp$ have no common factor. Otherwise the shared line gives a nonzero polar with kernel of dimension at least two. Thus they cut out a complete intersection of length four in $\PP V$ with Hilbert function $1,3,4,4,\ldots$, by the two-equation Koszul resolution. The ideal is saturated since the quotient is one-dimensional Cohen–Macaulay. In degrees $j\ge2$ its dual spaces are the symmetric prolongations of $P$, by pairing against all degree-$(j-2)$ multiples of the quadrics.

In both remaining cases we have an algebra $D$ of length $n+1$ obtained by dehomogenizing at a linear form $l$ nonzero on the finite scheme, with five reduced points for $n=4$. The homogeneous evaluations in degrees two through four are onto $D$ after division by the corresponding power of $l$. Their duals identify $D^*$ with the prolongations just found. The functional $\mu$ for $f$ in degree three is Frobenius. Otherwise quotient by the kernel of its pairing. Concision forces the quotient to have dimension at least $n$. In dimension exactly $n$ the linear inputs span it. A character of the quotient would then give a square in $R$, since every functional there is multiplication followed by $\mu$. This is impossible.

Use $D[\eta]/(\eta^2)$ and send the input $t^*$ to $\eta$ and linear inputs on $V$ to their evaluations divided by $l$. Products on three or four inputs span this algebra. The allowed four-slot space lies in its dual multiplication image, since there is at most one $t$ and the other slots satisfy the prolongation constraints. The functional giving $P_4(f)$ takes the coefficient of $\eta$ followed by $\mu$, hence is Frobenius. Contraction at $l$ is injective on the image, since $l$ gives the unit. As in the $t^2$ case, the operators force dimension at least $2(n+1)$, a contradiction. $\square$

### Six variables

In this subsection take $n=6$ and general $f$. We include the additional obstruction to fourteen terms.

**Lemma 18.** Put $I=R^\perp\subset\Sym^2 V^*$. Multiplication on $\Sym^2 I$ is injective and $A_f$ is not smoothable. The scalar conclusion of (10) holds for subspaces of dimension at least four.

*Proof.* Section 8 checks on one example that $I$ has dimension fifteen, its products have dimension $120$ and their multiples in degree five span all $252$ dimensions. These open conditions therefore hold for general $f$. In particular multiplication is injective. The multiplication map is the one used in [2, equation (4) and Proposition 3.8]. Here is a direct obstruction. Write $S=\Sym V^*$ and $J_f=\Ann(f)$. Then
$$
 \dim S/J_f^2\le 1+6+21+56+(126-120)=90 .
$$
A smoothing in affine space would force at least $14\cdot7=98$ dimensions, by values and gradients at the distinct points. In detail, in a family with constant length fourteen the quotients by the squares are finite over the base, as they are extensions of the coordinate algebras by their conormal modules. Their fiber dimensions are upper semicontinuous. A smoothing as abstract algebras would give one in the indicated affine space by lifting the generators, since generation is open.

Suppose (10) holds on $U$ of dimension at least four. Put $r(x,y)=(Ax)y-(Ay)x\in I$. The two-row minor identity
$$
 r(x,y)r(z,w)-r(x,z)r(y,w)+r(x,w)r(y,z)=0
$$
holds in $\Sym^4 V^*$, so it holds in $\Sym^2 I$. Evaluating by any functional on $I$ gives an alternating form on $U$ of rank at most two. The supporting two-planes of the nonzero forms meet pairwise, by applying the same assertion to sums. They either share a line or are contained in a three-space. To see this, choose two distinct planes. A plane missing their common line must lie in their three-dimensional sum, and its presence excludes planes through that line extending outside the sum. The case of a single plane is immediate.

In the common-line case $r$ vanishes on a hyperplane in $U$. In the three-space case there is a nonzero $x$ with $r(x,y)=0$ for all $y$. For independent $x,y$ the identity $(Ax)y=x(Ay)$ forces $Ax,Ay$ to be the same scalar multiples of $x,y$. Consequently $A$ is scalar on a subspace of dimension at least three in either case. Subtract this scalar. Equation (10) now forces every polar from the image to kill that subspace. Every nonzero polar has rank at least four by Lemma 11. Thus the shifted map vanishes. $\square$

**Lemma 19.** Suppose $P\subset V\otimes V$ contains $R$ with $\dim(P/R)=k\le2$. Consider $g\in V^{\otimes3}$ symmetric in the first two slots with $g(x,-,-)\in P$ for every $x$. These tensors form a space of dimension at most $1+k^2$.

*Proof.* On the kernel $U$ of the slice map modulo $R$, of dimension at least $6-k$, write $g(x,-,-)=f(Ax,-,-)$. The symmetry gives (10) on $U$, so $A$ is scalar by Lemma 18. After subtracting a multiple of $f$, the remainder has equal supports in the first two slots of dimension at most $k$. The support in a slot is the annihilator of the kernel of slicing in that slot.

These remainders form a vector space. To justify this, the multiple of $f$ is unique since its nonzero first mode rank is six. If the multiples failed to add, $f$ would be a sum of three remainders after rescaling. Their first supports would have to be complementary two-spaces. Contracting against a nonzero vector killing two supports would give a nonzero polar of rank at most two, impossible.

Choose a remainder $g_0$ of maximum first mode rank. If this rank is zero there is nothing to check. If it is one, the first two slots are supported on a fixed line throughout the remainder space. Indeed a sum of two tensors of the form $a^2\otimes b$ with independent $a$ has first mode rank two. Slicing and reducing modulo $R$ is injective on the remainder space because the slices have rank at most two. This proves the bound in this case.

For maximum rank two, $k=2$ and the slices of $g_0$ map onto $P/R$. Write $L$ for the common two-dimensional support of its initial slots. For another remainder $g_1$ let the corresponding support be $L'$. If $L'$ meets $L$ nontrivially, every slice of $g_1$ equals a slice of $g_0$ modulo $R$ and the difference has rank at most three. The difference is therefore zero. The same argument works if $\dim L'\le1$.

If the two supports are disjoint two-spaces, take $x$ in the first kernel of $g_0$. The slice $g_1(x,-,-)$ lies in the slice image of $g_0$. Indeed $g_0+\epsilon g_1$ has rank at most two on this flattening, so differentiating its three-row minors at zero gives this containment, as seen in bases with the only nonzero block of $g_0$ an identity of size two. That slice must vanish because its second support lies in both $L,L'$. This forces $L'\subset L$, a contradiction. Thus the whole remainder space embeds by slicing modulo $R$ into $L\otimes(P/R)$, of dimension four. $\square$

**Proposition 20.** For a general cubic in six variables, $\br(P_4(f))\ge15$.

*Proof.* Suppose the simultaneous spaces have dimension fourteen. By (18) the wedge rank allows just seven more dimensions on a pair. If $t^2$ is missing, the two extra directions are in degrees one and two. Two in degree one cost at least nine, since the wedges of a two-space with $V$ have dimension $5+4$. For $k$ new degree-two directions the cost in degree three is at least $6k-k^2$ by Lemma 19, applied to the kernel of the wedge map on $V\otimes P$. Thus two such directions cost at least eight, and one of each kind costs at least ten in disjoint degrees. Every pair contains $t^2$.

Color an edge $ij$ blue if its remaining extra direction is in degree two, red if in degree one. On a blue edge, moving a single $V$ slot to the other, empty, position yields exactly the same component. On a red edge the difference lies in a fixed line of $V$. This means that after fixing all other inputs, the two degree-one vectors differ by a vector on that line. Both statements follow from the diagonal $t V$ and the one available extra direction. The degree-two space of a red edge is exactly $R$.

For a pure degree-three tensor on a triple, if any edge is red its slice constraint gives a tensor $f(Ax,-,-)$ with $x$ in the opposite slot. On a subspace of codimension at most one in another slot the corresponding representation uses a map $B$. More generally, on every triple each slot has such a representation on a subspace $U_i$ of dimension at least five, with map $A_i$. The maps agree on intersections because the polar of their difference at a common input kills $U_k$ in the remaining slot. On each $U_i$ equation (10) holds whenever one argument is in $U_i\cap U_j$ for $j\ne i$, by comparing the two representations. This suffices by alternation since that intersection has codimension at most one in $U_i$. Lemma 18 and the intersections give a common scalar. Thus after subtracting a multiple of $f$, the remainder vanishes if there is any red edge, and otherwise is a product supported on one line per slot. On a fixed triple there is at most one extra product direction. Indeed any two such products give proportional pair matrices modulo $R$ on every edge and these proportionalities are exact by the rank bound on their differences.

Let $a_j$ be the degree-$j$ dimension on all four slots. We show that every triple contains all of $Z_3$. It already contains $tR$ and $f$. We will use the following observation. If the four-slot space contains the diagonal copies of a subspace of $R$ of dimension at least three in degree two, then contracting any one slot against all inputs in $V^*$ supplies the six diagonal linear directions on the other three slots. Otherwise some nonzero input would annihilate every matrix in that subspace, giving a polar kernel of dimension at least three.

If all edges are blue, the degree-one components agree, as do all degree-two components, which are symmetric. This follows by moving occupied slots through empty positions. The degree-three components are determined by any one of them by the same moves, so $a_3\le2$. We have $a_4\le1$. Indeed a fourfold tensor on $V$ slices in the fourth and third slots into multiples of $f$ plus at most one prescribed product in each triple. If the $f$ coefficient is nonzero at some fourth input, take a nonzero third input killing the $f$ coefficient of the other description. This would express a nonzero polar as the difference of two matrices of rank at most one. Thus both coefficients vanish and there remains at most one product line, by intersecting the two constraints. We get $a_1\le6$ and $a_2\le7$. Since $a_0\le1$ and the sum is fourteen, $a_1\ge3$, so every triple contains the constant by contraction. Also $a_2\ge4$, giving at least three diagonal directions in $R$. The observation finishes this case.

Suppose a red edge exists. Now $a_4=0$ by the same two-slice argument, taking a triple with a red edge. In degree three the scalar multiples of $f$ agree on all triples. Indeed moving one occupied slot gives a difference of mode rank at most one, and the two possible product corrections have mode rank at most one each, whereas $f$ has mode rank six. Any product correction can occur only on an all-blue triangle. If a blue edge joins that triangle to the fourth vertex, moving along it propagates the correction to another all-blue triangle. With a red edge present this leaves no correction unless one all-blue triangle is isolated from the last vertex by three red edges. To check this, in the case of two all-blue triangles the only red edge joins their two nonshared vertices. Move a shared vertex to the outside vertex to reach a triangle containing that red edge. Thus $a_3\le2$ and $a_3>1$ requires the isolated triangle.

In degree two, the matrices on the red edges are in $R$ and agree. Adjacent ones differ by a matrix of rank at most one. For disjoint edges compare through a connecting edge, giving rank at most two. Subtract the common value diagonally in the ambient space of components. The remaining matrices vanish on red edges. They vanish everywhere if the blue graph is connected, since transpositions on a connected graph generate all permutations of vertices, and moving one occupied vertex to an empty vertex preserves the matrix along blue edges. If disconnected, an internal edge of a blue component has both supports confined to prescribed lines by moving either endpoint outside the component. Thus it contributes at most one parameter. In a component of size three the internal matrices are determined by one of them by the blue moves. It follows that the dimension $b$ lost upon intersecting the degree-two space with diagonal $R$ is at most two, at most one for an isolated triangle and zero for all-red edges.

Consequently $a_2\le6+b$ and $a_1\ge4$, since $b+a_3\le3$. The projection of the degree-one space to every vertex is nonzero, as otherwise each of the other three entries would be confined to a line. Thus every triple contains the constant. Its degree-one dimension is at most six since the constant, $tR$ and $f$ already take eight dimensions. If any edge is blue, forgetting one endpoint is injective on the four-slot linear space, so $a_1\le6$. Then
$$
 a_2-b\ge14-1-6-(a_3+b)\ge4.
$$
If all edges are red, forgetting any vertex loses at most one dimension and $a_1\le7$. Then $a_2-b\ge5$. The observation again supplies every linear direction.

All the triples are now $Z_3$. Hence the quadruple is $Z_4$, and Lemma 14 gives a smoothable cover of length at most fourteen. It must coincide with $\Spec A_f$ by equality of lengths, contrary to Lemma 18. $\square$

### Completing the table

*Proof of Theorem 1.* For $n\ge8$ combine Propositions 10 and 13 and use Theorems 2 and 3 with Lemma 11. For $3\le n\le7$ use Propositions 17 and 20 at degree four. The examples in dimensions three and four suffice because the lower border rank loci are closed. The lower bounds extend by contraction, and Proposition 10 gives the matching upper bounds. This also proves the claim for the whole osculating spaces in these dimensions.

For $n=2$ take $f=x^3+y^3$, the general binary cubic up to linear change and scaling, since three distinct points on a projective line are equivalent. In degree four, $t x^3$ and $t y^3$ each have symmetric border rank at most two by first differences. The middle flattening has rank four. On the whole space $t(x^3+y^3)+t^2xy$ has middle rank six by direct differentiation. In degree five, $t^2(x^3+y^3)$ has flattening rank five. A limiting decomposition of length five forces every triple space to be
$$
 \langle t^2x,t^2y,t x^2,t y^2,x^3+y^3\rangle .
$$
Every quadruple is symmetric and all its derivatives must lie in this triple space. By comparing monomials the only possibilities are in the span of $t^2x^2,t^2y^2,t(x^3+y^3)$, contradicting dimension five. Proposition 10 supplies six terms, and contraction covers all higher degrees.

For $n=1$, $t^{d-3}x^3$ has both border ranks $\min(d-3,3)+1$ by the middle flattening and finite differences of the indicated order from the nearer pure power. The whole space has generic rank three in degrees four and five. Indeed sums of three powers fill the binary ambient space after closure in both degrees. Their derivative is onto at three distinct projective points since a binary form of degree at most five cannot have three double roots unless zero. The quartic $t^2x^2$ and quintic $t^2x^3$ have flattening rank three. Use Proposition 10 from degree six. Finally, any general value on one of the indicated linear spaces is its maximum by closedness of the border rank loci. $\square$

## 8. Reproducible calculations

**Computational result 21.** The following rational configurations have the full ranks in Lemma 9, and the following integral cubic has the product ranks in Lemma 18.

Start an integer stream at seed $s_0$. For each new entry use
$$
 s_{i+1}=(1664525s_i+1013904223)\bmod 2^{32},
 \qquad a_{i+1}=(\lfloor s_{i+1}/2^{16}\rfloor\bmod97)-48 .
$$
For a row of the table put $m=r_N-N$ and start at seed $2$. Begin with the initial $N$ columns of the identity of size $m$. Left multiply successively by $N+2$ matrices $I-2vv^\top/(v^\top v)$, where each $v$ uses the next $m$ entries. The result is $Q$ in Lemma 9. For (B) the additional points are the rows of a square matrix of size $N+3$ filled in row order from a fresh stream at seed $42$.

$$
\begin{array}{c|rrrrrrrrr}
 N&2&3&4&5&6&7&8&9&10\\\hline
 r_N&4&6&8&10&12&15&16&20&23\\
 \text{rank for (A)}&4&10&20&35&56&84&120&165&220\\
 \text{rank for (B)}&-&-&-&-&-&-&166&199&235
\end{array}
$$

The columns are the cubic monomials, restricted in (B) to monomials involving a new variable. The rows are partial derivatives at the listed points. Each rank equals the number of columns. For Lemma 18 fill the tensor entries $f_{ijk}$ in lexicographic order $1\le i\le j\le k\le6$ from seed $123$ and extend symmetrically. The map from degree-two monomials $ij$ to the columns $(f_{ijk})_k$ has rank six. The products of a basis of its kernel have rank $120$. Their variable multiples have rank $252$. The ranks follow by elimination modulo $1009$ in the program below. The nonzero pivots certify nonzero minors over the rationals. The kernel computation lifts by using the same invertible six columns over the rationals.

**Computational result 22.** An independent computation modulo $1013$ gives the same ranks. It multiplies the reflection matrices with integer denominators cleared, forms tangent cubics by multiplying squares by variables and uses sparse column elimination. For the products it eliminates the pure squares from each mixed pair by solving a six-variable linear system. Both computations check the needed denominators.

**How to verify.** Run from the archive root with Python 3.9 or later, using only its standard library.

    python3 verify/check.py
    python3 verify/stress.py

The latter program also confirms that one gradient block at $N=8$ is redundant, as follows from (9), but two cannot be deleted since only $14\cdot 8$ conditions would remain. The script `stress.py` rejects 8 altered inputs and checks that both programs refuse optimized execution. One test uses proportional vectors modulo $1013$. Seven exercise `check.py` modulo $1009$, including a corrupted residual system and an altered orthogonal frame in dimension six. Its gradient matrix has rank $48$ instead of $56$, testing the coordinate assumption used to eliminate square factors. The computations prove the finite rank assertions. The generic and all-dimension statements use the arguments above.

Each program took under 5 seconds on an Apple M5 Max with one process. The expected residual ranks are $166,199,235$, and the product ranks are $120,252$. The README gives the complete output. The logs give individual timings.

## 9. Scope and limits

A smoothable cover of minimum length may itself be difficult to find. The pointwise characterization gives ordinary border rank only under the hypotheses of Theorem 3. The interpolation and product calculations are computer-assisted. The general arguments are on paper. AI referees checked the manuscript. It has not been peer reviewed. The original code is MIT licensed.

## 10. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex assisted with the constructions, proofs, writing, programming and verification.

## References

\raggedright

1. Gianfranco Casnati, Joachim Jelisiejew and Roberto Notari. *Irreducibility of the Gorenstein loci of Hilbert schemes via ray families*. 2014. [arXiv:1405.7678v4](https://arxiv.org/abs/1405.7678v4).
2. Joachim Jelisiejew. *VSPs of cubic fourfolds and the Gorenstein locus of the Hilbert scheme of 14 points on $\mathbb A^6$*. 2016. [arXiv:1611.04345v2](https://arxiv.org/abs/1611.04345v2).
3. Cristina Bertone, Francesca Cioffi and Margherita Roggero. *Smoothable Gorenstein points via marked schemes and double-generic initial ideals*. 2017. [arXiv:1712.06392v2](https://arxiv.org/abs/1712.06392v2).
4. Maria Chiara Brambilla and Giorgio Ottaviani. *On the Alexander-Hirschowitz Theorem*. 2007. [arXiv:math/0701409v2](https://arxiv.org/abs/math/0701409v2).
5. Maciej Gałązka, Tomasz Mańdziuk and Filip Rupniewski. *Distinguishing secant from cactus varieties*. 2020. [arXiv:2007.16203v3](https://arxiv.org/abs/2007.16203v3).
6. Tomasz Mańdziuk and Emanuele Ventura. *Symmetrization maps and minimal border rank Comon's conjecture*. 2024. [arXiv:2411.05721v2](https://arxiv.org/abs/2411.05721v2).
7. Markus Bläser and Vladimir Lysikov. *On degeneration of tensors and algebras*. 2016. [arXiv:1606.04253v1](https://arxiv.org/abs/1606.04253v1).
8. Cosimo Flavi, Weronika Obcowska and Tim Seynnaeve. *Polynomials of minimal border rank*. 2026. [arXiv:2606.23814v1](https://arxiv.org/abs/2606.23814v1).
9. Matěj Doležálek and Mateusz Michałek. *Nonlinear methods for tensors: determinantal equations for secant varieties beyond cactus*. 2026. [arXiv:2602.12762v1](https://arxiv.org/abs/2602.12762v1).
10. Jarosław Buczyński, Adam Ginensky and J. M. Landsberg. *Determinantal equations for secant varieties and the Eisenbud-Koh-Stillman conjecture*. 2010. [arXiv:1007.0192v4](https://arxiv.org/abs/1007.0192v4).
11. Aditya Reddy Pullagurla. *Components and border ranks of the fourteenth cactus variety (computer-assisted)*. Zenodo, v1, 2026. [doi:10.5281/zenodo.25544782](https://doi.org/10.5281/zenodo.25544782).
