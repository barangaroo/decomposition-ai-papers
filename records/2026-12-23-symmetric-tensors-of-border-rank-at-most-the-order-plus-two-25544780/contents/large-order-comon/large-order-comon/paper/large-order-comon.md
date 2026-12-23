---
title: "Symmetric tensors of border rank at most the order plus two"
subtitle: "A criterion using the flattenings of mixed polars"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "13 December 2026 · doi:10.5281/zenodo.25544780 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usepackage{booktabs}
 - \usepackage{array}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\C}{\mathbb C}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\PP}{\mathbb P}
 - \newcommand{\Sym}{\operatorname{Sym}}
 - \newcommand{\Ann}{\operatorname{Ann}}
 - \newcommand{\rk}{\operatorname{rank}}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\sbr}{\underline{\mathrm R}_{\mathrm{sym}}}
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\M}{\mathcal M}
---

## Abstract

Let $T$ be a symmetric complex tensor of order $d\ge3$. We prove that ordinary and symmetric border rank agree if the ordinary border rank is at most $d+2$. Over the reals we prove equality through ordinary border rank $d$ using weighted powers. The rank can exceed the number of essential variables. The proof uses a graph on the tensor factors. A matrix rank $s$ obtained by contracting $q$ slots at individual inputs suffices for equality whenever the ordinary border rank is less than $s+q$. This test also applies over the reals with weighted powers and has an exact-rank version. At equality in the numerical test we use limiting spaces of partial products, Hilbert functions and the classification of polynomials of low Hessian rank. In three variables the argument avoids a general weak Lefschetz assumption by analyzing restrictions of quartics to lines.

## 1. Results

Write $T\in\Sym^d V$ and regard it as a symmetric multilinear function on $V^*$. Throughout, $V$ has finite dimension over $\C$ or $\R$. The ordinary rank $\mathrm R(T)$ is the least number of products of $d$ vectors summing to $T$. The symmetric rank $\mathrm R_{\mathrm{sym}}(T)$ uses terms $c v^{\otimes d}$ with coefficients in the ground field. The corresponding border ranks $\br(T)$ and $\sbr(T)$ allow limits in the ordinary topology over that field. Over $\C$, taking the Zariski closures gives the same values by constructibility. We use $d\ge3$. The zero tensor has all four ranks zero.

**Theorem 1.** Over $\C$,
$$
 \br(T)\le d+2\quad\Longrightarrow\quad \sbr(T)=\br(T).
 \tag{1}
$$
Over $\R$ the conclusion holds if $\br(T)\le d$.

For example, in any complex dimension the conclusion applies through rank eight in order six and through rank twelve in order ten. A test using the entries of the tensor reaches other ranges as well. Contract $q$ slots at $q$ independently chosen linear functionals and flatten the remaining slots into two groups of sizes $a,b$. Write $\rho_{a,b}(T)$ for the maximum rank of the resulting matrix. General choices attain the maximum. Repeating a single input is allowed for witnessing a lower bound. For $q=0$ put $h_a(T)=\rho_{a,d-a}(T)$, the catalecticant rank.

**Theorem 2.** Over either field take $a,b,q\ge1$ with $a+b+q=d$. Let $r$ denote either $\br(T)$ or $\mathrm R(T)$. If
$$
 r < \rho_{a,b}(T)+q ,
 \tag{2}
$$
then the symmetric rank of the same kind equals $r$.

The $r$ in (2) is the ordinary rank of the chosen kind. In particular the border conclusion can hold when exact rank is larger than the right side of (2). One may replace $r$ in the hypothesis by an upper bound for it.

**Corollary 3.** Let $s\ge1$. Suppose the degree-$s$ catalecticant has rank $h_s$ and contraction by a repeated input on $d-2s\ge1$ slots leaves a matrix of rank $h_s$ on the two groups of $s$ slots. Equality in the corresponding rank comparison holds if
$$
 r\le h_s+d-2s-1.
$$
In particular, if a form in $n$ variables has a nonsingular Hessian at some point then $r\le n+d-3$ suffices.

*Proof.* Use $a=b=s$ in (2). For $s=1$ the repeated polar is a scalar multiple of the Hessian. $\square$

### Earlier results and method

Friedland [1, Conjecture 8.2] asks about the case of a strict drop from rank to border rank, with border rank at most the number of essential variables plus one. Corollary 3 includes this case with nonsingular Hessian in every order at least four, over either field. Mańdziuk and Ventura [2, Conjecture 1.1 and Corollary 5.4] treat the question at minimal border rank. In particular, for a concise complex tensor in $n$ variables with $\br(T)=n$ they establish equality when $n\le d+1$. They also prove equality for tame and for sharp tensors of minimal border rank [2, Corollary 5.5 and Theorem 5.13]. Equation (1) includes the next value $n=d+2$ and dispenses with minimality in its entire range. Buczyński, Ginensky and Landsberg [3, Example 4.2.5] discuss equations inherited from the full tensor space, including cases with $d\ge2r-1$ and (projective dimension at most three or $r\le10$). Our comparison uses the restrictions of that example.

For complex cubics the part of (1) with $d=3$ is already covered by Li [4, Theorem 2.7], since the number of essential variables is at most five there. For concise complex cubics, Koide [10, Corollary 1.3] gives equality at border rank $n$ for $n\le7$, and [11, Theorem 1.1] gives it at $n+1$ for $n\le7$ as well as with a nonsingular polar for $n\le11$ and in an additional case in all dimensions. For Hankel tensors Holden [12, Theorem 6.1] gives equality of the complex border ranks, also recovered in [4, Corollary 2.5]. Some of the constructions below are familiar from work on wild forms. In particular we use the dependence of powers on a line as in Huang, Michałek and Ventura [5, Lemma 6.1]. Jelisiejew and Mańdziuk [6, Proposition 1.7] compare symmetric border rank and smoothable rank for ternary forms of symmetric border rank at most $d+3$. Our starting hypothesis concerns limits of products on the Segre variety.

We searched arXiv, Zenodo, GitHub and the web for the border rank comparison on 13 December 2026. OpenAlex returned individual records but rate limited the initial citation queries. No priority is claimed. Figure 1 plots the exact $(d,r)$ bounds of Theorem 1 against the minimal complex range of [2, Corollary 5.4], and Table 1 summarizes how Theorems 1 and 2 sit alongside the prior results cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[x=1.05cm,y=0.45cm,>=stealth,font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact $(d,r)$ parameter ranges for orders $d=3,\dots,10$ (script \texttt{paper/figures/make\_fig1.py}). Solid circles: $\br(T)\le d+2$ over $\C$ (Theorem 1). Open squares: minimal concise complex tensors $n=\br(T)\le d+1$ ([2, Corollary 5.4]). Crosses: $\br(T)\le d$ over $\R$ with weighted powers (Theorem 1).}
\end{figure}

\begin{table}[htbp]
\centering
\small
\caption{Summary of prior border-rank equality results cited in Section 1 alongside Theorems 1 and 2.}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{4.1cm}>{\raggedright\arraybackslash}p{5.5cm}>{\raggedright\arraybackslash}p{4.7cm}@{}}
\toprule
Source & Setting and hypotheses & Comparison established \\
\midrule
Li [4, Thm.\ 2.7] & Complex cubics ($d=3$), $n\le 5$ essential variables & $\sbr(T)=\br(T)$ \\
Mańdziuk–Ventura [2, Cor.\ 5.4] & Concise complex tensors, minimal border rank $n=\br(T)\le d+1$ & $\sbr(T)=\br(T)$ \\
Mańdziuk–Ventura [2, Cor.\ 5.5, Thm.\ 5.13] & Concise complex tame or sharp tensors, minimal border rank & $\sbr(T)=\br(T)$ \\
Buczyński–Ginensky–Landsberg [3, Ex.\ 4.2.5] & Complex forms, $d\ge 2r-1$ with $\dim\PP V\le 3$ or $r\le 10$ & Equations from full tensor space \\
Koide [10, Cor.\ 1.3]; Pullagurla [11, Thm.\ 1.1] & Concise complex cubics: $\br=n\le 7$, or $\br\le n+1$ ($n\le 7$) & $\sbr(T)=\br(T)$ \\
Holden [12, Thm.\ 6.1]; Li [4, Cor.\ 2.5] & Complex Hankel tensors & $\sbr(T)=\br(T)$ \\
This paper (Theorem 1) & Symmetric tensors, $d\ge 3$: $\br(T)\le d+2$ ($\C$); $\br(T)\le d$ ($\R$) & $\sbr(T)=\br(T)$ (nonminimal allowed) \\
This paper (Theorem 2, Cor.\ 3) & $\C$ or $\R$, $a,b,q\ge 1$, $a+b+q=d$, $r\in\{\br(T),\mathrm{R}(T)\}$, $r<\rho_{a,b}(T)+q$ & $\sbr(T)=\br(T)$ or $\mathrm{R}_{\mathrm{sym}}(T)=\mathrm{R}(T)$ \\
\bottomrule
\end{tabular}
\end{table}

The main point in (2) is to recover a power decomposition from a product decomposition in which the factors in different slots may have unrelated limits. A graph records which evaluations are injective on the limiting spans. On an edge one can replace two different actions by the same action on the tensor. The numerical condition forces enough edges to repeat one action in all slots. Section 3 gives an additional argument when the dimension estimate is an equality.

In Sections 4–7 we use three ingredients to cover the last two values of (1). De Bondt's classification of Hessians [7] reduces the number of variables. The weak Lefschetz theorem of Boij, Migliore, Miró-Roig and Nagel [8] controls some of the mixed contractions. In low degrees we use complete intersections, with smoothability in small length from Casnati, Jelisiejew and Notari [9]. Section 8 describes the scope of the Lean proofs and exact tests.

## 2. The graph on the slots

The support of $T$ is the image of its flattening onto a single slot. If the support has dimension $n$, we may use that space as $V$. Inclusion and linear retraction preserve each rank in both directions. We then say that $T$ is concise, and $n=h_1\le\br(T)$ by the matrix rank bound on a flattening. We omit the trivial cases $n\le1$.

For border rank take a sequence $T_\nu$ of sums of $r$ products converging to $T$. Write $D_I$ for a simultaneous limit, over a subsequence, of the spans of the $r$ partial products on the slot sets $I$. We will use sets with $n^{|I|}\ge r$. We may take the partial products independent before passing to the limit. This is a nonempty open condition for each set separately, as seen by using basis tensors, and the finitely many conditions hold at once after arbitrarily small perturbations of the factors. Compactness of the Grassmannians gives the simultaneous limits. In (2) we need $|I|\ge d-a=b+q$, and $r\le n^b+q-1\le n^{b+q}$. In Lemma 8 below $|I|\ge m\ge3$ and $r\le2m+1\le n^m$ suffice for the spaces used there.

For exact rank take a shortest expression for $T$ and the actual partial spans. They may have dimension less than $r$. In both settings the spaces contain all contractions of $T$ on the omitted slots. Arbitrary contractions map larger spans into the corresponding smaller spans. Write $U$ for the space on all $d$ slots and use $D_{-A}$ when $A$ denotes the *omitted* slots, writing $D_{-j}$ for one omission.

Write $p_i(x)$ for plugging $x\in V^*$ into slot $i$. Call slot $i$ **good** on a space if $p_i(e)$ is injective there for some $e$, hence for general $e$. Otherwise it is **bad** on the space.

**Lemma 4.** Goodness on $D_I$ implies goodness on $D_J$ if $I\subset J$. Badness on any space persists on its image after specializing any other slots at independently general inputs. Each such bad slot lowers the dimension by at least one when specialized.

*Proof.* For the first claim, test a possible kernel tensor by contracting all slots of $J$ outside $I$ arbitrarily. For the second, at a general input in the bad slot choose a nonzero kernel element depending rationally on that input. One obtains it by elimination on an open set of maximum rank. Evaluating the other slots independently does not kill this element generically, since products of functionals span the dual. The nonvanishing is open on the product of input spaces. Thus after general evaluations elsewhere the bad slot has a kernel at a general input, which suffices. Iterating proves the dimension assertion. $\square$

The vertices of the graph are the good slots on $U$. Join distinct vertices $i,j$ when simultaneous evaluation there at general inputs is injective on $U$. For good $j$ a general evaluation in $j$ maps $U$ onto $D_{-j}$. Indeed for a limiting decomposition both have dimension $r$, and for an actual decomposition one can choose an input nonzero on each factor. Thus, for good $j$, an edge means exactly that $i$ is good on $D_{-j}$.

Consider the following conditions.

* (A) For every slot $j$ there is a slot $i$ good on $D_{-j}$.
* (B) Every two distinct vertices are joined or have a common neighbor.

**Lemma 5.** Inequality (2) implies (A) and (B). If either condition fails, then for every $a\ge2$ with $a<d$ for which the indicated spaces are available, there is a set $A$ of $a$ omissions such that every slot of $D_{-A}$ is bad.

*Proof.* Assume (2) and fix any $a$ omissions. If every remaining slot is bad on $D_{-A}$, specializing $q$ of them independently gives dimension at most $r-q$ by Lemma 4. The image contains all columns of a general mixed polar with groups of sizes $a,b$, contradicting (2). For (A) include $j$ among the omissions and apply the propagation of goodness. If $a\ge2$ we can include two vertices to obtain a common neighbor.

Suppose $a=1$ and vertices $i,j$ are neither joined nor have a common neighbor. Evaluate $i$ generally, obtaining $D_{-i}$. Then $j$ is bad there, so evaluating it loses at least one dimension. Each other slot is bad on $D_{-i}$ or on $D_{-j}$, since goodness on both would give a common neighbor. After evaluating $i,j$ in either order we have the same space, so all remaining slots are bad on it by Lemma 4. Evaluating a further $q-1$ slots leaves dimension at most $r-q$. On the other hand, we started from the whole $D_{-i}$ after evaluating $i$. Thus the resulting space contains all columns from varying the input in slot $i$ of $T$ with $q$ other general inputs fixed. This again contradicts (2).

For the final assertion, if (A) fails include the offending $j$ among the omissions. If (B) fails include the two offending vertices. A good slot on the remaining space would propagate to the corresponding one-omission spaces, which is impossible. $\square$

**Lemma 6.** If (A) and (B) hold, the corresponding symmetric rank is at most $r$.

*Proof.* Fix a common general $e$ for the good evaluations on $U$ and the one-omission spaces. For each vertex $i$ define on $U$
$$
 M_i(x)=p_i(e)^{-1}p_i(x)
$$
where the inverse is on the image. To justify this in the limiting case, injectivity holds on the approaching spans for all sufficiently large $\nu$. On those spans the operators are diagonal in the product basis, with eigenvalues
$$
 \frac{x(v_{\nu k i})}{e(v_{\nu k i})},
$$
where $v_{\nu k i}$ is the factor in slot $i$ of term $k$. Indeed all denominators are nonzero by injectivity and the partial evaluations at $x$ lie in the image at $e$. These properties pass to the limit as regards the image inclusion and the operators. Choose converging bases of the spaces and invert a fixed nonsingular minor of the evaluation at $e$. In these bases the operators converge for every $x$. For exact rank the product basis on all slots is independent by minimality and the diagonal description applies directly.

Fix $x$ and write $M_i=M_i(x)$. If $i$ is good on $D_{-j}$, then for all $k\ge0$
$$
 p_j(x)M_i^k T=p_j(e)M_i^{k+1}T.
 \tag{3}
$$
For $k=0$, evaluate $i$ at $e$ on both sides, use $p_i(e)M_i=p_i(x)$, and apply symmetry of $T$. The test is injective on $D_{-j}$. For the next step use the same test. Evaluating the new identity at $e$ in slot $i$ gives precisely the preceding identity evaluated there at $x$.

If $j$ is a vertex too, (3) implies $M_i^k T=M_j^kT$ for all $k$, by induction using injectivity of $p_j(e)$ on $U$. By (B) these iterates agree on the entire graph, which is nonempty by (A). Fix one vertex with operator $M$. By (A), identity (3) now holds with this $M$ in every slot $j$. Applying it once in each slot gives
$$
 T(x,\ldots,x)=e^{\otimes d}M(x)^d T .
 \tag{4}
$$

For the approaching decomposition contract $M_\nu(x)^d T_\nu$ at the same $e$ in all slots. If the chosen vertex is $i$, and coefficients have been absorbed into the factors, this gives
$$
 \sum_{k=1}^r \left(\prod_{j=1}^d e(v_{\nu k j})\right)
       \left(\frac{x(v_{\nu k i})}{e(v_{\nu k i})}\right)^d .
 \tag{5}
$$
These weighted powers converge as a sum to (4) by convergence of the operators. Pointwise convergence here gives coefficientwise convergence by interpolation, and polarization recovers the tensor. For exact rank the same single expression gives (4) without a limit. $\square$

Theorem 2 follows from Lemmas 5 and 6 and the reverse inequality by definition. In particular no comparison of rates at which different terms of an approximation diverge is needed.

## 3. The equality case in the dimension count

From here on the limiting spaces concern ordinary border rank. The arguments using projective schemes are over $\C$. By a scheme of length $r$ we mean a zero-dimensional scheme with coordinate algebra of dimension $r$ in an affine chart containing its support. Write $H_X(j)$ for the dimension of the restrictions of forms of degree $j$ to $X$, trivializing by a linear form nonzero on the support. These spaces increase strictly until they span the whole algebra, since equality at successive steps implies stability under all affine variables.

**Lemma 7.** A scheme $X$ of length at most $2m+1$ in projective space with $H_X(m)<\operatorname{length}(X)$ meets some line in length at least $m+2$.

*Proof.* Induct on $m$ and on the projective dimension. The claim is immediate in dimension one and vacuous for $m=0$. In higher dimension take a hyperplane with maximum intersection length $s$, with $s\ge2$ since a length-two subscheme spans at most a line. The residual is defined by the ideal quotient by the hyperplane equation and has length $\operatorname{length}(X)-s$. If the section separates in degree $m$ and the residual in degree $m-1$, so does $X$ in degree $m$. Indeed after matching the values on the section the difference is the hyperplane equation times a function on the residual, by the exact sequence of multiplication by the equation.

If $s\le m$, the section separates by strict growth. Induction on the residual gives a line of intersection length at least $m+1$, contradicting maximality of $s$. Otherwise the residual has length at most $m$ and separates. Apply induction in the hyperplane. $\square$

**Lemma 8.** Suppose (A) or (B) fails and $r=d+2$. Fix $a=2$ or $3$ and put $m=d-a\ge a+1$. Assume that for some $2\le b\le m$
$$
 \rho_{a,b}=a+b+2.
 \tag{6}
$$
There is a set $A$ of $a$ omissions such that $D_{-A}$ is contained in $\Sym^m V$ and has no good slot. If $h_a(T)\ge2a+3$, it also contains $\Sym^m L$ for some two-dimensional subspace $L\subset V$.

*Proof.* Take a space $D_{-A}$ as in the last assertion of Lemma 5. Contraction to $b$ slots at independent general inputs has image of dimension at most $r-(m-b)=a+b+2$. By (6) this image is exactly the corresponding space of columns from $T$, which is symmetric. This includes $b=m$. Every pair lies in such a set of $b$ slots. By closure and multilinearity $D_{-A}$ is symmetric.

Take a flat limit $X$ of the $r$ reduced points giving these partial products on the Segre variety, after passage to a subsequence in the projective Hilbert scheme. Each linear equation on $D_{-A}$ vanishes on $X$ as a scheme. In fact the equation lifts to equations on the approaching spans by Grassmann convergence, and vanishing on a finite scheme is closed in the pair of the equation and the scheme, by restriction to the universal family. In particular the antisymmetry equations on any two slots, times arbitrary linear forms in the other slots, vanish. The $2$-by-$2$ minors cut out the diagonal scheme-theoretically, as is seen in common affine charts. Thus we can regard $X$ as a scheme in $\PP V$.

Suppose $H_X(m)=r$. Then $D_{-A}$ is precisely the vector span of the Veronese image of $X$ in degree $m$. Every degree-$a$ equation of $X$ annihilates this space by contraction, since all its degree-$m$ multiples vanish on $X$. Therefore it annihilates $T$ by testing against all contractions on the omitted slots. This gives $H_X(a)\ge h_a(T)\ge2a+3$. By strict growth
$$
 H_X(m-1)\ge\min\{r,2a+3+m-1-a\}=r.
$$
Consequently contraction in any slot at an input nonzero on the support is injective on $D_{-A}$, by dualizing the surjective evaluations in degrees $m$ and $m-1$. This contradicts the choice of $A$.

We have $r=m+a+2\le2m+1$. Lemma 7 gives a line meeting $X$ in length at least $m+2$. A degree-$m$ polynomial on a line vanishing on this intersection vanishes identically. Thus the span of $X$ in degree $m$, and hence $D_{-A}$, contains the asserted binary space. $\square$


## 4. Low Hessian rank and the reduction in dimension

We use polynomials and symmetric tensors interchangeably. For an input $z$ write $F_z$ for contraction, normalized so $F_z(x)=F(z,x,\ldots,x)$. For a homogeneous differential operator $P$ use $P\lrcorner F$ for the corresponding contraction. Thus a usual partial derivative is a nonzero scalar times the normalized one. The annihilator $\Ann(F)$ consists of operators contracting to zero. The graded algebra
$$
 A_F=S/\Ann(F),\qquad S=\Sym V^*,
$$
has degree-$j$ dimension $h_j(F)$. It is Gorenstein, with multiplication giving perfect pairings in complementary degrees, by definition of the contraction kernel. In particular the dimensions are symmetric about the middle. If an ideal of projective points annihilates $F$, then $F$ belongs to their Veronese span in its degree, by duality of the equations and the span. For a nonreduced scheme the same assertion uses restrictions to its coordinate algebra.

For complex binary forms of degree $d$ we use the upper bound $\lfloor d/2\rfloor+1$ on symmetric border rank. Indeed at this many distinct points the derivative of the sum of powers is onto. A dual form killing its image would have double zeros at the points, which is impossible by degree. A polynomial map with surjective differential has dense image in this sense. The same argument works on the span of a rational normal curve of degree $d$.

**Lemma 9.** Over either field the two border ranks agree on binary forms. Over $\C$, a ternary form with a nonzero apolar quadric has symmetric border rank at most $d+1$. For a two-dimensional $L\subset V$ every element of $(\Sym^{d-1} L)V$ has symmetric border rank at most $d+2$ over either field.

*Proof.* For the binary comparison, $d+1$ distinct powers span. For $r=\br(T)\le d$, in each approaching sum choose an input in the $k$th slot killing the $k$th term, $1\le k\le r$. Take unit representatives and subsequential limits. The product of the limiting inputs is a nonzero split binary form of degree $r$ annihilating $T$. Approximate it by forms with distinct roots over the given field. Contraction by a nonzero form of this degree is onto, by duality with multiplication in a polynomial ring. Hence the kernels vary continuously, and $T$ is a limit of forms killed by split forms with distinct roots. Each such kernel is spanned by the corresponding $r$ powers, by dimension and independence.

For a smooth plane conic, its degree-$d$ Veronese image is a rational normal curve of degree $2d$ in its span, giving the second bound. Vary a singular quadric to smooth ones and lift the form along the kernels of contraction as above.

For the last assertion take $d+2$ distinct lines in $L$, with representatives $v_j$. Their $d$th powers have a relation with all coefficients nonzero, since any $d+1$ are independent. Varying the representatives arbitrarily in the relation and taking a first difference gives all sums of $v_j^{d-1}$ times arbitrary vectors. The powers of degree $d-1$ span. This is the dependence construction in [5, Lemma 6.1] applied to the full space. $\square$

We will also use the following elementary observation. In a continuously varying family of linear equations of constant rank, every vector in a specified kernel is a limit of vectors in the nearby kernels. This follows by solving on a fixed invertible minor. We will refer to this operation as lifting along kernels.

**Proposition 10.** Over either field the border rank conclusion in Theorem 1 holds through $r=d$ in all dimensions and through $r=d+1$ when $n\ge4$. When $n\ge5$ it holds through $r=d+2$.

*Proof.* Use the rank of the Hessian at a general point, computed over $\C$ also for a real polynomial. A polynomial minor nonzero over $\C$ is nonzero at some real point for real data. De Bondt [7, Theorem 7.2 and Corollary 7.3(iii)] gives the following statements over a field of characteristic zero. A homogeneous polynomial of positive Hessian rank at most three uses at most that many variables. A homogeneous polynomial of Hessian rank four using more than four variables has, after a linear change of coordinates, the form
$$
 T=g(x,y,w),\qquad w=\sum_i z_i p_i(x,y)
 \tag{7}
$$
where the $p_i$ are homogeneous of the same degree. Here one takes the two coordinates of the polynomial coefficient ring in the second case of Corollary 7.3(iii), and the homogeneous choice in Theorem 7.2. The Hessian has positive rank for every nonzero form here, by contraction at a point with nonzero value.

By (2) with $a=b=1$ and by Lemma 9 this proves all the assertions except possibly $n\ge5,r=d+2$ at Hessian rank four. In (7) concision makes the $p_i$ independent, so their degree is at least two. If the degree of $g$ in $w$ is one, apply the last assertion of Lemma 9.

Otherwise let that degree be $k\ge2$, so $d\ge6$. Contract $k-2$ times in general $z$ directions to leave a form whose quadratic part in the $z_i$ is
$$
 u(x,y)\left(\sum_i z_i p_i(x,y)\right)^2,\qquad u\ne0.
$$
The binary coefficients of the products $z_i z_j$ span at least three dimensions, by using two independent $p_i$. Contract to a quartic by repeating a general binary input. The resulting coefficient quadrics span all binary quadrics. Indeed for any three independent binary forms of the same degree the evaluation of jets through order two has rank three at a general point. After dehomogenizing, take a basis of distinct leading degrees. The leading coefficient of the Wronskian is a nonzero scalar times the Vandermonde in the degrees. At a fixed point the jet is, up to invertible coordinates and nonzero factors, exactly the contraction leaving two binary slots.

Order the pair inputs of the quartic by two $z$ directions, one, and none. The blocks with more than two $z$ directions in total vanish. On the block antidiagonal the two opposite blocks have rank three by the jet calculation. The middle block is nonzero since it reads the same coefficients. Thus the rank is at least seven, for instance by choosing nonsingular minors along this antidiagonal. Now $7+d-4>d+2$ and Theorem 2 applies. $\square$

## 5. Contractions in small dimensions

For the rest of the proof take the ground field to be $\C$. Let $G$ have degree $k$, let $h_j=h_j(G)$, and write $h'_j=h_j(G_\ell)$ for a general input $\ell$. Put $b_j=\dim(A_G/(\ell))_j$. Multiplication by $\ell$ has rank $h'_{j-1}$ in target degree $j$, hence
$$
 b_j=h_j-h'_{j-1}.
 \tag{8}
$$
We recall the two numerical rules in [8, Theorem 2.6]. Write a positive integer in decreasing binomial expansion starting at degree $j$, choosing the largest possible upper index at each step, then proceeding to $j-1$ and so on. Macaulay's bound on the next Hilbert value shifts both indices in each binomial up by one. Green's bound on the hyperplane quotient in the same degree reduces each upper index by one. A term whose upper index falls below the lower one is zero.

In particular a value at most $j$ cannot increase, and a value at most $2j+1$ for $j\ge2$ gives at most $2(j+1)+1$, by the expansion $\binom{j+1}{j}+\binom j{j-1}$. We use the weak Lefschetz property, meaning that multiplication by a general linear form has maximum possible rank in every degree. By [8, Theorem 4.1] it holds when the maximum Hilbert value of this Gorenstein algebra is at most $k+1$. In that case multiplication is injective from degree $i$ to degree $i+1$ for $i<k/2$. Indeed surjectivity persists to higher degrees in a standard graded algebra, and duality gives the assertion.

**Lemma 11.** Suppose $G$ has at most four variables. For $k\ge6$ and $h_2\ge6$, a general derivative has $h'_2\ge6$. This holds also for $k=5,h_2=6$.

*Proof.* Suppose $h'_2\le5$. By Green's bound, $h_3\le7$, since a value at least eight gives $h_3-b_3\ge6$. At eight the expansion is $\binom43+\binom32+\binom11$. The lower bound obtained by subtracting Green's bound is nondecreasing, by the binomial expansion. Also $b_3\le2$. Thus $b_{k-2}\le b_3$ by Macaulay, and (8) and symmetry of $h'$ give $h_2\le h_3$.

For $k\ge6$ all Hilbert values from degree three through the middle are at most $2j+1$ in degree $j$. We need the same overall bound $k+1$ on $h_1$ as well. In our applications $G$ has at most four variables. Under this restriction all values are at most $k+1$, also in the stated case $k=5$. Weak Lefschetz now contradicts the assumed loss in degree two. $\square$

**Lemma 12.** Suppose $G$ is ternary, $k\ge8$ and $h_3\ge9$. Then $h'_3\ge9$.

*Proof.* Suppose $h'_3\le8$. Green's bound gives $h_4\le10$, since at eleven the expansion is $\binom54+\binom43+\binom22+\binom11$ and the quotient has dimension at most two. In particular $b_4\le2$. Now $b_{k-3}\le b_4$, giving $h_3\le h_4$ by (8). If $h_4\le9$, the bound $2j+1$ from degree four through the middle gives weak Lefschetz, a contradiction. Thus $h_4=10$ and $b_4=2$. The five-dimensional space $J_4=\Ann(G)_4$ restricts to dimension three on a general projective line.

It cannot have a common quadratic divisor $Q$. Otherwise $Q\lrcorner G$ is annihilated by at least five independent quadrics. Thus its second rank is at most one. A nonzero symmetric tensor of degree at least three with second rank one is a power. Indeed it factors across the pair and the remaining slots, and a swap of one slot from each side forces the corresponding individual supports to be the same line, by fixing the other inputs. Therefore at least two independent linear forms times $Q$ annihilate $G$, contradicting $h_3\ge9$.

If $h_3=10$, then $b_{k-3}=2$ and hence $b_5=2$. On a general line the three-dimensional space of restricted quartics has a four-dimensional space of quintics in the restricted ideal. Thus the restricted quartics share a quadratic factor. Here is the binary calculation. A space of $s$ binary forms of one degree, in variables $u,v$, gives dimension at least $s+1$ on multiplication by $u,v$ together, by leading monomials. In case of equality, the intersection of the two images has dimension $s-1$ and consists of $uv$ times forms whose multiples by $u$ and $v$ already belong to the original space. These forms of degree one less therefore generate that space on multiplication, again by the lower bound. Induction shows that the space is a common factor times all forms of degree $s-1$. With $s=3$ the factor has degree two. Removing the global greatest common divisor of the quartics leaves at most a finite base locus in the plane, which a general line misses. Hence there is also a global quadratic divisor, a contradiction.

Finally let $h_3=9$. Write
$$
 J_4=C S_1+\langle P,Q\rangle
$$
for the cubic generator $C$ and two further quartics. On a general line the restrictions of $P,Q$ are dependent modulo the restricted $C$, since the linear multiples of that restriction already take up two of the three dimensions. Divide out the common divisor of $C,P,Q$, preserving that dependence. Denote the residual forms by $C',P',Q'$. We show that $\deg C'\le1$, again giving a common quadratic divisor in $J_4$.

Suppose $\deg C'\ge2$. Choose a general denominator among the two residual sections, say $Q'$, so it vanishes identically on no component of $C'$. The ratio $P'/Q'$ is constant on each general line section of $C'$, including multiplicities. If there is a nonlinear irreducible component, joining two general points on it gives a general line. Indeed the map from pairs to lines has finite general fibers. The ratio is therefore constant on the component. If there are two distinct components, the same joining argument with points on different components forces one constant on both. This handles all cases except a multiple of one line. There the restriction to a general transverse line has zero derivative at its intersection point, since the section has length at least two. At a general point this works in general transverse directions in the plane. Thus the differential of the ratio vanishes there, and the restriction to the reduced line is constant in characteristic zero.

In all cases the section constants must be this fixed value $c$. Consequently $P'-cQ'$ vanishes on the full general line section, so $C'$ divides it. Indeed a component occurring with too small a multiplicity would be detected at a general transverse intersection. This contradicts independence modulo $C$. $\square$

## 6. Three variables

For use in two small cases, consider a zero-dimensional projective complete intersection with a choice of linear coordinate nonzero on the scheme. Let $D$ be the affine coordinate algebra, filtered by the images $D_j$ of forms of degree $j$ divided by that coordinate to the same power. We use the following elementary complete intersection facts. The associated graded algebra is the quotient of the homogeneous coordinate ring by the chosen linear form. Indeed the new relations on passing from $D_{j-1}$ to $D_j$ are the multiples of that linear form. The equations are a regular sequence, and the linear form is regular on the one-dimensional graded quotient. The Hilbert series of the associated graded algebra is therefore the product of $1+t+\cdots+t^{e-1}$ for the equation degrees $e$. The graded quotient by a regular sequence of full length is Gorenstein, for example by duality of the Koszul resolution. Thus the graded pairing into the last degree is perfect. If the last degree is $s$, a nonzero functional $\lambda$ killing $D_{s-1}$ gives a perfect pairing $\lambda(ab)$ on $D$, by pairing leading classes. We use these facts also for nonreduced intersections.

**Proposition 13.** Equation (1) holds for ternary forms.

*Proof.* By Proposition 10 and Lemma 9 assume $r=d+1$ or $d+2$ and $h_2=6$. It suffices to bound the symmetric border rank by $r$. All power counts below allow limits.

We first give small ambient bounds. Cubics in three or four variables have symmetric border rank at most four or five respectively. At the coordinate points and the all-ones point the derivative of the sum of powers is onto. A cubic singular at the coordinates is squarefree in each variable. For three variables its one monomial is excluded by the last point, and for four the remaining gradient matrix is the all-ones matrix minus the identity. Ternary quartics have symmetric border rank at most six. Take five distinct points on a smooth conic and one off it. A quartic singular at all six contains the conic by intersection degree, and the residual quadric passes through the five points, so is the same conic. This fails at the last point.

Ternary quintics have symmetric border rank at most seven. Use the cusp of $X^2 Z=Y^3$ and the six smooth points $(1,t,t^3)$ for $t=0,\ldots,5$. A quintic singular there vanishes identically on the cubic. Indeed its restriction by $(s^3,s^2 t,t^3)$ has degree fifteen, with a zero of multiplicity at least four at the cusp parameter and six further double zeros. The residual conic must contain the six smooth points. Its restriction at $(1,t,t^3)$ has degree at most six and no term of degree five, whereas the monic polynomial with those six roots has nonzero term of degree five. A nonzero conic cannot contain the cubic. This again proves surjectivity of the derivative. For $d=3$ we have $h_2\le3$, so the assumption $h_2=6$ is only used from degree four.

When $r=d+1$ and $d=4$ the middle flattening already excludes $h_2=6$. From $d=5$, successive general contractions down to degree four preserve second rank six by Lemma 11, since there are only six ternary quadrics. Thus $\rho_{2,2}=6$ and Theorem 2 applies. In using this and subsequent successive contractions, general choices can be made in the order stated, or over successive fields of independent coefficients. A witnessed lower bound on matrix rank holds on a nonempty open subset of the full product.

It remains to consider $r=d+2$, $d\ge6$. Suppose (A) or (B) fails. If $h_3(T)\ge9$, then $d\ge7$ by the rank bound. By Lemma 12, $\rho_{3,4}\ge9$. A larger value would imply (2) for $d>7$ and is impossible at $d=7$. Apply Lemma 8 with $a=3,b=4$. Take a nonzero input $l$ vanishing on its binary space $L$. Then
$$
 h_3(T_l)\le (d+2)-(d-2)=4
$$
since the third derivatives of $T$ lie in $D_{-A}$, and contraction by $l$ kills its subspace $\Sym^{d-3}L$. Also $h_2(T_l)\le4$. Indeed for $G=T_l$ of degree $k\ge6$, the bound $h_3(G)\le4$ gives $b_3\le1$ by Green and hence $b_{k-2}\le b_3$, giving $h_2(G)\le h_3(G)$ as in Lemma 11. Cubic operators modulo multiples of $l$ have dimension four. Therefore $h_3(T)\le4+h_2(T_l)\le8$, a contradiction.

Consequently there are at least two independent apolar cubics. Here are the possibilities for any such pair.

* If their common divisor is a conic $Q$, then $Q\lrcorner T$ is zero or a power at a point $p$, since two independent inputs kill it. In the latter case move $Q$ to avoid $p$, lifting $T$ along the kernels so that the contraction stays fixed. More explicitly a surjective family of linear maps admits local linear right inverses, so one can correct a small change in the prescribed value by a small change in the preimage. Subtract a multiple of $p^d$ to obtain a form with an apolar conic. This gives at most $d+2$ terms in the limit by Lemma 9.
* If the greatest common divisor is a line $l$, then $T_l$ is in the span of a complete intersection of two quadrics. Vary the quadrics to cut out four distinct points off $l$. Their degree-$(d-1)$ spans have constant dimension four by the complete intersection calculation, so one can lift $T_l$ in these spans. The resulting four terms can each be integrated to a multiple of a $d$th power, since $l$ is nonzero at the points. The remaining binary component has symmetric border rank at most $\lfloor d/2\rfloor+1$. To justify the limit even if the integrals diverge, choose forms tending to $T$ with the prescribed moving contraction, using a fixed right inverse. Their differences from the four integrated terms are binary at each stage. The sum of the two bounds is at most $d+2$.
* For coprime cubics the scheme has length nine. It gives at most nine powers in the limit by the same deformation to distinct points. This is sufficient for $d\ge7$.

For $d=6$ choose the pair more carefully. We have $\rho_{2,2}=6$ as before. Lemma 8 with $a=b=2$ gives an eight-dimensional symmetric four-slot space $U_4$ without a good slot. On one of its triples, the symmetric part of the triple space has dimension at most eight. It contains all first derivatives of $U_4$ and all third derivatives of $T$. Choose two independent cubic equations of that symmetric part. They are apolar to $T$, so we need only consider the case where they are coprime. Then $U_4$ lies in the nine-dimensional span of their complete intersection in degree four, since the cubics times the linear inputs are all its equations in that degree.

Use $D$ as above. The dimensions through degree four are $1,3,6,8,9$. Identify the degree-four span with $D^*$. For a general linear input with image $c\in D$, a unit, the kernel of contraction on $D^*$ is the line spanned by
$$
 u\longmapsto \lambda(u/c),
$$
where $\lambda$ kills $D_3$. Indeed the image of multiplication of $D_3$ by $c$ has codimension one. These kernels span $D^*$. The inverses of general $c$ span $D$, since a linear relation on them, expanded at $1-tx$ for any $x\in D_1$, would kill all powers of every $x$, hence all products by polarization. Also the pairing of $\lambda$ is perfect. The proper subspace $U_4$ therefore misses a general kernel line. This gives a good slot, a contradiction. With Lemma 6 this proves the proposition. $\square$

## 7. Four variables

Take $n=4$ and $d\ge4$. A line of points will be written $\PP L$ with $\dim L=2$, and $L^\perp\subset V^*$ is its space of vanishing inputs. We need two elementary integration arguments.

**Lemma 14.** Suppose $T$ is concise and $h_2(T)\le6$. If some nonzero input $w$ gives a power $T_w$, then $\sbr(T)\le d+2$.

*Proof.* Absorb a scalar and write $T_w=p^{d-1}$. If $w(p)\ne0$, split off a multiple of $p^d$ to leave a ternary form on the kernel of $w$. Its second rank is at most five by the disjoint variables, so Lemma 9 applies.

If $w(p)=0$, use ordinary polynomial notation and write $T=B+c y p^{d-1}$ where $w(y)=1$, $c\ne0$, and $B$ uses only the plane $\ker w$. The space of apolar quadrics has dimension at least four, with exactly three multiples of $w$, namely $w p^\perp$. A further equation restricts to a nonzero plane quadric $Q$. Comparing the coefficient of $y$ and then the constant part in $y$ gives
$$
 Q(p)=0,\qquad Q\lrcorner B\in\C p^{d-2}.
$$
Move the conic through $p$ to smooth ones, correcting $B$ so that the latter contraction stays fixed, as in Proposition 13. For each smooth choice a term $v p^{d-1}$ in the plane has any desired contraction proportional to $p^{d-2}$, by nonvanishing of the differential of the conic at $p$. Thus we have a form in the conic span plus a term $p^{d-1}v'$ with $v'$ arbitrary. Its symmetric border rank is at most $d+2$. Indeed take the difference quotient for $(p+\epsilon v')^d$ and absorb its subtracted multiple of $p^d$ into the conic span. $\square$

For a pencil $\M$ of forms, its *combined first derivatives* span the space generated by differentiating all members in all directions. Its *quadratic output* is the joint span of the quadrics obtained by contracting all but two slots, again over all members. These spaces need not have the same dimension.

**Lemma 15.** Write $\M=\{T_z:z\in L^\perp\}$ for a binary space $L$ and a concise $T$.
If the combined first derivatives have dimension at most three and $h_2(T)\le6$, then $\sbr(T)\le d+2$. The same upper bound holds, without a condition on $h_2(T)$, if every member of $\M$ is supported on a common binary space.

*Proof.* First suppose all members use only $Q$ with $\dim Q=2$. Every product of one input vanishing on $L$ and one vanishing on $Q$ kills $T$. For $L=Q$ the last assertion of Lemma 9 applies. For disjoint vector spaces this gives a sum of two binary forms by comparing monomials. If the spaces meet in the line $\C p$, choose coordinates with $L=\langle p,y\rangle$, $Q=\langle p,z\rangle$, and fourth coordinate $v$. The possibilities are the two binary spaces and the extra monomial $p^{d-1}v$, by the same product equations. These are limits of sums on two binary spaces by moving $p$ in $Q$ to $p+\epsilon v$ and using the difference of the two $d$th powers. The symmetric border rank is at most $2(\lfloor d/2\rfloor+1)\le d+2$.

Now assume the first hypothesis. Write $G=T_z,H=T_w$ for a basis of $\M$, so $z,w$ span $L^\perp$. If any nonzero member is a power, use Lemma 14. Each member uses at most three variables by its first derivatives.

Suppose $G$ uses three variables. The first derivatives of $H$ are combinations of those of $G$. Thus $H$ lies on the same three-dimensional space $E$, since its derivatives are supported there. On $E^*$ there is a nonscalar operator $A$ with
$$
 H(u,v,\ldots)=G(Au,v,\ldots)=G(u,Av,\ldots).
$$
If an eigenspace has dimension at least two, subtracting the corresponding scalar from $A$ gives rank one, hence a power in the pencil. Otherwise $A$ is cyclic by Jordan form. Identify $E^*$ with $D=\C[t]/(P)$ for the characteristic polynomial $P$, so $A$ is multiplication by $t$. Denote the induced surjection $V^*\to D$ by $X$. Powers of $A$ can be moved between inputs. Expanding each input in $1,t,t^2$ gives, in tensor normalization,
$$
 G(u)=\lambda((Xu)^{d-1}),\qquad
 H(u)=\lambda(t(Xu)^{d-1})
$$
for a linear functional $\lambda$ on $D$. Its pairing is perfect, since an element annihilating the pairing would lie in the polar kernel of $G$ on $E^*$. Comparing $G_w=H_z$ now gives $Xw=t Xz$, because products of the remaining inputs span $D$.

In the fixed power basis vary the monic polynomial $P$ to cubics with three distinct roots. Vary $Xz$ to a unit $a$, prescribe $Xw=ta$ and keep the other two images in a basis fixed. Such choices tend to the original data, by density of the simple-root and unit conditions. The resulting forms $G,H$ tend to the given pair, and are contractions in $z,w$ of
$$
 u\longmapsto \lambda(a^{-1}(Xu)^d).
$$
This is a sum of at most three weighted powers by evaluation at the three roots. As in Proposition 13 lift the moving pair to forms tending to $T$, using a linear section on the image of the simultaneous contraction map. The kernel is $\Sym^d L$. Thus the total bound is $3+\lfloor d/2\rfloor+1\le d+2$.

It remains that all nonzero members use exactly two variables. If the supports of $G,H$ differ they meet in a line $\C p$, since otherwise their sum uses four variables. Write their variables as $(p,y)$ and $(p,z')$. The partials $G_y,H_{z'}$ in these coordinates are proportional. Otherwise the $p$ partial of each $G+cH$ for $c\ne0$ belongs to their span, forcing the two individual $p$ partials there too. Then the combined derivative space has dimension two, impossible since the separate two-dimensional derivative spaces meet in at most the line of $p^{d-2}$. Proportionality makes both partials multiples of $p^{d-2}$, so
$$
 G=p^{d-2}u,\qquad H=p^{d-2}v
$$
for $p,u,v$ independent. The identity $G_w=H_z$ forces $w(p)=z(p)=0$ by reduction modulo $p$ after removing $p^{d-3}$. Thus $p\in L$. Comparing monomials gives $T\in\Sym^d L+p^{d-2}\Sym^2 V$.

Assume by taking limits that the quadratic block outside $L$ is nonsingular. Completing squares leaves a binary form and $p^{d-2}(u_1^2+u_2^2)$ in suitable coordinates. Take three vectors $v_i$ in the span of $u_1,u_2$ with sum zero and sum of squares $u_1^2+u_2^2$, for instance the directions at angles $0,2\pi/3,4\pi/3$ scaled by $\sqrt{2/3}$. The second-order term of $\sum_i(p+\epsilon v_i)^d$ gives the required quadratic expression up to a nonzero factor. Absorb the constant term into the binary form before rescaling. This proves the same upper bound of three plus the symmetric border rank bound for binary forms. $\square$


**Proposition 16.** Suppose $T$ is concise in four variables, $d\ge4$, $h_2(T)\le6$ and $\br(T)\le d+2$. Then $\sbr(T)\le d+2$.

*Proof.* Put $J=\Ann(T)_2$, of dimension at least four. Suppose first that the common projective zero set of $J$ is finite, possibly empty. Choose three members giving a complete intersection. Indeed at each step we can avoid vanishing identically on every positive-dimensional component remaining. Let $D$ be the affine algebra of the intersection as in Section 6. Its filtration dimensions are $1,4,7,8$ and we have a perfect pairing from a functional $\lambda$ killing $D_2$. The form $T$ defines a linear functional $\phi$ on $D$ by degree-$d$ evaluation, since $d\ge4$ and the three equations annihilate it.

Choose a further member with nonzero, nonunit image $q\in D$. Here are the details of existence. The only quadrics with zero image are the span of the three chosen ones. If $\dim J\ge5$ we can also impose vanishing at a chosen point of the intersection. When $d\ge5$ a unit image is impossible anyway, since $\phi$ kills $qD_{d-2}=qD$. Finally, for $\dim J=4$ and $d=4$, the two-slot limiting space contains the six-dimensional flattening image, so they coincide since $r\le6$. That image contains a product by taking a limit of projective products. It is a symmetric product, hence a square up to scale. The corresponding point is a common zero of $J$.

The kernel of multiplication by $q$ is a nonzero ideal. No such ideal is contained in $D_2=\ker\lambda$, by perfection of the pairing. Hence $qD_2=qD$, so even in degree four $\phi$ kills $qD$. Also $\dim qD\ge2$, since $\lambda(q)=0$ while $\lambda$ does not kill the whole ideal. The quotient
$$
 D/\{b:\phi(bD)=0\}
$$
therefore has length at most six. It is Gorenstein by the induced perfect pairing, and $T$ belongs to the degree-$d$ span of the corresponding subscheme since $\phi$ factors through it. The scheme is smoothable by [9, Theorem 6.17]. Its span lies in limits of spans of at most six powers. For instance, lift the functional in a local basis of the finite flat family along a smoothing and evaluate it on the degree-$d$ monomials in the affine chart. This proves the required bound.

Suppose now that the base contains a curve. An irreducible nonplanar curve imposes at least seven conditions on quadrics. At a smooth point divide the four coordinates by a unit and choose a basis of their span with four distinct orders of vanishing. Pairwise sums of these orders give at least seven distinct orders, by adding first the least and then the greatest to all four. This is impossible here. An irreducible plane curve of degree at least three forces every member of $J$ to be divisible by the equation $w$ of its plane. Thus $J=wV^*$, contrary to concision. For a plane conic the restrictions to the plane span at most one dimension. At least three independent quadrics in $J$ are divisible by $w$, so $T_w$ is a power. Apply Lemma 14.

In the remaining case the base contains a line $\PP L$. As $J$ vanishes on the line, the dimension of the combined first derivatives of $\M=\{T_z:z\in L^\perp\}$ is $h_2(T)-3$. Indeed their operators are the quadrics vanishing on the line, a subspace of codimension three containing $J$. Apply Lemma 15. $\square$

**Proposition 17.** Equation (1) holds in four variables.

*Proof.* We may assume concision. By Proposition 10 we need only consider $r=d+2$. For cubics use the five-term bound in Section 6. Suppose $d\ge4$. By Proposition 16 we can take $h_2(T)\ge7$, so $d\ge5$. Also suppose that (A) or (B) fails, in view of Lemma 6.

By Lemma 11, general contractions down to degree five give a form of second rank at least six. If it has second rank six, general contraction to degree four gives second rank at least six. This implies $\rho_{2,2}=6$, since a larger value would give (2). In the other case $\rho_{2,3}\ge7$, so $\rho_{2,3}=7$ by (2) when $d>5$ and by the flattening bound when $d=5$. Lemma 8 now gives a symmetric space $D_{-A}$ of dimension $d+2$ containing $\Sym^{d-2}L$ for some binary space $L$.

The quadratic output of $\M=\{T_z:z\in L^\perp\}$ has dimension at most three. Indeed take the map sending a quadratic operator to its contraction on $T$, followed by the simultaneous contractions in a basis of $L^\perp$. The first image lies in $D_{-A}$, and the second map on this space kills the binary subspace of dimension $d-1$. The transpose of the composite has image the quadratic output. On the other hand the combined first derivatives span at least $h_2(T)-3\ge4$ dimensions, since their operators have codimension three in all quadratic operators.

No member of $\M$ can use four variables, since its Hessian would have rank four by [7], exceeding the quadratic output dimension. Suppose a member $G$ uses three variables. Then its Hessian has rank three and its space of output quadrics $W$ has dimension three. All output quadrics of the pencil thus lie in $W$. Here is the consequence for higher degrees. In the quotient of $S$ by the ideal generated by $W^\perp\subset S_2$, multiplication by a general linear form $e$ maps degree one onto degree two. This follows by contracting $W$ at $e$, which is injective since the Hessian at a general $e$ has rank three. Hence multiplication by $e$ remains onto in every subsequent degree, by generation in degree one. Every first derivative of the pencil is annihilated by $W^\perp$, so they span at most three dimensions by duality in degree $d-2$. This is a contradiction.

Finally take two independent members. Each must have two essential variables and their two spaces of first derivatives have zero intersection, by the lower bound of four on the combined dimension. Therefore the kernel of the first derivative map of their sum is the intersection of the two kernels. As the sum uses at most two variables, both supports coincide. The last assertion of Lemma 15 proves the result. $\square$

*Proof of Theorem 1.* Use Proposition 10 over both fields. For the remaining complex cases use Lemma 9 and Propositions 13 and 17. $\square$

## 8. Verification and scope

**Proposition 18 (conditional formal statement).** Given the rank data, evaluation tests and approximating sequences of `SlotTransfer.Model` and `Model.Sequence` for each good slot, the function obtained by evaluating the designated tensor on the diagonal belongs to the pointwise closure of sums of $r$ weighted $d$th powers of linear forms.

*Proof.* The statement is `SlotTransfer.Model.powers_from_profile`. The Lean files prove the dimension count giving (A) and (B), the iterated substitution in (3) and (4), the power expression and the pointwise limit. Here is the dictionary for the hypotheses.

* In `Profile` the finite set indexes the slots. Take `reg` at $A,i$ to mean goodness on $D_{-A}$ for $i\notin A$, setting it false for $|A|>a$. Take `rank` at $A,B$ to be the generic dimension after evaluating $D_{-A}$ on $B$, setting unused entries to zero. The upper and lower bounds are the dimension and mixed polar bounds in Lemma 5. Monotonicity and loss follow from Lemma 4. The exchange identity holds since evaluating either good slot first gives the whole corresponding space, and then the evaluations commute.
* In `Model` use evaluation on $U$, the operators $M_i(x)$, the injective tests on $U$ and $D_{-j}$ and symmetry of $T$. For `Sequence` take coordinates on the approaching spaces using converging bases as in Lemma 6. The coordinates for the diagonal action itself use the product basis. The assumptions give this action and the weighted pairing at $e$, convergence of the tensors and convergence of the actions and pairing on converging sequences of vectors.

The construction of these data from a border decomposition, the passage from diagonal functions to tensors, and the geometric and Hilbert function arguments are proofs on paper. The formal result uses Lean 4.34.1 and the mathlib revision listed in the archive. $\square$

**Computational result 19.** The three configurations of Section 6 for ternary and quaternary cubics and ternary quintics have full differential ranks $10,20,21$, respectively, modulo both $101$ and $103$.

*Proof.* The first program constructs the gradient matrix on homogeneous monomials and uses row elimination modulo $101$. The second expands each linear form to degree $d-1$ by polynomial multiplication, multiplies by each variable and reduces columns modulo $103$. In each characteristic the two descriptions are equivalent by invertible diagonal scalings, since $d!$ is nonzero. The stress tests also cover changed input data and rejection of optimized Python execution. These calculations give separate checks on the small configurations. The proofs above are independent of the programs. $\square$

**How to verify.** From the unpacked directory run the following with Python 3.8 or later, using only its standard library and with assertions enabled.

    python3 verify/check.py
    python3 verify/stress.py

Each recorded run took less than one second on an Apple M5 Max with single-process matrix arithmetic. Individual timings are in `logs/`. The expected output is

\begingroup\scriptsize

    The gradient ranks modulo 101 are 10, 20 and 21.
    The tangent ranks modulo 103 are 10, 20 and 21.
    Rejected 7 mutations and checked optimized execution and import refusal.

\endgroup

The second program checks that both inputs agree and rejects 7 mutations. To check Proposition 18 use Lean 4.34.1 with the mathlib revision listed in the archive. In the built mathlib project set `PACKAGE` to the absolute unpacked path and run

    lake env sh "$PACKAGE/lean/check.sh"

The file `Challenge.lean` type-checks the statements for coverage, connectivity, the diagonal identity and the conditional closure conclusion. The recorded axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The other declarations are supporting lemmas.

## 9. Scope and limits

The general comparison arguments are proofs on paper. The unrestricted border-rank question remains open here. In particular we do not infer the full complex range over the real field. The mathematical arguments, including those outside Proposition 18, should be assessed from their proofs. The manuscript has been checked by AI referees and has not been peer reviewed. The Python and Lean sources were written for this paper and are MIT licensed. Lean and mathlib are separate dependencies.

## 10. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex assisted with research, proof development, writing, programming and verification.

## References

\raggedright

1. Shmuel Friedland. *Remarks on the symmetric rank of symmetric tensors*. 2015. [arXiv:1505.00860v4](https://arxiv.org/abs/1505.00860v4).
2. Tomasz Mańdziuk and Emanuele Ventura. *Symmetrization maps and minimal border rank Comon's conjecture*. 2024. [arXiv:2411.05721v2](https://arxiv.org/abs/2411.05721v2).
3. Jarosław Buczyński, Adam Ginensky and J. M. Landsberg. *Determinantal equations for secant varieties and the Eisenbud-Koh-Stillman conjecture*. 2010. [arXiv:1007.0192v4](https://arxiv.org/abs/1007.0192v4).
4. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. 2026. [arXiv:2610.24982v1](https://arxiv.org/abs/2610.24982v1).
5. Hang Huang, Mateusz Michałek and Emanuele Ventura. *Vanishing Hessian, wild forms and their border VSP*. 2019. [arXiv:1912.13174v2](https://arxiv.org/abs/1912.13174v2).
6. Joachim Jelisiejew and Tomasz Mańdziuk. *Limits of saturated ideals*. 2022. [arXiv:2210.13579v3](https://arxiv.org/abs/2210.13579v3).
7. Michiel de Bondt. *Polynomial Hessians with small rank*. 2016. [arXiv:1609.03904v2](https://arxiv.org/abs/1609.03904v2).
8. Mats Boij, Juan C. Migliore, Rosa Maria Miró-Roig and Uwe Nagel. *The weak Lefschetz property for artinian Gorenstein algebras of small Sperner number*. 2024. [arXiv:2406.17943v1](https://arxiv.org/abs/2406.17943v1).
9. Gianfranco Casnati, Joachim Jelisiejew and Roberto Notari. *Irreducibility of the Gorenstein loci of Hilbert schemes via ray families*. 2014. [arXiv:1405.7678v4](https://arxiv.org/abs/1405.7678v4).
10. Akihiro Koide. *Polar Defect and 111-Sharpness of Symmetric Cubics through Seven Variables, with the Six-Variable Orbit Classification*. Zenodo, 2026. [doi:10.5281/zenodo.24102154](https://doi.org/10.5281/zenodo.24102154). [PDF](https://zenodo.org/api/records/24102154/files/Koide_Polar_Defect_and_111_Sharpness.pdf/content).
11. Aditya Reddy Pullagurla. *Ordinary and symmetric border rank of complex cubics one above the flattening bound*. Zenodo, v1, 2026. [doi:10.5281/zenodo.24864382](https://doi.org/10.5281/zenodo.24864382).
12. Sidney Holden. *Exact Rank of Complex Hankel Tensors*. 12 September 2026. [OpenProblemsInNLA, TR-14, Section 6](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/tensor-computations/TR-14/solution.tex#L570-L577).
