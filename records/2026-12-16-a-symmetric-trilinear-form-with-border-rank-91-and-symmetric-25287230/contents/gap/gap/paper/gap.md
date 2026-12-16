---
title: 'A symmetric trilinear form with border rank 91 and symmetric border rank 92'
subtitle: 'A computer-assisted construction in every dimension from 90 onward'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "16 December 2026 · doi:10.5281/zenodo.25287230 · Preprint, not peer reviewed"
geometry: margin=0.94in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,array}
  - \usepackage{tikz}
  - \usetikzlibrary{arrows.meta,positioning}
  - \setlength{\emergencystretch}{2em}
  - \newcommand{\C}{\mathbb C}
  - \newcommand{\kF}{\Bbbk}
  - \newcommand{\LL}{\mathbb L}
  - \newcommand{\OO}{\mathcal O}
  - \newcommand{\mm}{\mathfrak m}
  - \newcommand{\BR}{\underline{\mathrm R}}
  - \newcommand{\sBR}{\underline{\mathrm R}_{\rm sym}}
  - \newcommand{\im}{\operatorname{im}}
  - \newcommand{\tr}{\operatorname{tr}}
  - \newcommand{\rk}{\operatorname{rank}}
  - \newcommand{\Span}{\operatorname{span}}
  - \newcommand{\Sym}{\operatorname{Sym}}
  - \newcommand{\tens}{\otimes}
  - \newcommand{\defect}{\mathcal D}
  - \newcommand{\pr}{\operatorname{pr}}
  - \newcommand{\diag}{\operatorname{diag}}
  - \newcommand{\res}{\operatorname{res}}
  - \newcommand{\fin}{\hfill$\square$}
---

# Abstract

We give a computer-assisted argument for a counterexample to border Comon's conjecture. A rational cubic in 90 variables has ordinary border rank 91 and symmetric border rank 92 over both the complex and real numbers. For cubic tensors with an invertible polar, equality is known at minimal border rank. This example lies one above that rank. Changing one factor in a weighted sum produces a prescribed cube while preserving the mixed lower moments. To exclude a symmetric approximation of the same length we study limits of point configurations with zero lower moments. Their fourth moments restrict the possible limits to a short list. In the case where two groups separate, a rational function forces too many points in those groups. The proof uses exact linear calculations in characteristic 1009. The passage from a complex approximation to these calculations allows unbounded coefficients. Adding independent cubes gives a tensor using all $n$ variables with the two border ranks $n+1$ and $n+2$ in every dimension $n\ge90$. Varying one coefficient gives infinitely many inequivalent examples. Over the complex numbers the examples are wild for the Segre variety and tame for the cubic Veronese variety.

# 1. The tensor and the question

For a symmetric trilinear form $H$, let $\BR(H)$ denote the least number of products of three linear forms whose sums approximate $H$ arbitrarily closely. The three inputs of a product may have different factors. Write $\sBR(H)$ when each term must be a scalar multiple of the tensor cube of one form. We use ordinary Euclidean limits over the indicated field. In polynomial notation $H(x)=H(x,x,x)$ and products of covectors denote symmetric products, with the average over permutations.

**Theorem 1.** Let $V$ have dimension 44. With the rational cubic $F$ of Section 2 the following cubic on $\mathbb Q\oplus V\oplus V^*\oplus\mathbb Q$ has the stated border ranks after extension of scalars to $\C$ or $\mathbb R$.
$$
 H(u,x,y,v)=F(x)+6u\,y(x)+3u^2v,\qquad
 \BR(H)=91,\quad \sBR(H)=92 .
$$
The rank of its one-input flattening is 90. Its ordinary tensor rank is greater than 91.

The border rank question appears in Oeding's workshop report [10, Section 2, problem (1), with subspace dimension one] and in [11, Section 1.3]. See [1, introduction] for the general formulation and [8, Conjecture 5.6.1.5] for cubics. Friedland [2, Conjecture 8.2] asks for equality under the two further conditions that border rank be strictly below ordinary rank and at most one above the unfolding rank. Theorem 1 meets both conditions. Theorem 27 extends the gap to cubics of full unfolding rank in every larger dimension. Table 1 gives the relevant comparisons.

\begin{center}
\begin{tikzpicture}[box/.style={draw,rounded corners=2pt,minimum height=8mm,inner sep=4pt,fill=black!3},flow/.style={-{Stealth[length=2mm]},semithick}]
\node[box] (start) at (0,0) {$[X^3]$};
\node[box] (sym) at (4.4,0.62) {add a cube $3L^3$};
\node[box] (asym) at (4.4,-0.62) {one slot $X+3aL$};
\node[box] (s) at (10.3,0.62) {$\sBR(H)\le 92$};
\node[box] (r) at (10.3,-0.62) {$\BR(H)\le 91$};
\draw[flow] (start.east) -- (sym.west);
\draw[flow] (start.east) -- (asym.west);
\draw[flow] (sym.east) -- node[above,font=\small]{one extra term} (s.west);
\draw[flow] (asym.east) -- node[below,font=\small]{same rows} (r.west);
\end{tikzpicture}

\small Figure 1. Schematic of two constructions for the same $H$ in Section 2.
The weighted identity $[aX^2]=L^2$ makes the lower path possible.
\end{center}

\begin{center}\small
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{.235\linewidth} >{\raggedright\arraybackslash}p{.47\linewidth} >{\raggedright\arraybackslash}p{.20\linewidth}@{}}
\toprule
Source & Hypotheses & Conclusion\\ \midrule
Mańdziuk and Ventura [1, Cor.\ 5.5] &
Concise complex symmetric tame tensor of minimal border rank & Equal border ranks\\[3pt]
Pullagurla [3, Thm.\ 1.1(ii)] & Concise complex cubic, $N$ variables, invertible polar, $\BR=N+1$, $N\le 11$ & $\sBR=N+1$\\[3pt]
Theorem 1 & One rational cubic, $N=90$, invertible polar, $\BR=N+1$ & $\sBR=N+2$\\
\bottomrule
\end{tabular}

Table 1. Cases of the equality question. Tame in [1] means that smoothable rank equals border rank. The last row concerns the specific cubic in Figure 1.
\end{center}

In the dimension-free part of [3, Theorem 1.1(i)] the commutator forms must have no common linear factor. For $H$ the operators of multiplication commute. In fact, at the vector $e=(1,0,0,0)$ the polar pairing $H(e,-,-)$ identifies $H$ with multiplication in a graded algebra. The positive degrees are $V,V^*,\mathbb Q$ with products $xx'=F(x,x',-)$, $xy=y(x)$ and all products of degree above three zero. The scalar in degree zero is the unit coordinate. Symmetry of $F$ gives associativity. At any other invertible polar we divide the multiplication by a unit, so the commutators still vanish.

A related use of configurations with zero lower moments is Sheshadri's chart and differential test [4, Lemmas E.106 and E.107]. Here the required exclusion is global. A local obstruction near the rows defined in Section 2 would leave other configurations and divergent limits to consider.

## Map of the proof

The upper bounds in Figure 1 lead to a single task. We must exclude symmetric approximations with 91 terms. Section 3 reduces this to a problem over a valued field. The following table locates the steps of that exclusion.

\begin{center}\small
\begin{tabular}{@{}p{.14\linewidth}p{.39\linewidth}p{.38\linewidth}@{}}
\toprule
Sections & Input & Output\\ \midrule
4--5 & Local space of dimension nine, with eight private coordinates & Polar, syzygy and quartic tests\\
6--7 & Quartic on all the blocks & Reduction to four shared coordinates\\
8--9 & Point relations in a limit & Scalar equations and minimal length exclusions\\
10--11 & Scalar equations & Five finite directions and one direction at infinity\\
12 & Transverse point relations & Exclusion at infinity\\
13--14 & A finite direction & Two shorter configurations that cannot fit together\\
15 & Explicit tables and linear maps & Replays of the finite calculations\\
\bottomrule
\end{tabular}

Table 2. The exclusion argument. Section 14 uses the smaller configurations of Section 9.
\end{center}

# 2. The rational data

Write $k=8$ and $d=5$. The space
$$
    V=K_1\oplus\cdots\oplus K_d\oplus C
$$
has $\dim K_i=k$ and $C=\mathbb Q[t]_{\le3}$ in increasing powers. We call $K_i$ a private space since its variables occur in only one block. For $x\in V$ denote its private coordinates by $h_i$ and its polynomial by $f$. A form on a summand extends by zero on the others. Set
$$
 (r_1,\ldots,r_5)=(1,7/23,13/27,2,13/29),\quad a_i=r_i^2,\quad a_0=0,
 \quad D(t)=\prod_{i=1}^5(t-a_i).
$$
Write $v_i(f)=f(a_i)/D'(a_i)$ and $L(f)=[t^3]f$. Interpolation gives $\sum v_i=0$, $\sum a_i v_i=L$. Any four $v_i$ form a basis of $C^*$. Let $B(t)=t^3+t^2+2t+1$ and put
$$
 \mu_i=\frac{B(a_i)}{a_iD'(a_i)},\qquad
 \delta_i=\frac{D'(a_i)}{B(a_i)}\quad (1\le i\le5),
 \qquad \mu_0=\frac{1}{D(0)} .
$$
Use the six covectors $y_i=y(a_i)$ given in the polynomial basis by
$$
       y(t)=B(t)^{-1}(t^2+t+1,-t-1,-t(t+1),2t+1).
$$

## The local table

Start with the $18$ by $10$ matrix of columns $e_0,e_1,e_2+e_3,\ldots,e_{16}+e_{17}$, with indices starting at zero. For the diagonal pairing with entries $45600,1026,(1,-1)^8$, reflect each column $x$ successively by
$$
                x\longmapsto x-2r\,\frac{\langle r,x\rangle}{\langle r,r\rangle}.
$$
The reflecting vectors are the following rows in order, also given in the file \texttt{rows.txt}.

\begin{center}\small
\begin{verbatim}
  0 -1  2  1  2 -1 -2  0 -3 -1  0 -1  2  3  0  2  3  1
 -2  1 -3  2  1 -2  0 -1 -2 -1 -2 -3  1  3 -2 -3  1  2
  3 -1  2  0  3  3 -3 -3 -3  3  2  1 -2 -3  0  0 -3  2
  0 -2  1 -1  1  1 -2  2 -3  1 -2  1  3 -3  0  1  0  2
  1  0  0  1  0  1 -3  2  2 -3 -2  3  2 -1 -1 -1  3  2
  0  2 -1 -3 -1 -2 -1 -1 -1  1  1  3  3  1 -2 -3  0  3
  3  0 -3  1 -3 -2  2  0 -3  0 -2  3  1 -3  3  1 -2 -2
 -3  2 -1 -3  0 -1  0 -1  1  2  2 -3  1  0 -1 -2 -1 -1
\end{verbatim}
\end{center}

Divide each row by its entry in column zero and multiply its diagonal weight by the square of that entry. Denote the resulting columns by $1,\tau_*,X_{*1},\ldots,X_{*8}$. For block $i$ multiply the weights by $\mu_i/45600$ and replace $\tau_*$ by $\tau_i=(20r_i\delta_i/3)\tau_*$. Denote the weighted sum by $[\ ]_i$ and the unchanged private columns applied to $h_i$ by $K(h_i)$. Here $K$ denotes this column map whenever it has an argument. We use a separate copy of it on each private space. The Gram matrix of $(1,\tau_i,K)$ is diagonal with entries $\mu_i,\delta_i,0,\ldots,0$.

Let $W_i=K_i\oplus\mathbb Q z_i$ be the local space with last coordinate denoted by $v$. The projection $\pi_i:V\to W_i$ retains $h_i$ and takes $v=v_i(f)$. Write $U_i=\ker\pi_i$. Define the local column, cubic, quartic and restricted cubic by
$$
  X_i=K(h_i)+v\tau_i,\quad G_i=[X_i^3]_i,\quad
  T_i=[X_i^4]_i,\quad g_i=G_i|_{K_i}.
$$
We use the same symbols for pullbacks by $\pi_i$, choosing any lift of $z_i$ in $C$ when needed.

## The global rows

Use the $90$ rows $X_i+y_i$ in their respective blocks and one more row $y_0$ of weight $\mu_0$. Write $X$ for this column map on $V$, $a$ for the column equal to $a_i$ on block $i$ and zero on the singleton, and $[\ ]$ for the combined weighted sum. Define
$$
 \begin{split}
 F&=[X^3]+3L^3=\sum_i G_i+A,\\
 A&=\sum_{i=0}^5\mu_i y_i^3+3\sum_{i=1}^5\delta_i y_i v_i^2+3L^3 .
 \end{split}                                                    \tag{1}
$$
Indices without specified bounds run over the five blocks. The cubic $A$ will be called the core cubic.

**Lemma 2.** All divisions in these tables use units at $1009$. The weights are units there. Writing $P(u,x)=u1+X(x)$ gives
$$
       [P^2]=0,\qquad [aP^2]=L^2,\qquad [a^2]=1 .                  \tag{2}
$$
The $45$ columns of $P$ are independent, also after reduction. The two upper bounds in Figure 1 hold over both fields.

*Proof.* The table assertions are direct rational calculations. Section 15 describes the two replays of (2), including the reductions. In particular $a$ is perpendicular to the columns of $P$ for the nondegenerate weighted pairing. Take columns $Y(y)$ depending linearly on $y\in V^*$, perpendicular to $1,a$, with $[Y(y)X(x)]=y(x)$. Choose $S$ with $[S]=1$. Set
$$
 B_j=u1+\epsilon X^{(j)}(x)+\epsilon^2Y(y)+\epsilon^3 vS,\qquad
 X^{(1)}=X+3aL,\quad X^{(2)}=X^{(3)}=X .
$$
Use separate inputs in the three factors of $[B_1B_2B_3]$. All mixed terms of degrees below three vanish by (2) and the choices of $Y,S$. For example, the coefficient of degree two from the first two slots uses $[(X+3aL)X]=0$. The second moment of the changed slot by itself is $[(X+3aL)^2]=9L^2$, which is not required to vanish. The degree-three part is the polarization of $H$ since the change in the trilinear part on $V$ is $3L\tens L\tens L$. Divide by $\epsilon^3$ and pass to the limit. Using $X$ in all slots instead, the missing $3L^3$ costs just one more cube. \fin

## Why the symmetric lower bound suffices

The polar at $e$ is nonsingular, so the unfolding has rank 90. The equality of the two border ranks at minimal rank in this case is known [8, Proposition 5.6.1.6]. We include a direct argument that uses no limiting choices of bases.

For a three-input array $T$ of the same size write $T_i$ for its slice with the first index fixed at $i$. Use a basis containing $e$, put $c=(\det H_e)^{-2}$ and consider the polynomial map
$$
  \Phi(T)_{ijk}=
     c\big(T_i\,\operatorname{adj}(T_e)\,T_j\,
                \operatorname{adj}(T_e)\,T_k\big)_{ee}.
$$
If $T$ is a sum of 90 products then $T_i=Y\Delta_i Z$ with $Y,Z$ square and all $\Delta_i$ diagonal. The matrix
$$
 Z\operatorname{adj}(T_e)Y=\det(Z)\det(Y)\operatorname{adj}(\Delta_e)
$$
is diagonal even when a factor is singular. Hence $\Phi(T)$ is a sum of at most 90 weighted cubes of the forms with coefficients $(\Delta_i)_{aa}$ as $i$ varies. For $T=H$, row $e$ of $H_i$ is row $i$ of $H_e$ and column $e$ of $H_k$ is column $k$ of $H_e$. Therefore $\Phi(H)_{ijk}=(H_j)_{ik}=H_{ijk}$ by symmetry. Continuity gives $\sBR(H)\le 90$ whenever $\BR(H)\le 90$. It now suffices to exclude $\sBR(H)\le 91$ over $\C$.

The strict comparison with ordinary tensor rank in Theorem 1 is a known consequence of the Alder–Strassen bound [9, Theorem 13]. The multiplication algebra in Section 1 is local since its ideal of positive degrees is nilpotent with scalar quotient. Here is the elementary count for this example. In any exact decomposition the first factors span the dual space by the unfolding rank. Choose $89$ of them whose restrictions to the hyperplane $u=0$ are independent. They vanish simultaneously at some input with $u=1$, by solving $89$ linear equations on that affine space. Its polar is invertible since the input is a unit. At least $90$ further products are therefore needed. This gives the familiar lower bound $179$ over either field. We only use that it exceeds $91$.

# 3. Passing to weighted points

We work over an algebraically closed valued field $\LL$ of characteristic zero. Write $\OO$ for its valuation ring, $\mm$ for the maximal ideal and $\kF$ for its residue field, here of characteristic $p=1009$. A bar denotes reduction. The residue field is algebraically closed by lifting monic polynomials and factoring. We sometimes use the same letter, such as $F$, for the specified rational form and its reduction. A bounded array has entries in $\OO$. A small array, denoted $o(1)$, has entries in $\mm$. Limits in this setting mean reductions. No assumption on the rank of the valuation is used.

For finite arrays, size comparisons use the maximum absolute value in the ordered multiplicative value group, with zero adjoined. Thus an array can be divided by one of its entries to become bounded with nonzero reduction whenever it is nonzero. A subspace has a basis of bounded vectors with independent reductions. For example choose a maximal minor of largest absolute value and use it to make the pivot submatrix the identity. We use these facts also for maps with moving subspaces. In particular, a full-rank minor in the residue field gives bounded solutions of a surjective system, or a bound on the input in terms of the output for an injective system.

We use two facts about local rings. A local subring of a field is dominated by a valuation ring of that field [5]. Over $\OO$ a zero of a square system in the residue field with invertible Jacobian lifts to a zero. Indeed $\OO$ is henselian by the monic simple-root condition, since monic polynomials split over $\LL$ and all roots are integral. Invert the Jacobian determinant by one more variable and one more equation. The resulting algebra is étale and the rational point lifts by [6, 7].

Call a weighted list of length $r$ on an $n$-space a *frame* when its nonzero weights and column map $X$ satisfy
$$
              [1]=[X]=[X^2]=0,\qquad 1,X_1,\ldots,X_n
              \ \text{are independent}.                           \tag{3}
$$
Here subscripts on the unadorned column list refer to coordinates. We will specify when a list is the one in Section 2. The output of any frame is $F'=[X^3]$. If this output is concise, meaning that its polar map is injective, the independence in (3) follows from the other conditions. A constant column $X(x)$ would give a zero polar.

**Lemma 3.** If the complex symmetric border rank in Theorem 1 is at most 91, there is such a valued field with a length-91 frame on $V_{\LL}$ whose output is bounded and reduces to $F$. The individual entries and weights need not be bounded.

*Proof.* Use 91 generic linear forms with independent indeterminate coefficients over $\mathbb Q$, and let $\mathcal H$ be the sum of their cubes. In the algebraic closure $\LL$ of the rational function field, take the ring generated over $\mathbb Z_{(p)}$ by the coefficients of $\mathcal H$. Evaluation of those coefficients at $H$ followed by reduction is well defined. Indeed any relation holds for all sums of cubes over $\C$, hence also at the limit, and Lemma 2 gives integrality. Localize at the kernel of this evaluation and apply [5]. Now $\mathcal H$ is bounded and reduces to $H$.

Let $s$ be the basis vector in the last coordinate. The equation $\mathcal H(e+t s)=0$ has a simple residue root $t=0$. Take its lift and write $e'=e+t s$. No summand vanishes there. On this line the root of any one generic linear form is not a root of the sum of cubes, since the other forms have independent coefficients. The pairing $\mathcal H(e',-,-)$ has invertible reduction and $e'$ is isotropic. We may choose $44$ more vectors reducing to a basis of $V$ so that these vectors and $e'$ span a totally isotropic space. To do this, complete $e'$ to a hyperbolic pair with second vector reducing to $s$, normalizing the pairing and subtracting a multiple of $e'$. Project the other original basis vectors to its perpendicular. Their Gram matrix has the desired hyperbolic reduction. Any two symmetric matrices with the same nonsingular reduction in odd characteristic are congruent by a matrix reducing to the identity. In a common basis with nonzero successive residue pivots use orthogonalization, then scale by square roots reducing to one.

Restrict every linear form to the chosen space and normalize its value at $e'$ to one, assigning the cube of that value as weight. Isotropy gives (3). The linear forms span because the pairing on the full space is invertible. The cubic on the remaining vectors reduces to $F$. \fin

## Relations in a frame

Since the span of $1,X$ is totally isotropic, $r\ge 2n+2$. We will use $r=2n+2$ and $2n+3$. In the larger case take a column $w$ of norm square one perpendicular to $1,X$. In the smaller case omit $w$ and its accompanying terms. Choose isotropic duals $S,Y(V^*)$ to $1,X(V)$ perpendicular to $w$. Any duals in $w^\perp$ can be adjusted by half their Gram matrix along $1,X$. Put
$$
 I'_{\!F}=\ker(F':S^2 V_{\LL}\to V_{\LL}^*),
 \qquad T=[X^4],\qquad Q=[wX^2].
$$
We will write $I(F')$ for $I'_{\!F}$ and $I=I(F)$ after reduction. A quadratic $q\in S^2V$ is a polynomial on the row space $V^*$. The notation $X^2(q)$ means its evaluation on all rows. Expanding in the dual basis gives
$$
 \begin{split}
 X^2(q)&=c(q)1+X(Dq)+Q(q)w+Y(F'(q,-)),\\
 T(q,r)&=F'(r,Dq)+F'(q,Dr)+Q(q)Q(r).
 \end{split}                                                       \tag{4}
$$
In particular $T|_{I(F')\times I(F')}=Q\tens Q$. On $I(F')$ the first line has no $Y$ term.

Adding $X(b)$ to $w$ changes $Q$ by a polar $F'(b,-,-)$ and preserves the norm of $w$ and its orthogonality to $1,X$. Rechoose the duals. For instance, keep $S$ and replace $Y(y)$ by $Y(y)-y(b)(w+X(b)/2)$, using the old $w$ in this expression. Adding a multiple of $1$ to $w$ leaves $Q$ unchanged and again allows new duals. Adding $a(x)1$ to $X(x)$ preserves $F',Q$, changes $T$ by $4a F'$ and changes $D(xy)$ on $I(F')$ by $a(x)y+a(y)x$, extended linearly. Call this operation a translation. Scaling $X$ by $\alpha$, the weights by $\alpha^{-3}$ and $w$ by $\alpha^{3/2}$ scales $T,Q$ by $\alpha,\alpha^{1/2}$, preserving $F'$.

The skew ambiguity in $D$ on all pairs can be removed. For $F'$ concise, the kernel in $D$ of the second line of (4) consists of $Dq=B(F'(q,-))$ with $B:V^*\to V$ skew. Indeed test on the kernel of $F'$ and then on a complement. Changing $Y$ by such a skew multiple of $X$ realizes the change of $D$, with either sign. When $F'$ has concise reduction, this kernel has the same dimension on reduction. Hence if $T-Q\tens Q$ is bounded we can choose $D$ bounded by a pivot minor.

# 4. One block over the residue field

We work with the reduced forms over the algebraically closed field $\kF$. The linear rank calculations remain valid over any extension of the prime field. Suppress $i$ and write $W=K\oplus\kF z$, $v(z)=1$, $G=G_i$, $g=g_i$ and $T_*=T_i$. The following spaces use contraction with $G$:
$$
 I_K=\ker(S^2 K\to W^*),\qquad I^0=\ker(KW\to W^*),
 \qquad J=\ker(S^2 W\to K^*).
$$
A product of subspaces of a symmetric algebra means the linear span of their products. For example $KW$ consists of the quadrics with at least one private factor. Use $K(h)$ for the private column of Section 2 and $X_*=K(h)+v\tau$ for the local column in this section only.

**Lemma 4.** Every nonzero $b\in W$ gives a form $G(b,-,-)|_{K^2}$ of matrix rank at least three. For $H=K$ or any hyperplane $H\subset K$, a map $M:H\to W$ satisfying
$$
          G(Mh,k,x)=G(Mk,h,x)\qquad(h,k\in H,\ x\in K)
                                                                    \tag{5}
$$
is a scalar times inclusion.

*Proof.* The $3$ by $3$ minors of the restricted polar span the $165$ cubics on $W$ by the first calculation of Section 15. Thus the minors cannot vanish simultaneously away from the origin. It follows also that $S^2H\to W^*$ is onto. A symmetric form zero on $H^2$ has rank at most two.

For the full space the alternating defect map $M\mapsto G(Mh,k,x)-G(Mk,h,x)$ has rank $71$ on a $72$-space. Let $\mathcal R\subset\Lambda^2 K\tens K$ be the annihilator of its image, and $\mathcal B=\ker(K\tens K\to W^*)$. For $\alpha\in K^*$ there is a complex
$$
 \mathcal R\xrightarrow{\iota_\alpha}\mathcal B
                    \xrightarrow{\alpha\tens 1} K,
 \quad (h\wedge k)\tens x\longmapsto(\alpha(h)k-\alpha(k)h)\tens x .
$$
The first map lands in $\mathcal B$ by testing the defect of $h\mapsto\alpha(h)b$. Regard both maps as matrices of linear polynomials on $K^*$. With coefficients of degrees two and three in the source, the second map has ranks $960,2640$, the dimensions of its targets. With coefficients of degree two the first has rank $3960=55\cdot120-2640$, so the complex is exact in the middle with coefficients of degree three.

Here is why this works on every nonzero fiber. For a kernel element at $\alpha$ multiply the constant vector by the cube of a linear polynomial equal to one there. Its image is a vector quartic vanishing at $\alpha$. Write it as a sum of linear forms vanishing at $\alpha$ times vector cubics by choosing coordinates at that point. Lift those cubics by surjectivity with source degree two. Subtract the corresponding products. The corrected vector lies in the polynomial kernel, hence comes from the preceding map, and its value at $\alpha$ is unchanged.

Extend $M$ on $H=\ker\alpha$ to $K$. Its defect is $\alpha\wedge B$ in the first two places for some bilinear $B$. Since the defect annihilates $\mathcal R$, the form $B$ kills $\mathcal B\cap(H\tens K)$ by fiber exactness. It therefore equals $G(b,-,-)$ plus $\alpha\tens c$ on $K^2$. Subtract the map $h\mapsto\alpha(h)b$. The defect is now zero, giving (5). \fin

**Lemma 5.** The following statements hold for each block.

1. $I_K K=g^\perp$ in $S^3K$. For $0\ne l\in K^*$,
   $(I_K\cap\ker l^2)K=\{g,l^3\}^{\perp}$. Also $I_K S^2K=S^4K$.
2. Quartics on $K$ killing $I_K\times I_K$ are spanned by $4a g$, $a\in K^*$, and $[K^4]$. With $I_K$ replaced by $\ker(g:S^2K\to K^*)$ only the translations $4a g$ remain.
3. For $q\in I^0$, $X_*^2(q)=K(d(q))$ for a unique $d(q)\in K$. On the private polynomial ring impose
   $q=\sigma d(q)$ for $q\in I_K$ and $\sigma\in\kF$.
   For $\sigma\ne0$ the quotient is the function algebra of the $18$ private rows scaled by $\sigma$, together with the origin. For $\sigma=0$ it is graded of dimensions $(1,8,9,1)$. The unscaled private row squares have just one relation up to scalar, given by their weights.

*Proof.* A cubic annihilating $I_K K$ has polars $G(Mh,-,-)|_{K^2}$. Lemma 4 forces $M$ scalar. With one more allowed polar $l^2$ the polars are
$G(Mh,-,-)|_{K^2}+b(h)l^2$. If $b\ne0$, subtract the multiple of $g$ indicated by Lemma 4 on $\ker b$. Then $M$ vanishes on $\ker b$. For a remaining vector $h$, symmetry forces the restricted polar of $Mh$ to have rank at most one on $(\ker b)\times K$, hence at most two on $K^2$. It vanishes. Symmetry of $b\tens l^2$ implies $b$ is proportional to $l$. This proves the cubic statements. A quartic annihilating $I_K S^2 K$ has all its polars proportional to $g$, impossible for a nonzero quartic since $g$ is concise of dimension eight.

The orthogonal complement of the private columns in the $18$-space is the span of $1,\tau,K$. For $q\in J$, $X_*^2(q)$ is in this complement and its pairings with $1,\tau$ are $\delta v^2(q),G(z,q)$. Thus
$$
 X_*^2(q)=\frac{\delta}{\mu}v^2(q)1+
             \frac{G(z,q)}{\delta}\tau+K(d(q)) .                  \tag{6}
$$
In particular the statement for $I^0$ holds and $[K^4]$ kills $I_K\times I_K$. For $r\in S^2K$ with $G(r,-)=v$, this fourth moment has value $1/\delta$ at $(r,r)$ by (6), whereas every translation vanishes there. Such $r$ exists by Lemma 4. The two product spaces in part 2 have codimensions nine and eight by Section 15. The indicated subspaces attain them since multiplication by $g$ is injective on linear forms.

Part 1 gives the graded dimensions and the same upper bound on length for the filtered quotient at any scale. At nonzero scale evaluation on the $18$ distinct nonzero scaled rows and the origin gives the opposite inequality by polynomial interpolation. The distinctness, nonvanishing and rank $17$ of row squares are checked in Section 15. The weights give a relation by the Gram identity. \fin

Two observations will be useful. For $q\in I^0$ the quartic $T_*(q,-,-)=G(d(q),-,-)$ is a polar indexed by $K$. On $J\times J$, (6) gives
$$
    T_*=\frac{\delta^2}{\mu}v^2\tens v^2+
                       \frac{1}{\delta}G(z)\tens G(z),             \tag{7}
$$
where $G(z)=G(z,-,-)$. Thus all three symmetric pairings of $v^2,G(z)$ on $J$ extend to quartics, using (7), $v^4$ and $4vG$. For a covector $a$ on $W$, restriction of $4aG$ to $J\times J$ gives
$$
       2\big(G(z)\tens (v a)+(v a)\tens G(z)\big).
$$
Indeed $G(q,-)=G(z,q)v$ on $J$, and contracting $a$ into either of the two arguments of one pair gives the factor two. Thus the symmetric pairing also extends.

# 5. A projected square test

Consider a functional $q$ on $J$. It is a quadratic form on $W$ modulo $G(K)$, the space of polars indexed by $K$. We need to know when the pairing $q\tens q$ on $J$ can be the restriction of a symmetric four-form. Write $\epsilon^2=0$ when using dual numbers over $\kF$. In such a calculation a unit has nonzero constant term.

**Lemma 6.** Suppose $q\tens q$ extends to a quartic.

1. If $q$ takes a unit value on $I_K$, then $q$ is represented by a square. This holds over $\kF$ and over the dual numbers.
2. Over the field, if $q$ kills $I_K$ it belongs to the span of $G(z),v^2$ on $J$. The space of $b$ for which $v^2\tens b+b\tens v^2$ extends is the image of $vW^*+\kF G(z)$ on $J$.

*Proof.* We give details of the linear tests, including the use of the cubic excess in Section 15. Multiplication $S^2J\to S^4W$ is onto, of rank $495$. Thus the extension $T$ is unique. Let $N$ be the $208$-dimensional kernel. On a fixed complement to $J$ in $S^2W$ use coordinates $u$. Form
$$
        P_{ab,u}=q(a)T(b,u)-q(b)T(a,u),\qquad a,b\in J.
$$
These are linear measurements on a symmetric cubic tensor on $J$, namely $q^3$, since the values of $T$ are linear combinations of $q(a)q(b)$. Choose the combinations by writing $bu$ as a sum of products from $J$. The cubic tensor annihilates $NJ\subset S^3J$ by the extension hypothesis.

In the space of cubic tensors annihilating $NJ$ the image of these measurements has dimension at most $28$. Indeed this space has dimension $9139-6108=3031$. The functionals induced from $(S^6 W)^*$ give $3003$ dimensions with zero measurements by associativity of multiplication. Here $J^3=S^6W$ since $J^2=S^4W$ and $JW=S^3W$, the latter of rank $165$.

For clarity, the two further linear calculations are as follows.

* In this space restrict to cubic tensors on $J/I_K$ and compute the measurement image. It has dimension $28$, so this gives the whole image $\mathcal P$.
* On $J^*\tens\mathcal P$ impose the vanishing of the exterior product in each complementary coordinate $u$, sending $b\tens P$ to $(b\wedge P_u)_u$. The kernel has dimension $47$. Its projection to $I_K^*\tens\mathcal P$ is zero.

These are linear assertions over the prime field, so they remain valid over $\kF$ and over dual numbers by extending bases. For our tensor $q\tens P$ each exterior product vanishes by definition. When $q|_{I_K}$ takes a unit value we conclude $P=0$.

Choose $a_0\in J$ with $q(a_0)=1$. The vanishing gives
$$
               T(a,u)=q(a)R(u)\quad (a\in J,\ u\in S^2W),
               \qquad R(u)=T(a_0,u).
$$
In particular $R$ extends $q$. For every row $h$ of $R$ the functional $q\tens h$ kills the linear syzygies, meaning the kernel of $J\tens W\to S^3W$. We claim over the field that the space of **all** such $h\in W^*$ has dimension at most one for any nonzero $q$. For two such forms $h,h'$, $q\tens(hh')$ kills all linear multiples of the linear syzygies. These multiples have rank $1169$ in the kernel of $J\tens S^2W\to S^4W$, whose dimension is $37\cdot45-495=1170$. Evaluating on $a\tens b-b\tens a$ for $a,b\in J$, all the forms $q\wedge(hh')|_J$ therefore lie in one fixed space of dimension at most one. If two independent forms were allowed, their three products would remain independent on $J$. A nonzero linear combination in $G(K)$ would contradict the polar rank in Lemma 4. Wedging with $q$ loses at most one dimension, giving a contradiction.

Consequently $R$ has rank one over the field. Over the dual numbers take a row with a unit entry. From each row subtract a multiple of this row to kill its reduction. The remaining infinitesimal row, after removing the factor $\epsilon$, satisfies the field equations for the reduction of $q$, hence is again a multiple of the reduced chosen row. This gives a rank-one symmetric matrix also over the dual numbers. It has a unit diagonal entry. Its reduction has a nonzero square root in $\kF$, which lifts over the dual numbers since $2$ is invertible. This proves part 1.

For part 2 the linear test at $v^2$ consists in annihilating $N$ by $v^2\tens b+b\tens v^2$. It has rank $27$ on $37$ unknowns. The asserted ten-space is in its kernel by $v^3a$ and the observations after (7), and has dimension ten by Lemma 4. Any $q$ killing $I_K$ is represented by $t G(z)+v a$, since its restriction to $S^2 K$ is a restricted polar. All products with $G(z)$ involved in squaring this expression extend, by (7) and the translation identity. The extension test for $(v a)\tens(v a)$ is the test for $v^2\tens a^2+a^2\tens v^2$ since this pairing plus $4(v a)\tens(v a)$ is fully symmetric. Thus $a^2|_K$ is a restricted polar, forcing $a|_K=0$. \fin

We record one consequence of the proof. If $l\ne0$ on $W$, the image of $l^2$ in $J^*$ is nonzero. A cubic on $W$ whose polars lie in $G(K)+\kF l^2$ is a multiple of $l^3$. Indeed the coefficient functional of $l^2$ annihilates the linear syzygies when paired with $l^2|_J$. The one-dimensional space just proved contains $l$, and after subtracting a multiple of $l^3$ the cubic kills $JW=S^3W$.

# 6. The global quartic

Retain the reduced block notation. We will also use the four-block models obtained by deleting $K_i$ and restricting the core to $\ker v_i$. In such a model the remaining $v_j$ still have just the relation $\sum_j v_j=0$. The arguments below involving an extra square are required only for the five-block model.

Write $I=I(F)$. A local quadratic involving $z_i$ is lifted using a fixed vector in the core on which $v_i$ equals one. In particular $I_i^0$ lifts into $I$. Different choices change this subspace only by cross products $K_iU_i\subset I$. The private squares $S^2K_i$ map onto $W_i^*$ under $F$, by Lemma 4. We view $W_i^*$ as a subspace of $V^*$. Testing on all these squares shows that every nonzero polar of $F$ has rank at least three. This holds also for the four-block models and for each $g_i$.

## Linear symmetry

**Lemma 7.** If a cubic has its polars in $F(V)$ it is a multiple of $F$. With $l^2$ added to the allowed polars, $0\ne l\in V^*$, the cubics are exactly the span of $F,l^3$. The assertion without an added square holds also for the smaller models and $g_i$.

*Proof.* First, a map $M:V\to V$ with $F(Mx,y,z)=F(x,My,z)$ is scalar. On each $K_i$ its projection to $W_i$ is a scalar inclusion by (5). Comparing an arbitrary argument with one in $K_i$, testing the third in $K_i$ and using polar injectivity, gives $\pi_i M=c_i\pi_i$ on the whole space. The sole relation among the $v_i$ makes the scalars equal. The same proof gives the assertion for a map $U_i\to U_i$ with the corresponding symmetry on $U_i$ and arbitrary third argument. Use the other blocks, whose last coordinates on $U_i$ have just their sum relation. For $g_i$ use (5) with values in $K_i$.

In the extra-square case write the polars as $F(Mx)+b(x)l^2$. If $l$ is nonzero on $K_i$, compare $h\in K_i$ with $u\in U_i$ and test on $k\in K_i$. We get
$$
       F(Mu,h,k)=\big(b(h)l(u)-b(u)l(h)\big)l(k).
$$
By Lemma 4 both sides vanish for each $u$, so $M(U_i)\subset U_i$. If $l|_{U_i}\ne0$, $b$ is proportional to $l$ on $K_i+U_i$. Comparison of $u$ with a lift of $z_i$, still testing on $k$, extends the proportionality to all of $V$. If $l|_{U_i}=0$, then $b|_{U_i}=0$. Subtract a multiple of $F$ to make $M|_{U_i}=0$ by the preceding scalar assertion. The cubic then factors through $W_i$. All values of $M$ lie in $K_i$ by testing on the other private squares. Apply the consequence of Lemma 6 on $W_i$.

Finally suppose $l$ lives on the core alone. When testing the third input in $K_i$, the $l^2$ term is invisible. The same comparisons as in the scalar assertion give $M$ scalar. Symmetry now forces $b$ proportional to $l$. \fin

## The two fourth-moment tests

Consider either of the following data, allowing addition of a polar of $F$ to $Q$.
$$
 \begin{array}{ll}
 \text{square} & T|_{I\times I}=Q\tens Q,\\
 \text{tangent} & T_1|_{I\times I}=l^2\tens R+R\tens l^2,\quad l\ne0 .
 \end{array}                                                        \tag{8}
$$
Here $T,T_1$ are quartics. For the tangent use $T=l^4+\epsilon T_1$, $Q=l^2+\epsilon R$ over dual numbers. Changing $R$ by $2la$ and $T_1$ by $4l^3a$ preserves the test. In either notation, on $q\in I$ define $D$ by
$$
            T(q,-,-)=Q(q)Q+F(Dq,-,-).                               \tag{9}
$$
For the tangent test $D$ has zero constant term. Taking its coefficient of $\epsilon$ will be understood when working with $T_1$. A change $Q\mapsto Q+F(b)$ changes $Dq$ by $-Q(q)b$. Translations $4aF$ act as in (4).

Call a nonzero class in $I^*$ pure if it is represented by a square. The square determines its line uniquely since the difference of two squares has rank at most two. We use the following reduction before writing the equations on $C$.

**Lemma 8.** In the square test either the class of $Q$ is pure, or $Q$ kills every $K_iU_i$ and $I_i^0$. In the tangent test, if $l$ is nonzero on some $K_i$, then $R$ is in $lV^*+F(V)$. If $l$ lives on the core, we can subtract a tangent $2la$ to make $R$ kill all $K_iU_i$ and $I_i^0$.

*Proof.* We separate the comparisons because the rank-one condition on a cross matrix by itself gives no linearized constraint at a zero cross matrix.

### A unit cross entry

Fix $K=K_i$, $U=U_i$, $v=v_i$ and write $G=G_i$. For $h,k\in K$, $b,c\in U$, symmetry on $(h,b,k,c)$ gives
$$
                       Q(h,b)Q(k,c)=Q(h,c)Q(k,b).
$$
Suppose a cross entry is a unit. This case includes the tangent test when $l$ is nonzero on both $K$ and $U$. Factor $Q(h,b)=\alpha(h)\beta(b)$ with both factors taking a unit value. For fixed $b$, comparison of $h,k\in\ker\alpha$ with third argument in $K$ gives (5) for the projection of $D(hb)$. Thus it is $p(b)h$ on that hyperplane. Lemma 4 works on a lifted hyperplane over dual numbers as well. Subtract the scalar of the reduction, divide the residual equation by $\epsilon$ and apply the field result again.

Take $h_0$ with $\alpha(h_0)=1$. For $k\in\ker\alpha$ and arbitrary $x$ symmetry gives
$$
  F(D(h_0b)-p(b)h_0,k,x)=-\beta(b)Q(k,x).
$$
The remaining projection is uniquely determined, already with $x\in K$, by Lemma 4. It is $\beta(b)$ times a fixed vector in $W_i$. Add its lifted polar to $Q$. We obtain
$$
 Q(h,x)=\alpha(h)\gamma(x),\quad
 D(hb)=p(b)h+N_h b,\quad N_h b\in U ,
$$
with $\gamma|_U=\beta$ and $\gamma|_K=a\alpha$ for some scalar $a$.

For $q\in I_K$ and $r\in I\cap S^2U$, compare the two pairings of $T(q,r)$ to obtain
$$
                a\alpha^2(q) Q(r)=\alpha^2(q)\beta^2(r).
$$
The functional $\alpha^2$ takes a unit value on $I_K$ by Lemma 4. So does $\beta^2$ on $I\cap S^2U$. Otherwise its reduction would be a restricted polar, whose tests on the other private squares force its index into $K$ and its restriction to $U^2$ to be zero. Hence $a$ is a unit.

On $K^4$ subtract $a^2\alpha^4$ from $T$. Lemma 5 describes the difference since it kills $I_K\times I_K$. By (6), for each $q\in I_K$ its contraction is a polar indexed by $K$ on $K^2$ (for translations use $2q(p,-)$). Thus $Dq\in K+U$. Take $\alpha^2(q)=1$. Comparison of the cross pairs gives $T(q,bx)=\beta(b)\gamma(x)$ for $b\in U$. Adding the polar indexed by the $U$ part of $Dq/a$ to $Q$ makes $Q(b,x)=\beta(b)\gamma(x)/a$ and does not change any $K$ entry. It follows that
$$
                         Q=\gamma^2/a+t v^2 .                       \tag{10}
$$
The resulting maps $N_h$ are scalar by Lemma 7's argument on $U$. Indeed the $Q$ term in (9) is already symmetric in the two outside inputs. Translate on $K$ and $U$ to remove the scalars and $p$ there. In particular $T(K,U\cap\ker\beta,-,-)=0$.

### Restriction to a block

For $q\in J$ lift to $V$ using the chosen $z_i$. Its $F$-contraction belongs to $K^\perp$ and depends linearly on just $v^2(q),G(z_i,q)$. All contributions beyond $G$ involve only the square of the last coordinate. Choose $r(q)\in S^2(U\cap\ker\beta)$ linearly in these two values, with $F(r(q),-)=F(q,-)$. Such a choice is possible over the field by Lemma 4 on hyperplanes in the other private spaces. Over dual numbers one can lift those hyperplanes in $U\cap\ker\beta$ using a unit pivot of $\beta$ on $U$. The resulting products still span $K^\perp$ under contraction by reduction. Now $Q(r(q))=0$. Correct both inputs of $T|_{J\times J}$ by these $r$'s to lie in $I$. The corrections factor through $v^2,G(z_i)$ on both sides, because a pairing with a corrected outside pair kills every term with a $K$ factor. By (7) the corrections extend to quartics. Thus $Q|_J\tens Q|_J$ extends.

Lemma 6 makes $Q|_J$ a square. In (10) subtracting the square $\gamma^2/a$ on $J$ shows $t=0$: on $K^2$ the difference of the two squares is a restricted polar, so is zero by Lemma 4. Its polar index in $K$ is zero too. The mixed entries with $K$ then determine the whole square since it has a unit private entry. Over dual numbers the same argument follows by first reducing, matching the signs of the square roots on $K$, then observing that an infinitesimal difference of squares there has rank at most two after dividing by $\epsilon$. This proves the asserted purity or tangency when a unit cross entry exists.

### Zero cross entries

If $Q(K,U)=0$, comparison as in (5), now on the full $K$, and the scalar argument on $U$ give
$$
                      D(hb)=p_i(b)h+d_i(h)b.                         \tag{11}
$$
We can remove both functionals by translation for this block. Then $T(K,U,-,-)=0$. For $q\in I_i^0$, $T(q,bx)=0$ for $b\in U$. If such a $q$ has unit value under $Q$, replace $Q$ by $T(q,-,-)/Q(q)$ using (9). It is now supported on $W_i$. Repeat the preceding restriction with corrections in $S^2 U$ and no $\beta$ condition. Over the field the exceptional span in Lemma 6(2) kills $I_i^0$, so the restriction is pure. The ambiguity $G_i(K_i)$ consists of global polars. This proves the square assertion. The same proof applies over dual numbers when $l$ lives on this $W_i$ and has a nonzero private part. In that case $l^2$ is a unit on some element of $I_K$.

It remains in this last tangent case to obtain zero cross entries. Initially $Q(h,b)=\epsilon R(h,b)$. For fixed $b$ write $\alpha=R(-,b)|_K$, and suppose $\alpha\ne0$. Comparing two elements of $\ker\alpha$ gives scalar projection for $D_1(hb)$ there, where $D_1$ is the coefficient of $\epsilon$. Taking $\alpha(h_0)=1$ as before gives a polar agreeing with $-l(k)l(x)$ for $k\in\ker\alpha,x\in K$. That polar has rank at most two on $K^2$, so $l$ is zero on $\ker\alpha$. Thus $R(h,b)=l(h)\beta(b)$, removable by a tangent. We only need zero cross entries for this one block in the previous paragraph. This completes the case where $l$ has a private component.

### A tangent supported on the core at order zero

Suppose $l$ is on the core. In (9) on $hb$ the extra term at first order is $R(h,b)l^2$. Testing the third input in $K$ again gives $D_1(hb)=p_i(b)h+N_h b$. By testing in each other private space instead, the same scalar comparison on $U$ gives $N_h=d_i(h)\operatorname{Id}$. The extra term is invisible in both tests. Now test symmetry on arbitrary $b,c\in U$ to obtain
$$
                     R(h,b)l(c)=R(h,c)l(b).
$$
Unless $l$ is proportional to $v_i$ this correction can be removed by a tangent with coefficient supported on $K_i$. These changes are compatible for different $i$ since $l$ kills all private arguments.

For all blocks simultaneously the $d_i$ in (11) can be removed by one translation supported on the private spaces. Indeed comparison at $K_i K_j$ gives $p_i|_{K_j}=d_j$ for $j\ne i$. Thus $p_i$ on $U_i$ is now supported on the core. In the exceptional case scale $l=v_i$. For $h\in K_i$, $b\in U_i$, take the two quadrics
$$
                    h z_i-q,\qquad b z_i-r
$$
in $I$, with $q\in S^2K_i$ and $r$ a sum of other private squares, possible by Lemma 4. Both are killed by $l^2$. Pairing them by $T_1$ gives zero. The $p_i(b)G_i(h,z_i,z_i)$ and $p_i(b)G_i(q,z_i)$ terms cancel. The terms with $r$ vanish by (11) tested on a second private argument of another block. What remains is $R(h,b)=0$.

We have now obtained (11) with zero cross corrections for every block. For $q\in I_i^0$ we have $T_1(q,bx)=p_i(b)G_i(q,x)=0$ when $b\in U_i$. If $l$ is not proportional to $v_i$, take $b$ in the outside core with $l(b)\ne0$ and correct $b^2$ by other private squares to obtain $r\in I\cap S^2U_i$ with $l^2(r)\ne0$. Pairing with $q$ gives $R(q)=0$.

For $l=v_i$, translate for this one comparison to make $T_1(K_i,U_i,-,-)=0$. Restrict again to $J$, correcting with pairs in $S^2U_i$. This time the restrictions of $R$ on the correcting pairs are combinations of $v_i^2,G_i(z_i)$ as functionals of the original $J$ argument. Their pairings with $v_i^2$ extend by (7), as do the corrections to $T_1$. Consequently $v_i^2\tens R+R\tens v_i^2$ on the local $J$ extends. By Lemma 6(2) subtracting a tangent supported on this $W_i$ makes $R$ kill $I_i^0$. This subtraction leaves every cross correction zero. \fin

When $l$ is on the core we can take the last tangent adjustments to be $2la$ with $a$ supported on private spaces. Later we may absorb further adjustments on the core into a core quartic.

# 7. Reduction to the core

We now treat a quartic $T$ with $T(K_i U_i,I)=T(I_i^0,I)=0$ for all blocks. This includes the zero right side in (8), the remaining square case of Lemma 8, and its remaining tangent case with $T$ now denoting the adjusted $T_1$. If a tangent has been removed completely, its adjusted quartic just has zero right side. In these applications (11) holds for the part indexed by $F$ on the cross products.

**Lemma 9.** After translations the quartic has the form
$$
        T=\sum_i\left(\sigma_i T_i+4p_iG_i\right)+T_C ,
        \qquad p_i\in C^*,\quad T_C\in S^4 C^*.                      \tag{12}
$$
This also holds in the four-block models for the zero right side.

*Proof.* From $T(K_iU_i,I)=0$ we get (11) by symmetry, using the two scalar tests. Remove all $d_i$ as in Lemma 8. Extend each remaining $p_i$ on $U_i\cap C$ to $C$. Temporarily subtract $4p_i G_i$ for one block. This term kills $I_i^0\times I$ since a private factor in the first pair gives a private polar there after contraction by $p_i$. The difference kills $K_i U_i\times S^2 V$. Restrict it to $W_i$ using $z_i$. Given $q\in I_i^0$ and $b\in J$, correct $b$ by other private squares as in Section 6. That correction pairs to zero with $q$ since $q$ has a private factor. Hence the local restriction kills $I_i^0\times J$. On $J$ the quotient by $I_i^0$ has the two coordinates $v_i^2,G_i(z_i)$, by (6) or by dimensions. All their symmetric pairings are accounted for by $T_i,4v_iG_i,v_i^4$, using (7). Because $J^2=S^4W_i$ this determines the entire restricted quartic. The $v_i^4$ term is on the core and the translation by $v_i$ changes only the extension of $p_i$. This determines every entry having a $K_i$ input. The subtractions for different blocks have no mixed private entries. The remaining quartic is on the core. \fin

Take $v_1,\ldots,v_{d-1}$ as coordinates on $C$, so $v_d=-\sum_{i<d}v_i$. Write $A=\sum_i v_i\tens A_i$ by lifting its leading input with $A_d=0$. Thus $A_i$ for $i<d$ is the polar at the corresponding coordinate vector. For $q\in I$, let $r$ be its projection in $S^2 C$. Contraction with the private inputs vanishes. The sole relation on the $v_i$ gives a common parameter $\lambda$ with
$$
                  G_i(q,-)=(\lambda-A_i(r))v_i .                   \tag{13}
$$
Every $(\lambda,r)$ occurs, by correcting with private squares. The kernel of these coordinates on $I$ is generated by $K_iU_i$ and $I_i^0$. Indeed, after removing the core part and the cross products we can group the terms with a private factor according to their block. Zero local polars then say exactly that these groups belong to $I_i^0$. In particular a normal killing these relations is $b\lambda+Q_c(r)$.

Set $s_i=\sigma_i/\delta_i$, $\kappa_i=\delta_i^3/\mu_i$ and $M_i=p_i\tens v_i+v_i\tens p_i$. The mean terms in (7) are multiples of $v_i^4$ on the core. Absorbing them into $T'_C$, (12) gives
$$
 T(q,q)=\sum_i\left\{s_i(\lambda-A_i(r))^2+
                 2M_i(r)(\lambda-A_i(r))\right\}+T'_C(r,r).          \tag{14}
$$
We can translate all $p_i$ by a common core covector, adjusting $T_C$, and generally use $p_d=0$. Let $P$ be the matrix with rows $p_i$ for $i<d$. Write $s=(s_1,\ldots,s_{d-1})$ in the core coordinates. Then $A(s)=\sum_i s_i A_i$. If $\sum_i s_i=0$, $v_i(s)=s_i$ also for $i=d$.

For a symmetric pairing $B$ on $S^2 C$ put
$$
       \defect(B)_{ij,kl}=B_{ik,jl}-B_{il,jk}\quad (i<j,\ k<l).
$$
This is zero exactly for a four-form, by symmetry within and between the pairs. For $B=Q_c\tens Q_c$ it is the second compound, the matrix of two-row minors. Use $U\odot V=U\tens V+V\tens U$ for pairings, without a factor of one half. The defect of the part in (14) independent of $\lambda$ is
$$
           \defect\left(\sum_i s_i A_i\tens A_i
                                -\sum_i M_i\odot A_i\right).        \tag{15}
$$

**Lemma 10.** In (14), if $T|_{I\times I}=0$ then
$$
        \sum_i s_i=0,\qquad 2P=A(s)                               \tag{16}
$$
in the gauge $p_d=0$. The same holds for the smaller core. In the five-block square case $T(q,q)=Q_c(r)^2$ these equations still hold and $Q_c$ has rank at most one.

*Proof.* The $\lambda$ coefficients give $\sum s_i=0$ and $P+P^t=A(s)$. The value $P=A(s)/2$ gives zero defect in (15), a linear identity checked on a basis for each core in Section 15. The skew part of $P$ gives an injective map into symmetric matrices on $\Lambda^2 C$ of rank six, respectively three. This proves the zero case.

For the core square, write $Q_c=Q$ in this paragraph and the six skew entries as $B$. We must compare the second compound of $Q$ with an injective linear function of $B$. Multiply the entrywise equalities by each of the ten entries of $Q$. The linear space of solutions in the $220$ cubic monomials of $Q$ and the $60$ mixed entries $Q\tens B$ projects to dimension $14$ on the mixed coordinates. On this $14$-space impose the two-row minors of the $10$ by $6$ mixed matrix, now as linear equations on its symmetric square. The kernel has dimension $21$. On this kernel, in each of the six columns reshaped to a symmetric $4$ by $4$ matrix, every two-row minor is zero as a linear functional. These last containments are checked directly in Section 15. If $B\ne0$ some column is a nonzero scalar times $Q$. Its minors force the compound to be zero, contradicting injectivity. If $B=0$, the compound is already zero. \fin

Thus a genuine non-pure square in Lemma 8 must have $b\ne0$ in $b\lambda+Q_c$. A tangent left over from that lemma is on a core covector $l$ with right side $2l^2(r)(b\lambda+R_c(r))$ in (14). We return to those two cases after deriving a further necessary equation from the point identities.

# 8. Taking a limit of the point relations

We apply Sections 4–7 to a frame as in Lemma 3. We will also use the case of length $2n+2$ on any of the smaller spaces with its indicated cubic as reduction. In this section accents distinguish moving data when needed. For example $I(F')$ is over $\LL$, and $I=I(F)$ is over $\kF$.

## Normalization

Choose complements to the polar space in the space of quadrics and to the translations $4aF'$ in the space of quartics, using nonzero residue minors. First represent $Q$ modulo the polars using this complement, which is possible by (4). If a nonzero class has pure projective reduction, we can change the representative again and write it as
$$
                    Q=\rho(l^2+E),\qquad E=o(1).                    \tag{17}
$$
Here $l$ is bounded with nonzero reduction and $E$ is in a fixed subspace complementary at reduction to $F(V)+\bar l V^*$. To see this, divide the original quadric by a scalar giving nonzero reduction. In the residue field write that reduction as a square plus a polar. The derivative of the map
$$
                  (l,a,E)\longmapsto l^2+F'(a)+E
$$
in the chosen complement is invertible there since no nonzero polar has rank at most two. Apply the lifting fact of Section 3 and restore the scale. We call (17) the square chart.

Remove translations from $T-\rho^2 l^4$ in this chart and from $T$ in all other cases. Apply the scaling of Section 3. In the chart require the maximum size of $T-\rho^2 l^4$ and $\rho^2E$ to be one. Off the chart require the maximum size of $T$ and $Q\tens Q$ to be one. For length $2n+2$ or a zero class use $Q=0$. We handle a maximum identically zero below. In every case $T-Q\tens Q$ is bounded. Choose $D$ bounded as in (4). The reductions have the following forms.

* Off the chart one obtains the square test of (8), including the possibility of a zero right side. If $\bar Q\ne0$ its class is non-pure.
* In the chart take $T_1=\overline{T-\rho^2 l^4}$ and $R=\overline{\rho^2 E}$. These give the tangent test of (8), since $\rho^2 E\tens E$ is small. Here $R$ lies in the transverse complement. If $R\ne0$, then $\rho^2$ and $T$ are unbounded.
* When the right side is zero the surviving quartic is nonzero modulo translations by normalization.

The restriction of $\bar D$ is determined by (9) in the square case and by its coefficient of $\epsilon$ in the tangent case. Removing a tangent $2\bar l a$ together with $4\bar l^3a$ does not change this restriction since the latter pairing is $\bar l^2\odot(2\bar l a)$. Polar changes in the tangent coefficient have no effect on $\ker\bar l^2$ inside $I$. Translations of the limiting quartic may be implemented by bounded translations before reduction. We choose the full map $D$ bounded again if necessary. For example a translation by a bounded $a$ adds the bounded terms $a(x)y+a(y)x$ in (4), and a skew change kills any remaining ambiguity.

## The syzygy equations

For an exact subspace $J'\subset I(F')$ on which $Q=0$ define its linear syzygies as before. If $\sum q_j\tens x_j$ is one, evaluate its zero product on the rows and use (4) twice. For $J'=I(F')\cap\ker Q$ this gives
$$
       U=\sum_j (Dq_j)x_j\in J',\qquad
       D(U)+\sum_j c(q_j)x_j=0 .                                   \tag{18}
$$
Indeed the first substitution gives $X^2(U)+\sum c(q_j)X(x_j)=0$. The $Y,w$ components give the membership, and the $X$ component gives the equality.

For the square chart let $J_0=I\cap\ker\bar l^2$ be the reduction of $J'$. For a non-pure $\bar Q$ let $J_0=I\cap\ker\bar Q$. When $Q=0$ take $J_0=I$. The following rank allowances apply to (18).

**Lemma 11.** For this lemma use the five-block model, or the four-block model at minimal length. In the square chart the reductions of the exact linear syzygies have codimension at most one in the syzygies of $J_0$. For $\bar Q=b\lambda+Q_c$ with $b\ne0$ the allowance is at most four. When $J'=I(F')$ there is no loss. In all these cases $c$ on $J'$ is bounded. On the syzygies of $J_0$ the joint map
$$
      \left(U\bmod J_0,\quad \bar D(U)+\sum_j \bar c(q_j)x_j\right)    \tag{19}
$$
has rank at most the corresponding allowance. In (19) use $\bar D$ to form $U$.

*Proof.* The image of multiplication by the variables on $J'$ is contained in the hyperplane killed by $F'$. The codimension of the limiting syzygies is exactly the possible increase of multiplication rank over that at reduction. By Lemma 7 the annihilator of $J_0 V$ in the square chart has dimension two, and for $J_0=I$ it has dimension one. In the case $b\ne0$, the private squares together span $S^2 V/J_0$. They give every polar and also represent the common relation with $r=0,\lambda=1$ in (13). Thus every cubic reduces modulo $J_0 V$ to pure private cubics. In detail replace one pair by private squares, then a remaining product with a private factor by squares on its own block modulo $K_i U_i$ and $I_i^0$. This replacement on a single block is possible by Lemma 4. Only one cubic dimension per block remains by Lemma 5. This gives codimension at most five, hence the allowance four.

We give the boundedness argument explicitly. Suppose $c$ on $J'$ is unbounded. Divide (18) by its size, realized by an entry, and reduce. This gives a nonzero functional $c_0$ on $J_0$ for which $\sum c_0(q_j)x_j$ has rank at most the allowance on the syzygies.

In the square chart put $H_i=K_i\cap\ker\bar l$. In other cases take $H_i=K_i$. For $h\in H_i$ and $x\in U_i$, use
$$
                   (hx)\tens u-(hu)\tens x
$$
with $u$ varying in another private space. Both products lie in $J_0$. If $c_0(hx)\ne0$ the output has rank at least seven, impossible. For $q\in J_0\cap U_iV$ multiply by $h$ and regroup each term using a factor in $U_i$ paired with $h$. This gives a syzygy with contraction $c_0(q)h$. Thus $c_0$ vanishes on $J_0\cap U_iV$ for every $i$.

Let $E_i$ denote the image of $S^2 W_i^*$ in $I^*$. The preceding vanishing puts $c_0$ in each of their restrictions to $J_0$, by factoring through $S^2 W_i$. For the five-block model any three $E_i$ are in direct sum. Test a relation on $I_i^0$ first. Each summand then factors through the two local coordinates in (7), so in (13) it is a combination of $\lambda-A_i(r)$ and $v_i^2(r)$. For any three indices the three squares and two differences of the $A_i$ have rank five by Section 15. Hence the six functionals are independent. Even on a hyperplane of $I$ the intersection of the three restricted spaces is zero, since three lifts of the same nonzero functional would be independent yet contained in a space of dimension at most two.

For the four-block model only $J_0=I$ is needed. If a common functional has nonzero $\lambda$ coefficient, all the $A_i$ differ from one common matrix by multiples of $v_i^2$. If that happens $A$ is a sum of multiples of $v_i^3$, which would make the skew map in Lemma 10 zero. Indeed each $M_i\odot v_i^2$ is fully symmetric and the common matrix contributes nothing for a skew change since $\sum M_i=0$. This contradicts injectivity. With zero $\lambda$ coefficient the distinct square lines intersect trivially.

Thus in the block models $c$ is bounded. Reducing (18) on the actual syzygy subspace now proves (19). \fin

## Two qualifications to the normalization

If the maximum in the normalization was zero, we either have $Q=T=0$ or $Q=\rho l^2$, $T=\rho^2 l^4$ exactly, after translation and polar changes. In both cases take $D=0$ by (4). For $Q=0$ subtract any two row identities on $I(F')$. The difference of their row squares is a polar of $F'$, so it vanishes. Indeed the rank-three lower bound for nonzero polars lifts, by normalizing the index of a putative lower-rank polar and reducing. Thus the rows are proportional, contrary to independence. For exact $Q=\rho l^2\ne0$ in the square chart the contraction argument of Lemma 11 applies to any nonzero $c|_{J'}$, dividing by its actual size since $D=0$. Thus $c|_{J'}=0$ exactly. Every row square belongs to $F'(V)+\LL l^2$. The same rank argument makes all rows proportional to $l$, again impossible.

There is one other case. Off the square chart, $Q\ne0$ may reduce to zero. Its projective class then still has non-pure reduction. The next argument allows use of (19) on the full $I$ with rank allowance zero in this case.

**Lemma 12.** Suppose the normalized $Q$ is small, nonzero and off the square chart. One may choose $c$ bounded on $I(F')$ so that on all syzygies of $I$,
$$
         U\in I,\qquad \bar D(U)+\sum_j\bar c(q_j)x_j=0 .
$$

*Proof.* Write $\eta=|Q|$, using the complement to polars in the normalization. Let $H_0x$ be the $X$ coefficient of $w X(x)$ and $g(x)=[w^2 X(x)]$. The symmetry of $[w X(x)X(y)X(z)]$ says that
$$
             F'(H_0 x,y,z)+Q(x,D(yz))+g(x)Q(y,z)
$$
is symmetric. Shifting $w$ by a multiple of $1$ removes the scalar part of $H_0$ without changing $D,g,Q$. The defect map on a complement to scalars is injective at reduction by Lemma 7. Thus $|H_0|\le \eta\max(1,|g|)$. Put $M=\max(1,|X|)$. The trace of multiplication by $X(x)$ in the basis of (4) is
$$
             2\tr D(x,-)+g(x)=\sum_{\nu} X_\nu(x),
$$
where the sum is over rows without weights. The $X,Y$ diagonal blocks have equal trace by adjointness and the $1,S$ diagonal entries vanish. In particular $|g|\le M$.

All syzygies on $I$ lift by Lemma 7 and the dimension argument of Lemma 11. Repeating the substitution for (18) on $I(F')$ adds $\sum Q(q_j)H_0 x_j$ to the second equation. The $Y$ equation becomes $F'(U,-)+\sum Q(q_j)Q(x_j,-)=0$. We get
$$
                    |c|_{I(F')}\le\max(1,\eta^2 M).
$$
Otherwise divide the second equation by the larger size and apply the homogeneous contraction argument in Lemma 11 on $I$.

If $M>1$, take a row of size $M$. On $I(F')\cap\ker Q$ divide its quadratic identities by the square of an entry of size $M$. The linear and constant terms are then small. The normalized row reduces to a nonzero covector whose square kills the reduction of this subspace. The square would be a polar, or would represent the projective normal, both impossible. Thus $M=1$. The extra terms in the two equations are small, giving the conclusion. \fin

# 9. Constants and the case of zero right side

We now work over $\kF$ with the rank condition (19). Drop bars from the maps it uses. In the zero right side case use either $J_0=I$ or $J_0=I\cap\ker l^2$ for any $l$. In the non-pure case use $J_0=I\cap\ker(b\lambda+Q_c)$ with $b\ne0$. In the remaining tangent case use $J_0=I\cap\ker l^2$ with $l$ on the core. Center the translations as in (12). In particular $D$ vanishes on products of two different private spaces. For $q\in J_0$, projection of $Dq$ to the core will be denoted $D_Cq$.

**Lemma 13.** In these cases for $q\in J_0$ we have
$$
 \begin{split}
 v_i(D_C q)&=M_i(r)+s_i(\lambda-A_i(r)),\\
 c(q)&=E_i(q):=p_i^2(r)+\kappa_i s_i^2 v_i^2(r)-p_i(D_Cq)
                 \qquad\text{for every } i .
 \end{split} \tag{20}
$$
When the right side of the fourth-moment test is zero and $l$ has a private component, the assertion about $c$ will only be used, and is asserted, for a common relation $\Lambda$ specified in the proof.

*Proof.* Pair $q$ with arbitrary private squares of block $i$ in (9) using (12). The square term vanishes there since $q\in J_0$. In the tangent case $R(q)l^2$ vanishes on these private squares. Formula (6) applies to the projection of $q$ to $W_i$. Its $\tau_i$ coefficient is $(\lambda-A_i(r))/\delta_i$ and its constant coefficient is $\delta_i v_i^2(r)/\mu_i$. The latter pairs to zero with private squares. Injectivity of the restricted polar gives
$$
              \pi_i Dq=\sigma_i d_i(q)
                  +s_i(\lambda-A_i(r))z_i+2\pi_i q(p_i,-),           \tag{21}
$$
where $d_i$ denotes the private vector of (6). Indeed the translation term paired with two private arguments contributes only the contraction by $2q(p_i,-)$. This proves the leading equation of (20). In the zero case $\bar D$ on all of $I$ comes from $T$ alone, so (21) holds on all of $I$.

For each block evaluate polynomials by the map on linear forms
$$
          \varphi_i(x)=\sigma_i X_i(x)+p_i(x)1 .
$$
Equations (6) and (21) give
$$
                 \varphi_i(q)-\varphi_i(Dq)=E_i(q)1.                 \tag{22}
$$
For instance the constant from the local mean is $\sigma_i^2\delta_i v_i^2(r)/\mu_i=\kappa_i s_i^2 v_i^2(r)$. If $t$ has a private $K_i$ factor and lies in $I$, taking a sum of such terms if necessary, then on $J_0$ it has $D t\in K_i$ and $E_i(t)=0$. Here $I\cap K_iV$ is generated by the cross products $K_iU_i$ and $I_i^0$.

Suppose first $J_0$ contains all these private relations, as it does when any extra condition is only on $(\lambda,r)$. We claim $c(t)=0$ on them. For cross products of two private spaces, test (19) on $(hk)\tens u-(hu)\tens k$ with $u$ varying in a third private space. Then $U=0$, and if $c(hk)\ne0$ the output rank is at least seven. This also works when a square condition with private entries is present, provided $h\in\ker l$. For a general private relation $t=\sum h_a x_a$ with $h_a\in K_i$, use
$$
                 t\tens u-\sum_a (h_a u)\tens x_a
$$
for $u$ in another private space. Here $U=(Dt)u$ and its next reduction is zero, giving $c(t)=0$. In the case of a private $l$, use this argument for $t\in I_{K_i}\cap\ker l^2$, taking $u$ in that other space intersected with $\ker l$. The cross constants then vanish by interchanging the two private factors.

Take $q\in J_0$ and $h\in K_i$. Write
$$
                  qh=\sum_j t_j x_j,\qquad t_j\in I\cap K_i V .
$$
A linear choice in $h$ is possible. Replace every product $hx$ by squares in $K_i$ modulo the indicated relations, then do the same to the remaining factor paired with a private one. The cubic now in $S^3K_i$ is killed by $g_i$ since $F(q,h)=0$ and $F$ kills every removed term. Apply Lemma 5(1). This gives a syzygy for (19). Since the allowance is smaller than eight we may choose a nonzero $h$ giving zero in both components of (19). Thus
$$
        U=(Dq)h-\sum_j(Dt_j)x_j \in J_0\cap K_i V,\qquad
                       D(U)+c(q)h=0 .                              \tag{23}
$$
If $\sigma_i\ne0$, (22) applied to this identity and the original product gives
$\varphi_i(DU)=\varphi_i(U)=-E_i(q)\varphi_i(h)$. The map $\varphi_i$ is injective on $K_i$, proving the assertion.

If $\sigma_i=0$, (21) on a private relation gives $Dt=2t(p_i,-)$, since the other projections vanish and the last coordinate is zero. Contract the identity for $qh$ twice against $p_i$ and multiply by three. As $t_j(p_i,p_i)=0$ this yields $\sum p_i(x_j)Dt_j=p_i^2(r)h$. Consequently $DU=(p_i(D_C q)-p_i^2(r))h$ and (23) gives the same conclusion.

For a private $l$ and zero right side take $r_j\in S^2K_j$ with $G_j(r_j,-)=v_j$, and set $\Lambda=\sum r_j$. Adjust one $r_j$ by an element of $I_{K_j}$ to make $l^2(\Lambda)=0$. This is possible by the polar rank on a block where $l$ is nonzero. Then $r=0,\lambda=1$ in (13). Use $h\in K_i\cap\ker l$. For $j\ne i$ the terms $r_j h$ use only cross relations with $h$ as one input. For $r_i h$, both $g_i$ and $(l|_{K_i})^3$ vanish, so Lemma 5(1) permits just the private relations in $I_{K_i}\cap\ker l^2$. The constants needed above are zero, at least seven choices of $h$ remain in dimension, and (23) gives the claimed assertion for $\Lambda$. \fin

**Proposition 14.** The normalized zero right side is impossible. In particular there is no frame of length $2n+2$ whose output reduces to the full $F$, to any of the four-block restrictions of Section 6, or to a single $g_i$, with $n$ the dimension of the respective cubic.

*Proof.* For the single $g_i$, Lemma 5(2) leaves just translations, contradicting normalization. For the block models take the relation $\Lambda$ above. If there is no private square condition, use any lifts $r_j$ as specified there. By (20) we have $D_C\Lambda=s$ and $c(\Lambda)=-p_i(s)$ for every $i$. With $p_d=0$ and (16), this gives $A(s,s,-)=0$. The full core and each restricted core are smooth cubics, as checked by spanning the degree $\dim C+1$ part of the gradient ideal in Section 15. Thus $s=0$ and $P=0$. In (12) only $T_C$ is left. This too is zero since all $r$ occur in (13) and the right side vanishes. \fin

We can henceforth assume that the rows in Lemma 3 are distinct. If two agree, combine their weights and discard zero weights. The output is still concise and (3) holds. The smaller length must be at least $2n+2$ by isotropy, and equality was just excluded.

# 10. The non-pure square

Suppose $T(q,q)=(b\lambda+Q_c(r))^2$ with $b\ne0$. By scaling using a unit we take $b=1$. Here $s_d=1-\sum_{i<d}s_i$, by (14). That equation also gives
$$
 \begin{split}
      Q_c&=P+P^t-A(s),\\
 \defect\left(\sum_i s_i A_i\tens A_i
             -\sum_i M_i\odot A_i-Q_c\tens Q_c\right)&=0.
 \end{split} \tag{24}
$$
In (20) all $r$ occur with $\lambda=-Q_c(r)$. Thus as forms in $r$,
$$
 D_j=M_j-s_j A_j-s_j Q_c\quad(j<d),\qquad
 p_i^2+\kappa_i s_i^2 v_i^2-\sum_{j<d}p_{ij}D_j
                         =\kappa_d s_d^2 v_d^2 \quad (i<d).         \tag{25}
$$
Here $D_j=v_j(D_C q)$ as a functional of $r$. Write $u_i=(P s)_i$ to replace the coefficients of $Q_c$ in the last equations. With $u=Ps$ the system (24)–(25) is quadratic in $24$ affine variables.

**Lemma 15.** In the residue field (24)–(25) force precisely one of the five $s_i$ to equal one and all others to equal zero.

*Proof.* Introduce a homogenizing variable $h$ to stand for one and put $s_d=h-\sum_{i<d}s_i$. In (24) multiply the two sums inside the defect by $h$, retaining the square of $Q_c$ as written. In (25) write $u h=Ps$ and replace $-\sum p_{ij}D_j$ by
$-\sum p_{ij}(M_j-s_j A_j)+u_i Q_c$. The span has dimension $64$ in the $325$ quadratic monomials.

Multiply the relations to degree three. Take the intersection with the quadrics times $h$ and divide by $h$. Repeat, then use degree four with $h^2$ in place of $h$. These operations retain necessary conditions at $h=1$. The successive dimensions at degree two are
$$
                64,\ 111,\ 139,\ 140,\ 145,\ 207,\ 260,\ 260.
$$
Section 15 checks that the final degree-four span contains
$(s_i^2-s_i h)^2$ for all five indices, including the dependent one. Thus each $s_i$ is zero or one over the field. Their sum is one and $p>5$. \fin

## The remaining length

We will need a fact about active blocks, those with $\sigma_i\ne0$. Suppose the moment functional on the private variables of a block satisfies the local equations of Lemma 5(3), also multiplied by arbitrary polynomials. Suppose its second moment is zero and its third is $g_i$. On the function algebra of that lemma the mass at each nonzero point $\sigma_i K_\nu$ is then exactly $\omega_\nu/\sigma_i^3$, where $\omega_\nu$ is the original local weight. Indeed the second moment forces the weights proportional to the original ones and the third fixes the scalar. All these masses are nonzero.

**Proposition 16.** The case $b\ne0$ of the square test cannot arise from a frame.

*Proof.* With $J_0=I\cap\ker(\lambda+Q_c)$ we have
$$
                           J_0 S^2V=S^4 V .
$$
As in Lemma 11, replace any pair by private squares. Products between different blocks vanish modulo the ideal. The remaining private fourth powers vanish by Lemma 5. This spanning persists for $J'$ in (18), using a unit minor. On the exact rows, $X^2(q)=X(Dq)+c(q)$ for $q\in J'$ with bounded coefficients. Reduction of degree-four factors by these identities lowers degree. Therefore all ordinary weighted moments of fixed degree are bounded, starting with the moments through degree three. Their reductions define a functional $\phi$ on $\Sym(V)$ over $\kF$. Each relation
$$
                        q=Dq+c(q),\qquad q\in J_0,                  \tag{26}
$$
holds against every polynomial under $\phi$, by lifting it to the exact subspace.

Quotient by the kernel of the full pairing $\phi(ab)$. This is an ideal by associativity. The resulting algebra has a nondegenerate pairing and dimension at most 91, since every minor of order $92$ vanishes on the original row pairing and hence on reduction. Equation (26) holds in this algebra. In particular different private spaces multiply to zero, and on $I_{K_i}$ we have $q=\sigma_i d_i(q)$ by (20)–(21).

By Lemma 15 one block is active. Its $18$ nonzero points supply $18$ distinct nonzero orthogonal idempotents by the mass calculation. Their span is nondegenerate since their masses are nonzero. The variables of the four inactive spaces kill those idempotents, which are represented by polynomials in the active variables with zero constant term. In the nondegenerate perpendicular of dimension at most $73$ the products from the four inactive private squares span at least $36$ dimensions. Indeed pairing with the linear variables gives the four spaces $W_j^*$, in direct sum since the four remaining $v_j$ are independent. The products are mutually isotropic by cross vanishing and the graded fourth-degree vanishing on each inactive space. A product of three variables with nonzero $\phi$-value on any inactive block is also isotropic and orthogonal to them by the same relations. It is independent because $\phi$ vanishes on the squares. This gives an isotropic space of dimension at least $37$ in dimension at most $73$, impossible. \fin

# 11. The tangent directions

We are left with (17), $R\ne0$ transverse, and $l$ on the core by Lemma 8. We use $l$ also for its reduction. After the adjustments there, (14) has right side $2l^2(r)(b\lambda+R_c(r))$. In particular
$$
          \sum s_i=0,\qquad 2P=A(s)+B+b\, l\tens l                 \tag{27}
$$
for a skew matrix $B$, in the gauge $p_5=0$. For $q\in J_0$ the conditions are $l^2(r)=0$ and arbitrary $\lambda$. Taking coefficients of $\lambda$ in the differences $E_i-E_5$ gives $Ps=0$. For the remaining terms put
$$
       D_j^0=M_j-s_j A_j,\qquad
       E_i^0=p_i^2+\kappa_i s_i^2 v_i^2-\sum_{j<5}p_{ij}D_j^0 .
$$
Then $E_i^0-E_5^0$ is proportional to $l^2$. Equivalently wedging its leading index by $l$ gives zero, since the matrix is symmetric.

**Lemma 17.** Up to translations and rescaling there are only the following possibilities for the tangent data.

* $l=v_i$ for one $i$, all $s_j=0$, all $p_j=0$ except $p_i=\gamma v_i$ with $\gamma\ne0$.
* $l=L$, all $\sigma_i=1$, $b=-3$ and $p_i=y_i-y_5$.

In both cases the adjusted extra functional is nonzero on the common relation $\Lambda$, where it has value $b\ne0$ with the chosen scaling.

*Proof.* If $B=b=0$, $Ps=0$ and core smoothness force $s=0$ by (27). Only a core quartic remains. Its pairing on all core pairs is $l^2\odot R_c$. Symmetry forces $R_c$ to vanish on $(\ker l)^2$ by exchanging $(z,z,h,k)$ with $(z,h,z,k)$ for $l(z)=1$, $l(h)=l(k)=0$. Thus $R_c\in l C^*$, which would mean the original $R$ was tangent modulo polars. This is impossible by transversality.

Apply (15). The defect of $l^2\odot R_c$ dies after wedging one of its two alternating index pairs by $l$. The canonical part in (27) already has zero defect. Hence a $24$ by $7$ matrix annihilates $(B,b)$, using six independent entries for $B$. Its columns are obtained by applying
$$
 P_0\ \longmapsto\
   (l\wedge -)\,\defect\left(\sum_{i<5}
       ((P_0)_i\tens v_i+v_i\tens(P_0)_i)\odot A_i\right)             \tag{28}
$$
to the six skew basis matrices and to $l\tens l$. Here the wedge sends $\Lambda^2 C^*$ to $\Lambda^3 C^*$ in one index and the other index has dimension six. The uniform factor $1/2$ has no effect.

In the original polynomial basis write $l=(x_0,x_1,x_2,x_3)$. The six linear and one cubic columns have maximal minors of degree nine. Section 15 checks that they span the degree-nine part of the cube of the ideal
$$
              (x_0x_2-x_1^2,\ x_0x_3-x_1x_2,\ x_1x_3-x_2^2).
$$
Consequently all three quadrics vanish. For example each cube of a generator times any $x_j^3$ vanishes. Thus projectively $l=l(t)=(1,t,t^2,t^3)$ or $l=L=(0,0,0,1)$. The same calculations check that on the entire curve the last column vanishes and the skew kernel is spanned by
$l\tens l'-l'\tens l$, where the derivative is taken in a local parameter. At infinity use $l'=(0,0,1,0)$. In the $v$ basis we now have
$$
       2P=A(s)+u(l\tens l'-l'\tens l)+b\,l\tens l.                 \tag{29}
$$

At finite $t$ substitute (29) into $Ps=0$ and $l\wedge(E_i^0-E_5^0)=0$ on one index for $i<5$. These are $4+96$ homogeneous quadratics in the six entries
$\xi=(s_1,\ldots,s_4,u,b)$. Assign weights $(0,0,0,0,4,6)$ to them, using additive weight $w$ on monomials. The skew term has degree at most four in $t$ by cancellation. For monomial $\xi^\alpha$ the coefficient degree in $t$ is at most $w(\alpha)+e$, with $e=0$ on the four equations and $e=3$ on the remaining ones. Multiply each equation by every $\xi^\beta t^j$ with $|\beta|=2$ and $0\le j\le3+w(\beta)-e$. The columns are $\xi^\alpha t^j$ with $|\alpha|=4$ and $0\le j\le3+w(\alpha)$.

The resulting $9352$ by $1344$ matrix has nullity $36$. Its row span contains each $s_i^4$ and $u^4$ with no $t$ factor. Hence $s=u=0$. The coefficients of $b^2$ in the equations have monic gcd $\prod_{i=1}^5(t-a_i)$ in the residue field. Thus $l$ is proportional to one of the $v_i$. Normalize to $l=v_i$. For $i<5$ we get $p_i=(b/2)v_i$ as the sole nonzero row. For $i=5$ all four rows are $-(b/2)v_5$, and a common translation isolates the fifth row. We get $\gamma=b/2$ in either case.

At infinity multiply just by all degree-two monomials in $\xi$. The $126$ columns have a one-dimensional nullspace. The vector
$$
          \xi=(1/\delta_1,\ldots,1/\delta_4,0,-3)
$$
satisfies the equations and is nonzero. Its fourth-power vector therefore determines the only projective solution, by comparing the entries $\xi_j^4,\xi_j^3\xi_i$ for a nonzero $\xi_j$. The calculations also check $s_5=1/\delta_5$, $L(s)=1$ and the asserted $p_i$ in (29). We may rescale the whole leading equation to use this vector, by multiplying the rows by a unit and rescaling the weights as in Section 3. In both cases $R(\Lambda)=b$ by (13) after adjustment. Subtracting a tangent does not change this value since $\Lambda$ uses only private squares. \fin

# 12. Transverse coordinates and the direction at infinity

In both cases of Lemma 17 we still have the exact expression (17) with $\rho^2$ unbounded. Use $l$ for its bounded varying covector, choosing its representative so that its reduction has the normalization in that lemma. Denote the limiting hyperplane $\ker\bar l$ by $J$. This notation for a hyperplane replaces the local quadratic space of Section 4. Choose a basis of $\ker l$ reducing to a basis of $J$, and a bounded vector $z$ with $l(z)=1$ reducing to a fixed core vector. Write $h$ for the list of transverse row coordinates and $Z=X(z)$ for the remaining one. Thus $h$ consists of $m=n-1=43$ columns. We can take the values of $Z$ pairwise distinct by perturbing $z$ by small vectors in $\ker l$. For a distinct row pair its difference either has nonzero constant value on $l(z)=1$ or gives a proper affine hyperplane to avoid. The small lifts are Zariski dense in that affine space.

Let
$$
           \mathcal E=I\cap S^2J,\qquad
           \mathcal E_0=\mathcal E\cap\ker R .
$$
The restriction of the original $R$ to $\mathcal E$ is unchanged by the tangent and polar adjustments in (8). In particular $R(\Lambda)=b\ne0$.

**Lemma 18.** In the two remaining cases the following reductions are available.

1. There is an exact space of leading quadrics on $h$ alone reducing to $\mathcal E_0$, with their evaluations on the rows linear in $1,h,Z$ with bounded coefficients. The space satisfies $\mathcal E_0 S^2J=S^4J$.
2. For each transverse basis coordinate there is a relation $Z h_a=\psi_a(h)+$ a bounded linear combination of $1,h,Z$, with $\psi_a$ a bounded homogeneous quadratic. In the residue field $F(\bar\psi_a,-)=F(\bar z,h_a,-)$ where a basis symbol also denotes its corresponding input vector.
3. Every weighted moment of fixed degree in $h$ is bounded, as are those with one additional factor $Z$.

*Proof.* On $S^2(\ker l)$ the exact conditions for $J'=I(F')\cap\ker Q$ can be written as $F'(q,-)=0$ and $\rho^2 E(q)=0$, with bounded coefficients. Their reductions have full row rank since the private squares map onto $V^*$ and the remaining functional is nonzero on $\Lambda$. The actual linear and constant terms in (4) are bounded by Lemma 11. This proves the lifting assertion. Every quadratic on $J$ can be matched by private squares under these two maps, correcting the last value by $\Lambda$. Cross products between private spaces, and all $I_{K_i}$, are in $\mathcal E_0$. Thus in degree four the same reductions as in Proposition 16 prove the spanning assertion.

On $z h_a$ the $l^2$ term still vanishes. Use the same surjectivity to subtract a quadratic $\psi_a$ in the transverse variables. Apply (4). In this step the unadjusted $\overline{\rho^2 E}$ can differ from the adjusted extra functional in (14) on $z h_a$. This only changes the chosen quadratic lift.

Finally the quartic spanning in part 1 persists over $\OO$ by a unit minor. Reduce transverse products of degree $j\ge4$ to bounded combinations of transverse products of degrees at most $j-1$ and terms $Z$ times products of degree $j-2$. Part 2 removes $Z$ successively, lowering its accompanying degree and using transverse terms of degree at most $j-1$. We have $[Z]=0$ and bounded transverse moments through degree three. Induction proves part 3. \fin

**Proposition 19.** The direction $l=L$ is impossible.

*Proof.* For any individual row put $B=\max(1,|h|)$ and $N=\max(1,|Z|)$. From the quartic reductions $B^4\le B^2\max(B,N)$. If $B>1$ this gives $B^2\le N$. But the $Zh_a$ relations give $NB\le\max(B^2,N)$ when $N>1$, a contradiction. Thus all transverse row values are bounded.

In the reduced transverse moment functional consider just the private variables. By Lemma 18 the relations from $\mathcal E_0$ hold against all polynomial multipliers in the transverse variables with the linear and constant terms given by (20)–(21) on the right. Indeed errors with small coefficients, even multiplying $Z$, disappear by part 3. In particular the private equations of Lemma 5 hold at all five blocks with $\sigma_i=1$, and products between different private spaces vanish. The functional on private polynomials therefore factors through the function algebra on the $90$ nonzero points in separate blocks and the origin. To see this directly, modulo the cross products every polynomial is a constant plus a sum of separate polynomials with zero constant term. Its values on each block together with zero determine each summand in the corresponding local quotient.

The nonzero points all have their original weights by the argument preceding Proposition 16. Their combined mass is $-\mu_0$, so the origin has mass $\mu_0\ne0$ as the total mass is zero. All 91 of these locations must occur among the reductions of the actual private coordinates. If a location were absent, choose for each actual row an affine linear polynomial over $\OO$ zero on its private coordinates and nonzero on reduction at that location. Their product is zero on the actual rows. Multiply by a lift of the indicator of the missing location on the 91-point support and reduce the moment, a contradiction.

Thus the private reductions are all distinct. Interpolation on them gives a square evaluation matrix invertible on reduction. The bounded moments and the nonzero limiting masses imply all weights are bounded with nonzero reduction. If $Z$ is unbounded at a row, dividing every $Z h_a$ relation by $Z$ forces each reduced coordinate to equal the reduced coefficient of $Z$ on its right. This is the same transverse location for every such row, so at most one can have unbounded $Z$. Since $[Z]=0$ and all weights are units there is none. The fourth moment $T$ is then bounded, contradicting the unbounded $\rho^2 l^4$ in its normalization. \fin

# 13. Separation at a finite label

Fix a finite alternative of Lemma 17 with $\bar l=v_i$. Center the translations so $p_i=\gamma v_i$ and all other $p_j=0$. Then $J=K_i\oplus V_0$, where $V_0$ consists of the other private spaces and $\ker v_i$ in the core. We have
$$
           F|_J=g_i+F_0,\qquad F(\bar z,K_i,V_0)=0,
$$
where $F_0$ is the four-block model of dimension $35$. Choose the transverse basis respecting this splitting on reduction. Give the private $i$ coordinates the value $d_a=\gamma$ and the $V_0$ coordinates $d_a=0$.

On $J_0=I\cap\ker v_i^2$, (20)–(21) imply $D_C q=0$, $c(q)=0$ and
$$
               Dq=2\gamma\,\pr_{K_i} q(v_i,-).
$$
Thus $D$ vanishes on $\mathcal E$ and $D(\bar z h_a-\bar\psi_a)=d_a h_a$. The linear and constant terms for the exact relations in Lemma 18(1) are small. We obtain
$$
       Z h_a=\psi_a(h)+d_a h_a+o(1)\cdot(1,h,Z),                    \tag{30}
$$
lifting the $d_a$ by any bounded representatives. In addition to Lemma 18, the ordinary transverse moments of degrees at least four reduce to zero by its proof. Every element of $\mathcal E$ lifts to a relation with small linear and constant terms if we allow a small coefficient on $Z^2$ and small changes to its quadratic coefficients. This follows because $J'$ reduces to $I\cap\ker v_i^2$ on the full variable space, and $D,c$ vanish on $\mathcal E$.

## A rational function of one variable

Give $\LL(t)$ the Gauss valuation. The size of a polynomial is the maximum size of its coefficients, and the size of a quotient is the quotient of the sizes. Multiplicativity follows by normalizing each polynomial to have nonzero reduction. The residue field is $\kF(t)$. Define
$$
       m_t(P)=\left[\frac{P}{t-Z}\right],\qquad M=m_t(1),\qquad
       m_t(ZP)=t m_t(P)-[P].
$$
The row values of $Z$ are distinct with nonzero weights, so these are simple poles of $M$. Define $B$ on each of the two summands of $J$ by restricting $F(\bar z,-,-)$, with restrictions $B_i,B_0$ extended by zero across the splitting. We use symmetric moment arrays. The notation for rational functions below refers to identities in $\kF(t)$.

**Lemma 20.** The function $M$ is unbounded in the Gauss valuation. With
$$
          c(t)=m_t(h)/M,\qquad C_j(t)=m_t((h-c(t))^j)
$$
we have $c(t)=o(1)$ and $C_j$ bounded for all fixed $j\ge2$, with
$$
 \begin{split}
      \bar C_3&=\frac{g_i}{t-\gamma}+\frac{F_0}{t},\\
      \bar C_2&=\frac{B_i}{(t-\gamma)^2}+\frac{B_0}{t^2},
                     \qquad \bar C_j=0\quad(j\ge4).
 \end{split} \tag{31}
$$

*Proof.* First use uncentered moments $m_j=m_t(h^j)$. The quartic reductions by $\mathcal E_0$ express $m_4$ in terms of $m_2,m_3$ and bounded ordinary moments, all with small coefficients. Indeed the only extra factor $Z$ is paired with two transverse variables and is removed by the resolvent identity. For $j=3,2,1$ use (30) on a distinguished factor $h_a$ with $P$ the other $j-1$ factors. This gives
$$
 (t-d_a)m_t(h_aP)=m_t(\psi_a P)+[h_aP]
                    +o(1)\cdot(m_j,m_{j-1},[P]),                   \tag{32}
$$
where $m_0=M$. For each monomial choose one distinguished factor. In descending degree these equations and the quartic reductions give a square system for $m_4,m_3,m_2,m_1$ with triangular invertible reduction.

If $M$ is bounded, so are these moments. The fourth reduces to zero and the third reduces to the expression in (31) by $F|_J=g_i+F_0$. For the second, the term with $\psi_a$ is obtained by inserting $\bar\psi_a$ in this third moment. On a last argument in either block this gives $F(\bar z,h_a,-)$ divided by the denominator of that block, since $F(\bar\psi_a,-)=F(\bar z,h_a,-)$. The mixed entries vanish. Division by $t-d_a$ now gives precisely the claimed second moment in (31). But apply the lifted relation for $\Lambda\in\mathcal E$ in the resolvent. The small coefficient on $Z^2$ is harmless since $m_t(Z^2)=t^2 M$ by the lower moments, and the mixed terms are bounded as well. Thus $\bar m_2(\Lambda)=0$. On the other hand $F(\bar z,r_j)=v_j(\bar z)$, $v_i(\bar z)=1$ and $\sum v_j(\bar z)=0$, giving
$$
              \bar m_2(\Lambda)=\frac1{(t-\gamma)^2}-\frac1{t^2}
                        \ne0 .
$$
This proves unboundedness.

Divide the same system by $M$. Its right side now reduces to zero, so $m_j/M$ is small for $1\le j\le4$. In particular $c(t)$ is small. Translate the exact equations by writing $h=(h-c)+c$. The relations with leading quadrics lifting $\mathcal E_0$ have small coefficients on all lower terms, including $Z$. Therefore the quartic reductions on centered variables still have small coefficients, and every $Z$ in them occurs with two centered factors. After the same translation (30) retains its form with centered variables and small errors, including the term $-c_a Z$. Use (32) only for $j=3,2$. Constant terms now multiply either $C_2$ or $C_1=0$. The ordinary moments appearing as corrections remain bounded with unchanged reduction. No $C_0=M$ occurs in this system. Thus the invertible triangular reduction gives boundedness and (31) through degree four. For higher degrees replace four factors using the same quartic reductions. The remaining centered degrees are lower and at least two, and bounded ordinary moments again handle any $Z$ correction. This proves the assertion by induction. \fin

## Counting zeros

**Lemma 21.** The numerator of $M$ has exactly $2k$ roots reducing to $\gamma$ and exactly $2\dim V_0$ roots reducing to zero, counted with multiplicity. These are all its roots of bounded size.

*Proof.* Use $M=N/D_Z$ with $D_Z=\prod_\nu(t-Z_\nu)$ over all rows. The expansion at infinity and (3) give $\deg N\le r-4$ with coefficient of degree $r-4$ equal to $[Z^3]$, which is bounded. Since $D_Z$ is monic and $M$ unbounded, $N$ has unbounded size. Normalize $N$ by dividing by an entry of largest size. Its reduction has degree at most $r-5=86=2m$. This counts its bounded roots after reduction. Indeed in the linear factorization each unbounded root contributes only a constant to the reduction after normalizing the factor.

Choose $m$ quadratic monomials or linear combinations $Y$ on the transverse variables pairing dually to them by the two concise cubics in their respective summands. Use bounded lifts. Form the matrix with entries $m_t(fg)$ for $f,g$ in $1,h,Y$. Its determinant divided by $M$ has denominator dividing $N$. To see this, each simple pole contributes a rank-one matrix, so a determinant expansion has at most one pole factor at each row. The determinant is a polynomial divided by $D_Z$.

Translating $h$ by $-c(t)$ and applying the same substitution to $Y$ has determinant one on this basis. Take the Schur complement of $M$. Its block on the linear coordinates is $C_2$. The off-diagonal blocks are given by $C_3$, and the quadratic block comes from $C_4$ and products of $C_2$ divided by $M$, hence reduces to zero. By (31) the determinant of this complement reduces to
$$
                    (-1)^m(t-\gamma)^{-2k}t^{-2\dim V_0}.
$$
It equals the original determinant divided by $M$. Multiplying by the normalized $N$ gives a bounded polynomial. Thus the reduced normalized $N$ contains both required factors. They already account for degree $2m$, proving the counts. \fin

# 14. Extracting shorter frames

For $a=\gamma$ or $0$, let $u$ be the dimension of its summand ($k$ or $\dim V_0$) and $G$ its cubic ($g_i$ or $F_0$). Let $n_a$ be the number of poles of $M$ reducing to $a$. We will count the minimum number of rows required to account for the $2u$ zeros of Lemma 21.

We need a residue fact valid in our valuation. If $f\in\LL(t)$ is bounded in the Gauss valuation, the sum of its ordinary rational-function residues at all poles reducing to $a$ belongs to $\OO$, with reduction $\res_a\bar f$. The proper partial fraction component at just these poles is bounded and is small if $f$ is small. Indeed write $f=P/Q$ with both integral and $\bar Q\ne0$. Factor $Q=Q_a Q'$ with $Q_a$ the monic product of factors for roots reducing to $a$. Then $Q'$ is integral and its reduction is prime to $\bar Q_a=(t-a)^{\deg Q_a}$. In $\OO[t]/Q_a$, multiplication by $Q'$ is invertible by its residue determinant. Represent $P/Q'$ there by $U$ of degree below $\deg Q_a$. The local proper part is $U/Q_a$ and the residue sum is the coefficient of degree $\deg Q_a-1$ of $U$, by expansion at infinity. Reduction gives the assertion, also for multiple zeros. For an empty group the sum is zero.

**Lemma 22.** If $n_a\le 2u+2$, then there is a frame of length $2u+2$ whose output reduces to $G$.

*Proof.* Form a rational function $M_a$ with the $2u$ numerator zeros reducing to $a$ and the $n_a$ poles reducing to $a$, keeping multiplicities. Add $2u+2-n_a$ distinct simple poles at bounded points with residues in the field $\kF$ different from $a$, avoiding all existing poles and zeros. These extra poles will only adjust the degree at infinity. Choose the multiplicative scalar of $M_a$ so that
$$
                       W=M_a/M,\qquad \bar W(a)=1 .
$$
This is possible since $W$ has neither zeros nor poles reducing to $a$. Explicitly normalize the remaining linear factors separately, so that $W$ has size one and nonzero finite reduction at $a$, and scale by a unit.

Restrict $c(t)$ and the centered moments in Lemma 20 to the selected summand. Write $c_a$ for the local proper part of $c$ at poles reducing to $a$. It is small. Its possible poles come only from those $2u$ numerator roots, with order bounded by their multiplicities, as follows from $c=m_t(h)/M$. Thus $M_a c_a$ has no poles there. Put $c_{\rm out}=c-c_a$, regular above $a$.

Take an affine polynomial $r_0(t)$ with bounded coefficients such that
$$
        \bar r_0(a)=1,\qquad (\bar W\bar r_0^2)'(a)=0 .
$$
The derivative can be chosen to be $-\bar W'(a)/2$. At each pole $z'$ of $M_a$ take the weight $\res_{z'}M_a$ and the point $r_0(z')c_a(z')$. These $2u+2$ weights are nonzero. The zeroth and first moments are zero, since $M_a$ and $M_a r_0 c_a$ have no other finite poles and decay at least as $t^{-2}$ at infinity.

For $j\ge2$, polarization or evaluation on one linear direction suffices. The $j$th moment of this list is exactly the sum of residues above $a$ of
$$
        W r_0^j \sum_{q=2}^j {j\choose q}c_a^{j-q} C_q .             \tag{33}
$$
Indeed, add $M_a r_0^j c_a^j$ to (33). By $C_1=0$ the result is
$$
                    W r_0^j m_t\big((h-c_{\rm out})^j\big).
$$
Above $a$ it can have poles only at the actual row poles. At such a pole $Z_\nu$ we have $c(Z_\nu)=h_\nu$ by division of the two simple principal parts. The residue is therefore the prescribed weighted power there. The added term has zero sum of all finite residues by its decay at infinity, and outside this group its only possible poles are the extra poles, with precisely their prescribed contributions. This proves (33).

Equation (33) is bounded in Gauss size by Lemma 20. Its residue sum is bounded by the residue fact. For $j=2$ its reduced residue is zero by the derivative condition and the double pole in (31). For $j=3$ only $C_3$ contributes on reduction and the resulting moment reduces to $G$. Every fixed higher moment is bounded. Only degrees up to nine are needed below.

It remains to make the small second moment exactly zero. Denote the linear columns of the list by $x_1,\ldots,x_u$. Choose $u$ quadratic columns pairing dually with the linear ones on reduction by concision of $G$. Choose also a cubic column with unit mean. Make the quadratic columns have zero mean by subtracting small multiples of this cubic column. The Gram matrix of the linear and adjusted quadratic columns is bounded, with invertible cross block on reduction and small upper left block. It has the same nonsingular reduction as the matrix obtained by setting that upper left block to zero. By the congruence argument of Lemma 3, a change reducing to the identity achieves the latter matrix. Use the resulting linear columns. They still have mean zero and their third moments have unchanged reduction by boundedness through degree nine. Independence together with $1$ follows from concision as in Section 3. This gives the asserted frame. \fin

## Conclusion of Theorem 1

Proposition 14 excludes both shorter frames of Lemma 22. Thus at the two centers we need at least
$$
            (2\cdot8+3)+(2\cdot35+3)=92
$$
distinct rows in total, whereas the frame has only 91. This excludes the finite directions in Lemma 17. Proposition 19 excluded the direction at infinity. By Propositions 14 and 16 and the reductions of Sections 6–8, no frame in Lemma 3 is possible. Therefore $\sBR(H)>91$ over $\C$. Section 2 gives both border-rank values over $\C$. The upper constructions are real as well, and any real approximation is a complex one. This completes the proof of Theorem 1. \fin

# 15. Finite calculations

The arithmetic starts only from the integers in Section 2. All ranks and containments in this section are over $\mathbb F_{1009}$ unless specified otherwise. They are used over its extensions by linear algebra. We make no inference of affine infeasibility in characteristic zero from infeasibility modulo a prime. Lemma 3 explains why it suffices to test equations in the residue field after the normalizations and reductions of Sections 6–11.

**Computational result 23.** For the specified rows, the rational moment assertions of Lemma 2 and the linear tests in Lemmas 4–6, 10–11, 15 and 17 hold, with the ranks, containments and identities given below.

## How to verify

In the archive enter the directory \texttt{verify} and run

~~~sh
python3 check.py
python3 stress.py
~~~

The test environment was Python 3.12.13, NumPy 2.5.5 and python-flint 0.9.0 on an Apple M5 Max. Allow several minutes and several GB of free memory. The run logs give the timings. The final lines are

~~~text
All rational and residue-field assertions in the first calculation hold.
Independent calculations and stress assertions hold.
~~~

The scripts require assertions. Both use FLINT for finite matrix arithmetic. The implementations differ in their construction of the matrices and their elimination tests. The checks use integer arithmetic, rational matrices and finite-field operations. In the array contractions between modular reductions the factors are reduced residues or the displayed short sums. For example the contraction on the local cubic probes uses at most $1000$ products of four residues per entry, within signed $64$-bit arithmetic. The signed $16$-bit arrays are used only to store reduced coefficients before elimination.

The rational construction in \texttt{data.py} reflects columns and checks the two Gram matrices, the squared norm of the label and the span of the affine columns. The reconstruction in \texttt{rebuild.py} multiplies full rational reflection matrices, generates $y$ recursively and reverses the order of the private coordinates and the blocks. Both use the same integer vectors in \texttt{rows.txt}. The parameters $r_i$ reduce to square roots of $1,2,3,4,5$ in the indicated order of Section 2. The initial diagonal entries $45600,1026$ reduce to $195,17$.

## The private spaces

Use ordinary monomial bases $e_{i_1}\cdots e_{i_s}$ with weakly increasing indices in a symmetric power. A functional on these monomials uses the corresponding multilinear entries without multinomial factors. Products of polynomials are expanded with multiplicities. For the local tests one may drop the nonzero scalar on the weights and rescale the last coordinate to use the base table. All tested dimensions and containments are invariant under this rescaling. For instance $J,I_K$ and $vW^*+\kF G(z)$ transform by the induced linear changes.

The two local files are \texttt{block.py} and \texttt{second\_local.py}. Table 3 gives the calculations used in Sections 4–5. For the polar minors one computation expands determinants in monomials. The other evaluates the minors at $165$ directions, the sums of three basis vectors with repetitions, and checks full rank. For (5) both form the alternating defect and compute its annihilator. For Proposition 25 the map on $8$ by $9$ arrays with $120$ output coordinates has rank $72$. The two methods use the trilinear coefficients of $3G_i(Uh,h,h)$ and evaluation of $G_i(Uh,h,h)$ at the sums of three private basis vectors with repetitions. The maps with polynomial coefficients are obtained by multiplying each source row by every monomial of the indicated degree.

\begin{center}\small
\begin{tabular}{@{}lr@{}}
\toprule
Map or test & Rank\\ \midrule
Private row squares, with all $18$ rows distinct and nonzero & $17$\\
Restricted polar, then span of its three-row minors & $9,\ 165$\\
Alternating defect on $K\to W$ & $71$\\
$\mathcal B$ contraction at coefficient degrees two and three & $960,\ 2640$\\
$\mathcal R$ contraction at coefficient degree two & $3960$\\
Products $I_K^2$ and $(\ker g)^2$ on $K$ & $321,\ 322$\\
$JW,\ J^2$ on $W$ & $165,\ 495$\\
Linear multiples of linear syzygies of $J$ & $1169$\\
Tangency equations at $v^2$ on $J^*$ & $27$\\
Products of $N=\ker(S^2J\to S^4W)$ by $J$ & $6108$\\
Cubic measurements of Lemma 6 & $28$\\
Exterior product on $J^*\tens\mathcal P$ & $1036-47=989$\\
\bottomrule
\end{tabular}

Table 3. Local ranks. The projection of the last kernel to $I_K^*\tens\mathcal P$ is zero.
\end{center}

Here are details for replicating the last two tests. One can extend a basis of $I_K$ to a basis of $J$ and then to all pairs. Restrict the $208$ relations $N$ to the last ten coordinates of $J$ and multiply by those ten variables. The annihilator on symmetric cubics in ten variables has dimension $47$. Extend these tensors by zero. For each fixed leading slot find the quartic extending the other two slots on $J\times J$ by linear elimination. Use it in $P_{ab,u}$ of Lemma 6. The resulting measurement vectors span a $28$-space. For each outside coordinate $u$ impose the alternating equations on all triples of the $37$ basis indices. On the resulting kernel every coefficient on the $27$ initial indices of the leading factor vanishes.

The other implementation supplies probes rather than solving for them. Start with the ten linear forms $v^2,G(z),2v x_j$ on $J$, where the $x_j$ are private coordinates. In their symmetric triple products group by the counts of the leading two forms. For the remaining zero, one, two or three private indices use respectively the scalar one, the coordinate vector, the nine entries $G(-,e_i,e_j)$ or the scalar $g(e_i,e_j,e_k)$ as entries of a symmetric tensor. This produces $47$ probes. The script checks that each annihilates $NJ$, then checks the measurement span and the exterior kernel by explicit multiplication in a basis of $495$ quartic products. The projection is checked by annihilating the entire ten-dimensional span in the leading factor.

## The core and the parameter line

The core files are \texttt{core.py}, \texttt{curve.py}, \texttt{scalars.py} and their counterparts \texttt{second\_core.py}, \texttt{symbolic.py}. The basis change is the inverse of the evaluation matrix of the $v_i$ with one omitted. In the independent calculation one instead takes the polynomials
$$
              (a_i-a_d)\prod_{j\ne i,d}(t-a_j)
$$
with a different reference label $d$, using the root of the deleted space in the product on a restriction. Each basis element takes values $1,-1$ under $v_i,v_d$ and zero under the others. A restriction to $\ker v_i$ in the original basis uses multiplication by $t-a_i$ on polynomials of degree at most two.

For the full and restricted cores the degree $\dim C+1$ gradient ranks are $56$ and $15$, respectively. The skew ranks are six and three. The canonical substitution in (15) is checked on a basis in $s$ and by polynomial expansion. The triple test in Lemma 11 has rank five on each of the ten triples, or six when the common $\lambda$ coordinate is retained. In Lemma 10 we project a linear kernel to the $60$ mixed coordinates, or eliminate the $220$ other coordinates by a left annihilator. Both give dimension $14$. The $105$ quadratic coordinates on this space give rank $84$ for the minors of the mixed array. Appending the minors of all six restored symmetric matrices leaves the same rank.

For (28) expand the rows as polynomials in the original four coordinates. There are $14$ independent rows over the constant field. Of their maximal minors there are $\binom{14}7=3432$, in $220$ monomials. Their rank, the rank of all degree-nine monomial multiples of triple products of the three quadrics of Section 11, and the joint rank are each $92$. The term "degree-nine" here refers to the total degree after multiplication. On the parametrized curve the skew columns have rank at least five everywhere. A subcollection of their five-row minors has gcd one at finite parameter, and the rank at infinity is tested separately. The two kernel identities are polynomial identities of degree at most nine. One replay uses polynomial arithmetic throughout. The other uses evaluation and interpolation, with $16$ values sufficient even for minors of degree $15$.

The coefficient bounds in Lemma 17 give degree at most $15$ in $t$ for all scalar equations before multiplication. One replay interpolates at $16$ values. The other forms the equations directly over a multivariate polynomial ring. At finite $t$ the $9352$ rows on $1344$ columns have rank $1308$, unchanged on appending the four fourth powers of $s_i$ and the fourth power of $u$. Both compute the gcd for $b^2$ and check the degree-four rank $125$ at infinity. Both check the solution there, including $2P=A(s)-3L\tens L$ and $P_i=y_i-y_5$ in the indexing of the main calculation.

## The affine branch

For Lemma 15, \texttt{finite.py} uses coefficients from polarization and row reductions. The cubic rank calculations use all multiples by one variable. To compute the degree-four kernel take the cubic pivot equations, ordering monomials by increasing powers of $h$ and then lexicographically. Express any quartic divisible by a pivot using one chosen cubic equation, proceeding from later to earlier monomials. Then impose all pivot equations times all variables on the remaining coordinates. This gives the full degree-four kernel since every chosen substitution was a required equation. Its dimension in the final step is $80$. To return to degree two, restrict the kernel to the monomials divisible by $h^2$ and take the annihilator. The five required polynomials are checked directly against all $80$ columns.

The alternate replay in \texttt{symbolic.py} and \texttt{slices.py} constructs the polynomial equations with the opposite ordering of the five labels. It requires a quartic evaluation tensor to have cubic slices annihilating the cubic multiples. For a list of directions starting with $h$, let $Y_i$ be the cubic slice in direction $i$. Impose that contracting $Y_i$ in direction $j$ agrees with contracting $Y_j$ in direction $i$. The image of the twice contracted $h$ slice gives the allowed degree-two coordinates. The directions are the rows $(1,i,\ldots,i^{24})$ for $i$ starting at zero. Using seven and then four directions gives the necessary dimensions $207$ and $260$ for the degree-two relations. At the last step all $25$ directions are used and the $80$-dimensional solution space is tested against the same five polynomials in that basis.

The stress file also builds the actual fourth moment of the display in Section 2 on all $990$ quadratic coordinates. Its restriction to $I\times I$ has rank two and it vanishes on the square of $I\cap\ker L^2$. The pairing of $\Lambda$ with a corrected quadratic giving $L^2$-value one is $-3$. The file checks these boundary identities, rejection of 21 deliberate corruptions and refusal of optimized Python in every script. Both entry scripts check the digest of the integer table. The stress file compares its entries to the table printed in Section 2. It also matches all rational rows, weights and labels entrywise after undoing the changes of order. Reversing the sign of the last local coordinate in any single block preserves the Gram checks but changes the cubic. The comparison detects all five changes. A change from zero to $1009$ would be invisible to the modular calculations. One changed diagonal coefficient survives the canonical defect test alone. The check against the specified rows detects that change. \fin

# 16. Varying the coefficient of the added cube

The lower bound also applies to a line of cubics. Keep the rational rows fixed and let
$$
 F_b=[X^3]+b L^3,\qquad
 H_b=F_b+6u\,y(x)+3u^2v.
$$
Thus $H_3$ is the tensor in Theorem 1.

**Corollary 24.** Over $\C$ we have $\BR(H_b)=91$ and $\sBR(H_b)=92$ for all $b$ outside a finite set of algebraic numbers. This holds in particular for every $b\in 3+1009\mathbb Z_{(1009)}$. For real $b$ in the indicated range the same statements hold over $\mathbb R$.

*Proof.* In Lemma 2 change the altered slot to $X+baL$, or the separate cube to $bL^3$. These give the same upper bounds for every $b$. The polar at $e$ stays fixed, so the adjugate argument of Section 2 still applies.

Let $\mathcal H$ be the sum of 91 generic cubes from Lemma 3. There must be a polynomial $f$ in the tensor entries over $\mathbb Z_{(1009)}$ with
$$
            f(\mathcal H)=0,\qquad f(H_3)\not\equiv0\pmod{1009}.
$$
Otherwise evaluation of the entries at $H_3$ followed by reduction would be well defined on the ring generated by the entries of $\mathcal H$. From that point the proof of Lemma 3 gives a frame, excluded in Sections 4–14. Now $f$ vanishes on the complex Euclidean closure of sums of 91 cubes by continuity. The polynomial $f(H_b)$ in $b$ is nonzero and its value is a unit at every indicated rational number. Its finitely many roots contain all exceptions. Real approximations again give complex ones. \fin

## Distinguishing the tensors

**Proposition 25.** For any complex $b$, only finitely many complex $c$ give a tensor $H_c$ equivalent to $H_b$ by invertible changes of coordinates, even with separate changes on the three inputs. In particular the rational parameters of Corollary 24 give infinitely many equivalence classes over $\C$.

*Proof.* Denote the multiplication algebra of Section 1 for $F_b$ by $A_b$. Its polar identifies the output of the product with the dual of the third input space. Thus equivalence would give linear isomorphisms $R,S,T:A_c\to A_b$ satisfying
$$
                        T(xy)=R(x)S(y).
$$
Taking one input equal to the unit shows that $R(1)$ and $S(1)$ are units in $A_b$, since multiplication by each is bijective. Consequently $T(1)^{-1}T$ is a unital algebra isomorphism.

In every $F_b$ the private squares contract onto the spaces $W_i^*$, which span $V^*$. This follows over $\C$ from the rank-nine calculation on each rational block, since a minor nonzero modulo $1009$ is nonzero in characteristic zero. The ideal $\mathfrak n$ of elements of positive degree is the unique maximal ideal, with $\mathfrak n^2$ equal to the sum of degrees two and three, and $\mathfrak n^3$ equal to degree three. The triple product on $\mathfrak n/\mathfrak n^2$ with values in $\mathfrak n^3$ is exactly $F_b$. Hence $F_c(x)=F_b(Mx)$ for an invertible $M$, absorbing a nonzero scalar by a complex cube root.

Fix $b$. At any solution $(M,c)$ of this last coefficient system with $M$ invertible, a vector in the kernel of its differential satisfies
$$
                 3F_c(Nx,x,x)=\dot c\,L(x)^3,\qquad N=M^{-1}\dot M.
$$
Restrict to $x=h\in K_i$. The map $U\mapsto G_i(Uh,h,h)$ on $\operatorname{Hom}(K_i,W_i)$ has rank $72$ by the calculation in Section 15, transferred again by a nonzero minor. Thus $\pi_i N h=0$ for all $h\in K_i$. For arbitrary $x$ we now have $F_c(Nh,h,x)=0$. Taking the coefficient of $t$ at $h+tx$ gives $F_c(Nx,h,h)=0$. Injectivity of the restricted polar yields $\pi_i Nx=0$. This holds for every block, so $N=0$ and $\dot c=0$.

For completeness, full column rank of the differential makes the set of such solutions finite. At each solution $a$ choose as many equations as unknowns with nonsingular derivative there. For their vector $f_a$ write $f_a(X)-f_a(a)=D_a(X)(X-a)$ by changing the coordinates one at a time. The matrix at $a$ is the chosen derivative, and the entries have degree at most two. Therefore $\det D_a$ is nonzero at $a$ and zero at every other solution. These polynomials are linearly independent and have bounded degree in a fixed number of variables, proving finiteness. \fin

## A component of the symmetric section

For $n\ge90$ let $\mathcal X_n$ be the set of symmetric complex three-input tensors in $n$ variables of ordinary border rank at most 91. Let $\mathcal Y_n$ be the set of those of symmetric border rank at most 91. These are affine cones. The former is the symmetric linear section of the cone over the secant variety of the Segre variety, the latter the corresponding cone for the cubic Veronese variety. We use the fact that Euclidean and Zariski closures agree for complex polynomial images, as in [3, Section 2].

**Corollary 26.** For every $n\ge90$, $\mathcal Y_n$ is an irreducible component of $\mathcal X_n$ and there is at least one other component.

*Proof.* The cone $\mathcal Y_n$ is irreducible as the closure of a polynomial image of an affine space. The inclusion in $\mathcal X_n$ is strict by Theorem 1, also in more variables since restricting any putative shorter symmetric approximation recovers one on the original space. We give a nonempty Zariski open subset of $\mathcal X_n$ contained in $\mathcal Y_n$. Any irreducible component containing $\mathcal Y_n$ then meets that open subset and is contained in $\mathcal Y_n$ by density.

For $n\ge91$, restrict to a fixed 91-dimensional subspace and require a nonsingular polar there at a fixed vector, taken as the sum of the basis vectors. The sum of 91 coordinate cubes meets this condition. The one-input flattening of the full tensor has rank at most 91, so its kernel complements the chosen subspace. By symmetry the tensor is the pullback of the restriction. On the subspace apply the adjugate proof of Section 2 in dimension 91 and pull the resulting approximations back.

For $n=90$ use [3, Theorem 1.1(i)]. At $e=(1,\ldots,1)$ require a nonsingular polar $B$ and form
$$
     L_x=B^{-1}T(x,-,-),\qquad R_e(x,y)(u,w)=B([L_x,L_y]u,w).
$$
Require that $\ell\mapsto(\ell\wedge R_e(e_i,e_j))_{i<j}$ be injective, where $e_i$ are the coordinate vectors. This is open by minors and means that the two-forms have no common linear factor. With this polar the unfolding rank is $n$. At ordinary border rank $n$ use Section 2, and at $n+1$ the cited result gives membership in $\mathcal Y_n$.

To check nonemptiness take $\sum_i x_i^3+(\sum_i x_i)^3$. Then $B=I+n\,e e^\top$ and $B^{-1}=I-n\,e e^\top/(1+n^2)$. For inputs $x,y$ of coordinate sum zero their slices are diagonal, so $R_e(x,y)$ is up to sign $n/(1+n^2)$ times $x\wedge y$, identifying coordinates with covectors. Taking the three pairs from three independent such covectors rules out a common factor. \fin

# 17. Keeping the gap in larger dimensions

Adding unused variables would preserve the two ranks. We instead require the unfolding rank to grow with the dimension. For $s\ge0$ define
$$
            H_{b,s}=H_b+\sum_{j=1}^s z_j^3,\qquad n=90+s .
$$

**Theorem 27.** For every $s\ge0$ and $b=3$ the unfolding rank is $n$ and
$$
          \BR(H_{b,s})=n+1,\qquad \sBR(H_{b,s})=n+2 .
$$
The same statement holds for all $b$ outside one finite set of algebraic numbers independent of $s$, disjoint from $3+1009\mathbb Z_{(1009)}$. The field is $\C$, or $\mathbb R$ for real parameters. For every $s$ this gives infinitely many inequivalent rational examples, even allowing separate changes on the three inputs over $\C$.

The two upper bounds come from adjoining the indicated cubes to the constructions of Section 2. An invertible polar is available by taking the old unit and all scalar coordinates equal to one. Hence the adjugate argument again leaves only the exclusion of a symmetric approximation with $n+1$ terms. This requires a proof even for one added cube. For the separate question of additivity of ordinary border rank with a one-dimensional summand see [12, Section 2.3]. Theorem 2.7 there covers a Hankel summand with a partner of border rank at most three or a symmetric partner with at most five essential variables. We prove the required case for this family directly. Sections 17–18 establish the additional exclusion needed in Section 19, which deals with the separate summands.

## A minimal length obstruction

For a cubic $f$ on a space of dimension $m$, use
$$
           \mathcal H(f)=f(x)+6u\,y(x)+3u^2v
$$
as in Theorem 1. In this section write $m=44$ and consider $F$ of Section 2. Add one variable to $F$ **inside** this construction. Thus $\mathcal H(F+Z^3)$ has dimension $2m+4$.

**Lemma 28.** Suppose there is a frame of length $2m+4$ whose output reduces to $F+Z^3$ on $V\oplus\kF z$. Here $Z$ denotes the last coordinate. After a translation and scaling we may take all rows bounded and the fourth moment bounded, with at least one nonzero entry on reduction among these rows and this moment. Write $h$ for the columns on $V$ and $Z$ also for the column on $z$. We can arrange that in the residue field
$$
 \begin{split}
 T(h,z,-,-)&=0\quad (h\in V),\qquad
                   T|_{V^4}=4aF\quad (a\in V^*),\\
 D(hz)&=0,\quad c(hz)=0\quad(h\in V),\\
 Dq&=2q(a,-),\qquad c(q)=-a^2(q)\qquad(q\in I(F)).
 \end{split}                                                        \tag{34}
$$
Here $T,D,c$ are the reductions of (4), using the smaller length without the $w$ term.

*Proof.* Use the original valuation convention of Section 3. The output $F'$ is concise on reduction. The reduced space of apolar quadrics is
$$
                    I_+=I(F)\oplus Vz .
$$
The exact apolar space reduces onto it. Before scaling, translate to kill all entries of the fourth moment of type $Vz^3$ and one entry of type $V^3z$ chosen where $F$ is nonzero. Indeed the translation map $a'\mapsto4a'F'$ onto these $m+1$ entries has invertible reduction. Now scale the rows, adjusting the weights as in Section 3, so that the maximum size of the rows and the fourth moment is one. Both scale by the same factor. The maximum was nonzero by independence. Choose $D$ bounded in (4). The constants on the exact apolar space are bounded as well, just by evaluating each relation at a bounded row.

We have $T(I_+,I_+)=0$, so $T(V,V,z,z)=0$. The cubic $T(z,-,-,-)|_{V^3}$ kills $I(F)V$ and is a multiple of $F$ by Lemma 7. The chosen zero entry kills the multiple. Thus all mixed entries vanish. Contraction in (9) gives $D(Vz)=0$ and $D(I(F))\subset V$.

The syzygy rank allowance here is at most one. Indeed modulo $I_+(V\oplus\kF z)$ only $z^3$ and one cubic class on $V$ survive, by Lemma 7. In other words the annihilator has basis $F,Z^3$. The exact annihilator contains $F'$, so the proof of (18)–(19) applies with this allowance. Testing $(hz)\tens k-(kz)\tens h$ shows $c(hz)=0$. If it were nonzero the vectors $c(hz)k-c(kz)h$ would span at least $m-1$ dimensions.

Restrict the syzygies to those of $I(F)$ with arguments in $V$. The rank allowance on them is still at most one. We spell out why the zero case of Section 9 applies. With $T|_{V^4}$ killing $I(F)\times I(F)$, center this restriction by translations on $V$ as in Lemmas 9–10 and take $p_5=0$. These translations can be made on the exact rows using bounded lifts before applying (19). They keep $D(I(F))\subset V$, since they leave $T(V,V,z,z)=0$. Thus we have exactly the component equations of (19) on the smaller space, with at most one dimension lost. In the proof of Lemma 13 the tests on private products require allowance less than seven and (23) requires allowance less than eight. Both hold. Consequently (20) holds for every $q\in I(F)$ in these centered coordinates. Applying it to $\Lambda$ gives $A(s,s,-)=0$ as in Proposition 14. Core smoothness forces $s=0$, all $p_i=0$ and the remaining core quartic zero. Then (20) gives $c=0$ on $I(F)$ and (9) gives $D=0$ there.

Undo just this last translation on $V$, writing $a$ for the shift back. On $I(F)$ the coefficient of the linear part becomes $2q(a,-)$ and the constant becomes $a^2(q)-2a^2(q)$. This is the formula for the shifted row, with the linear part written in the shifted coordinates. It gives (34). \fin

# 18. Finding a group of at most 91 poles

Keep the hypothetical frame of Lemma 28. The rows are distinct, since combining equal rows would violate the minimal length $2(m+1)+2$ for a concise output. As in Section 12 perturb the lifted last basis vector by a small vector to make the column $Z$ have distinct entries. We retain the letter $z$ for the lift.

**Lemma 29.** We may choose transverse basis vectors lifting the given basis of $V$ so that on the rows
$$
             Zh_j=\psi_j(h)+o(1)\cdot(1,h,Z),                       \tag{35}
$$
where the $\psi_j$ are homogeneous quadratics with small coefficients. With the notation of Section 13, $M$ has Gauss size one, its numerator $N$ has degree $2m$ and reduces to $t^{2m}$. In addition,
$$
          \bar m_t(h)=\bar m_t(h^2)=0,\qquad
          \bar m_t(h^3)=F/t .
                                                                    \tag{36}
$$
Each displayed reduction is of a bounded function. At least one entry of $Z$ has nonzero reduction.

*Proof.* We first justify the absence of a $Z^2$ term in (35). Choose $m$ quadratic combinations $Y_j$ on the transverse space whose contractions with $F$ form a dual basis. Lift their coefficients. Vary the transverse basis as $h_i'=h_i+\theta_i z$ and take $z'=z+\sum_i\xi_i h_i$, using the original lifted basis here. We impose the equations
$$
 F'(Y_j(h'),z')=0,\qquad F'(z,h_i',z')=0
$$
for small $\theta,\xi$. At zero the equations vanish on reduction. The derivative in $\xi$ of the first set is invertible and its derivative in $\theta$ zero, since the mixed terms of $F+Z^3$ vanish. The derivative in $\theta$ of the second set is the identity. Thus the lifting fact of Section 3 applies. The contractions of the $Y_j(h')$ span the annihilator of $z'$ with a unit minor. In this basis the contraction of $zh_i'$ is small and belongs to the same space. Subtract a small combination of the $Y_j(h')$ to get an exact apolar quadric. Apply (34) to obtain (35), dropping the primes on the transverse variables.

Every transverse quartic is a sum of products of a quadric in $I(F)$ with a transverse quadric, by the private-square reductions of Proposition 16. Indeed every pair can be matched by private squares modulo $I(F)$, different private spaces multiply to zero, and Lemma 5 kills the resulting fourth powers. Lift these relations, correcting each quadric by small combinations of the $Y_j$ and $z^2$ to annul its exact polar. The transverse parts of their products with transverse quadrics still span the transverse quartics by a unit minor. Hence on the rows the transverse quartics reduce to bounded combinations of terms of degrees two and three in $h$ and small combinations of $Z h^2,Z^2 h^2$. We allow products of different transverse coordinates in this notation.

We give the resolvent calculation because in this case $M$ need not be unbounded. For $m_j=m_t(h^j)$ the quartic relations express $m_4$ by bounded coefficients on $m_3,m_2$ and bounded terms. For example
$$
               m_t(Z^2 h^2)=t^2m_2-t[h^2]-[Z h^2].
$$
For $j=3,2,1$ we use (35) on one factor. This gives $t m_j=[h^j]$ plus small coefficients times $m_{j+1},m_j,m_{j-1}$ and bounded terms with small coefficients. As in (32) the system has triangular invertible reduction in descending degree. If $M$ is bounded this proves (36).

Suppose instead that $M$ is unbounded. Divide the system by $M$ to see that $c_*=m_1/M$ is small. Use the centered variables $h-c_*$ in the same equations. The quartic reductions are obtained by multiplying the translated quadratic relations by two centered factors, so the additional terms $Z^2(h-c_*)^2$ still require only centered degree two. In (35) the additional coefficient on $Z$ is small. Hence the equations for degrees four, three and two use no $M$, since the centered first moment vanishes. Ordinary moments in their right sides are bounded by the initial conditions through degree three and the bounded fourth moment. We obtain bounded centered moments with
$$
       \bar C_2=0,\qquad \bar C_3=F/t,\qquad C_4\text{ bounded}.
$$

In both cases use the determinant on $1,h,Y$ in Lemma 21. In the unbounded case use the centered calculation there. The Schur complement has upper left block zero on reduction and off-diagonal block $I_m/t$. Its lower right block need only be bounded. Thus its determinant reduces to $(-1)^m/t^{2m}$. In the bounded case the coefficient $[Z^3]$ of degree $r-4=2m$ in $N$ is a unit, where $r=2m+4$. The monic denominator $D_Z$ has integral coefficients, so $M=N/D_Z$ then has size one. The same Schur complement calculation works directly using (36), since the first moments and the pairings with $Y$ reduce to zero in the first row off the diagonal.

As in Lemma 21 the determinant divided by $M$ has denominator dividing $N$. Thus $t^{2m}$ divides the reduction of $N$ normalized to have size one. Its leading coefficient $[Z^3]$ reduces to one. An unbounded $N$ would lose this leading coefficient under normalization, while the normalized polynomial has nonzero reduction. This proves boundedness of $M$ and $\bar N=t^{2m}$.

Since $D_Z$ is integral monic, (36) and the expression for $M$ give bounded coefficients in the expansions at infinity, with reduction computed by expanding the reduced fractions. In particular $[Z^d h^j]$ for $j=1,2$ reduces to zero for all $d\ge0$, and all $[Z^d]$ are bounded. Multiply a lifted relation for $q\in I(F)$ by $Z^3$ and take its weighted sum. The preceding vanishings also apply to the linear terms. All small corrections to the lifted quadratic, including a possible $Z^2$ term, disappear. We get $c(q)[Z^3]=0$ on reduction. By (34) the square $a^2$ is a polar of $F$, so $a=0$ by Lemma 4 applied on the blocks.

Each reduced transverse row now satisfies every $q\in I(F)$ by (34). Its square would be a polar, so it is zero. If all entries of $Z$ also reduced to zero, we would have $\bar M=t^{-4}$ since $\bar D_Z=t^r$. In particular $[Z^4]$ would reduce to zero. By (34) the entire fourth moment and all the rows would then have zero reduction, contrary to the normalization. \fin

**Proposition 30.** The symmetric border rank of $\mathcal H(F_b+Z^3)$ over $\C$ exceeds $92$ for all $b$ outside a finite set of algebraic numbers disjoint from $3+1009\mathbb Z_{(1009)}$.

*Proof.* First exclude the frame of Lemma 28. Lemma 29 gives $2m$ numerator roots reducing to zero and at most $2m+3=91$ poles reducing there. Also $c_*=m_t(h)/M$ is small. For every fixed higher moment the resolvent is bounded. Indeed the quartic reductions, multiplied by the remaining factors, lower the transverse degree. For terms with $Z$ or $Z^2$ use the resolvent identity and bounded ordinary moments with zero or one additional $Z$. These ordinary bounds follow at each preceding degree by expansion at infinity with denominator $D_Z$.

Apply the construction of Lemma 22 at zero with **$2m+3$ nodes**, adding poles off the center as necessary. In this use of the construction the numerator has degree $2m$ and the denominator degree $2m+3$. Thus the products used for the zeroth and first moments and the added term for each higher moment decay at least as $t^{-3}$. This suffices for the identical residue calculation, including the extra nodes. The second moment reduces to zero by (36), and the third to $F$ by the simple pole. Higher centered moments need only be bounded. In fact they reduce to zero. After $a=0$ in Lemma 29 the lifted apolar relations have small linear and constant parts, so all coefficients in the transverse quartic reductions are small. The Gram correction is unchanged. We obtain a frame of length $91$ reducing to $F$, already excluded in the proof of Theorem 1.

Applying the proof of Lemma 3 with $m+1$ variables and $2m+4$ terms would give the excluded frame from a symmetric approximation with $2m+4$ terms. The same proof needs only the specialization of polynomial identities. Applying the argument of Corollary 24 to the present line of tensors proves the statement. \fin

# 19. The direct sum with cubes

## Compression of a putative approximation

We give the linear algebra behind the reduction to Proposition 30. Work over $\C$. Let $\mathcal A$ be the graded algebra for $F_b$ in Section 1 and let $\tau$ take the coefficient of its degree-three basis element $p$. Its character $u$ takes the degree-zero coordinate. Thus $\tau(p)=1$ and $px=u(x)p$. Write
$$
   \mathcal B=\mathcal A\oplus\C^s,\qquad
   H_{b,s}(x,y,z)=\tau(x_{\mathcal A}y_{\mathcal A}z_{\mathcal A})
                  +\sum_{j=1}^s x_j y_j z_j
$$
using componentwise multiplication of the summands. Assume $s\ge1$ and that a sequence of sums of $n+1$ cubes tends to this trilinear form. By perturbation we may take every form nonzero. Pass to a subsequence on which every projective direction converges. Choose a unit $d$ in $\mathcal B$ outside the kernels of all limiting forms and with $d_i^3+d_j^3\ne0$ for $i\ne j$ on the scalar components. This avoids only finitely many proper algebraic sets.

Apply multiplication by $d$ on all inputs. In the resulting coordinates the trilinear form is $\Phi(xyz)$ with
$$
         \Phi(x)=\tau(d_{\mathcal A}^3 x_{\mathcal A})+\sum_j c_j x_j,\qquad c_j=d_j^3 .
$$
Its polar at the unit $e$ is the nondegenerate pairing $B(x,y)=\Phi(xy)$. Normalize each approximating form to take value one at $e$, putting its cube of the removed scalar in its weight. Use $f_{\nu a}$ for the resulting convergent forms, $w_{\nu a}$ for the nonzero weights and $f_a$ for the limits. After discarding finitely many initial terms all normalizing evaluations and the determinants of the indicated polars are nonzero.

The evaluation map $x\mapsto(f_{\nu a}(x))_a$ identifies $\mathcal B$ as a hyperplane in $\C^{n+1}$. Indeed the diagonal bilinear pairing with weights $w_{\nu a}$ restricts there to the polar $B_\nu$ at $e$, with $B_\nu\to B$. Choose a perpendicular vector of norm square one. In this decomposition the multiplication by the evaluation of $x$ is a block matrix
$$
       D_{\nu x}=
       \begin{pmatrix} L_{\nu x}& q_\nu(x)\\
                       Q_\nu(x,-)& g_\nu(x)\end{pmatrix},
       \qquad B_\nu(q_\nu(x),y)=Q_\nu(x,y).                       \tag{37}
$$
Here $Q_\nu$ is symmetric by coordinatewise multiplication and $Q_\nu(e,-)=0$. The operators $L_{\nu x}$ converge to $L_x$, multiplication by $x$ on $\mathcal B$, by convergence of the trilinear forms and polar inverses. The eigenvalues of $D_{\nu x}$ with multiplicity are $f_{\nu a}(x)$, so traces give convergence of $g_\nu$ to a linear form $g$. In particular
$$
       2B_\nu(q_\nu(x),q_\nu(x))=
       \sum_a f_{\nu a}(x)^2-\tr(L_{\nu x}^2)-g_\nu(x)^2 .          \tag{38}
$$
The right side is bounded for each fixed $x$.

**Lemma 31.** If the symmetric border rank of $H_{b,s}$ is at most $n+1$, then at least one of the following holds over $\C$.

1. The symmetric border rank of $H_{b,s-1}$ is at most $n$.
2. The symmetric border rank of $H_b$ is at most $90$.
3. The symmetric border rank of $\mathcal H(F_b+Z^3)$ is at most $92$.

*Proof.* Denote the unit vectors of the scalar factors by $e_j$ and their coordinates by $\chi_j$. First suppose a limiting row $f_a$ is a nonzero multiple of $\chi_j$ or, when $s=1$, has the form $\alpha\chi_1+\beta u$ with $\alpha\ne0$. Restrict the approximations to the graphs solving $f_{\nu a}=0$ for the indicated scalar coordinate. These maps converge, and remove one term exactly. In the pure case we have the first conclusion after reversing the coordinate changes. When $s=1$ the resulting cubic differs from a copy of $H_b$ only by a multiple of $u^3$, since multiplication by a unit scales $u$. Such a cube is absorbed by a linear change of the last coordinate $v$ in $3u^2v$. This again gives the first conclusion.

If $Q_\nu\to0$, the limits in (37) have blocks $L_x,g(x)$ on the diagonal and zero off it. The characteristic polynomials give
$$
       \prod_a(t-f_a(x))=(t-u(x))^{90}\prod_j(t-\chi_j(x))(t-g(x)).
$$
Indeed multiplication on $\mathcal A$ is triangular by degree. Unique factorization in $t$ and the coordinates of $x$ gives a row equal to each $\chi_j$, as required.

Otherwise take a subsequence with the size of $Q_\nu$ bounded below. Let $m_\nu$ be its maximum absolute entry in a fixed basis. Pass to limits of $Q_\nu/m_\nu$ and of $m_\nu$ in the extended positive real line. The upper left commutation equations in (37), and commutation of the $L_x$, give
$$
 q_\nu(x) Q_\nu(y,-)-q_\nu(y) Q_\nu(x,-)\longrightarrow0 .
$$
Thus all two-row minors of $Q_\nu$ tend to zero. Its normalized limit has rank one and is $l^2$ with $l(e)=0$. Write $q=B^{-1}l$. The top right commutation equations, divided by $m_\nu$, give
$$
                         x q=g(x)q\qquad(x\in\ker l) .             \tag{39}
$$
It follows that $\ker l$ is a unital subalgebra, as $l(xy)=\Phi(qxy)$.

Every limiting square $f_a^2$ belongs to the span of the polars $\Phi(x\,{-}\,{-})$ and $l^2$. At a finite stage every coordinate vector is a sum of an evaluation column and a perpendicular vector. Pairing with the coordinatewise product of two evaluations gives the assertion there with the approximating polars and $Q_\nu$. In the limit the polars and the normalized extra form remain independent. The polars are independent on testing one argument at $e$, where $l^2$ vanishes. Hence one may pass to the limit of the spans.

Suppose $l(e_j)=0$ for some scalar factor. There are no mixed entries involving that factor in any of these limiting squares. Hence a row nonzero there must be pure. To see that one exists, take $x_0$ with $l(x_0)\ne0$. In any fixed Euclidean norm on the coordinate space, $q_\nu(x_0)$ has size comparable to $m_\nu$. The wedge of $q_\nu(x_0)$ and $q_\nu(e_j)$ tends to zero by the same commutation equations, using the bounded inverse of $B_\nu$. Projecting orthogonally for this auxiliary Hermitian norm gives
$$
       q_\nu(e_j)=t_\nu q_\nu(x_0)+o(1/m_\nu),\qquad t_\nu\to0
$$
because $q_\nu(e_j)/m_\nu\to0$. Equation (38) at $x_0$ now implies $B_\nu(q_\nu(e_j),q_\nu(e_j))\to0$, even for unbounded $m_\nu$. If all $f_a(e_j)$ were zero, trace in (37) would give $g(e_j)=-1$, and the right side of (38) at $e_j$ would tend to $-2$. This proves the assertion.

It remains that every $l(e_j)$ is nonzero. Project $\ker l$ onto all factors except one scalar factor. This is a linear bijection, so the missing scalar is given by a unital character of the remaining product algebra. Each such character is $u$ or one of the other scalar coordinates, by the idempotents of the product and nilpotence of the positive degrees in $\mathcal A$. It follows after rescaling $l$ that either
$$
                 s=2,\quad l=\chi_1-\chi_2,
        \qquad\text{or}\qquad s=1,\quad l=\chi_1-u .
$$
In the two cases $B(q,q)$ is respectively $1/c_1+1/c_2$ and $1/c_1$, up to the square of the rescaling. For the second calculation the $B$-dual of $u$ is $p'=d_{\mathcal A}^{-3}p$, with square zero. Both values are nonzero. It follows from (38) that $m_\nu$ is bounded. Thus (37) has a limit with $Q=\beta l^2$, $\beta\ne0$, now using the displayed normalization for $l$.

For $s=2$ let $e_{\mathcal A}$ be the unit of the first summand. Equation (39) gives $g(e_{\mathcal A})=0$. The limit of $D_{\nu e_{\mathcal A}}$ is the projection onto the $90$-dimensional space $\mathcal A$. Exactly $90$ eigenvalues tend to one and the others tend to zero. Let $P_\nu$ be the monic product of the linear factors for the latter eigenvalues with multiplicity. It tends to a positive power of $t$. In the approximations multiply each weight $w_{\nu a}$ by $P_\nu(f_{\nu a}(e_{\mathcal A}))$, keeping at most $90$ terms. The resulting trilinear forms restricted to $\mathcal A$ converge to the original restriction. Indeed they pair $P_\nu(D_{\nu e_{\mathcal A}})x$ with $D_{\nu y}z$ using the pairing $B_\nu\oplus(1)$. The former tends to $x$ and the latter is bounded with first block tending to $yz$. This gives conclusion 2.

Finally suppose $s=1$. By the description of limiting squares a row with nonzero $\chi_1$ coordinate has its remaining part proportional to $u$, which was handled at the start. Suppose then that every $f_a(e_1)=0$. Write $c=c_1$ and $z=e_1$. Trace gives $g(z)=-1$, and (38) gives $\beta^2=-c$.

We show explicitly what the limit multiplication is. Denote the extra basis vector by $w$. Identify the fixed space $\mathcal B\oplus\C w$ with the coordinate algebra of the $n+1$ rows at each stage using the chosen basis. All multiplication operators on this fixed space converge. This is already known for inputs in $\mathcal B$. For $w$ use the fact that $D_{\nu z} z$ has last coordinate tending to $\beta\ne0$. Multiplication by $D_{\nu z}z$ is $D_{\nu z}^2$ by associativity, so solving for multiplication by $w$ gives convergence as well. The limit product is commutative and associative with unit $e$.

Write $\mathfrak n$ for the positive degrees of $\mathcal A$. Products within $\mathfrak n$ are unchanged, and $z$ kills $\mathfrak n$ since $l$ kills it. By (37) and the value of $\beta^2$,
$$
         z^2=z+\beta w,\qquad
         zw=\beta(z/c-p')-w,\qquad z^3=c p',\qquad z^4=0 .
$$
The unit, $\mathfrak n$, $z$ and $z^2$ span the whole space independently. Thus we have the graded algebra of $F_b+Z^3$ after multiplying $z$ by a nonzero scalar to make $z^3=p$. The degree-two partner of $z$ is its rescaled square.

Taking any fixed linear functional of the product of three elements at a finite stage gives a sum of $n+1$ weighted cubes, because that stage is a coordinate algebra. Use the functional that in the limiting graded basis takes the coefficient of $p$. The products converge, giving $\mathcal H(F_b+Z^3)$ in the limit, on $n+1=92$ coordinates. This gives conclusion 3 and completes the proof. \fin

## Proof of Theorem 27

Take the union of the two exceptional sets in Corollary 24 and Proposition 30. Outside this union the theorem follows by induction on $s$, starting at Corollary 24. In Lemma 31 the first alternative is excluded by induction, the second by Corollary 24 and the third by Proposition 30. The upper constructions are real at real parameters, giving the same conclusion over $\mathbb R$. For inequivalence repeat Proposition 25. The radical of the enlarged algebra is the old radical with zero scalar components. Its triple product still recovers $F_b$ up to linear equivalence and nonzero scalar. \fin

**Corollary 32.** For every $r\ge91$ and $n\ge r-1$, the cone of complex cubic tensors of symmetric border rank at most $r$ is an irreducible component of the symmetric section of the cone of ordinary border rank at most $r$. The section has at least one other component.

*Proof.* In dimension $r-1$ use Theorem 27 for strict containment. In larger dimension extend by unused variables and restrict back for the lower bound. For the open subset in the proof of Corollary 26 replace $91$ by $r$ and $90$ by $r-1$. Both arguments there work in these dimensions, since [3, Theorem 1.1(i)] has no dimension bound. \fin

# 20. Which approximations can give the gap?

We now work over $\C$. Any sum of products belongs to the span of points of the Segre variety, with one projective space of linear forms for each input. For sums of cubes the points lie on the diagonal, embedded by the cubic Veronese map. In either setting one can replace a finite set by a finite scheme. The least length whose span contains the tensor is the *cactus rank*. Requiring the scheme to be a flat limit of distinct points gives the *smoothable rank*. See [1, Definitions 2.3–2.5] for the terminology of smoothable rank, tame and wild. When the smoothable rank equals the corresponding border rank the tensor is called tame. When it is greater the tensor is wild.

The following implication does not require a multiplication algebra on the input space. It concerns the same one-step range as Theorem 27.

**Theorem 33.** Let $T$ be a symmetric trilinear form on an $n$-dimensional complex space $E$, with an invertible polar. If its Segre smoothable rank is at most $n+1$, then $\sBR(T)\le n+1$. In particular when $\BR(T)=n+1$, tameness for the Segre variety implies equality of the two border ranks.

## Restriction to a scheme

*Proof.* Suppose a smoothable scheme of length $r\le n+1$ spans $T$. Choose $e\in E$ with invertible polar avoiding the kernels in all three factors at all support points. These are finitely many open conditions on $e$, each nonempty. Trivialize the three line bundles using the sections $e$. The resulting restrictions of linear forms are maps $u_i:E\to R$ sending $e$ to $1$, where $R$ is the commutative coordinate algebra of dimension $r$ on the scheme. The span condition gives a functional $\lambda:R\to\C$ with
$$
          T(x,y,z)=\lambda(u_1(x)u_2(y)u_3(z)).                    \tag{40}
$$
Indeed a tensor in the span vanishes on the kernel of restriction of forms of multidegree $(1,1,1)$. The resulting functional on their image extends to $R$.

For any one linear map $w:E\to R$ the cubic $\lambda(w(x)^3)$ has symmetric border rank at most $r$. In a smoothing choose a local basis of the finite flat family of algebras and extend the map and functional in that basis. Multiplication specializes to that of $R$. On a reduced fiber the algebra is a product of $r$ copies of $\C$ and the cubic is a sum of $r$ weighted cubes. This argument also gives the usual inequality from border rank to smoothable rank in either setting, using the three maps in (40) for the Segre case.

Put $B(v,w)=\lambda(vw)$ on $R$. Pairing any two distinct input maps by $B$ gives the invertible polar $T(e,-,-)$. Hence $r\ge n$ and the images $U_i$ have dimension $n$. If $B$ has rank $n$, pass to its quotient by the radical, which is an ideal. The three maps there are bijective and identical by testing differences against the remaining map. Thus (40) already gives $\lambda(u_1(x)^3)$ on the diagonal. We may assume $r=n+1$ and $B$ nonsingular.

If two images coincide the corresponding maps agree by the same test, using the nondegenerate pairing with the third image. Assume the maps are not all equal. For distinct indices $i,j,k$ one has
$$
                    (u_i-u_j)(E)\subset U_k^\perp .
$$
The right side is a line. If there are three distinct images, the three lines are distinct and the three cyclic differences sum to zero. The kernels of all differences therefore coincide, since any two of the lines are independent. When just two images are distinct the nonzero differences have the same kernel as well.

Let $G$ be the common image of that hyperplane under the three maps. Identify its preimage with $G$, so $1\in G$, and choose a remaining input $z$. Put $p_i=u_i(z)$ and $D=\Span\{p_i-p_j\}$. Then $D\subset G^\perp$ has dimension one or two. For every $h\in G$ the multiplication by $h$ preserves each nonzero difference line. Indeed
$$
            \lambda\big(h(p_i-p_j)u_k(x)\big)=0
$$
by symmetry, using the two possible orders of the inputs in (40). In the two-dimensional case three distinct invariant lines force the same eigenvalue. Thus there is a linear functional $\beta$ on $G$ with $h d=\beta(h)d$ for $d\in D$.

## The common subalgebra

With one case already giving the result, we show
$$
        GG\subset G,\qquad h d=\beta(h)d
                   \quad(h\in G,\ d\in G^\perp).                  \tag{41}
$$
The set of all elements of $R$ acting by a scalar on $D$ is a unital subalgebra containing $G$ and contained in $D^\perp$, since $\lambda(D)=0$. If $\dim D=2$ then $D^\perp=G$, proving (41).

Suppose $\dim D=1$ and reorder so $p_2=p_3=p$ and $p_1=p+a$. Write $U=G+\C p=U_2=U_3$. Its pairing is nondegenerate and $D=U^\perp=\C a$. If $\lambda(ap^2)=0$, then $\lambda(aU^2)=0$ because $ha=\beta(h)a$. In this case (40) equals the cube construction from $u_2$. Otherwise $p$ cannot act by a scalar on $D$, so the subalgebra just described equals $G$. Now $hU\subset U$ for $h\in G$ by orthogonality. In $hp=\theta p+g$ with $g\in G$, multiplying by $pa$ and applying $\lambda$ gives
$$
                  \theta\lambda(p^2a)=\beta(h)\lambda(p^2a).
$$
For $d\in G^\perp$, the element $(h-\beta(h)1)d$ pairs to zero with $U$, since $(h-\beta(h)1)U\subset G$. It also pairs to zero with $a$. This proves (41).

## Choosing one map for all inputs

Write the diagonal of (40) in the coordinates $h+t z$ with $h\in G$. Replace its three $p_i$ by a single $b\in R$. We want the result to agree with (40), possibly in the limit. The restricted pairing on $G$ has nullity at most one since $T(e,-,-)$ is nonsingular and $G$ represents an input hyperplane.

Suppose it is nonsingular. Subtract a common element of $G$ from $p_i$ by changing $z$ so all $p_i$ are in $G^\perp$. This is possible since the differences belong to $G^\perp$. Then the cubic is
$$
          \lambda(h^3)+3t^2\beta(h)q_*+t^3 c_* ,
          \qquad q_*=\lambda(p_i p_j)\quad(i\ne j),\quad
          c_*=\lambda(p_1p_2p_3).
$$
Here $q_*\ne0$ by the nonsingular input polar in these orthogonal coordinates. A single $b\in G^\perp$ gives the same formula with $q(b)=\lambda(b^2)$ and $c(b)=\lambda(b^3)$. The binary quadratic $q$ is nonsingular. If $c$ vanishes identically, $c_*=0$ by polarization and we can match $q_*$. Otherwise $c^2/q^3$ is nonconstant on the projective line since the two distinct linear factors of $q$ cannot occur to odd powers in a square. Its values off the zeros of $q$ are dense in $\C$. Indeed a nonconstant rational map of projective lines is onto, and removing finitely many points loses at most finitely many values. Scale $b$ to make $q(b)=q_*$ and use either sign. We can thus make $c(b)$ tend to $c_*$.

Finally suppose the pairing on $G$ has radical spanned by $k$. Scale $k$ so $\lambda(kp_i)=1$ for all $i$, possible by the input polar and the common differences. By (41), $hk=\beta(h)k$. Take $b$ on the affine space $p_1+D$. Terms of degrees zero and one in $t$ already match because $G$ is a subalgebra. Write $q_*=\lambda(p_i p_j)$ for $i\ne j$ as above. The difference in the coefficients of $3t^2$ is
$$
      \lambda(h b^2)-\lambda(hp_i p_j)
            =\beta(h)\big(q(b)-q_*\big)
$$
because $b^2-p_i p_j$ is a sum of multiples of elements of $D$. Replacing $b$ by $b+s k$ with $s=(q_*-q(b))/2$ corrects this difference, since $\lambda(hkb)=\beta(h)$ and $\lambda(h k^2)=0$. It preserves the terms already matched. The coefficient of $t^3$ is now
$$
 c(b)+3s\lambda(k b^2)+3s^2\beta(k).
$$
If nonconstant on $p_1+D$ this polynomial takes every complex value, by restriction to a line.

To handle constancy, note that $\lambda(k b^2)=m_0+\beta(k) q(b)$ for a constant $m_0$, since $k$ acts by $\beta(k)$ on $D$. Also $q$ is not identically zero on $D$. For a line $D=U^\perp$ this follows from nondegeneracy on $U$, and for $D=G^\perp$ it follows since the radical there is just $\C k$. Hence the degree-four part in $d=b-p_1$ is $-3\beta(k)q(d)^2/4$, so constancy forces $\beta(k)=0$. In that case the constant identity is
$$
                    c(b)+\tfrac32 m_0(q_*-q(b))=\text{constant}.
$$
Insert $b=\sum_i t_i p_i$ for $\sum_i t_i=1$ and homogenize to degree three. The coefficient of $t_1t_2t_3$ in the homogenization of the parenthesis is zero, since all three cross pairings equal $q_*$. The identity therefore gives the constant $c_*$. This proves that a single map suffices in all cases, allowing a limit in the nonsingular case. Closedness of the locus of symmetric border rank at most $r$ finishes the proof. \fin

**Corollary 34.** The complex tensors in Theorem 27 are wild for the Segre variety and tame for the cubic Veronese variety. Their ranks are given by Table 4.

\begin{center}
\begin{tabular}{@{}lccc@{}}
\toprule
Variety & Cactus rank & Border rank & Smoothable rank\\ \midrule
Segre & $n$ & $n+1$ & $n+2$\\
Cubic Veronese & $n$ & $n+2$ & $n+2$\\
\bottomrule
\end{tabular}

Table 4. Ranks of $H_{b,s}$ under the hypotheses of Theorem 27.
\end{center}

*Proof.* The invertible polar forces length at least $n$ even without smoothability, by the pairing argument in (40). The algebra $\mathcal A\oplus\C^s$ of Section 19 realizes length $n$ on the diagonal. In the affine chart at its unit, send each input to the corresponding algebra element. This defines a closed immersion of its spectrum since the elements span the algebra. Applying the coefficient functional of Section 19 to products of three inputs gives the tensor.

Theorem 33 and Theorem 27 require length at least $n+2$ for any smoothable scheme spanning the tensor. For the opposite inequality we give a diagonal smoothing. In the coordinate algebra of the $91$ rows of Section 2 take the basis
$$
                  1,\quad X,\quad Y,\quad a,\quad S
$$
with weights of the filtration $0,1,2,2,3$, respectively. Here $X,Y$ denote all their columns. This is a basis by their pairings in Lemma 2. Scale each basis element by $\epsilon$ to its indicated power. The resulting multiplication coefficients are polynomial in $\epsilon$. Indeed the only products of positive filtration degrees with sum below three are those of two $X$ columns, and their $S$ component is $[X^2]=0$. Thus this basis defines a free family of algebras including at $\epsilon=0$.

Use the input map $u1+X(x)+Y(y)+vS$ in the scaled basis. It gives a closed immersion into the affine chart at $e$ throughout the family. The one missing coordinate $a$ is generated by products $X(x)^2$ since its coefficient in the scaled basis is $[a X(x)^2]=L(x)^2$, nonzero for some $x$. For $\epsilon\ne0$ there are $91$ distinct points. The functional extracting the coefficient of $S$ from a triple product specializes to
$$
                  [X^3]+6u\,y(x)+3u^2v
$$
on the diagonal by the same filtration and Lemma 2. At zero the positive filtration degrees form a nilpotent ideal, so the special scheme has just the support $[u]$. Add the point $[L]$ for the term $bL^3$ and the $s$ coordinate points for the added cubes. These points are disjoint from the special scheme and from one another. Their union with the family, near zero, gives the desired smoothable scheme of length $91+1+s=n+2$. \fin

# 21. Scope and assistance

These results do not establish the smallest dimension admitting unequal border ranks, the maximum gap or the answer for all tensors of minimal border rank. The finite calculations are part of the proof. The proof of their sufficiency is on paper. The two replays share the prime, the input data, the mathematical reduction and the FLINT library. They do not constitute a formal proof of the reduction.

The author directed the research. OpenAI Codex contributed to the construction, mathematical arguments, programming, writing and checking. This manuscript has not been peer reviewed. No priority claim is made.

# References

\raggedright

1. Tomasz Mańdziuk and Emanuele Ventura. *Symmetrization maps and minimal border rank Comon's conjecture*. [arXiv:2411.05721v2](https://arxiv.org/html/2411.05721v2), 2026.
2. Shmuel Friedland. *Remarks on the symmetric rank of symmetric tensors*. [arXiv:1505.00860v4](https://arxiv.org/abs/1505.00860v4), 2016.
3. Aditya Reddy Pullagurla. *Ordinary and symmetric border rank of complex cubics one above the flattening bound*. [Zenodo, version 1](https://doi.org/10.5281/zenodo.24864382), 2026.
4. Karthik Sheshadri. *Coefficient-space computation and arithmetic tensor complexity: Deterministic algorithms, integral descent, and smoothability*. [arXiv:2612.00999v1](https://arxiv.org/abs/2612.00999v1), 2026.
5. The Stacks Project Authors. *Valuation rings*, [Tag 00IA](https://stacks.math.columbia.edu/tag/00IA), Lemma 10.50.2. Consulted 16 December 2026.
6. The Stacks Project Authors. *Henselian local rings*, [Tag 04GE](https://stacks.math.columbia.edu/tag/04GE), Lemma 10.153.3, conditions (1) and (8). Consulted 16 December 2026.
7. The Stacks Project Authors. *Étale morphisms*, [Tag 03PC](https://stacks.math.columbia.edu/tag/03PC), Proposition 59.26.2(3). Consulted 16 December 2026.
8. J. M. Landsberg. *Geometry and Complexity Theory*. [Author's prepublication version](https://people.tamu.edu/~jml/simonsclass.pdf#page=149), copyright 2016, p. 139. Consulted 16 December 2026.
9. Jeroen Zuiddam. *A note on the gap between rank and border rank*. [arXiv:1504.05597v2](https://arxiv.org/abs/1504.05597v2), 2017.
10. Luke Oeding. *Report on "Geometry and representation theory of tensors for computer science, statistics and other areas."* [arXiv:0810.3940v1](https://arxiv.org/abs/0810.3940v1), 2008.
11. Jarosław Buczyński, Adam Ginensky and J. M. Landsberg. *Determinantal equations for secant varieties and the Eisenbud-Koh-Stillman conjecture*. [arXiv:1007.0192v4](https://arxiv.org/abs/1007.0192v4), 2012.
12. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. [arXiv:2610.24982v1](https://arxiv.org/html/2610.24982v1), 2026.
