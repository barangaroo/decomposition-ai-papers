**Abstract.** Alternating least squares (ALS) fits a sum of $k$ rank-one terms to a three-way tensor by replacing one whole factor matrix at a time with a minimizer of the squared residual. Arvanitakis, Srinivas and Vijayaraghavan asked whether a randomly started ALS method can fit tensors with Gaussian-perturbed factors of rank $r$ using $k=o(r^2)$ terms. A recent construction does this in exact arithmetic with four whole-mode updates at width $8r-1$, and with three updates at width $2r-1$ when the first choice among tied minimizers reads a residual vector. We prove four limits of such finite exact constructions. (1) From any fixed starting factors of full column rank in an order-$d$ problem, with mode sizes at least $k+r$, almost surely no finite sequence of whole-mode updates fits exactly when $k<r^{d-1}$, and the first update that has visited every mode fits exactly when $k\ge r^{d-1}$. Tan and Wang proved this threshold for jointly generic targets and starts; here every full-rank start is covered. (2) At width $2r-1$, $r\ge3$, three updates cannot fit exactly if the first one sees only its own least-squares objective, constant term included. (3) Four updates at width $2r-1$ cannot fit exactly for $r\ge37$ when the mode left untouched by the first two updates starts with a column span of dimension at most two and the first two updates see only least-squares objectives. (4) Four updates at width $2r-1$ cannot fit exactly for $r\ge131072$ and $n\ge3r-1$ from any input-independent start, when the first two updates see only least-squares objectives and the third is a least-squares minimizer. The arithmetic model allows field operations, comparisons and real root extractions; all statements hold with probability one over the Gaussian perturbation. The proofs are written; exact computer checks test their finite ingredients. None of the statements concerns approximate fitting.

# Introduction {#sec-intro}

Let $A,B,C\in\mathbb R^{n\times r}$ and $T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i$, where $a_i,b_i,c_i$ are the columns. A fit of width $k$ is a triple $X,Y,Z$ of $n\times k$ matrices, and its residual is $\|T-\sum_{j=1}^k x_j\otimes y_j\otimes z_j\|_F^2$. A *whole-mode update* replaces one of the three matrices by a global minimizer of this residual with the other two held fixed. Such a minimizer always exists; it is unique when the design matrix of the update has independent columns, and otherwise it can be chosen from an affine set.

Arvanitakis, Srinivas and Vijayaraghavan [ASV26, §2, Open Problem 2] ask whether $k(r)=o(r^2)$ terms suffice for an ALS or gradient method from random initialization on tensors whose factors are arbitrary matrices plus small Gaussian perturbations; their earlier guarantee uses $k=O(r^2)$ [ASV25]. Their Open Problem 3 asks conversely whether $k\le r^{1+c}$ forces convergence to a positive objective value with constant probability [ASV26, §2]. The same algorithmic question, with precise conventions on exact real arithmetic, smoothing and initialization, is entry TR-09 of an open-problem catalogue [TR09]. In exact arithmetic, Pullagurla [Pul26, Theorems 1 and 9] gives four whole-mode updates at width $8r-1$ from structured input-independent starts with a prescribed choice among tied minimizers, and three whole-mode updates at width $2r-1$ when the first tie choice reads the residual of the first least-squares problem. Esa [Esa26, Theorem 1] gives width $11r$ with $66r-4$ least-squares minimizations over proper subsets of the columns of one mode, each with a unique minimizer; at the cited revision the catalogue lists TR-09 with status "Lean verified" on the strength of this theorem and a Lean proof of it [TR09]. The number $2r-1$ is the least length of an exact decomposition whose entries are obtained from the entries of $T$ by field operations, comparisons and real root extractions, for $r\ge3$ [Pul26, Theorems 3 and 13]. Holden [Hol26, Theorem 7.1] gives an algebraic, non-ALS recovery with $2r-1$ terms.

This note asks what such finite exact constructions cannot do. Its statements are about exact termination after finitely many updates in restricted models; they are not lower bounds of the kind asked for in Open Problem 3, which concerns approximate fitting. The nearest impossibility-type results we know are those of Zhang, Tang, Yin, Chen, Qian and Zou [Zha26, §4.1.2, Theorems 4.2 and 4.3], for $r<k\le r^{5/4}$: a positive limiting objective with probability at least $1/4$ for ALS and gradient descent in which one factor is confined to the span of its starting value, and a positive limiting loss for a half-relaxed parallel ALS on the event of a trajectory certificate. Those statements concern approximate fitting by modified methods, and they do not overlap with ours. Tan and Wang [TW26, Theorem 2.1] proved that for an order-$d$ tensor the least width at which whole-mode ALS terminates exactly after finitely many updates, for almost every joint choice of target factors and initialization, is $r^{d-1}$. Below that width their obstruction is for almost every start; it says nothing at the singular starts used in [Pul26] and [Esa26], as each of these papers points out for its own starts [Pul26, §1.2], [Esa26, §1]. Our four results are as follows. Precise statements are in the sections indicated.

* **Theorem 1 (Section \ref{sec-full}).** For order $d\ge3$, mode sizes $n_i\ge k+r$ and *every* fixed starting tuple with full column rank in each mode, almost surely over the smoothed target, simultaneously for every finite word of whole-mode updates: if $k<r^{d-1}$, no update fits exactly; if $k\ge r^{d-1}$, the update that first completes a visit to every mode fits exactly. So correlated but full-rank starts cannot replace the rank-deficient starts of [Pul26].
* **Theorem 2 (Section \ref{sec-three}).** At width $2r-1$ with $r\ge3$ and $n\ge r$, at most three whole-mode changes fit exactly with probability zero if the first change is a least-squares minimizer chosen using only its own quadratic objective (constant term included), the starting factors and independent randomness. The three-update method of [Pul26, Theorem 9] reads the residual vector, so it is outside this model.
* **Theorem 3 (Section \ref{sec-twotags}).** At width $2r-1$, $r\ge37$, $n\ge r$, at most four changes fit exactly with probability zero if every mode left unchanged by the first two distinct changes starts with a column span of dimension at most two, and the first two changes are least-squares minimizers that read only the quadratic objectives seen so far.
* **Theorem 4 (Section \ref{sec-four}).** At width $2r-1$, $r\ge131072$, $n\ge3r-1$, at most four changes fit exactly with probability zero from any input-independent start, if every change is a least-squares minimizer that reads only the quadratic objectives seen so far; for the two orders that are not already excluded by Theorem 2, the third and fourth changes may read the whole tensor and the fourth need not minimize anything.

A search on 24 December 2026 (arXiv, OpenAlex, a theorem-statement index, zbMATH Open, Zenodo, GitHub code and repositories, the TR-09 catalogue and its pull requests, and the web; log in the archive file `SEARCH_LOG_2026-12-24.md`) found no earlier statement of Theorems 1–4; this is not a claim of priority.

The arithmetic model in Theorems 2–4 allows field operations, comparisons, arbitrary real root extractions with real intermediate values, countably many real constants and an independent random tape. The constant $131072=2^{17}$ comes from crude dimension counts and is not optimized. Figure 1 shows how the statements depend on each other. Table 1 places them next to the known constructions.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\begin{tikzpicture}[x=1cm,y=1cm,every node/.style={font=\footnotesize},
  box/.style={draw,rounded corners=2pt,align=center,inner sep=2.5pt,minimum height=7mm},
  thm/.style={draw,very thick,rounded corners=2pt,align=center,inner sep=2.5pt,minimum height=7mm},
  inp/.style={draw,dashed,align=center,inner sep=2.5pt,minimum height=7mm},
  arr/.style={-latex,thick}]
\node[box] (L34) at (-6.4,3.2) {Lemmas 3--5\\free variables,\\dominance};
\node[box] (L6) at (-6.4,1.6) {Lemma 6\\Fourier witness};
\node[thm] (T1) at (-6.4,-0.2) {Theorem 1\\fixed full-rank\\starts, $r^{d-1}$};
\node[inp] (P) at (-1.6,3.3) {[Pul26, Thm 13]\\three-cycles};
\node[box] (L7) at (1.4,3.3) {Lemma 7\\reciprocal rank two};
\node[box] (L9) at (-3.9,1.9) {Lemma 9\\bilinear\\observation};
\node[box] (L2) at (-1.6,1.9) {Lemma 2\\radical towers};
\node[box] (L8) at (1.4,1.9) {Lemma 8\\one-row rigidity};
\node[box] (L10) at (4.4,1.9) {Lemma 10\\degree of output};
\node[box] (L1112) at (-2.2,0.3) {Lemmas 11--12};
\node[box] (L1317) at (1.4,0.3) {Lemmas 13--17};
\node[box] (L1825) at (4.8,0.3) {Lemmas 18--25};
\node[thm] (T2) at (-2.2,-1.0) {Theorem 2\\three updates};
\node[thm] (T3) at (1.4,-1.0) {Theorem 3\\two slice directions};
\node[thm] (T4) at (4.8,-1.0) {Theorem 4\\four updates};
\draw[arr] (L34)--(L6); \draw[arr] (L6)--(T1);
\draw[arr] (P)--(L2); \draw[arr] (L2)--(L7); \draw[arr] (L7)--(L8); \draw[arr] (L7)--(L10);
\draw[arr] (L9)--(L1112); \draw[arr] (L8)--(L1112); \draw[arr] (L8)--(L1317);
\draw[arr] (L10)--(L1317); \draw[arr] (L10)--(L1825);
\draw[arr] (L1112)--(T2); \draw[arr] (L1317)--(T3); \draw[arr] (L1825)--(T4);
\draw[arr] (L1112.south east) to[bend right=10] (L1317.south west);
\draw[arr] (L9.south) |- (6.6,-1.85) |- (L1825.east);
\draw[arr] (L1317.east)--(L1825.west);
\end{tikzpicture}
\captionof{figure}{Proof map. Thick boxes are the main theorems; the dashed box is the cited input (the three-cycle argument of [Pul26], reproved in Lemma 2). Theorems 3 and 4 use Lemmas 11--12 to dispose of the update orders in which the first updated mode is never changed again (arrows from Lemmas 11--12 to Lemmas 13--17, and on to Lemmas 18--25, which also reuse Lemma 14). Schematic: no numbers are drawn.}
\end{minipage}\par\medskip
```

: Finite exact fitting by whole-mode ALS for tensors with Gaussian-perturbed factors of rank $r$ (order three unless stated). "First choice" is the information used to pick the first minimizer. Rows marked "this note" are impossibility results with probability one.

| Source | Width | Updates | Start | First choice | Result |
|---|---|---|---|---|---|
| [TW26, Thm 2.1] | $k\ge r^{d-1}$ | one sweep | almost every | any minimizer | exact fit |
| [TW26, Thm 2.1, Cor. 7.5] | $k<r^{d-1}$ | any finite word | almost every | any minimizer | no exact fit |
| [Pul26, Thms 1, 11] | $8r-1$ | 4 | structured, rank deficient | prescribed average | exact fit |
| [Pul26, Thm 9] | $2r-1$ | 3 | structured | reads residual vector | exact fit |
| [Esa26, Thm 1] | $11r$ | $66r-4$ column-block minimizations | axis frame, random signs | unique | exact fit |
| Theorem 1, this note | $k<r^{d-1}$ | any finite word | every full column rank | any minimizer | no exact fit |
| Theorem 1, this note | $k\ge r^{d-1}$ | first visit of all modes | every full column rank | any minimizer | exact fit |
| Theorem 2, this note | $2r-1$, $r\ge3$ | $\le3$ | any input-independent | own quadratic only | no exact fit |
| Theorem 3, this note | $2r-1$, $r\ge37$ | $\le4$ | mode untouched by the first two updates: span $\le2$ | quadratics only | no exact fit |
| Theorem 4, this note | $2r-1$, $r\ge131072$, $n\ge3r-1$ | $\le4$ | any input-independent | quadratics only | no exact fit |

# Setting {#sec-setting}

**Smoothed input.** Fix $n\ge r$ and arbitrary real base matrices $\bar A,\bar B,\bar C\in\mathbb R^{n\times r}$. Add independent centred Gaussian entries of a common variance $\sigma^2>0$ to all $3nr$ entries, giving $A,B,C$, and put $T=\sum_i a_i\otimes b_i\otimes c_i$. All statements below hold for every choice of base matrices and every $\sigma>0$; for order $d$ the same convention applies to $d$ factor matrices $A_1,\dots,A_d$ with $A_i\in\mathbb R^{n_i\times r}$.

**Notation.** For matrices with the same number of columns, $X\odot Y$ is the matrix whose $j$th column is $x_j\otimes y_j$, and $*$ is the entrywise product. For a matrix $V$, $V'$ denotes its leading $r$ rows. The mode-one unfolding of $T$ is $A(B\odot C)^\top$. With $Y,Z$ fixed, the update of the first mode minimizes $\|A(B\odot C)^\top-X(Y\odot Z)^\top\|_F^2$, and every minimizer satisfies the normal equations
$$
\begin{aligned}
&X\,(Y\odot Z)^\top(Y\odot Z)=A\,(B\odot C)^\top(Y\odot Z),\\
&(Y\odot Z)^\top(Y\odot Z)=(Y^\top Y)*(Z^\top Z),\qquad (B\odot C)^\top(Y\odot Z)=(B^\top Y)*(C^\top Z).
\end{aligned} \tag{2.1}
$$
The *restricted quadratic* of this update is the polynomial $X\mapsto\|A(B\odot C)^\top-X(Y\odot Z)^\top\|_F^2$; its coefficients are the entries of $(Y\odot Z)^\top(Y\odot Z)$, of $A(B\odot C)^\top(Y\odot Z)$, and the constant term $\tau=\|T\|_F^2$.

**Arithmetic model.** A *program* computes from given real numbers using field operations, comparisons, extraction of real roots $x\mapsto x^{1/a}$ of positive integer order whenever the result is real, countably many fixed real constants, and an independent random tape; every output uses finitely many operations, and the map from inputs and tape to outputs is measurable. For a countable subfield $K\subset\mathbb R$ and a subfield $F\supseteq K$ of $\mathbb R$ let $R(F)$ be the smallest subfield of $\mathbb R$ containing $F$ and containing every real $x$ with $x^a\in R(F)$ for some integer $a\ge1$. For a fixed tape, every value computed by a program from inputs generating $F$ over $K$ lies in $R(F)$ when $K$ contains the constants; every branch is finite.

**Algebraic independence and derivations.** Let $K$ be a countable subfield of $\mathbb R$. Almost surely the $3nr$ entries of $A,B,C$ are algebraically independent over $K$, since countably many nonzero polynomials are excluded and each zero set has Lebesgue measure zero. All derivations below are derivations of fields of characteristic zero that vanish on $K$. We use three standard facts, proved here for completeness.

**Lemma 1 (derivations).** Let $F_0=K(A,B,C)$ with the entries algebraically independent, and let $L\supseteq F_0$ be a finite algebraic extension. (a) Any assignment of values in $L$ to the entries of $A,B,C$ extends uniquely to a derivation of $L$. (b) If every element of a subfield $F\subseteq L$ has derivative zero, so does every element of $L$ algebraic over $F$. (c) Let $F$ be a subfield with $K\subseteq F\subseteq L$. For $x_1,\dots,x_s\in L$, the dimension over $L$ of the space of vectors $(\partial x_1,\dots,\partial x_s)$, as $\partial$ runs over derivations of $L$ vanishing on $F$, equals the transcendence degree of $F(x_1,\dots,x_s)$ over $F$.

*Proof.* (a) A derivation of $F_0$ into $L$ is determined by arbitrary values on the free generators. For a primitive element $\alpha$ of $L$ over $F_0$ with minimal polynomial $f$, set $\partial\alpha=-(\partial f)(\alpha)/f'(\alpha)$, where $\partial f$ differentiates the coefficients only; $f'(\alpha)\ne0$ in characteristic zero, and this is the only value compatible with $f(\alpha)=0$. (b) If $g(\beta)=0$ is the minimal polynomial of $\beta$ over $F$, then $0=\partial(g(\beta))=g'(\beta)\partial\beta$ because the coefficients of $g$ have derivative zero. (c) Let $x_{i_1},\dots,x_{i_p}$ be a transcendence basis of $F(x_1,\dots,x_s)$ over $F$. The entries of $A,B,C$ generate $L$ over $F$ up to algebraic elements, so the basis extends by some of these entries to a transcendence basis $t$ of $L$ over $F$; then $L$ is finite algebraic over the purely transcendental field $F(t)$. A derivation of $F(t)$ into $L$ vanishing on $F$ takes arbitrary values on $t$, and it extends uniquely to $L$ by the primitive-element argument of (a) with $F(t)$ in place of $F_0$. So the values of $\partial x_{i_1},\dots,\partial x_{i_p}$ are arbitrary, and by (b), applied to the difference of two derivations that agree on $F(x_{i_1},\dots,x_{i_p})$, the other $\partial x_i$ are determined by them. For $F=K$ this is the count used most often. $\square$

Every *dimension count* below is an application of Lemma 1(c): if $x$ is a tuple and a family of derivations vanishing on $F$ moves $x$ through a space of dimension $q$, then the transcendence degree of $x$ over $F$ is at least $q$.

**Lemma 2 (contractions over radical towers).** Let $r\ge3$, let $K$ be countable and assume the entries of $A,B,C$ are algebraically independent over $K$. Put $L=K(T)$. (a) For every finite set $S\subset R(L)$ and every three-cycle $\sigma$ of the hidden column indices, the automorphism of $K(A,B,C)$ that permutes the columns of $A,B,C$ simultaneously by $\sigma$ extends to an automorphism of order three of a field containing $K(A,B,C)$ and $S$, fixing $S$ pointwise. (b) If $0\ne z\in R(L)^r$, then $z^\top a'_j\ne0$ for every $j$, and the same holds in the other two modes.

*Proof.* This is the argument of [Pul26, proof of Theorem 13]. Simultaneously permuting the hidden column indices of $A,B,C$ by a three-cycle $\sigma$ defines an automorphism of $F_0=K(A,B,C)$ fixing $L$ pointwise, with $\sigma^3=1$; for $r\ge3$ any index $j$ is moved to any other index by some three-cycle. The finitely many elements of $S$ (for (b), the entries of $z$) lie in a finite tower $L=L_0\subset L_1\subset\dots\subset L_t$ with $L_{s+1}=L_s(x_s)$, $x_s$ real, $x_s^{p_s}\in L_s$, $p_s$ prime. Put $F_s=F_0L_s$. Inductively extend $\sigma$ to $F_s$, fixing $L_s$ pointwise, with $\sigma^3=1$. Let $a=x_s^{p_s}\in L_s$. If $X^{p_s}-a$ has a root in the real field $F_s$, then $x_s\in F_s$ (the only real roots are $\pm x_s$), and $\sigma$ permutes the at most two real roots in $F_s$ with $\sigma^3=1$, so it fixes $x_s$. Otherwise $X^{p_s}-a$ is irreducible over $F_s$: for $p_s=2$ a proper factor is linear, hence a root; for odd $p_s$ a monic factor of degree $0<e<p_s$ has constant term $\pm b$ with $b^{p_s}=a^e$ (replace $b$ by $-b$ if needed), and with $eu+p_sv=1$ the element $b^ua^v$ is a root in $F_s$. Then $\sigma$ extends to $F_s[X]/(X^{p_s}-a)$ by fixing $X$. This proves (a) with $S$ contained in $L_t$. For (b), if $z^\top a'_j=0$, applying the three-cycles gives $z^\top a'_i=0$ for all $i$, so $z^\top A'=0$; but $A'$ is invertible almost surely, so $z=0$. $\square$

**Exact output.** A program *fits exactly* if its final factors satisfy $\sum_j x_j\otimes y_j\otimes z_j=T$. Throughout, the initialization and tape are independent of the input. Fix the tape and include all initial entries, all constants and the tape in $K$; this is a countable field. Every exceptional set below is a null set for each fixed tape, and integrating over the tape, and taking a countable union over specified procedures, preserves probability zero.

# Fixed full-rank starts {#sec-full}

Here the order is $d\ge3$ and the factors are $A_i\in\mathbb R^{n_i\times r}$. Each change replaces one factor matrix by any global least-squares minimizer, with the others fixed.

**Theorem 1.** Fix $d\ge3$, $r,k\ge1$ and $n_i\ge k+r$. Fix any starting factors $L_i\in\mathbb R^{n_i\times k}$ of full column rank $k$. Almost surely over the smoothed target, simultaneously for every finite word of mode changes, including repeated letters, adaptive choices of the next mode and arbitrary choices among tied minimizers:

1. every change before the one that first completes a visit to every mode has a unique minimizer, and the fit before that change is inexact;
2. if $k<r^{d-1}$, every change has a unique minimizer and no finite word fits exactly;
3. if $k\ge r^{d-1}$, the change that first completes a visit to every mode fits exactly, whatever minimizer it takes, and every later change keeps the fit exact.

The starting matrix of the first updated mode is overwritten before it is used, so it may be arbitrary. Integrating over an input-independent random start whose factors have full column rank almost surely gives the same conclusions for almost every start; this need not hold at every point of the support of a continuous law (for $k=r$ and Gaussian starts, the support contains starts equal to the true factors). Tan and Wang proved the threshold for almost every joint choice of target and start, with one sweep at and above the threshold, and for every fixed target at $k=r^{d-1}$ [TW26, Theorem 2.1]; their Corollary 7.6 records that the lower bound for every fixed target is not known to them. Theorem 1 fixes the start instead of the target.

Write $G_i=A_i^\top A_i$, $F_i=L_i^\top L_i$, $W_i=A_i^\top L_i$. A set of matrices is *dense* if no nonzero polynomial in its independent scalar coordinates vanishes on it (for symmetric matrices, the upper triangle); a rational map is *dominant* if its image is dense. Every nonzero polynomial condition on the target variables then holds almost surely.

**Lemma 3 (free variables).** The matrices $G_i,W_i$ ($1\le i\le d$), with each $G_i$ symmetric, form a dense set as the target varies.

*Proof.* Given any $W_i$, take $A_i=L_iF_i^{-1}W_i^\top+E_i$ with $L_i^\top E_i=0$. Since $n_i-k\ge r$, $E_i^\top E_i$ can be any positive definite matrix, so $G_i-W_iF_i^{-1}W_i^\top$ ranges over the positive definite cone, an open set. The image of the target-to-$(G_i,W_i)$ map contains an open set, hence is dense. $\square$

As long as every update has a unique minimizer, a visited mode $j$ carries a factor of the form $A_jP_j$ for some $r\times k$ matrix $P_j$, because the right side of (2.1) lies in the column space of $A_j$. Put $(U_j,H_j)=(G_jP_j,\,P_j^\top G_jP_j)$ for a visited mode and $(U_j,H_j)=(W_j,F_j)$ for an unvisited mode. By (2.1), an update of mode $i$ whose design Gram matrix is invertible gives
$$
P_i=\Big(\mathop{*}_{j\ne i}U_j\Big)\Big(\mathop{*}_{j\ne i}H_j\Big)^{-1}. \tag{3.1}
$$
If an unvisited mode is among the fixed ones and every visited column is nonzero, the design has independent columns: a linear functional dual to one column of the unvisited start kills the other slots in that mode.

**Lemma 4 (dominance in one argument).** Suppose at least one unvisited mode is held fixed while mode $l$ is updated, and all the other arguments of (3.1) together with the $G_i$ are free variables. Replacing one visited argument $P_j$ by the output $P_l$, keeping the other arguments, is dominant. Replacing an unvisited argument $W_j$ by the output is also dominant, even if it is the only unvisited argument held fixed.

*Proof.* For $W_j$: the Gram factor in (3.1) does not involve $W_j$; generically every entry of the product of the other numerator factors is nonzero, and entrywise multiplication by it followed by right multiplication by an invertible matrix is an invertible linear map. For $P_j=P$: write $G=G_j$ and combine the remaining numerator and denominator factors into $V$ and $F$, so the map is
$$
P\longmapsto\big((GP)*V\big)\big((P^\top GP)*F\big)^{-1}. \tag{3.2}
$$
It suffices to find a point where the denominator is invertible and the partial derivative in $P$ is nonsingular. Specialize every other visited argument to $P_i=\mathbf 1_r\mathbf 1_k^\top$ with $G_i=I$, so that $U_i=\mathbf 1_r\mathbf 1_k^\top$ and $H_i=r\,\mathbf 1_k\mathbf 1_k^\top$ only rescale the entrywise products; the remaining unvisited Grams $F_i$ are fixed and at least one is positive definite, so $F$ is the Gram matrix of independent product columns and is positive definite. Set $G=I$, $u=\mathbf 1_r$ and $V=uw^\top$ (possible by choosing one free unvisited cross-product equal to $uw^\top$), with every entry of $w$ and of $F^{-1}w$ nonzero. At $P=u\mathbf 1_k^\top$ split variations into those parallel to $u$ in each column and those orthogonal to $u$. Along $P=up^\top$, (3.2) equals $\tfrac1r uw^\top F^{-1}\operatorname{diag}(p)^{-1}$, whose derivative on parallel changes is invertible at $p=\mathbf 1$. For a transverse change $E$ with $u^\top E=0$ the first derivative of $P^\top P$ vanishes and the derivative of (3.2) is $E\operatorname{diag}(w)F^{-1}/r$, an invertible map of the transverse space to itself. The full Jacobian is block triangular with these invertible blocks. By the inverse function theorem the map is open near this point, hence dominant. The specialization need not satisfy the positivity constraints of Lemma 3: we test a rational map on independent coordinates. $\square$

**Lemma 5 (the state before the last new mode).** After a nonempty prefix that has not visited every mode, let $l$ be the last updated mode. The collection
$$
(G_i)_{i=1}^d,\qquad (P_j)_{j\text{ visited},\,j\ne l},\qquad (W_j)_{j\text{ unvisited}} \tag{3.3}
$$
is the output of a dominant rational map, $P_l$ is given by (3.1) from it, every update in the prefix is unique and every installed column is nonzero, generically. Immediately before the change that visits the last unvisited mode $i_{\rm last}$, the matrices $(G_i)_i$ and $(P_j)_{j\ne i_{\rm last}}$ are free variables.

*Proof.* At the first update use Lemma 3, discarding the overwritten cross-product; (3.1) is defined because the starting Grams are positive definite, and its output has no zero column generically by varying one unvisited argument (Lemma 4). If the next update is again $l$, its solution is unchanged. If the next mode $j$ differs, the new collection replaces one old argument by $P_l$ ($P_j$ if $j$ was visited, $W_j$ otherwise), and this replacement is dominant by Lemma 4 applied to the preceding update. Dominant rational maps compose. While some mode is still unvisited after the new change, its Gram matrix is generically invertible by the dual-functional argument, and the output has nonzero columns by varying a remaining $W$. Before the last new mode, the same replacement drops its $W$. $\square$

*Proof of Theorem 1, parts 1 and 3.* Before every mode is visited, the column span of the unfolding of $T$ in an unvisited mode $i$ is $\operatorname{col}A_i$ (full ranks of the true factors and a dual functional), and almost surely $\operatorname{col}A_i\not\subseteq\operatorname{col}L_i$ since $n_i>k$; so the fit is inexact. If $k\ge r^{d-1}$, Lemma 5 makes the $P_j$, $j\ne i_{\rm last}$, free before the last new mode is updated. The products of their columns then span the whole $r^{d-1}$-dimensional product space generically (witness: one slot for each tuple of coordinate vectors), so the column space of the design contains every product of true columns and the least-squares optimum is zero. A tied minimizer may put columns outside the true spaces, but every minimizer attains zero, and no later minimizer can increase the residual. $\square$

**Lemma 6 (Fourier witness).** Let $k<r^{d-1}$. Take any finite word containing every mode and start just before its first visit to the last mode. Every design Gram determinant used in a later application of (3.1), and the final squared residual, are nonzero rational functions of the free variables of Lemma 5.

*Proof.* After this point all factors lie in the true column spaces, and every design Gram, every contraction with a true term and the squared residual are computed from the $P_j$ and $G_i$ by entrywise products of inner products. These are rational identities, so they may be tested at complex values, still using transposes and no conjugation. Let $\omega=e^{2\pi i/r}$. On the leading $r$ coordinates (indexed $0,\dots,r-1$) take every true factor equal to $(\omega^{ab})_{a,b}$, one of them scaled by $1/r$, with zeros elsewhere. Then the true tensor equals one on the $r^{d-1}$ leading tuples whose indices sum to zero modulo $r$, and zero elsewhere. Choose any $k$ distinct tuples of this support, and choose each visited $P_j$ so that the current columns are the corresponding coordinate vectors. In every mode, the products of the other $d-1$ chosen coordinates are distinct, since a support tuple is determined by any $d-1$ of its entries. Their Gram matrix is the identity, and contracting the target with each of them returns the omitted coordinate vector. Hence every later update keeps the chosen tuples with unit coefficients, every denominator is invertible, and the final squared residual is $r^{d-1}-k>0$. $\square$

This witness is a variant of the Fourier configuration of Tan and Wang [TW26, §3, Lemma 3.2], who take the diagonal tensor as target and Fourier vectors as iterates; here the roles are exchanged by a Fourier change of coordinates in every mode, and the chosen tuples need not form a negation-invariant set. What Theorem 1 adds is that the witness is reached from the free variables of Lemma 5, which exist for every fixed full-rank start.

*Proof of Theorem 1, part 2.* By Lemma 6, for each word the conditions "all later design Grams are invertible and the final residual is nonzero" pull back to nonzero rational conditions on the real target variables. There are countably many words; excluding all their zero sets and denominators gives one full-measure set on which part 2 holds for every word at once. Adaptive choices need no regularity, since each run follows some word. $\square$

# Exact outputs at the field minimum {#sec-structure}

From now on the order is three, $m=2r-1$, $r\ge3$, and $K$ contains the initial entries, constants and tape. Assume the entries of $A,B,C$ are algebraically independent over $K$; all conclusions are pointwise at such a tuple.

**Lemma 7 (structure of an exact output).** Let $(X,Y,Z)$ be an exact output of width $m$ whose entries lie in $R(K(T))$. Put $P=(A')^{-1}X'$, $Q=(B')^{-1}Y'$, $U=(C')^{-1}Z'$. Then
$$
\sum_{j=1}^m p_j\otimes q_j\otimes u_j=\sum_{i=1}^r e_i\otimes e_i\otimes e_i, \tag{4.1}
$$
every $r$ columns of each of $P,Q,U$ are independent, all their entries are nonzero, and the matrix $(1/P_{ij})$ of entrywise reciprocals of $P$ has rank exactly two (likewise for $Q$, $U$). Moreover $X=AP$, $Y=BQ$, $Z=CU$ on all $n$ rows.

*Proof.* Restricting all modes to the leading $r$ coordinates and multiplying by the inverses of $A',B',C'$ gives (4.1). By Lemma 2, every nonzero contraction over $R(K(T))$ of the restricted tensor in mode one is a nonsingular matrix. If some $r$ columns of $X'$ were dependent over $\mathbb R$, they would be dependent over their coefficient field (determinant test), and a nonzero covector over that field annihilating them would contract the output to at most $r-1$ terms, contradicting nonsingularity. If one coordinate of $p_j$ vanished, then by the three-cycles of Lemma 2, which fix $X'$, all coordinates of $p_j$ would vanish, contradicting independence. The same holds in all modes.

Write $P_j,Q_l$ for *rows* now. Contracting (4.1) with $e_j$ in mode one and $e_l$ in mode two shows that the vector $P_j*Q_l$ lies in $\ker U$ (viewed as a space of $m$-vectors) whenever $j\ne l$. For fixed $j$ these $r-1$ vectors are independent (rows of $Q$ are independent and $P_j$ has no zero entry), hence a basis of the $(r-1)$-dimensional kernel. So $w*(1/P_j)\in\operatorname{row}Q$ for every $w\in\ker U$ and every $j$. Given three slot positions, take $r-2$ other positions and a nonzero $w\in\ker U$ vanishing there; it vanishes nowhere else since any $r$ columns of $U$ are independent. The subspace of $\operatorname{row}Q$ vanishing at those $r-2$ positions has dimension two. Restricting to the three positions and dividing by $w$ shows that every three columns of the reciprocal matrix have rank at most two; two proportional reciprocal rows would give proportional rows of $P$. So the reciprocal matrix has rank two.

For the physical rows: the products $y'_j\otimes z'_j$ ($1\le j\le m$) are independent. Indeed, for a fixed slot, partition the other $2r-2$ slots into two sets of $r-1$; in each of the two modes choose a functional vanishing on the columns of one set and not on the fixed column. Their product isolates the slot. Hence row $i$ of $X$ is determined by the slice $T_{i,:,:}$ restricted to leading coordinates, and $AP$ satisfies the same equations. The other modes are identical. $\square$

**Lemma 8 (one-row rigidity).** In the situation of Lemma 7, let $\partial$ be a derivation of a finite algebraic extension of $K(A,B,C)$ containing the output entries, and suppose $\partial P=e_j\lambda^\top P$ for some index $j$ and some $\lambda\in\mathbb R^r$ (in the field). Then $\lambda_l=0$ for all $l\ne j$. In particular no factor of an exact output can equal its starting value: an exact program changes every mode.

*Proof.* Put $U_l=1/P_l$ (entrywise, rows). The $r-1$ rows $U_l$ with $l\ne j$ are unchanged and span the reciprocal plane (Lemma 7), so differentiating the expansion of $U_j$ in two of them shows that $\partial U_j$ lies in the plane too. Choose $i\ne j$ and put $t=U_i/U_j$ entrywise; write $U_l=U_j*(a_l+b_lt)$ with $a_j=1$, $b_j=0$ and $b_l\ne0$ for $l\ne j$. The $m$ entries of $t$ are distinct: a repetition would make two columns of the reciprocal matrix proportional, hence two columns of $P$. Since $\partial P_j=\sum_l\lambda_lP_l$, dividing $-\partial U_j=U_j^{2}*\partial P_j$ by $U_j$ gives at the $m$ entries of $t$ the identity $\sum_{l=1}^r\lambda_l/(a_l+b_lt)=c+dt$ for some $c,d$. Clearing the $r-1$ linear denominators gives a polynomial identity of degree at most $r<m$ at $m$ distinct points, hence an identity of polynomials; comparing the coefficient of $t^r$ forces $d=0$, and then $\lambda^\top P=cP_j$, so $\lambda_l=0$ for $l\ne j$ by independence of the rows of $P$.

If $X$ is the unchanged starting factor, set $\partial A=-Ae_je_i^\top$ for distinct $i,j$ and $\partial B=\partial C=0$; this extends to the output entries (Lemma 1), $\partial X=0$ since $X$ has entries in $K$, and differentiating $X'=A'P$ gives $\partial P=e_je_i^\top P$, a contradiction. $\square$

**Lemma 9 (size of a bilinear observation).** Let $D$ be an $n^2\times m$ matrix over a field $F\supseteq K$, of rank $d$, and let $\phi(b,c)=D^\top(b\otimes c)$. If $b,c\in\mathbb R^n$ have entries algebraically independent over $F$ and $p$ is the transcendence degree over $F$ of the entries of $\phi(b,c)$, then $d\le\lfloor(p+1)^2/4\rfloor$, that is, $p\ge2\sqrt d-1$.

*Proof.* Row-reduce the $m$ bilinear forms in a fixed monomial order. The $d$ distinct leading monomials $b_sc_t$ are the edges of a simple bipartite graph. For a spanning forest of its nonisolated vertices, the corresponding forms are algebraically independent: the exponent vectors of their leading monomials are linearly independent (remove leaves), so distinct monomials in these forms have distinct leading monomials and no polynomial relation is possible. If the components have sides $a_i,b_i$ and $w_i=a_i+b_i-1$ edges in the forest, then $\sum w_i\le p$ and $d\le\sum a_ib_i\le\sum(w_i+1)^2/4\le(p+1)^2/4$, merging two components at a time. $\square$

**Lemma 10 (degree of an exact output).** In the situation of Lemma 7, $\operatorname{trdeg}_KQ\le6r-6$ and
$$
\operatorname{trdeg}_K(P,Q,U)\le c:=9r-8. \tag{4.2}
$$

*Proof.* A rank-two matrix with no zero entries is determined by two rows and two columns crossing at a nonsingular minor, so the reciprocal matrix of $Q$, hence $Q$, is determined by $2(r+m-2)=6r-6$ entries. For the joint bound, (4.1) gives $\ker U=P_i*\operatorname{span}\{Q_l:l\ne i\}$ for each $i$ (both sides have dimension $r-1$). So $Q$ and the first row of $P$ determine $\ker U$, and each other row $P_i$ is determined up to a scalar by the linear conditions $P_i*Q_l\in\ker U$ ($l\ne i$): if $x$ is another solution, $x/P_i$ is a diagonal operator preserving $\ker U$; on any $r+1$ positions the part of $\ker U$ supported there is one-dimensional and nonzero at each of those positions (every $r$ columns of $U$ are independent), so the operator is constant on every set of $r+1$ positions, hence scalar. Finally $P,Q$ determine $U$ by independence of the products $p_j\otimes q_j$. This costs at most $(6r-6)+m+(r-1)=9r-8$ parameters. $\square$

# Three updates {#sec-three}

**Theorem 2.** Let $n\ge r\ge3$ and $m=2r-1$. From any input-independent initialization of width $m$, at most three changes of whole factor matrices fit exactly with probability zero, under the following conventions. All values are computed by programs in the sense of Section \ref{sec-setting}. If all three modes change and the first changed mode is never changed again, the first change is a minimizer of its restricted quadratic computed from the starting factors, the tape and the coefficients of that quadratic, including $\tau=\|T\|_F^2$, and from nothing else; later changes may read all of $T$ and need not minimize anything. The output is the final iterate.

With at most three changes and every mode changed (Lemma 8), each mode changes exactly once, so the hypothesis covers all cases. The three-update construction of [Pul26, Theorem 9] chooses its first minimizer using the residual vector of the first least-squares problem, which is not a function of the quadratic; Theorem 2 shows that this extra information cannot be removed. [Pul26, Theorem 9] also states that fewer than three updates cannot fit exactly when $n>m$; Lemma 8 gives this for all $n\ge r$.

Call the first changed mode $X$, and let $D=Y_0\odot Z_0$ be the design built from the starting factors of the other two modes. Put $\phi(b,c)=D^\top(b\otimes c)$, $d=\operatorname{rank}D$, and let $p$ be the transcendence degree of $\phi(b,c)$ over $K$ for independent $b,c$. Let $V$ be the $m\times r$ matrix with columns $v_j=\phi(b_j,c_j)$. By (2.1) the first normal equations are $X(D^\top D)=AV^\top$, and the coefficients of the quadratic are $D^\top D$, $AV^\top$ and $\tau$.

**Lemma 11.** If an exact output exists and the first changed mode is final, then $p\le6-6/r$.

*Proof.* Since $X=AP$ is final, restricting the normal equations to leading rows gives $P(D^\top D)=V^\top$. The entries of $V$ have transcendence degree $rp$ over $K$, because the pairs $(b_j,c_j)$ are disjoint sets of independent variables. But $P$ has transcendence degree at most $2(r+m-2)=6r-6$ by the rank-two argument of Lemma 10. $\square$

**Lemma 12 (a variation invisible to the quadratic).** Under the hypotheses of Lemma 11, for each $j$ the image $W_j$ of the differential of $\phi$ at $(b_j,c_j)$ and the vectors $v_l$, $l\ne j$, form a direct sum of dimension $p+r-1$. In particular $d\ge p+r-1$.

*Proof.* Suppose some $\sum_{l\ne j}\lambda_lv_l$ with a nonzero coefficient lies in $W_j$; all these vectors lie in the $d$-dimensional image of $D^\top$, and linear choices can be made over the field of the entries. Put $\lambda_j=0$, prescribe derivatives of $b_j,c_j$ that change $v_j$ by this combination, keep all other entries of $B,C$ fixed, and set $\partial A=-Ae_j\lambda^\top$. Then $\partial V=V\lambda e_j^\top$ and $\partial(AV^\top)=0$.

There is a second derivation $\delta$ with $\delta A=0$, $\delta V=0$ and $\delta\tau\ne0$. The changes $w=\dot b_j\otimes c_j+b_j\otimes\dot c_j$ span a space of dimension $2n-1$, which exceeds $p$, because $2n-1\ge2r-1>6-6/r\ge p$ by Lemma 11 (at $r=3$: $5>4$). So there is $w\ne0$ with $D^\top w=0$, with coefficients and input changes in $K(b_j,c_j)$. Then $\delta\tau/2=\sum_l\langle a_j,a_l\rangle\langle w,b_l\otimes c_l\rangle$; for $l\ne j$ the second factor is nonzero because $(b_l,c_l)$ is independent of $K(b_j,c_j)$, and the terms involve distinct monomials in the first-mode entries, so $\delta\tau\ne0$.

Replace $\partial$ by $\partial-(\partial\tau/\delta\tau)\delta$. It still has the displayed effect on $A$ and $V$, and now fixes every coefficient of the first quadratic. The entries of $X$ are algebraic over $K$ and those coefficients, so $\partial X=0$ (Lemma 1(b)). Differentiating $X'=A'P$ gives $\partial P=e_j\lambda^\top P$ with $\lambda$ having a nonzero coordinate outside $j$, contradicting Lemma 8. No decision boundary of the program is differentiated: we differentiate identities in a field at a fixed algebraically independent point. $\square$

*Proof of Theorem 2.* Suppose an exact output exists at an algebraically independent point. Since $d\le m$, Lemma 12 gives $p\le r$. Lemmas 9 and 12 give $p+r-1\le d\le(p+1)^2/4$, that is $(p-1)^2\ge4(r-1)$. For $r=3$ use $p\le3$; for $r=4,5$ use $p\le4$ (Lemma 11); for $r\ge6$ use $p\le5$. The left side is then at most $4$, $9$ or $16$, while the right side is at least $8$, $12$ or $20$. This contradiction holds for every order of the modes. $\square$

# Two starting slice directions {#sec-twotags}

**Theorem 3.** Let $r\ge37$, $n\ge r$, $m=2r-1$. Use any input-independent initialization and tape, and at most four whole-mode changes. Assume that each mode left unchanged by the first two distinct changes has a starting column span of dimension at most two. Assume that the first two changes are global minimizers of their restricted quadratics, computed by programs from those quadratics (including constant terms), the quadratics of earlier changes, the starting factors and the tape; later changes may read all of $T$ and need not minimize anything. Then an exact final tensor has probability zero.

*Reduction.* Every mode changes (Lemma 8). If the first changed mode is final as soon as another mode changes, Lemmas 11 and 12 apply unchanged, because they use neither the third change nor how the other two modes are computed; repeated consecutive changes of the first mode see the same quadratic. Up to renaming, the remaining words of length at most four are $X,Y,X,Z$ and $X,Y,Z,X$; in both, $Y$ is final after change two, and the mode $Z$ untouched by the first two changes has a starting span of dimension at most two. Choosing adaptively among finitely many words does not matter, since each is excluded on a full-measure set.

Assume exact output in one of these two orders, at an algebraically independent point; adjoin to $K$ the coefficients of an orthonormal basis $g,h'$ of a plane containing the starting third columns. By Lemma 7, $Y=BQ$ with $\operatorname{trdeg}_KQ\le6r-6$ (Lemma 10), every $r$ columns of $Q$ independent, and $Q$ of rank $r$. Let $Y_0,Z_0$ be the starting factors and $X$ the first update. Put
$$
\begin{aligned}
&D_0=Y_0\odot Z_0,\quad H_0=D_0^\top D_0,\quad D_1=X\odot Z_0,\quad H_1=D_1^\top D_1,\\
&R=C^\top Z_0,\quad W=(B^\top Y_0)*R,\quad M=A^\top X.
\end{aligned}
$$
Let $h=\operatorname{rank}D_0$. A slot is *active* if its starting third column is nonzero; let $a$ be the rank of $Y_0$ on the active slots, $M_*$ the active columns of $M$ and $b=\operatorname{rank}M_*$. By (2.1) and cancellation of $B$,
$$
XH_0=AW,\qquad QH_1=M*R. \tag{6.1}
$$
The entries of $X$ are algebraic over $K$ and the coefficients of the first quadratic ($H_0$, $AW$, $\tau$); the entries of $Y$ are algebraic over $K$, the entries of $X$, and the second quadratic ($H_1$, $B(M*R)$, $\tau$), together with the first quadratic if the second change reads it; every argument below that uses this fact also fixes the first quadratic, so this changes nothing. In this section and the next, derivations act on a finite algebraic extension of $K(A,B,C)$ containing all computed entries, as in Lemma 1.

**Lemma 13.** $b\ge\min(r,h)$ and $(r-a)_+(r-2b)_+\le6r-5$, where $x_+=\max(x,0)$.

*Proof.* The rank of $W$ is $\min(r,h)$: its rows $D_0^\top(b_i\otimes c_i)$ are independent generic samples from the $h$-dimensional row space of $D_0$, and rank-one tensors span. Since $MH_0=A^\top AW$ and $H_0$ vanishes on inactive rows, $b\ge\min(r,h)$. For the inequality, hold $A,C$ fixed and set $\partial B=BS$ with $Y_{0,*}^\top BS=0$ and $S(M*R)=0$, where $Y_{0,*}$ has the active columns. These $S$ include all maps from the quotient by $\operatorname{col}(M*R)$ (dimension at least $(r-2b)_+$, since $\operatorname{rank}(M*R)\le2b$ by expanding the active columns of $M$ and $R$ into rank-one terms) into the kernel of $Y_{0,*}^\top B$ (dimension at least $(r-a)_+$). Imposing $\partial\tau=0$ costs at most one dimension. Every coefficient of the first quadratic is then fixed, so $\partial X=0$; the second quadratic is fixed because $\partial(B(M*R))=BS(M*R)=0$. Hence $\partial Y=0$, so $\partial Q=-SQ$, injectively in $S$. Lemma 1(c) and $\operatorname{trdeg}Q\le6r-6$ give the inequality. $\square$

**Lemma 14.** $b(r-h+a)\le6r-5$. Moreover $h\ge r$, $b=r$, and $h=r+a-u$ with $1\le u\le5$.

*Proof.* Set $\partial A=AS$, hold $C$ fixed and vary $B$ to keep $AW$ fixed, that is $\partial W=-SW$. Row $j$ of $\partial W$ can be any element of $E_j=\{(x^\top Y_0)*R_j:x\in\mathbb R^n\}$, a space of dimension $a$ (every active entry of $R_j$ is nonzero) inside the $h$-dimensional row space of $D_0$, which contains the rows of $W$. Hence the admissible rows $S_j$ with $S_jW\in E_j$ form a space of dimension at least $r-h+a$, independently for each $j$. Vary only the $b$ rows of $S$ corresponding to independent rows of $M_*$, lift linearly to $\partial B$, and impose $\partial\tau=0$. The first update is fixed, so $H_1$ is fixed, and (6.1) gives $(\partial Q)H_1=(S^\top M)*R$, which is injective in these $S$ (independent rows, nonzero active entries of $R$). Lemma 1(c) gives the inequality.

Since $Z_0$ has rank at most two, $a\le h\le2a$ (contract the third mode by a functional nonzero on all active columns for the left inequality). If $h<r$, then $r-h+a\ge r-h/2>r/2$, so $b\le11$, and $a\le h\le b\le11$ by Lemma 13; but then $(r-11)(r-22)\le6r-5$, false for $r\ge37$. So $h\ge r$, $b=r$ and $r(r-h+a)\le6r-5$ gives $r-h+a\le5$. Finally $h-a\le\lfloor h/2\rfloor\le r-1$, so $u\ge1$. $\square$

Write the starting third columns as $\alpha_ig+\beta_ih'$, put $G=\operatorname{diag}(C^\top g)$, $H=\operatorname{diag}(C^\top h')$ (nonzero diagonals) and $\Lambda=HG^{-1}$. Put $f=m-h=r+u-a-1$ and $t=2h-3a=r-3u+1+f$, so $0\le f\le2u-1$ and $r-14\le t\le a$.

**Lemma 15.** There is a fixed $n\times t$ matrix $J$ of rank $t$ such that, with $N=B^\top J$ and $V=Y_0^\top J$,
$$
X\operatorname{diag}(\alpha)V=AGN,\qquad X\operatorname{diag}(\beta)V=AHN,\qquad \operatorname{rank}(Q^\top N-V)\le f_1:=m-\operatorname{rank}D_1. \tag{6.2}
$$

*Proof.* The column space of $D_0$ has codimension $2a-h$ in the product of the active span of $Y_0$ with the plane. Requiring that the products of a vector of the active span with both $g$ and $h'$ lie in $\operatorname{col}D_0$ imposes at most $2(2a-h)$ conditions, so there are $t$ independent such vectors over $K$; let $J$ have them as columns. The first fitted tensor agrees with the target on each of these contractions, which gives the two equalities. Let $\Pi$ be orthogonal projection onto the plane. The equalities give $D_1V=(A\odot\Pi C)N$; the omitted part $(A\odot(I-\Pi)C)N$ is orthogonal to the design. Multiplying by $D_1^\top$ and using (6.1), $H_1V=(M*R)^\top N=H_1Q^\top N$. Since $\ker H_1=\ker D_1$, the columns of $Q^\top N-V$ lie in a space of dimension $f_1$. $\square$

**Lemma 16.** Whatever first minimizer is chosen, $\operatorname{rank}D_1\ge t+\min(r,a-f)$.

*Proof.* Let $L=(A^\top A)^{-1}A^\top X$, so $LH_0=W$, and put $\Delta=L\operatorname{diag}(\beta)-\Lambda L\operatorname{diag}(\alpha)$. The row space of $D_1$ contains the rows of $L\operatorname{diag}(\alpha)$ and of $\Delta$ (contract the third coordinate and apply a linear map in the first). By (6.2), $L\operatorname{diag}(\alpha)V=GN$ and $\Delta V=0$. The first matrix has rank $t$, since $N$ is generic and $t\le r-u\le r$ (from $h\le2a$, $a\ge r-u$). It remains to bound $\operatorname{rank}\Delta$.

Restrict slot rows to the $m_*$ active positions. The kernel $F$ of the active block of $H_0$ has dimension $f_*=m_*-h\le f$. Row $j$ of $L$ is a particular row $l_j\in F^\perp$ plus a row of $F$; $l_j$ is a linear function, over $K(C)$, of the entries of $b_j$, of rank $a$ (by the description of $E_j$). The diagonal map $D_j=\operatorname{diag}(\beta-\Lambda_{jj}\alpha)$ on the active positions is invertible since the true third entries are generic. Pass to the quotient of the active row space by $F\operatorname{diag}(\alpha)+F\operatorname{diag}(\beta)$, of dimension at most $2f_*$, which contains $FD_j$. The image of $l_jD_j$ lies in $(F^\perp)D_j$, which meets $FD_j$ trivially, so it loses at most $f_*$ dimensions in the quotient. The resulting row is the image of row $j$ of $\Delta$, whatever kernel choices were made, and it ranges linearly over at least $a-f$ dimensions, independently for each $b_j$. So $\min(r,a-f)$ of these rows are independent generically (at each step the available dimension exceeds the number of earlier rows, and the corresponding nonzero minor over $K(C)$ stays nonzero at independent entries). $\square$

**Lemma 17.** The bounds of Lemmas 10, 14, 15 and 16 are incompatible for $r\ge37$.

*Proof.* Let $U$ be a left inverse of $Q^\top$ with entries in $K(Q)$. By (6.2), $\operatorname{rank}(N-UV)\le f_1$. Since $N$ has $rt$ entries algebraically independent over $K$, if $f_1<\min(r,t)$ then
$$
(r-f_1)(t-f_1)\le6r-6, \tag{6.3}
$$
because a matrix of rank $z$ is determined by $z(r+t-z)\le f_1(r+t-f_1)$ entries, and those entries together with $Q$ determine $N$. If $a-f\ge r$, Lemma 16 gives $f_1\le3u-2-f\le13$ and $t-f_1\ge r-6u+3+2f\ge r-27$, so the left side of (6.3) is at least $(r-13)(r-27)$. If $a-f<r$, Lemma 16 gives $f_1\le2u-1+f\le18$ and $t-f_1\ge r-5u+2\ge r-23$, so the left side is at least $(r-18)(r-23)$. These estimates also show $f_1<\min(r,t)$. At $r=37$ the two lower bounds are $240$ and $266$, both larger than $6r-6=216$, and the gaps grow with $r$. $\square$

This completes the proof of Theorem 3. For three or more starting slice directions the vectors used in Lemma 15 can fail to exist; for example, if each of $r$ independent second-mode vectors is paired with at most two of three coordinate directions and the $2r-1$ products are independent, a vector whose products with all three directions lie in the design span must vanish. Theorem 4 avoids Lemma 15 at the cost of a much larger $r$ and of optimality at the third change.

# Four updates from any start {#sec-four}

**Theorem 4.** Let $r\ge131072$, $m=2r-1$, $n\ge3r-1$. Use any input-independent initialization and tape, with arbitrary correlations and column ranks, and at most four whole-mode changes. Assume each change is a global minimizer of its restricted quadratic, computed by a program from the restricted quadratics seen so far (including constant terms), previous iterates, the initialization and the tape. Then an exact final tensor has probability zero. For the orders $X,Y,X,Z$ and $X,Y,Z,X$ the conclusion holds even if the third and fourth changes may read all of $T$ and the fourth need not minimize anything.

*Reduction.* As for Theorem 3, Lemma 8 and Lemmas 11–12 leave exactly the orders $X,Y,X,Z$ (Case A) and $X,Y,Z,X$ (Case B), with $Y$ final after change two. Assume an exact output at an algebraically independent point. By Lemma 7 the final factors are $AP,BQ,CU$ with (4.1), and Lemma 10 applies. Let $Y_0,Z_0$ be the starting factors of the second and third modes, $z_j$ the columns of $Z_0$, and define $D_0,H_0,D_1,H_1,R,W,M$ as in Section \ref{sec-twotags}, so that (6.1) holds. Put $h=\operatorname{rank}D_0$; a slot is active if $z_j\ne0$; $a=\operatorname{rank}Y_{0,*}$ and $b=\operatorname{rank}M_*$ on active slots. The observations that determine $X$ are $AW$, $H_0$ and $\tau$; $H_0$ has entries in $K$.

**Lemma 18.** $\operatorname{rank}W=\min(h,r)$, $\operatorname{rank}(M*R)=r$, $b(r-h+a)\le6r-5$ and $h\ge r/2$.

*Proof.* The first equality is as in Lemma 13. For the second, suppose $v^\top(M*R)=0$ with $v\ne0$. Choose $u\in\mathbb R^n$ orthogonal to the active columns of $Y_0$, outside $\operatorname{col}B$, and with $\partial\tau=0$ for $\partial B=uv^\top$, $\partial A=\partial C=0$. Such $u$ exists: the orthogonal space has dimension $n-a\ge n-m\ge r$, its intersection with $\operatorname{col}B$ has dimension $\max(0,r-a)$ generically, and the condition $\partial\tau=0$ is one linear equation; since $n\ge3r-1$, $n-a-1>\max(0,r-a)$. Then $\partial W=0$ and $\partial\tau=0$, so $\partial X=0$; and $\partial(B(M*R))=uv^\top(M*R)=0$, so the second quadratic is fixed and $\partial(BQ)=0$. But $\partial(BQ)=u(v^\top Q)+B\partial Q$ with $v^\top Q\ne0$ and $u\notin\operatorname{col}B$, a contradiction. The third inequality is proved exactly as the inequality of Lemma 14 (that part did not use the rank of $Z_0$).

For the last bound suppose $h<r/2$. Choose $h$ slots whose columns form a basis of $\operatorname{col}D_0$, and let $W'$ be the corresponding columns of $W$; generically its last $h$ rows form an invertible matrix. Replacing the last $h$ columns of $A$ by $AW'$ is a birational change of coordinates over $K(B,C)$, and $AW$ is determined by $AW'$ over $K$ (columns of $W$ are $K$-combinations of those of $W'$). Over $K(AW')$ the first $r-h$ columns of $A$ and all of $B,C$ remain algebraically independent. Adjoining $\tau$ and $X$, which are algebraic over $K(AW',\tau)$, lowers the transcendence degree by at most one, so after discarding at most one index there remain $r-h-1$ indices $i$ whose pairs $(a_i,c_i)$ are jointly independent over $F=K(AW',\tau,X)$. Indeed, over $E=K(AW')$ the pairs $(a_i,c_i)$, $i\le r-h$, together with the remaining entries $R$ of $B,C$ form an independent set, and for an independent set the algebraic closures of two subsets meet in the algebraic closure of their common part. If $\tau$ were algebraic over the complement of each single pair, it would therefore be algebraic over $E(R)$, hence would lie in $E(R)$, which is algebraically closed in the purely transcendental extension generated by the whole set. But $\tau\notin E(R)$. Let $W'_1$ be the first row of $W'$, $W'_{\rm last}$ its last $h$ rows, and $\kappa=W'_1(W'_{\rm last})^{-1}$, with entries $\kappa_i$ indexed by $i>r-h$. For $y\ne0$ and a scalar $s$, the substitution $a_1\mapsto a_1+sy$, $a_i\mapsto a_i-s\kappa_iy$ ($i>r-h$) keeps $AW'$, $B$, $C$ and $a_2,\dots,a_{r-h}$ fixed and changes $T$ to $T+s\,y\otimes w$ with $w=b_1\otimes c_1-\sum_{i>r-h}\kappa_ib_i\otimes c_i\ne0$. So $\tau=\|T+s\,y\otimes w\|_F^2$ is a quadratic in $s$ with leading coefficient $\|y\|^2\|w\|^2>0$, and $\tau\notin K(AW',B,C,a_2,\dots,a_{r-h})\supseteq E(R)$. Hence $\tau$ is transcendental over the complement of some single pair, the other pairs are independent over $E(\tau)$, and so over its algebraic extension $F$. The design $D_1$ is defined over $F$ and has rank at least $r$, because $H_1=D_1^\top D_1$ and $QH_1=M*R$ has rank $r$. Row $i$ of $M*R$ is $D_1^\top(a_i\otimes c_i)$, so by Lemma 9 each remaining row has transcendence degree at least $2\sqrt r-1$ over $F$, and these degrees add over disjoint independent pairs. Yet $M*R=QH_1$ has transcendence degree at most $6r-6$ over $F$. Since $(r/2-1)(2\sqrt r-1)>6r-6$, this is a contradiction. $\square$

**Lemma 19 (symmetric constraints).** Let $q_j\in\mathbb R^r$ ($j\in I$) be independent and let $V_j$ be matrices with $r$ columns and ranks $d_j$. The linear conditions $V_jGq_j=0$ ($j\in I$) on symmetric $r\times r$ matrices $G$ have rank at least $\tfrac12\sum_{j\in I}d_j$.

*Proof.* By a congruence we may assume $q_j=e_j$. Let $\Psi(G)=(V_jGe_j)_{j\in I}$ on all $r\times r$ matrices; its image is $\bigoplus_j\operatorname{im}V_j$, of dimension $\sum d_j$, spanned by the vectors $x_{jl}$ equal to $V_je_l$ in block $j$. Modulo $\Psi(\mathrm{Sym})$ we have $x_{jl}\equiv0$ for $l\notin I$ and for $l=j$ (images of $E_{lj}+E_{jl}$ and $E_{jj}$), and $x_{jl}\equiv-x_{lj}$ for $j\ne l$ in $I$. So the quotient $\Psi(\mathrm{All})/\Psi(\mathrm{Sym})$ is spanned by classes $[x_{jl}]$, $j<l$ in $I$, which we view as edges of a graph on $I$. Choose a basis of the quotient among these edges. The basis edges at a vertex $j$ are independent classes lying in the image of block $j$, which has dimension at most $d_j$, so vertex $j$ has degree at most $d_j$, and the number of basis edges is at most $\tfrac12\sum d_j$. Hence $\operatorname{rank}\Psi|_{\mathrm{Sym}}\ge\sum d_j-\tfrac12\sum d_j$. $\square$

Write $G_B=B^\top B$ and $G_A=A^\top A$. In either order the third change satisfies normal equations which, after cancelling the true factor of the updated mode, read
$$
V_jG_Bq_j=0,\qquad d_j=\operatorname{rank}V_j, \tag{7.1}
$$
for every slot $j$, with
$$
V_j=\operatorname{diag}(C^\top z_j)-P\operatorname{diag}(Z_0^\top z_j)Q^\top\ \ \text{(Case A)},\qquad V_j=\operatorname{diag}(A^\top x_j)-U\operatorname{diag}(X^\top x_j)Q^\top\ \ \text{(Case B)}, \tag{7.2}
$$
where $x_j$ is the $j$th column of the first update $X$: by (2.1), the right half of each $V_j$ times $G_Bq_j$ is the $j$th column of the new coefficient matrix times the design Gram, and the left half is the data term. The upper triangle of $G_B$ has $N=r(r+1)/2$ entries algebraically independent over $K(A,C,B^\top Y_{0,*})$: decompose $B$ into its components in the active span of $Y_0$ and in the orthogonal complement (adjoining fixed basis entries to $K$); the complement has dimension at least $r$, so its Gram ranges over the open positive definite cone. Likewise $G_A$ has $N$ independent entries over $K(B,C)$.

**Lemma 20 (Case A: size of the third starting span).** In Case A, $q=\operatorname{rank}Z_0$ satisfies $2\le q\le17$, and $h\ge r+a-5$, $a\ge(r-5)/16$.

*Proof.* Take $s=\min(q,r)$ independent columns $z_j$ ($j\in I$) and put $D=\sum_{j\in I}d_j$. Over $K$ the entries of $(C^\top z_j)_{j\in I}$ and $G_B$ have transcendence degree $rs+N$. By (7.1) and Lemma 19, conditioning on $C,P,Q$ (which cost at most $c$ over $K(C)$ by Lemma 10) gives $D/2\le c$. Over $K(P,Q)$ the off-diagonal entries of $V_j$ are fixed, and a matrix of rank $d$ with fixed off-diagonal entries has at most $d$ free parameters: if its diagonal is zero it is determined; otherwise pivot on a nonzero diagonal entry, whose value determines the off-diagonal entries of the Schur complement, of rank $d-1$, and induct. So the columns $C^\top z_j$ cost at most $D$ over $K(P,Q)$ (Lemma 1(c) over $K(P,Q)$), and then $G_B$ costs at most $N-D/2$. Hence $rs+N\le c+D+N-D/2\le2c+N$, so $s\le17$ and $q\le17$. Since $\operatorname{rank}(M*R)=r$ and $\operatorname{rank}R\le q$, expanding in rank-one terms gives $bq\ge r$; in particular $q\ge1$. With $h\le aq$ and Lemma 18, $h\ge r+a-6q$ and $a\ge r/(2q)$, so $h>r$ for $r$ in the stated range. Then $MH_0=G_AW$ has rank $r$, and $H_0$ vanishes on inactive rows, so $b=r$; Lemma 18 gives $h\ge r+a-5$, and $aq\ge h$ gives $a(q-1)\ge r-5$, so $q\ge2$ and $a\ge(r-5)/16$. $\square$

For the rest of Case A delete the inactive slots (and the corresponding columns of $Q$), keeping the names. Let $m_*$ be the number of active slots and $f=m_*-h$. Choose an $m_*\times f$ basis matrix $F$ of $\ker H_0$, with entries in $K$, whose rows on a set $J$ of $f$ positions form the identity. Let $L$ be the unique $r\times m_*$ matrix with $LH_0=W$ and $L_J=0$ (columns on $J$). Row $i$ of $L$ is linear in $b_i$, with coefficients linear in the projection of $c_i$ onto the $q$-dimensional span of the $z_j$, by the same bilinear map for every $i$. Then
$$
X=AL+EF^\top,\qquad E=X_J, \tag{7.3}
$$
which contains all the freedom of the first minimizer.

**Lemma 21 (Case A: corank).** For every active $j$, the matrix $C_j=\operatorname{diag}(C^\top z_j)-Q\operatorname{diag}(Z_0^\top z_j)L^\top$ has corank at most $11\sqrt r$.

*Proof.* Column $i$ of $C_j$ is $\gamma_ie_i-D_ib_i$, where $\gamma_i=c_i^\top z_j\ne0$ and $D_i$ depends linearly on the projection of $c_i$, by the same map for all $i$, when $Q$ is fixed. Let $\delta$ be the corank, and let the rows of $V$ and the columns of $Z$ be bases of the left and right kernels. Then $Ve_i\in\operatorname{col}(VD_i)$. For any $q$ indices the projected true columns form a basis, so every $D_l$ is a combination of the corresponding $q$ matrices $D_i$, and the spaces $\operatorname{col}(VD_i)$ over these $q$ indices sum to the whole $\delta$-dimensional space (the $Ve_l$ span it). Vary $B$ freely by derivations with $A,C$ fixed. Differentiating $VC_jZ=0$ kills the derivatives of $V$ and $Z$. The contribution of $\partial Q$ ranges over a space of dimension at most $6r-6$ (Lemma 10 and Lemma 1(c)), so the linear map $(\dot b_i)_i\mapsto\sum_i(VD_i\dot b_i)Z_{i,:}$ has rank at most $6r-6$. Restrict to $\delta$ indices where the rows of $Z$ are independent; there the image dimension is $\sum_i\operatorname{rank}(VD_i)$. Partitioning these indices into groups of $q$, each complete group contributes at least $\delta$, so $\delta\lfloor\delta/q\rfloor\le6r-6$ and $\delta\le\sqrt{6rq}+q\le11\sqrt r$. $\square$

**Lemma 22 (Case A is impossible).** The second normal equations contradict Lemma 20.

*Proof.* Let $x$ be the $(r+f)\times m_*$ matrix $[L;F^\top]$ with columns $x_j$, $I_0=[I_r;0]$ and $S=[A,E]^\top[A,E]$, whose leading $r\times r$ block is $G_A$. By (7.3), $X=[A,E]x$, $M=I_0^\top Sx$ and $H_1=(x^\top Sx)*(Z_0^\top Z_0)$, so the second equation of (6.1) is linear in $S$:
$$
B_j^\top Sx_j=0,\qquad B_j=I_0\operatorname{diag}(C^\top z_j)-x\operatorname{diag}(Z_0^\top z_j)Q^\top. \tag{7.4}
$$
The leading $r$ rows of $B_j$ form $C_j^\top$. Put $\Delta=\lfloor11\sqrt r\rfloor$. The columns $x_j$, $j\in J$, are the last $f$ standard vectors; add $r$ further columns whose leading parts are independent ($L$ has rank $r$). Process these $r+f$ basis vectors in order, standard ones first. Restricting $S$ to vanish on all earlier vectors, $Sx_j$ runs over the annihilator of the earlier vectors, so each new vector adds at least the rank of $B_j$ modulo the span of the earlier vectors. For the $f$ standard vectors this is at least $r-\Delta$ (project onto the leading coordinates); for the $i$th of the other $r$ vectors it is at least $\max(0,r-\Delta-i+1)$. So (7.4) on symmetric $S$ has rank at least $f(r-\Delta)+(r-\Delta)(r-\Delta+1)/2$. Its coefficients lie in $K(B,C,Q)$, over which the leading block of $S$ has transcendence degree at least $N-(6r-6)$. Allowing all other $rf+f(f+1)/2$ entries of $S$ to be free,
$$
f(r-\Delta)+\tfrac12(r-\Delta)(r-\Delta+1)\le rf+\tfrac12f(f+1)+6r-6,
$$
which rearranges to $(r-f)(r+f+1)\le2(r+f)\Delta+12r$, so $r-f\le22\sqrt r+12$. But $m_*\le2r-1$ and Lemma 20 give $r-f\ge a-4\ge(r-5)/16-4$. With $t=\sqrt r\ge362$, $(r-5)/16-4>22t+12$ is equivalent to $t(t-352)>261$, which holds. $\square$

**Lemma 23.** Let $L$ be as in Lemma 1 and $F$ a subfield with $K\subseteq F\subseteq L$. Let $Q,U$ be $r\times(2r-1)$ matrices over $F$ such that every $r$ columns of each are independent. If $v\in L^{2r-1}$ and $U\operatorname{diag}(v)Q^\top$ has rank $d$, then the entries of $v$ have transcendence degree at most $3d$ over $F$.

*Proof.* For $d=r$ this is trivial. Otherwise let $\mathcal L$ and $\mathcal R$ be the subspaces of $\operatorname{row}U$ and $\operatorname{row}Q$ obtained by multiplying $U$ and $Q$ on the left by vectors of the left and right kernels of $U\operatorname{diag}(v)Q^\top$; both have dimension $r-d$. A derivation of $L$ vanishing on $F$ (hence on $U,Q$) satisfies $(l*w)^\top\partial v=0$ for $l\in\mathcal L$, $w\in\mathcal R$ (differentiate the kernel identities; the derivatives of the kernel vectors contribute zero). We show $\dim\operatorname{span}\{l*w\}\ge2r-1-3d$, which bounds the space of possible $\partial v$, and Lemma 1(c) over $F$ concludes. At most $d$ positions vanish on all of $\mathcal R$, since the restriction of $\operatorname{row}Q$ to at most $r$ positions is surjective. Take $w\in\mathcal R$ nonzero at all other positions, and a set $J$ of $r-d-1$ such positions. There is a nonzero $l\in\mathcal L$ vanishing on $J$; its support has at least $r$ positions, so multiplication by $l$ is injective on $\mathcal R$ (a nonzero word of $\operatorname{row}Q$ has fewer than $r$ zeros), and $l*\mathcal R$ has dimension $r-d$ and vanishes on $J$. The projection of $w*\mathcal L$ onto $J$ has dimension at least $r-2d-1$, since $\operatorname{row}U$ projects onto the positions of $J$, $\mathcal L$ has codimension $d$ in it, and $w$ is nonzero on $J$. Adding, the span has dimension at least $2r-1-3d$. $\square$

**Lemma 24 (Case B: degree count).** In Case B, with $E=(X-AP)^\top X$, the joint transcendence degree of $P,Q,U,E$ over $K$ is less than $117r$.

*Proof.* Contracting (4.1) in mode one with $A^\top x_j$ gives $\operatorname{diag}(A^\top x_j)=U\operatorname{diag}((AP)^\top x_j)Q^\top$, so in (7.2) $V_j=-U\operatorname{diag}(E_{:,j})Q^\top$. Over $K(A,C,B^\top Y_{0,*},\tau,X)$ the upper triangle of $G_B$ still has transcendence degree at least $N-1$ ($X$ is algebraic over $K(AW,\tau)$). Adjoin $P,Q,U$, at cost at most $c$. For any $r$ indices the $q_j$ are independent, and Lemma 19 gives $\sum_jd_j\le2(c+1)$ over those indices; two such sets cover all $2r-1$ indices, so $\sum_jd_j\le4(c+1)<36r$. Applying Lemma 23 to each column over $K(P,Q,U)$ gives transcendence degree at most $3\sum_jd_j<108r$ for $E$, and with (4.2) the total is less than $117r$. $\square$

**Lemma 25 (Case B is impossible).** The first normal equations contradict Lemma 24.

*Proof.* Let $\mathcal D=W-PH_0$, of rank $d$, and $w=\operatorname{rank}W\ge r/2$ (Lemma 18). From $XH_0=AW$,
$$
H_0EH_0=\mathcal D^\top G_AW. \tag{7.5}
$$
For fixed $\mathcal D,W$ the map $G\mapsto\mathcal D^\top GW$ on symmetric matrices has rank $dw-i(i-1)/2\ge dw/2\ge dr/4$, where $i\le\min(d,w)$ is the dimension of $\operatorname{col}\mathcal D\cap\operatorname{col}W$ (in adapted bases, the only dependencies come from the symmetric pairing on the intersection). Over $K(B,C)$, $G_A$ has transcendence degree $N$; adjoining $P,Q,U,E$ determines both sides of (7.5) at a cost of less than $117r$ (Lemma 24). Hence $dr/4<117r$ and $d<468$. Let $p$ be the transcendence degree over $K$ of a single row of $W$; the $r$ rows have degree $rp$. Knowing $P$ and $d$ rows of $W$ whose rows of $\mathcal D$ form a basis, each remaining row of $W$ needs at most $d$ coefficients, so $rp\le c+dp+(r-d)d$ and $p\le d+c/(r-d)<478$. But Lemma 9 with $\operatorname{rank}D_0=h\ge r/2$ gives $p\ge2\sqrt{r/2}-1\ge511$. $\square$

Lemmas 22 and 25 exclude both orders, which proves Theorem 4.

# Verification {#sec-verify}

The theorems are proved on paper. The programs in the archive check, in exact rational arithmetic, the finite ingredients of the proofs and refuse to run under `python -O`.

* `check_fixed_start.py` (Theorem 1): whole-mode ALS from fixed full-rank starts (random, shared by all modes, and coordinate starts) for $(d,r)\in\{(3,2),(3,3),(4,2),(4,3)\}$ at $k=r^{d-1}-1$ and $k=r^{d-1}$, along 168 runs of words with repeated letters; in rational arithmetic for $(d,r)=(3,2)$, where every update is also compared with the dense unfolded normal equations and with formula (3.1), and modulo the prime $2^{61}-1$ otherwise. The predicted pattern (no exact fit and invertible design Grams below the threshold; exact fit exactly from the first visit of all modes at the threshold) holds in every run. It also checks the Fourier witness of Lemma 6 for 48 choices of $(d,r,k)$, with the Fourier sums evaluated exactly in $\mathbb Q(\omega)$.
* `check_structure.py` (Lemmas 7–10): exact decompositions (4.1) of length $2r-1$ for $r=3,\dots,7$ built by interpolation; every $r$ columns independent, no zero entry, reciprocal rank exactly two, the kernel identity and scalar stabilizer of Lemma 10; the one-row rigidity of Lemma 8 as a linear system; the bound of Lemma 9 on 149 random bilinear maps with prescribed supports, with equality for complete bipartite supports.
* `check_bounds.py` (Lemmas 19, 23, 25 and all numerical endpoints): rank of the symmetric constraints of Lemma 19 on 108 random and adversarial instances, including the paired example with equality; the product-span bound of Lemma 23 on 161 instances; the rank formula $dw-i(i-1)/2$; the integer endpoints of Theorem 2 for $3\le r\le10^4$; every parameter case of Lemmas 14 and 17 for $37\le r\le3000$, the positivity of their polynomial margins for all $r\ge37$, and a surviving case at $r=36$; and the inequalities of Lemmas 18, 20, 21, 22, 24 and 25 at $r=131072$, with their margins increasing in $r$ (checked symbolically).
* `stress.py`: an independent second implementation of the exact ALS update, boundary cases, and 10 mutations that must be rejected.

Last lines of the replays from a fresh unzip:

```{=latex}
\begingroup\footnotesize
```

```
Theorem 1 checks passed: 168 words at and below r^(d-1), 48 Fourier witness cases
Lemmas 7-10 checks passed: 5 decompositions, 5 rigidity systems, 149 bilinear maps
bounds checks passed: 108 constraint, 161 span, 142 pairing instances; all endpoints
stress: 10 mutations rejected, second implementation agrees on 8 updates, boundary cases pass
```

```{=latex}
\endgroup
```

# Scope and limits {#sec-limits}

* All four theorems concern exact output in exact real arithmetic. None gives a lower bound for approximate fitting, for convergence as the number of updates grows, or for floating-point computation. The width needed for approximation remains open.
* Theorem 1 needs $n_i\ge k+r$ and full column rank in every starting factor that is used. Rank-deficient starts, such as those in [Pul26] and [Esa26], are outside it, and so are updates of proper subsets of the columns of a mode.
* Theorems 2–4 restrict the information used by the first one or two choices among tied minimizers. They do not cover the residual-dependent choice of [Pul26, Theorem 9] or choices that read the tensor directly. Theorem 4 needs $r\ge131072$ and $n\ge3r-1$; we do not know the least $r$ for which four updates at width $2r-1$ fail. We give no lower bound on the number of updates beyond four.
* Lemma 2 is the argument of [Pul26, Theorem 13]. The comparison with [TW26] uses its version 1.0 and does not claim that it omits the fixed-start variant in any form other than as stated in its Corollary 7.6. Independent checks used AI assistance. This preprint has not been peer reviewed.

# AI disclosure

Text and code were produced with substantial help from AI systems, which also contributed to the derivations and to independent checks of the proofs. The author directed the work.

# References

- [ASV25] D. Arvanitakis, V. Srinivas and A. Vijayaraghavan, Guarantees for alternating least squares in overparameterized tensor decompositions, Advances in Neural Information Processing Systems 38 (2025), pp. 86725–86775, doi:10.52202/085713-2614.
- [ASV26] D. Arvanitakis, V. Srinivas and A. Vijayaraghavan, Open problem: How much overparametrization is needed for ALS in tensor decomposition?, Proceedings of the Thirty Ninth Conference on Learning Theory, PMLR 336 (2026), pp. 7105–7110, <https://proceedings.mlr.press/v336/arvanitakis26a.html>. Section 2, Open Problems 2 and 3.
- [Esa26] E. Esa, Finite termination of block alternating least squares for smoothed tensors at linear width, preprint dated 21 December 2026, <https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/d7edaacffbf41f8080addd2ce0c85a9687fc792a/references/esa-tr09-2026-12-20/preprint.pdf>. Not refereed.
- [Hol26] S. Holden, TR-09: Uniform local ALS rates and a linear-width algebraic benchmark, report dated 13 September 2026, <https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/d7edaacffbf41f8080addd2ce0c85a9687fc792a/references/holden-tr09-2026-09-13/report.pdf>. Not refereed.
- [Pul26] A. R. Pullagurla, Four alternating least-squares updates almost surely fit tensors with Gaussian-perturbed factors. Linear width, prescribed ties (Lean 4 verifies minimization and exact fit), Zenodo preprint (17 December 2026), doi:10.5281/zenodo.25313256. Not refereed.
- [TR09] OpenProblemsInNLA, TR-09: Subquadratic overparameterization for iterative decomposition of smoothed tensors, revision of 21 December 2026, <https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/d7edaacffbf41f8080addd2ce0c85a9687fc792a/tensor-computations/TR-09/README.md>.
- [TW26] X. Tan and Q. Wang, A sharp overparameterization threshold for the finite termination of alternating least squares in canonical polyadic decomposition, Zenodo preprint, version 1.0 (23 October 2026), doi:10.5281/zenodo.23585315. Not refereed.
- [Zha26] D. Zhang, X. Tang, X. Yin, X. Chen, J. Qian and D. Zou, VALG: An agentic system for ML theory research and demonstrations on COLT 2026 open problems, preprint, arXiv:2608.13060v2 (10 September 2026). Section 4.1.2, Theorems 4.2 and 4.3.
