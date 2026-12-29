**Abstract.** Let a group $G$ act linearly on a complex vector space $V$, and let $S\le V$ be a subspace. How many translates $g_1S,\dots,g_sS$ are needed before their intersection is zero? We answer this for a family of subspaces in the irreducible representations of $\mathrm{GL}_N(\mathbb C)$ of highest weight $m\omega_k+d\omega_{k+1}$, for all $k,m,d\ge1$ and $N\ge k+2$, and in the analogous representations of $\mathrm{Sp}_N(\mathbb C)$ for $N\ge2k+4$ and $\mathrm{SO}_N(\mathbb C)$ for $N\ge2k+3$. The representation is realized by functions on flags of a $k$-plane inside a $(k+1)$-plane, totally isotropic for $\mathrm{Sp}$ and $\mathrm{SO}$, and each translate $S_a$ is indexed by a line spanned by a vector $a$ of the standard representation, isotropic for $\mathrm{SO}$. We prove that translates have zero intersection if and only if their vectors span at least $k+2$ dimensions. So exactly $k+2$ translates are needed. When the vectors span exactly $k+1$ dimensions, the intersection is described explicitly and has dimension $\binom{m+k}{k}$. The main content is the symplectic and orthogonal case with $k\ge2$. For $\mathrm{GL}_N$ we also give a short direct proof, close to an argument of Jezernik and Špenko for exterior powers, and the case $k=1$ for $\mathrm{Sp}_N$ and $\mathrm{SO}_N$ was proved earlier by the author. The uniform proof compares derivatives in $k+1$ directions and reduces to one linear identity, followed by a bracket computation on isotropic Grassmannians. The range matters: in $\mathrm{Sp}_6$ with $k=2$ and $m=d=1$, four independent vectors can leave a two-dimensional intersection. In the language of Jezernik and Špenko, the group-additive diameter of the annihilator of $S$ is $k+2$. For $\mathrm{GL}_N$ with $k$ and $N$ fixed and $m=d$ large, this gives the covering ratio $(k+2)/2$, which is smaller than the lower bound they already obtain from other subspaces, so it does not improve what is known about their covering complexity. The proofs are on paper, except that the example in $\mathrm{Sp}_6$ uses an exact computation. Preprint, not peer reviewed.

# Introduction and prior work {#sec-intro}

Let a group $G$ act linearly on a finite-dimensional complex vector space $V$. Jezernik and Špenko define the group-additive diameter of a nonzero subspace $U\le V$ as the least number of translates of $U$ whose sum is $V$ [JŠ26, p. 1]. For an irreducible action, they call the quotient of the diameter by $\lceil\dim V/\dim U\rceil$ the covering ratio $R(V,U)$, and its maximum over nonzero $U$ the covering complexity $C(V)$ [JŠ26, Definition 3.6]. They ask whether $C(V)$ is bounded over all irreducible rational representations of a fixed connected reductive group [JŠ26, Question 7.9].

A sum of translates $g_1U+\dots+g_sU$ is $V$ exactly when the intersection of the translates $g_iU^\circ$ of the annihilator is zero in $V^*$. This note computes such intersections for one family of subspaces. In an earlier note [Pul26] the author treated functions on flags of a line inside a plane, isotropic for a symplectic or symmetric form, and found that three translates are needed and that three suffice exactly when three associated vectors are independent. Here the line and plane are replaced by a $k$-plane inside a $(k+1)$-plane, and the general linear group is included.

The closest earlier result is in [JŠ26, Lemma 5.7 and Proposition 5.9]: for a hyperplane $X\subset E=\mathbb C^n$ and $1\le j\le n-1$, the diameter of $\Lambda^jX$ in $\Lambda^jE$ under $\mathrm{SL}_n$ is $j+1$. The annihilators there are $\varphi\wedge\Lambda^{j-1}E^*$, and $j+1$ independent $\varphi$ suffice because no nonzero $j$-vector is divisible by $j+1$ independent vectors. For $j=k+1$ this is the count $k+2$ of this note, with $q$ alone and no $p$. In the linear setting the same divisibility argument, applied to flags, proves the vanishing in Theorem 1(a) and the formula in (b). We give that short proof in Section [3.7](#sec-linear). It does not extend to isotropic flags, where the vanishing can fail (Proposition 2). The symplectic and orthogonal statements for $k\ge2$ are the main content of this note.

Figure 1 shows the behaviour for $\mathrm{GL}_5$. The common part shrinks with each new independent vector and reaches zero at translate $k+2$. If the vectors stay in a space of dimension $k+1$, a nonzero common part remains however many translates are taken.

\begin{figure}[ht]
\centering
\includegraphics[width=\linewidth]{figure1.pdf}
\caption{Percentage of $V$ common to the first $j$ translates, for $\mathrm{GL}_5$ and $m=d=1$, with $k=1,2,3$. Solid line and discs: independent vectors, with the dimension of the intersection printed at each point. Dashed line and squares: vectors in general position in a space of dimension $k+1$, shown from $j=k+1$ on, where the dimension stays at $k+1=\binom{m+k}{k}$. Computed modulo the prime $1000003$ by \texttt{paper/make\_figure1.py}; the values at $j\ge k+1$ are those of Theorem 1.}
\end{figure}

Table 1 places the result among the known ones.

| Source | Representations and subspaces | Statement |
|------------------------|------------------------------|------------------------------------------|
| Jezernik–Špenko [JŠ26, Proposition 5.6] | $\mathrm{SL}_n$ on $\mathrm{Sym}^r\mathbb C^n$, $n\ge2$, subspace $\mathrm{Sym}^rX$ for a hyperplane $X$ | diameter exactly $r+1$ |
| Jezernik–Špenko [JŠ26, Proposition 5.9] | $\mathrm{SL}_n$ on $\Lambda^j\mathbb C^n$, $1\le j\le n-1$, subspace $\Lambda^jX$ for a hyperplane $X$ | diameter exactly $j+1$ |
| Jezernik–Špenko [JŠ26, Theorem 5.2] | connected reductive $G$, rays $V(r\lambda)$, $D_\lambda=\dim G/P_\lambda\ge1$, particular subspaces $U_{\ell,r}$ | diameter at least $r+1$; $\liminf_r R(V(r\lambda),U_{\ell,r})\ge D_\lambda$ |
| Pullagurla [Pul26, Theorem 1] | symplectic ($N\ge4$) and orthogonal ($N\ge5$), $k=1$, the spaces $S_a$ | dimension of every intersection; zero exactly when the vectors span at least $3$ dimensions |
| This note, Theorem 1 | $\mathrm{GL}_N$ ($N\ge k+2$), $\mathrm{Sp}_N$ ($N\ge2k+4$), $\mathrm{SO}_N$ ($N\ge2k+3$), all $k,m,d\ge1$, the spaces $S_a$ | zero exactly when the vectors span at least $k+2$ dimensions; diameter of $S_a^\circ$ exactly $k+2$ |

: Exact diameters and intersection results for particular subspaces. The last two rows overlap at $k=1$ for $\mathrm{Sp}_N$, $N\ge6$, and $\mathrm{SO}_N$, $N\ge5$. The records [JŠ26] and [Pul26] are preprints.

We found no earlier statement of Theorem 1 for $k\ge2$ or for the general linear group, although the linear case is close to known results as explained above. We searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub and other indexes on 30 December 2026. Some channels answered only through fallback indexes, and the list of works citing [JŠ26] could not be retrieved. The search log is in the archive. This is not a claim of priority.

# Results {#sec-results}

All vector spaces and groups are over $\mathbb C$. Let $k,m,d\ge1$, $D=m+d$, and let $W$ be a vector space of dimension $N$, in one of the settings of Table 2.

| Setting | Group $G$ | Form on $W$ | Allowed $U\subset W^*$ | Range |
|---|---|---|---|---|
| linear | $\mathrm{GL}(W)$ | none | all | $N\ge k+2$ |
| symplectic | $\mathrm{Sp}(W)$ | nondegenerate alternating | totally isotropic | $N\ge2k+4$ |
| orthogonal | $\mathrm{SO}(W)$ | nondegenerate symmetric | totally isotropic | $N\ge2k+3$ |

: The three settings. $W^*$ carries the induced form.

A flag is a pair $H\subset U\subset W^*$ with $\dim H=k$, $\dim U=k+1$ and $U$ allowed. Consider pairs $(p,q)$ with $0\ne p\in\Lambda^kH$ and $0\ne q\in\Lambda^{k+1}U$ for some flag. Let $V$ be the span of the functions $P(p)Q(q)$, where $P$ and $Q$ are homogeneous polynomials of degrees $m$ and $d$ on $\Lambda^kW^*$ and $\Lambda^{k+1}W^*$. The group acts by $(gf)(p,q)=f(g^{-1}p,g^{-1}q)$. Lemma 1 shows that $V$ is irreducible. For $\mathrm{GL}(W)$ its highest weight is $m\omega_k+d\omega_{k+1}$.

A *label* is a nonzero vector $a\in W$, required to be isotropic in the orthogonal setting. Let $i_a$ denote contraction with $a$. If $x_1,\dots,x_k$ is a basis of $H$ with $p=x_1\wedge\dots\wedge x_k$ and $q=p\wedge y$, then up to a common sign $i_aq$ is $y(a)p$ minus the sum over $i$ of $x_i(a)$ times $p$ with $x_i$ replaced by $y$. Define
$$
S_a=\{\,[t^d]\,F(p+t\,i_aq)\ :\ F\ \text{homogeneous of degree}\ D\ \text{on}\ \Lambda^kW^*\,\}\le V .\tag{1}
$$
Here $[t^d]$ takes the coefficient of $t^d$. Expanding a product of linear forms shows that $S_a\le V$, because each coordinate of $i_aq$ is linear in $q$. Moreover $gS_a=S_{ga}$, and $S_a$ depends only on the line of $a$. Since $G$ acts transitively on lines of labels, the $S_a$ are exactly the translates of one subspace.

**Theorem 1.** In each setting of Table 2, let $a_1,\dots,a_s$ be labels with linear span $L$.

(a) $S_{a_1}\cap\dots\cap S_{a_s}=0$ if and only if $\dim L\ge k+2$.

(b) If $\dim L=k+1$ and $b_0,\dots,b_k$ is a basis of $L$, the intersection is
$$
K_L=\{\,q(b_0,\dots,b_k)^d\,f(X_0,\dots,X_k)\ :\ f\ \text{homogeneous of degree}\ m\,\},
$$
where $X_i=(-1)^i\,p(b_0,\dots,\widehat{b_i},\dots,b_k)$, and it has dimension $\binom{m+k}{k}$.

Consequently, the least number of translates of $S_a$ with zero intersection is $k+2$, and the least number of translates of $S_a^\circ\le V^*$ whose sum is $V^*$ is $k+2$. A choice of $k+2$ translates works exactly when their labels are independent.

**Corollary 1 (repeated steps).** Let $a$ be a label and $h\in G$. Either $S_a\cap hS_a\cap\dots\cap h^{k+1}S_a=0$, or $S_a\cap hS_a\cap\dots\cap h^jS_a\ne0$ for every $j\ge0$.

**Proposition 1 (covering ratio).** In the linear setting fix $k$ and $N$ and let $m=d\to\infty$. Then $R(V^*,S_a^\circ)=(k+2)/2$ for all large $m$.

This ratio is smaller than what is known. The weights $m(\omega_k+\omega_{k+1})$ form a ray, for which $D_\lambda=\dim G/P_\lambda=k(N-k)+N-k-1\ge 2k+1$, and [JŠ26, Theorem 5.2] gives subspaces whose covering ratio has lower limit at least $D_\lambda$. Proposition 1 records how far the present subspaces are from that bound.

**Proposition 2 (the middle dimension).** Let $W$ be a symplectic space of dimension $6$ with basis $e_1,e_2,e_3,f_1,f_2,f_3$, $\langle e_i,f_j\rangle=\delta_{ij}$, $\langle e_i,e_j\rangle=\langle f_i,f_j\rangle=0$, and take $k=2$, $m=d=1$, with $V$ and $S_a$ defined as above. Then $\dim V=126$, $\dim S_a=75$, and
$$
\dim(S_{e_1}\cap S_{e_2}\cap S_{e_3}\cap S_{f_1})=2,\qquad S_{e_1}\cap S_{e_2}\cap S_{f_1}\cap S_{f_2}=0 .
$$

So already for $\mathrm{Sp}_6$ and $k=2$, where $N=2k+2$, the vanishing of an intersection is not decided by the dimension of the span of the labels. For $\mathrm{Sp}_4$ and $k=1$ part (a) still holds, but part (b) can fail: two labels spanning a Lagrangian plane give an intersection of dimension $4$ instead of $2$ when $m=d=1$ [Pul26, Theorem 1].

# Proofs {#sec-proofs}

Table 3 shows how the statements depend on each other.

| Statement | Uses | Section |
|---|---|---|
| Lemma 1 (irreducibility) | [Eti, Theorem 16.4, Sections 27.9, 28.4] | [3.1](#sec-irr) |
| Lemma 2 (general position and the chart) | Lemma 1 | [3.2](#sec-chart) |
| Lemma 3 (coefficients are killed by the fields) | Lemma 2 | [3.3](#sec-key) |
| Lemma 4 (the fields force constants) | Lemma 2 | [3.4](#sec-brackets) |
| Theorem 1 | Lemmas 1–4 | [3.5](#sec-thm); linear setting also [3.7](#sec-linear) |
| Corollary 1 | Theorem 1 | [3.6](#sec-cor) |
| Proposition 1 | Theorem 1, [Eti, Proposition 28.1] | [3.6](#sec-cor) |
| Proposition 2 | Lemma 1, [Eti, Proposition 28.1], exact computation | [3.6](#sec-cor) |

: Proof map.

## Transitivity and irreducibility {#sec-irr}

**Lemma 1.** In each setting $G$ is connected and acts transitively on lines of labels and on flags, and $V$ is an irreducible $G$-module. For $G=\mathrm{GL}(W)$ its highest weight is $m\omega_k+d\omega_{k+1}$. All statements except the last also hold for symplectic $W$ with $N=2k+2$.

*Proof.* Connectedness is standard, and transitivity in the linear setting is clear. In the other settings, and for symplectic $W$ with $N=2k+2$, Witt's extension theorem gives transitivity of the full isometry group, which is $G$ itself in the symplectic case. In the orthogonal setting $2(k+1)<N$, so $U^\perp/U\ne0$, and an isometry of determinant $-1$ fixing $U$ pointwise exists (a reflection in a nonisotropic vector of $U^\perp$). It corrects the determinant for flags. The same holds for an isotropic line.

Let $M$ be the span of the tensors $p^m\otimes q^d$ in $\mathrm{Sym}^m\Lambda^kW^*\otimes\mathrm{Sym}^d\Lambda^{k+1}W^*$. By transitivity, and since rescaling $p$ and $q$ rescales the tensor, $M$ is the cyclic span of one such tensor. Choose the flag to be stable under a Borel subgroup. Then the tensor is a highest weight vector. By complete reducibility and the classification by highest weights ([Eti, Theorem 16.4 and Section 27.9] for semisimple Lie algebras, which suffices because $G$ is connected, and [Eti, Section 28.4] for $\mathrm{GL}_N$), its cyclic span is irreducible: in a direct sum of irreducible modules its nonzero projections are highest weight vectors of one weight, and they generate a diagonal copy. The space $V$ consists of the restrictions of linear functionals to these tensors, so $V\cong M^*$. In the linear setting $V$ is a quotient of $\mathrm{Sym}^m\Lambda^kW\otimes\mathrm{Sym}^d\Lambda^{k+1}W$, and the image of the product of the highest weight vectors is a nonzero function, a product of powers of nonzero coordinates. It has weight $m\omega_k+d\omega_{k+1}$. $\square$

## The chart {#sec-chart}

**Lemma 2.** (a) Let $M\subset W^*$ be a subspace and $1\le r\le k+1$. In the symplectic setting let $\ell=N-1$, in the orthogonal setting $\ell=N-2$. If the variety of isotropic lines in $M$ is empty or has dimension less than $\ell-(r-1)$, then a general totally isotropic $R$ of dimension $r$ satisfies $R\cap M=0$.

(b) Let $L\subset W$ have dimension $k+1$ and annihilator $L^0\subset W^*$. The allowed $U$ with $U\cap L^0=0$ form a nonempty connected smooth variety $\mathcal U_L$, and the pairs $(p,q)$ whose $U$ lies in $\mathcal U_L$ are dense among all pairs.

Part (b) also holds for symplectic $W$ with $N=2k+2$.

*Proof.* (a) The variety of isotropic lines has dimension $\ell$, and $G$ acts transitively on it. The pairs (line in $R$, $R$) form a homogeneous bundle over it, so the $R$ containing a given line have codimension $\ell-(r-1)$ in the variety of all $R$. Those meeting $M$ therefore do not fill it.

(b) The allowed $U$ form a variety homogeneous under a connected group, hence smooth and irreducible, and $\mathcal U_L$ is open in it. A nonempty open subset of an irreducible variety is connected and dense, and the pairs $(p,q)$ also form an irreducible variety, being a single orbit of $G\times(\mathbb C^*)^2$. So it remains to show $\mathcal U_L\ne\emptyset$. In the linear setting this is clear, since $\dim L^0=N-k-1$. In the symplectic setting the lines in $L^0$ form a variety of dimension $N-k-2<(N-1)-k$, and (a) applies with $r=k+1$. In the orthogonal setting $N-k-1>N/2$ because $N\ge2k+3$, so $L^0$ is not totally isotropic, and its isotropic lines have dimension at most $N-k-3<(N-2)-k$. Again (a) applies. $\square$

Fix a basis $b_0,\dots,b_k$ of $L$. For $U\in\mathcal U_L$ the restrictions of $b_0,\dots,b_k$ to $U$ form a basis of $U^*$. Let $\alpha_0,\dots,\alpha_k$ be the dual basis of $U$, and put
$$
\pi_i=(-1)^i\alpha_0\wedge\dots\wedge\widehat{\alpha_i}\wedge\dots\wedge\alpha_k,\qquad \Delta=q(b_0,\dots,b_k).
$$
Then $q=\Delta\,\alpha_0\wedge\dots\wedge\alpha_k$, $p=\sum_iX_i\pi_i$ and, with the convention $i_bq=q(b,\cdot,\dots,\cdot)$, $i_{b_i}q=\Delta\pi_i$. Every nonzero element of $\Lambda^kU$ is decomposable, so $(U,X,\Delta)$ with $X\ne0$ and $\Delta\ne0$ are independent coordinates on the pairs over $\mathcal U_L$. By density, identities between elements of $V$ may be checked there. Suppose from now on that $b_0,\dots,b_k$ are labels, which is a condition only in the orthogonal setting. By (1), $h\in V$ lies in $S_{b_i}$ if and only if on these pairs
$$
\frac h{\Delta^d}=\frac1{d!}\,\partial_{X_i}^d\,F_i\Big(\sum_jX_j\pi_j\Big)\tag{2}
$$
for some homogeneous $F_i$ of degree $D$ on $\Lambda^kW^*$. The right side is a form of degree $m$ in $X$ whose coefficients are regular functions on $\mathcal U_L$. For $h\in S_{b_0}$ write $h/\Delta^d=\sum_{|\beta|=m}h_\beta X^\beta$.

## The linear identity {#sec-key}

At $U\in\mathcal U_L$ let $w\in L^0$, and in the symplectic and orthogonal settings let also $w\in U^\perp$. Let $A_{i,w}$ be the tangent vector to $\mathcal U_L$ at $U$ given by moving $\alpha_i$ in the direction $w$ and fixing the other $\alpha_j$. It is tangent: in the linear setting there is no condition, and in the other two $w$ is orthogonal to $U$. To first order the $\alpha_j$ remain dual to the $b_j$, because $w\in L^0$.

**Lemma 3.** If $h\in S_{b_0}\cap\dots\cap S_{b_k}$, then $A_{i,w}h_\beta=0$ for all $i$, all $\beta$ and all such $w$.

*Proof.* We first show that $T=\sum_iX_iA_{i,w}$, with $X$ held fixed, kills $\sum_jX_j\pi_j$. Since $\alpha_j\wedge\pi_i=\delta_{ij}\,\alpha_0\wedge\dots\wedge\alpha_k$, the $k$-plane of $p=\sum_jX_j\pi_j$ is $H=\{\sum_iu_i\alpha_i:\sum_iX_iu_i=0\}$. The linear map $\alpha_i\mapsto\alpha_i+\tau X_iw$ sends $\sum_iu_i\alpha_i$ to $\sum_iu_i\alpha_i+\tau(\sum_iX_iu_i)w$, so it is the identity on $H$ and fixes $p$. Differentiating at $\tau=0$ proves the claim.

Let $\widehat F_i(U,X)=F_i(\sum_jX_j\pi_j)$, so $T\widehat F_i=0$. By (2) the coefficient of $X^{\beta+de_i}$ in $\widehat F_i$ is $h_\beta/\binom{\beta_i+d}{d}$, where $e_i$ is the $i$-th unit vector. Coefficients of monomials with $X_i$-exponent below $d$ are not determined by $h$.

Fix $\gamma$ with $|\gamma|=m+1$. Put $y_j=A_{j,w}h_{\gamma-e_j}$ if $\gamma_j\ge1$ and $y_j=0$ if $\gamma_j=0$. Let $i$ be an index with $\gamma_i\ge1$. The coefficient of $X^{\gamma+de_i}$ in $T\widehat F_i$ is the sum over $j$ of $A_{j,w}$ applied to the coefficient of $X^{\gamma+de_i-e_j}$ in $\widehat F_i$. In all these monomials $X_i$ has exponent at least $\gamma_i+d-1\ge d$, so
$$
\frac1{\binom{\gamma_i+d}{d}}\sum_{j\ne i}y_j+\frac1{\binom{\gamma_i-1+d}{d}}\,y_i=0 .
$$
The first binomial coefficient is $(\gamma_i+d)/\gamma_i$ times the second. With $\sigma=\sum_jy_j$ the equation becomes
$$
\sigma+\frac d{\gamma_i}\,y_i=0\qquad(\gamma_i\ge1).\tag{3}
$$
So $y_i=-\gamma_i\sigma/d$ for every $i$, including those with $\gamma_i=0$. Summing over $i$ gives $\sigma\big(1+\frac{m+1}d\big)=0$. Hence $\sigma=0$ and all $y_i=0$. For given $\beta$ and $i$ take $\gamma=\beta+e_i$. $\square$

## The directions generate all tangent directions {#sec-brackets}

**Lemma 4.** A regular function on $\mathcal U_L$ that is killed by all $A_{i,w}$ is constant.

*Proof.* In the linear setting $L^0$ is a complement of $U$ in $W^*$, so the $A_{i,w}$ span the tangent space $\mathrm{Hom}(U,W^*/U)$ at every point. The function is constant because $\mathcal U_L$ is connected.

In the other settings $U\subset U^\perp$ and $W^*=U\oplus L^0$, so $U^\perp=U\oplus(U^\perp\cap L^0)$. The $A_{i,w}$ therefore span $\mathcal D_U=\mathrm{Hom}(U,U^\perp/U)$, which is a $G$-invariant subbundle of the tangent bundle of the variety of allowed $U$. A function killed by the sections of $\mathcal D$ is killed by their Lie brackets. We show that $\mathcal D$ and brackets of its sections span the tangent space. By invariance it is enough to do so at one point.

Let $\varepsilon=1$ in the orthogonal and $\varepsilon=-1$ in the symplectic setting. Choose totally isotropic $\langle\mathsf e_0,\dots,\mathsf e_k\rangle$ and $\langle\mathsf f_0,\dots,\mathsf f_k\rangle$ in $W^*$ with $\langle\mathsf e_i,\mathsf f_j\rangle=\delta_{ij}$ and $\langle\mathsf f_j,\mathsf e_i\rangle=\varepsilon\delta_{ij}$, and let $E$ be the orthogonal complement of all these vectors. It is nondegenerate of dimension $N-2k-2\geq1$, and at least $2$ in the symplectic setting. The allowed subspaces near $\langle\mathsf e_0,\dots,\mathsf e_k\rangle$ have unique bases
$$
\alpha_i=\mathsf e_i+u_i+\sum_jQ_{ij}\mathsf f_j,\qquad u_i\in E,\qquad Q_{ji}+\varepsilon Q_{ij}+\langle u_i,u_j\rangle=0 .\tag{4}
$$
Independent coordinates are the $u_i$ and the $Q_{ij}$ with $i<j$, and also the $Q_{ii}$ in the symplectic setting. In the orthogonal setting $2Q_{ii}=-\langle u_i,u_i\rangle$.

For $w\in E$ let $B_{i,w}$ be the vector field that moves $\alpha_i$ in the direction $w-\varepsilon\sum_j\langle w,u_j\rangle\mathsf f_j$ and fixes the other $\alpha_j$. This direction is orthogonal to every $\alpha_j$, since its product with $\alpha_j$ is $\langle w,u_j\rangle-\varepsilon^2\langle w,u_j\rangle=0$. So $B_{i,w}$ is tangent to the variety and lies in $\mathcal D$. It acts by
$$
B_{i,w}u_i=w,\qquad B_{i,w}Q_{ij}=-\varepsilon\langle w,u_j\rangle\ \text{for all}\ j,
$$
and it kills $u_l$ and $Q_{lj}$ for $l\ne i$. For $i\ne j$ and $w,z\in E$, the bracket $[B_{i,w},B_{j,z}]$ kills all $u$, and
$$
[B_{i,w},B_{j,z}]Q_{ij}=-B_{j,z}\big(-\varepsilon\langle w,u_j\rangle\big)=\varepsilon\langle w,z\rangle .
$$
It moves no other $Q_{lr}$ except $Q_{ji}$. In the symplectic setting $B_{i,w}Q_{ii}=\langle w,u_i\rangle$, so
$$
[B_{i,w},B_{i,z}]Q_{ii}=\langle z,w\rangle-\langle w,z\rangle=2\langle z,w\rangle,
$$
and this bracket kills all $u$ and the other $Q_{lr}$. Since $E\ne0$ is nondegenerate, the pairings $\langle w,z\rangle$ take nonzero values. At the origin of (4) the fields $B_{i,w}$ give all directions of the $u_i$, and the brackets give the remaining coordinate directions. $\square$

## Proof of Theorem 1 {#sec-thm}

*The spaces $K_L$.* Let $\dim L=k+1$ with basis $b_0,\dots,b_k$, and let $b=\sum_ic_ib_i\in L$ be a label. The $X_i$ are linear functions of $p$, and $X_i(i_{b_j}q)=\Delta\delta_{ij}$ since $i_{b_j}q=\Delta\pi_j$. So $X_i(p+t\,i_bq)=X_i+t\Delta c_i$. For a form $g$ of degree $D$ in $k+1$ variables, $F(p)=g(X)$ therefore gives
$$
[t^d]F(p+t\,i_bq)=\Delta^d\,\frac{\partial_c^dg}{d!}(X),\qquad \partial_c=\sum_ic_i\partial_{X_i}.
$$
Since $c\ne0$, $\partial_c^d$ maps forms of degree $D$ onto forms of degree $m$ (choose $c$ as a coordinate direction). Hence $K_L\le S_b$. The $X_i$ and $\Delta$ are independent coordinates on the pairs over $\mathcal U_L$, so $\dim K_L=\binom{m+k}k$.

*Part (b).* In the orthogonal setting too, the labels in the list contain a basis of $L$, and $K_L$ does not depend on the basis: a change of basis multiplies $\Delta$ by a nonzero constant and transforms $X$ linearly. Take $b_0,\dots,b_k$ in the list. The intersection contains $K_L$ by the previous paragraph. Conversely, let $h$ be in the intersection. By Lemmas 3 and 4 every $h_\beta$ is constant, so $h=\Delta^d\sum_\beta h_\beta X^\beta\in K_L$ on the dense set of Lemma 2(b), hence everywhere.

*Part (a), $\dim L\le k+1$.* If $\dim L=k+1$ the intersection is $K_L\ne0$. If $\dim L\le k$, add labels until the span has dimension $k+1$. This is possible because labels span $W$. The larger list has nonzero intersection.

*Part (a), $\dim L\ge k+2$.* Choose independent $b_0,\dots,b_{k+1}$ in the list, and let $h$ lie in all $S_{b_i}$. Put $L_1=\langle b_0,\dots,b_k\rangle$ and $L_2=\langle b_1,\dots,b_{k+1}\rangle$. By part (b),
$$
h=\Delta_1^d\,f_1(X^{(1)})=\Delta_2^d\,f_2(X^{(2)}),\tag{5}
$$
where $\Delta_j$ and $X^{(j)}$ are formed with the given bases of $L_1$ and $L_2$. The $X^{(j)}$ depend only on $p$. Fix a general $p$ with $k$-plane $H$ and write $q=p\wedge y$. Expanding along $y$ gives $\Delta_j=\pm y(v_j)$, where $v_j\in L_j$ is a combination of the given basis vectors whose coefficients are, up to sign, the $X^{(j)}_i$. For general $p$ all of these are nonzero, by Lemma 2(b) for $L_1$ and $L_2$. So $v_1$ has a nonzero coefficient at $b_0$, $v_2$ has a nonzero coefficient at $b_{k+1}$, and $v_1,v_2$ are linearly independent.

Let $Y$ be the set of allowed $y$. In the linear setting $Y$ is dense in $W^*$. In the symplectic setting it is dense in $H^\perp$. In the orthogonal setting it is dense in the cone of isotropic vectors of $H^\perp$. This cone is irreducible and spans $H^\perp$, because $H^\perp/H$ is nondegenerate of dimension $N-2k\ge3$. We claim that $v_1$ and $v_2$ are linearly independent as functions on the span of $Y$. In the linear setting this is clear. In the others, the vectors of $W$ that vanish on $H^\perp$ form the image $H^\sharp$ of $H$ under the isomorphism $W^*\cong W$ given by the form. The lines in $L_1+L_2$ form a variety of dimension $k+1$, which is less than $(N-1)-(k-1)$ in the symplectic setting and less than $(N-2)-(k-1)$ in the orthogonal setting. By Lemma 2(a), with $r=k$ and transported to $W$, we have $H^\sharp\cap(L_1+L_2)=0$ for general $H$. This proves the claim.

Suppose $f_1(X^{(1)})\ne0$ at this $p$. By (5), $y(v_1)^d=c\,y(v_2)^d$ on $Y$ for a constant $c$, possibly zero. Factoring over $\mathbb C$, the product of $d$ linear forms $y(v_1)-\zeta y(v_2)$ vanishes on $Y$. The closure of $Y$ is irreducible, so one of them vanishes on $Y$ and hence on its span, which contradicts the claim. Therefore $f_1(X^{(1)})=0$ for general $p$, and $h=0$ by (5).

*The count.* Fewer than $k+2$ labels span at most $k+1$ dimensions, and $k+2$ independent labels exist because labels span $W$ and $N\ge k+2$. For translates, $\sum_ig_iS_a^\circ=(\bigcap_ig_iS_a)^\circ$, which gives the statement for $S_a^\circ$. $\square$

## Corollary 1 and Propositions 1 and 2 {#sec-cor}

*Proof of Corollary 1.* The labels of the translates are $a,ha,h^2a,\dots$. If the first $k+2$ of them are independent, Theorem 1(a) gives zero. Otherwise some $h^ia$ with $i\le k+1$ lies in the span $L'$ of $a,\dots,h^{i-1}a$. Then $L'$ is stable under $h$, contains all $h^ja$, and has dimension at most $k+1$, so no intersection is zero. $\square$

*Proof of Proposition 1.* The points $p+t\,i_aq$ lie in $\Lambda^kU$, so they are decomposable, and $S_a$ is a quotient of the space of degree $D=2m$ forms on the cone over the Grassmannian of $k$-planes. That space has dimension $O(m^{k(N-k)})$, since the Grassmannian has dimension $k(N-k)$. By the Weyl dimension formula [Eti, Proposition 28.1], $\dim V$ is a polynomial in $m$ whose degree is the number of positive roots not orthogonal to $\omega_k+\omega_{k+1}$. This is the dimension of the variety of flags, $k(N-k)+(N-k-1)$. As $N\ge k+2$, $\dim S_a/\dim V\to0$. Since $S_a\ne0$, $\dim V/\dim S_a^\circ=(1-\dim S_a/\dim V)^{-1}$ is greater than $1$ and tends to $1$, so its ceiling is $2$ for large $m$. The diameter of $S_a^\circ$ is $k+2$ by Theorem 1. $\square$

*Proof of Proposition 2.* Exact computation with integers, by `verify/exact.py` (Section [4](#sec-verif)). The program evaluates spanning sets of $V$ and of the $S_a$ at $151$ integer isotropic flags, each checked to be spanned by three independent vectors. The evaluation of $V$ has rank $126$. By Lemma 1, whose symplectic part covers $N=2k+2$, $V$ is irreducible. Its dual has highest weight $(2,2,1)$ in the standard coordinates, and the Weyl dimension formula [Eti, Proposition 28.1] gives $\dim V=126$. So evaluation at these flags is injective on $V$. The dimensions of the intersections are then found from ranks of integer matrices. $\square$

In Proposition 2 fewer than four translates do not suffice: Lemma 2(b) holds for $N=2k+2$ in the symplectic setting, so the spaces $K_L$ are nonzero and lie in the $S_b$ with $b\in L$ as before. The least number of translates with zero intersection is therefore still $4=k+2$ in that module.

## A short proof in the linear setting {#sec-linear}

Let $G=\mathrm{GL}(W)$. For $i,j\ge0$ let $R_{i,j}$ be the span of the functions $P(x)Q(u)$, with $P,Q$ homogeneous of degrees $i,j$, on pairs $0\ne x\in\Lambda^kH'$, $0\ne u\in\Lambda^{k+1}U'$ for flags $H'\subset U'\subset W$. For such $(x,u)$ put $e_{x,u}(p,q)=x(p)^mu(q)^d$. These functions span a nonzero $G$-stable subspace of $V$, hence $V$. So $\varphi\mapsto\widehat\varphi$, $\widehat\varphi(x,u)=\varphi(e_{x,u})$, is an injective $G$-map from $V^*$ to $R_{m,d}$. The space $R_{m,d}$ is irreducible by Lemma 1 applied to $W^*$, so the map is an isomorphism.

The forms of degree $D$ on the cone of decomposable $k$-vectors $p$ are an irreducible module by the argument of Lemma 1, so they are spanned by the powers $x(p)^D$ with $x$ decomposable. Since $x(i_aq)=\pm(a\wedge x)(q)$, $S_a$ is spanned by the functions $x(p)^m(a\wedge x)(q)^d$. Hence $\varphi\in S_a^\circ$ if and only if $\widehat\varphi(x,a\wedge x)=0$ for all decomposable $x$ with $a\wedge x\ne0$. In particular, if $g$ is a linear form on $\Lambda^{k+1}W$ that vanishes on $a\wedge\Lambda^kW$, then $g\,R_{m,d-1}\subseteq S_a^\circ$, where $V^*$ and $R_{m,d}$ are identified.

If $b_0,\dots,b_{k+1}$ are independent labels, then $\bigcap_i b_i\wedge\Lambda^kW=0$, since no nonzero $(k+1)$-vector is divisible by $k+2$ independent vectors. So the forms $g$ for the different $b_i$ together span all linear forms on $\Lambda^{k+1}W$, and $\sum_iS_{b_i}^\circ=V^*$. This is the vanishing in Theorem 1(a).

If $b_0,\dots,b_k$ is a basis of $L$, the same intersection is the line of $b_0\wedge\dots\wedge b_k$. Extend to a basis of $W$ and use the coordinates $x_I$, $u_J$. Modulo $\sum_iS_{b_i}^\circ$ all products of bidegree $(m,d)$ containing some $u_J$ with $J\ne\{0,\dots,k\}=:J_0$ vanish. On flags write $u=x\wedge v$ with $v\in U'$. For $\eta\in\Lambda^kW^*$, $i_\eta u$ is $\pm\eta(x)v$ plus a vector of $H'$, and $x\wedge H'=0$, so $x\wedge i_\eta u=\pm\eta(x)u$. Taking $\eta$ to be the coordinate $x_I$ and comparing the coefficients at $J_0$ gives $x_Iu_{J_0}=\sum_{j\in J_0\setminus I}\pm x_{J_0\setminus j}\,u_{I\cup j}$. If $I\not\subset J_0$, then every $I\cup j\ne J_0$, so $x_Iu_{J_0}R_{m-1,d-1}\subseteq\sum_iS_{b_i}^\circ$. The quotient of $R_{m,d}$ by this sum is therefore spanned by the products of $u_{J_0}^d$ with monomials of degree $m$ in the $k+1$ coordinates $x_{J_0\setminus j}$, and the intersection of the $S_{b_i}$ has dimension at most $\binom{m+k}k$. It contains $K_L$, which has this dimension, by the first paragraph of Section [3.5](#sec-thm). This proves (b).

In geometric terms, the flags with $a\in U'$ form a Schubert variety, and the forms $g$ are the coordinates that vanish on it. Vanishing coordinates generate the ideal of any Schubert variety in the flag variety of $\mathrm{GL}_N$ [RS97, Theorem 4]. For isotropic flags the argument fails at the description of $S_a$: $a\wedge x$ is not isotropic for general isotropic $x$.

# Verification {#sec-verif}

The archive contains four verification programs in `verify/` and a shared module `spaces.py`. Run them from `verify/` with Python 3.10 or later, `numpy` and `python-flint`. Do not pass `-O`.

| Command | What it checks | Time (s) |
|------------------|------------------------------------------------|------|
| `python3 identity.py` | over $\mathbb Q$, that the linear system in the proof of Lemma 3 has only the zero solution, for $k\le5$ and $m,d\le8$ | 0.09 |
| `python3 exact.py` | Proposition 2, and Theorem 1 for one list of labels in each of five modules of $\mathrm{GL}_3$, $\mathrm{GL}_4$ and $\mathrm{Sp}_6$, with genuine integer flags, products of Plücker coordinates and integer ranks; dimensions of $V$ compared with the Weyl formula | 10.35 |
| `python3 finite_field.py` | Theorem 1 for $30$ lists of labels in $11$ modules of $\mathrm{GL}_N$, $\mathrm{Sp}_6$, $\mathrm{SO}_5$, $\mathrm{SO}_6$, $\mathrm{SO}_7$, modulo the prime $1000003$ with random flags, including that the explicit space $K_L$ lies in the intersection | 5.11 |
| `python3 stress.py` | Theorem 1 modulo the same prime on every initial segment of random label lists whose spans take every dimension from $1$ to $N$, with repeated labels and mixed pairings, including the containment of $K_L$; the exceptions for $\mathrm{Sp}_4$ and $\mathrm{Sp}_6$ | 28.52 |
| `bash controls.sh` | five deliberate errors, at least one per program, each rejected by an assertion; every Python file refuses `-O` | 0.83 |

: Verification programs. Times are from the fresh-unzip run in `logs/` on Apple M5 Max, Python 3.12.13, python-flint 0.9.0.

Each program prints its last line only after all its assertions hold. The last lines in that run are:

```
2536 systems nonsingular for k <= 5 and m, d <= 8
Exact ranks agree: 5 modules in range; Sp6 middle case leaves 2 and 0
30 label lists in 11 modules agree with the theorem
1376 initial segments agree, 465 of them zero; the statement fails outside the range at Sp4 and Sp6 as described
controls: all 5 mutations rejected by assertions
```

`finite_field.py` and `stress.py` share `spaces.py`; `exact.py` is separate and uses other spanning sets. The programs check finitely many cases of Theorem 1. The computations modulo a prime are evidence and not part of any proof. The programs do not check the paper proofs. Proposition 2 is the only statement whose proof uses a computation: the integer ranks of `exact.py`, together with Lemma 1 and the Weyl dimension formula.

# Scope and limits {#sec-scope}

- Theorem 1 concerns the spaces $S_a$ only. It gives no upper bound for the covering complexity $C(V)$ and does not answer Question 7.9 of [JŠ26]. Proposition 1 is weaker than the lower bound that [JŠ26, Theorem 5.2] gives with other subspaces.
- In the linear setting Theorem 1 has a short proof by known methods (Section [3.7](#sec-linear)). For $k=1$ the symplectic and orthogonal cases are in [Pul26].
- The rule for symplectic spaces of dimension $2k+2$ with $k\ge2$ is open. Proposition 2 is one example there. The orthogonal groups with $N\le2k+2$ are not treated.
- Theorem 1 gives the dimension of an intersection only when the labels span at least $k+1$ dimensions.
- The proofs of Theorem 1, Corollary 1 and Proposition 1 are on paper. Nothing is formalized in a proof assistant. The proofs were checked by AI referees, not by human peer review.
- The background results on Lie algebras are cited from the 223-page edition of Etingof's notes [Eti].

# AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[Eti] P. Etingof, 18.745: Lie groups and Lie algebras, I, lecture notes, MIT, 223-page edition, <https://math.mit.edu/~etingof/lnlg.pdf> (accessed 30 December 2026).

[JŠ26] U. Jezernik and Š. Špenko, Additive diameters and covering complexity of irreducible representations, arXiv:2609.03882v1 (3 September 2026). Not refereed. Definition, theorem, proposition, question and page numbers refer to this version.

[RS97] V. Reiner and M. Shimozono, Straightening for standard monomials on Schubert varieties, J. Algebra 195 (1997), 130–140, doi:10.1006/jabr.1997.7092.

[Pul26] A. R. Pullagurla, Exactly three translates are needed for a zero intersection: two infinite families of subspaces in irreducible representations of $\mathrm{Sp}_4(\mathbb C)$, Zenodo preprint (30 December 2026), doi:10.5281/zenodo.25762119. Not refereed.
