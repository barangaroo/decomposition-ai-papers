---
title: 'For $q<-1$, the One-Parameter Böttcher–Wenzel Commutator Bound Needs Only the Two Largest Singular Values of Either Matrix'
subtitle: 'In the bound for $\operatorname{Re}\langle BA-AB,\,BA-qAB\rangle$, the squared Frobenius norm of one factor, $A$ or $B$, may be replaced by the sum of its two largest squared singular values; the constant is sharp in every dimension $n\ge2$. This answers a question of J. Nicolas (computer-assisted)'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "27 December 2026 · doi:10.5281/zenodo.25684595 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

For complex $n\times n$ matrices $A,B$ and a real parameter $q$, let $f_q(A,B)=\operatorname{Re}\langle BA-AB,\,BA-qAB\rangle$ with the Hilbert–Schmidt inner product, and let $c(q)=\tfrac12\bigl(1+q+\sqrt{2(1+q^2)}\bigr)$. Chruściński, Kimura, Ohno and Singal conjectured $f_q(A,B)\le c(q)\|A\|_F^2\|B\|_F^2$. Nicolas proved, for $q\ge-1$, the sharper bound in which $\|A\|_F^2$ is replaced by $S(A)=s_1(A)^2+s_2(A)^2$, the sum of the squares of the two largest singular values, and asked whether this sharper bound also holds for every $q<-1$. Suzuki proved the Frobenius form for every $q<-1$. We prove that for every $q<-1$, every $n\ge2$ and all $A,B\in M_n(\mathbb C)$,
$$f_q(A,B)\le c(q)\,\min\{S(A)\|B\|_F^2,\ \|A\|_F^2S(B)\},$$
with a constant that cannot be lowered. The proof fixes the component $Bu$ along a leading singular vector, bounds the rest of $B$ by testing against four explicit matrices, and reduces the dimension-free inequality to the sign of one $6\times 6$ determinant in eight real parameters. The sign is established by an exact integer certificate: after a change of variables, a polynomial whose angular expansion (after pairing conjugate terms) has 47,438 integer terms is split into 3,680 coefficient arrays, which are grouped and subdivided in 4,790 nodes. A separate program, fed by a second derivation of the determinant, checks every node in integer arithmetic. The reduction is proved on paper. The result is computer-assisted and not peer reviewed. We do not classify the cases of equality.

# 1. Introduction and prior work

Let $M_n(\mathbb C)$ be the complex $n\times n$ matrices, $\langle X,Y\rangle=\operatorname{tr}(X^*Y)$ the Hilbert–Schmidt inner product, $\|X\|=\|X\|_F$ the Frobenius norm and $\|X\|_{\rm op}$ the operator norm. For $q\in\mathbb R$ put
$$f_q(A,B)=\operatorname{Re}\langle BA-AB,\ BA-qAB\rangle,\qquad c(q)=\frac{1+q+\sqrt{2(1+q^2)}}{2}.$$
Expanding gives $f_q(A,B)=\|BA\|^2+q\|AB\|^2-(1+q)\operatorname{Re}\langle BA,AB\rangle$ (Nicolas [2, (1.2)]). At $q=1$ the functional is $\|AB-BA\|^2$ and $c(1)=2$, so the Frobenius bound below is the Böttcher–Wenzel commutator inequality at that parameter [1, Abstract]; at $q=1$ the sharper form (1.1) below is a refinement due to Audenaert, as noted in [2, Introduction].

Chruściński, Kimura, Ohno and Singal [1, Theorem 1] proved $f_q(A,B)\le c(q)\|A\|^2\|B\|^2$ when $n=2$ or $A$ is normal, showed that the constant is attained, and conjectured the bound for all complex matrices (stated after [1, Theorem 1]). Nicolas [2, Theorem 1.4] proved, for every $q\ge-1$ and $n\ge 2$, the sharper estimate
$$f_q(A,B)\le c(q)\min\{S(A)\|B\|^2,\ \|A\|^2S(B)\},\qquad S(X)=s_1(X)^2+s_2(X)^2, \tag{1.1}$$
where $s_1(X)\ge s_2(X)\ge\cdots$ are the singular values; $S(X)$ is the square of the Ky Fan $(2),2$ norm. For $q<-1$ Nicolas proved the one-sided bound $c(q)S(X)$ times the squared Frobenius norm of the other factor under several hypotheses on one factor $X\in\{A,B\}$ [2, Table 1] (the neighbourhood result [2, Corollary 10.7] for fixed $q$ and $n$), and asked, as Open question 2 [2, p. 45, (10.19)], whether the one-sided bound
$$f_q(A,B)\le c(q)S(A)\|B\|^2$$
holds for every $q<-1$ and all pairs of complex matrices of the same size. A Lean 4 proof of the Frobenius form for every real $q$ and every $n$ (theorem `QBW.final`) was merged into the public repository open-math-agents on 3 December 2026 [5]; we read its statement but did not recompile it, and it is not peer reviewed. Suzuki [3, Theorem A] proved the Frobenius form $f_q(A,B)\le c(q)\|A\|^2\|B\|^2$ for every real $q$ and every $n$, with a correction term: the difference $c(q)\|A\|^2\|B\|^2-f_q(A,B)$ is at least $\gamma(q)\,s(A,B)$, where $s(A,B)=\|A\|^2\|B\|^2+|\operatorname{tr}(AB)|^2-\|AB\|^2-\|BA\|^2\ge0$ and $\gamma(q)>0$. Suzuki notes [3, §11, p. 35] that this gives the sharper form for $q<-1$ when $\operatorname{rank}A\le 2$, and, by [2, Corollary 7.3], for orthogonal direct sums of such matrices, and that the proof in [3] does not extend directly to the sharper form: for $A=\operatorname{diag}(2,1,1)$, $B=\operatorname{diag}(5,-2,-2)$ the analogue of the inequality behind that proof fails, although the bound itself holds for this commuting pair. Z. He [4, Theorem 1] proved the sharper bound for each fixed $q<-1$ for all $A$ in an explicit operator-norm neighbourhood of the matrix unit $E_{12}$, with a radius independent of $n$. Table 1 summarizes these results, and Figure 1 shows how the steps of our proof fit together.

![Schematic map of the proof: an arrow from one statement to another means that the proof of the second uses the first. Solid boxes are proved on paper in the sections named; the dashed box is an exact integer computation, checked by a separate program on a second derivation of the same polynomial (Section 4). The diagram contains no data.](figures/fig1_proof_map.pdf){width=100%}

| Source | Parameter | Matrices | Bound |
|:---------------|:----------|:----------------------------|:--------------------------|
| Chruściński–Kimura–Ohno–Singal [1, Thm 1] | all real $q$ | $n=2$, or $A$ normal | $c(q)\|A\|^2\|B\|^2$, sharp |
| Nicolas [2, Thm 1.4] | $q\ge-1$ | all $n\ge2$, all $A,B$ | (1.1), sharp |
| Nicolas [2, Table 1, Thms 5.1, 5.2, 5.4, 9.1, Cors 7.3, 7.4, 10.7] | $q<-1$ | a hypothesis on one factor $X\in\{A,B\}$ (e.g. collinear or orthogonal leading singular vectors, $X^2=0$, nilpotent of rank $\le2$, orthogonal sums of admissible blocks, near a plane block $T\oplus0$ with $T^2\ne0$, for fixed $q$ and $n$ [Cor 10.7]) | $c(q)S(X)$ times the squared Frobenius norm of the other factor; $c(q)s_1(X)^2\|\cdot\|^2$ when $X^2=0$ |
| open-math-agents [5] (Lean 4, unreviewed) | all real $q$ | all $n$, all $A,B$ | $c(q)\|A\|^2\|B\|^2$ |
| Suzuki [3, Thm A, §11] | all real $q$ | all $n$, all $A,B$ | $c(q)\|A\|^2\|B\|^2-\gamma(q)s(A,B)$; gives $c(q)S(A)\|B\|^2$ when $\operatorname{rank}A\le2$ or for orthogonal sums of such |
| Z. He [4, Thm 1] | each fixed $q<-1$ | $\|A-E_{12}\|_{\rm op}<r_q$, all $n\ge2$ | $c(q)S(A)\|B\|^2$ |
| **This paper, Theorem 1** | **every $q<-1$** | **all $n\ge2$, all $A,B$** | **$c(q)\min\{S(A)\|B\|^2,\|A\|^2S(B)\}$, sharp** |

: Bounds for $f_q(A,B)$ by the constant $c(q)$. "Sharp" means that the constant cannot be lowered. Theorem numbers were read in the cited versions.

Theorem 1 below answers Open question 2 of [2] affirmatively. By the adjoint identity $f_q(A,B)=f_q(B^*,A^*)$ [2, (1.1)] it gives both upper bounds in (1.1) for $q<-1$, so (1.1) holds for every real $q$. Since $S(A)<\|A\|^2$ when $\operatorname{rank}A\ge3$, the bound is smaller than the plain Frobenius bound whenever $A$ has rank at least three and $B\ne0$. It is not comparable with the corrected bound of [3, Theorem A]: at $q=-23/7$ (where $c(q)=9/7$ and $\gamma(q)=3/7$), for $A=B=I_3$ the corrected bound is $45/7$ and ours is $54/7$, while for $A=I_3$, $B=E_{12}$ the corrected bound is $24/7$ and ours is $18/7$.

Our proof starts from the signed parametrization of $q$ and the square in the deficit used by Nicolas [2, (1.5), (1.6)], and, like the proof of [2, Theorem 1.4], tests the deficit against chosen matrices. It differs in the choice of square, in using a four-dimensional space of test matrices instead of one, and in bounding the cost of the directions it discards.


We found no earlier proof of Theorem 1. We searched arXiv, OpenAlex (including the works citing [1] and [3] and the later works of the first authors of [1] and [3]), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, the Hexagon preprint server, the Palomar registry and GitHub on 27 December 2026, with the problem's names and with the object in words ("commutator Frobenius norm two largest singular values", "sharp commutator estimate Ky Fan 2-norm" and others; the log is in the archive). This is not a claim of priority.

# 2. Result

**Theorem 1.** Let $q<-1$ be real and $n\ge2$. For all $A,B\in M_n(\mathbb C)$,
$$f_q(A,B)\ \le\ c(q)\,S(A)\,\|B\|^2 \qquad\text{and}\qquad f_q(A,B)\ \le\ c(q)\,\|A\|^2\,S(B). \tag{2.1}$$
For each $q<-1$ and each $n\ge2$ the constant $c(q)$ cannot be replaced by a smaller one in either inequality.

The second inequality follows from the first applied to $(B^*,A^*)$: taking adjoints of both products preserves their norms and the real part of their inner product, so $f_q(A,B)=f_q(B^*,A^*)$ [2, (1.1)], while $S(A^*)=S(A)$ and $\|B^*\|=\|B\|$. Sharpness: write $q$ as in (3.1) below and take $A=E_{12}$, $B=E_{11}+tE_{22}$, padded by zeros to size $n$. Then $BA=A$, $AB=tA$, $S(A)=1$, $\|B\|^2=1+t^2$ and $f_q(A,B)=(1-t)(1-qt)=c(q)(1+t^2)$, so equality holds in the first inequality; this is the equality pair of [2, after (1.5)] with the sign of $t$ reversed. Applying the adjoint identity to this pair gives equality in the second. The remainder of the paper proves the first inequality. We do not determine all pairs attaining equality.

# 3. Proof

## 3.1 Parametrization and the quadratic inequality

Put
$$0<t<\sqrt2-1,\quad w=1+2t-t^2,\quad d=1-2t-t^2,\quad q=-\frac wd,\quad \rho=\frac{2t}{w},\quad K=\frac{(1-t)^2}{w}. \tag{3.1}$$
Since $w/d=1+4t/d$ increases from $1$ to $\infty$ on this interval, $t\mapsto q$ maps $(0,\sqrt2-1)$ onto $(-\infty,-1)$. Direct substitution gives
$$c(q)=\frac{(1-t)^2}{d},\qquad (1-\rho)^2=K\Bigl(1+\frac{2t^2}{w}\Bigr),\qquad \frac1{|q|}=1-2\rho . \tag{3.2}$$
(For the first identity check $(2c-1-q)^2=2(1+q^2)$ with $2c-1-q>0$.) This $t$ is the negative of the parameter $t$ in [2, (1.5)].

By homogeneity we may assume $s_1(A)=1$; the case $A=0$ is trivial. Choose a leading singular pair and write
$$A=uv^*+C,\qquad Av=u,\quad A^*u=v,\quad Cv=0,\quad C^*u=0,\qquad r=\|C\|_{\rm op}=s_2(A)\le1 .$$
Multiplying $A$ by a scalar of modulus one does not change the problem, so we may take $c:=u^*v\in[0,1]$. Assume first $0<c<1$ and set
$$h=\sqrt{1-c^2},\qquad a=(v-cu)/h,\qquad b=(u-cv)/h .$$
Then $v=cu+ha$, $u=cv+hb$, $a=hv-cb$, and $a,b$ are unit vectors with $a\perp u$, $b\perp v$.

Write $B=zu^*+Y$ with $z=Bu$ and $Yu=0$. Since $u^*C=(C^*u)^*=0$ and $Cv=0$, $BA=zv^*+YC$, and the two terms are orthogonal. Let
$$\theta=K\Bigl(1-\frac{2t^2r^2}{w}\Bigr),\qquad \eta=K\Bigl(\frac{2t^2}{w}-r^2\Bigr),\qquad Z_0=(Az)u^*-\rho zv^*,\qquad \mathcal TY=AY-\rho YC .$$

**Lemma 2.** With the notation above,
$$\frac{c(q)S(A)\|B\|^2-f_q(A,B)}{|q|}\ \ge\ \theta\|Y\|^2+\|Z_0+\mathcal TY\|^2-\eta\|z\|^2. \tag{3.3}$$
Moreover $\theta>0$, and if $\eta\le0$ the right side is nonnegative.

*Proof.* By (3.2), $c(q)/|q|=K$ and $f_q/|q|=(1-2\rho)\|BA\|^2-\|AB\|^2+2\rho\operatorname{Re}\langle BA,AB\rangle$. Completing the square, the left side of (3.3) equals
$$K(1+r^2)\|B\|^2-(1-\rho)^2\|BA\|^2+\|AB-\rho BA\|^2 .$$
Now $\|B\|^2=\|z\|^2+\|Y\|^2$ and $\|BA\|^2=\|z\|^2+\|YC\|^2\le\|z\|^2+r^2\|Y\|^2$, and $AB-\rho BA=Z_0+\mathcal TY$. Using $(1-\rho)^2=K(1+2t^2/w)$, the coefficient of $\|Y\|^2$ is at least $K(1+r^2)-K(1+2t^2/w)r^2=\theta$, and the coefficient of $\|z\|^2$ is $K(1+r^2)-K(1+2t^2/w)=-\eta$. Since $r\le1$ and $w-2t^2=1+2t-3t^2>0$ for $0<t<1$, $\theta>0$. If $\eta\le0$ every term on the right is nonnegative. $\square$

It remains to treat $\eta>0$, that is $r<t\sqrt{2/w}$. Since $w>1$, this gives $r<3t/2$. From now on assume $r>0$; quantities divided by $r$ below are defined only then. The case $r=0$ (rank one) follows at the end of Lemma 4 by approximation.

Let $P_u=I-uu^*$ and $P_v=I-vv^*$. On the space $\{Y:Yu=0\}$ the adjoint of $\mathcal T$ is $\mathcal T^*H=A^*HP_u-\rho HC^*$; the projection $P_u$ appears because the domain is this subspace, and the second term already vanishes on $u$ since $C^*u=0$. For any matrix $H$, two completions of squares give
$$\theta\|Y\|^2+\|Z_0+\mathcal TY\|^2\ \ge\ 2\operatorname{Re}\langle H,Z_0\rangle-\|H\|^2-\frac{\|\mathcal T^*H\|^2}{\theta}. \tag{3.4}$$
Indeed $\|Z_0+\mathcal TY\|^2\ge2\operatorname{Re}\langle H,Z_0+\mathcal TY\rangle-\|H\|^2$ and $\theta\|Y\|^2+2\operatorname{Re}\langle\mathcal T^*H,Y\rangle\ge-\|\mathcal T^*H\|^2/\theta$.

## 3.2 Four test matrices

Choose a unit vector $x\perp u$ with $z\in\operatorname{span}(u,x)$ (any such $x$ if $z$ is parallel to $u$), with its phase chosen so that $s:=a^*x\in[0,1]$. Let $J=[u\ \ x]$, an isometry from $\mathbb C^2$, and write $z=J\xi$ with $\xi\in\mathbb C^2$. Set
$$U=1-s^2,\qquad p=-x^*Cb/r,\qquad e=x^*C(x-sa)/r .$$
The vector $x-sa$ is orthogonal to $u$ and $a$ and has norm $\sqrt U$. Since $\|C^*x\|\le r$, $C^*x\perp v$ and $b,(x-sa)/\sqrt U$ are orthonormal and orthogonal to $v$,
$$|p|\le1,\qquad |e|^2\le U(1-|p|^2),\qquad T:=J^*AJ=\begin{pmatrix}c&hs\\-hrp&r(csp+e)\end{pmatrix}; \tag{3.5}$$
the bound on $e$ also holds when $s=1$ (then $e=0$).

Use indices $i,j\in\{0,1,2,3\}$, write $i'=\lfloor i/2\rfloor$, and let $d_i=1$ for odd $i$ and $d_i=0$ for even $i$. Define
$$(g_0,g_1,g_2,g_3)=(u,\ a,\ u,\ a+sx),\qquad H=\sum_{i=0}^{3}y_i\,J_{:,i'}\,g_i^*,\qquad y\in\mathbb C^4,$$
where $J_{:,0}=u$ and $J_{:,1}=x$ are the columns of $J$. The last test vector $a+sx$ matters: for the odd indices $g_i=f_isx+n_0$ with $f_1=1$, $f_3=2$ and the common residual $n_0=a-sx\perp x$. Put $N=1+3s^2$ and $L=1+s^2$. Then
$$\begin{aligned}
&D=\operatorname{diag}(1,1,1,N),\qquad \|H\|^2=y^*Dy,\\
&V_i=v^*g_i,\qquad V=(c,\ h,\ c,\ hL),\\
&X_i=x^*Cg_i/r,\qquad X=(-hp,\ cp,\ -hp,\ cLp+se),\\
&Q_{ij}=g_i^*P_vg_j,\qquad Z_{ik}=(1-d_i)\,T_{i'k}-\rho V_i\,\mathbf 1_{i'=k}\quad(k=0,1).
\end{aligned}$$
In particular $\langle H,Z_0\rangle=y^*Z\xi$. The Gram matrix of $g_0,\dots,g_3$ has rows $(1,0,1,0)$, $(0,1,0,L)$, $(1,0,1,0)$, $(0,L,0,N)$, and $Q$ is this Gram matrix minus $V^{\mathsf T}V$.

Write $f_i=d_i(1+i')$ (so $f_1=1$, $f_3=2$, $f_0=f_2=0$), $M_{ij}=f_iT_{i'j'}\overline{X_j}$, and $W=P_v-C^*xx^*C/r^2$, which is positive semidefinite because $C^*C\preceq r^2P_v$. Define the Hermitian $4\times4$ matrix
$$G_{ij}=\operatorname{diag}(0,1,0,r^2N)_{ij}+\rho^2r^2\mathbf 1_{i'=j'}Q_{ij}-\rho rs\,(M+M^*)_{ij}+3\rho r^2U\,d_i\mathbf 1_{i=j}+\frac\rho3\,(T^*T)_{i'j'}\bigl(Q_{ji}-X_i\overline{X_j}\bigr). \tag{3.6}$$

**Lemma 3.** For every $y\in\mathbb C^4$, $\|\mathcal T^*H\|^2\le y^*Gy$. Consequently $E_0=\theta D+G$ is positive definite, and the right side of (3.3) is nonnegative for all $Y$ and $z$ if
$$F:=\theta Z^*E_0^{-1}Z-\eta I_2\ \succeq\ 0. \tag{3.7}$$

*Proof.* Expand $\|\mathcal T^*H\|^2=\|A^*HP_u\|^2+\rho^2\|HC^*\|^2-2\rho\operatorname{Re}\langle A^*HP_u,HC^*\rangle$.

*First term.* $HP_u=\sum_i y_iJ_{:,i'}(P_ug_i)^*$ and $P_ug_i$ vanishes for $i=0,2$ and equals $g_i$ for $i=1,3$. Applying $A^*=vu^*+C^*$ to $J_{:,0}=u$ gives $v$, and to $J_{:,1}=x$ gives $C^*x$, of norm at most $r$ and orthogonal to $v$. With $\|g_1\|^2=1$ and $\|g_3\|^2=N$ this gives the term $\operatorname{diag}(0,1,0,r^2N)$.

*Second term.* Since $HC^*=\sum_iy_iJ_{:,i'}(Cg_i)^*$ and the columns of $J$ are orthonormal, $\|HC^*\|^2=\sum_{k}\|\sum_{i:i'=k}\overline{y_i}\,Cg_i\|^2$. By $C^*C\preceq r^2P_v$ this is at most $r^2\sum_{i'=j'}y_i\overline{y_j}\,Q_{ij}=r^2\sum_{i'=j'}\overline{y_i}y_j\,Q_{ij}$, the last step because $Q$ is real symmetric ($V$ and the Gram matrix are real). This gives the term $\rho^2r^2\mathbf 1_{i'=j'}Q_{ij}$.

*Mixed term.* Only the odd indices contribute to $A^*HP_u$, and for those $g_i=f_isx+n_0$. Hence
$$\langle A^*HP_u,HC^*\rangle=rs\,y^*My+\begin{pmatrix}\bar y_1&\bar y_3\end{pmatrix}J^*AHC^*n_0 .$$
Put $\widetilde H=J^*H$, so $J^*AH=T\widetilde H$ (the range of $H$ lies in that of $J$). Since $n_0\perp x$ and $\|n_0\|^2=U$, projecting $C^*$ onto $x$ and its orthogonal complement gives $C^*n_0n_0^*C\preceq U(r^2P_v-C^*xx^*C)=r^2UW$; this holds also when $U=0$. By $2\alpha\beta\le3\alpha^2+\beta^2/3$, twice the absolute value of the remaining scalar product is at most
$$3r^2U(|y_1|^2+|y_3|^2)+\tfrac13\operatorname{tr}\bigl(T\widetilde HW\widetilde H^*T^*\bigr).$$
The trace has coefficient $(T^*T)_{i'j'}\,g_j^*Wg_i$ on $\bar y_iy_j$, and $g_j^*Wg_i=Q_{ji}-X_i\overline{X_j}$. Multiplying by $\rho$ gives the last two terms of (3.6) together with $-\rho rs(M+M^*)$.

For positivity: $G$ is a function of $t$ and of the scalars $c,s,r,p,e$ (explicitly through $r$ and $\rho$, and through $T$, $V$, $X$, $Q$, $U$, $N$, $L$), and every choice of these scalars allowed by (3.5) is realized in $\mathbb C^3$: take an orthonormal triple $u,a,j$, $v=cu+ha$, $x=sa+\sqrt U\,j$, $b=(u-cv)/h$, and $C=rx\bigl(-pb^*+(e/\sqrt U)j^*\bigr)$ when $U>0$, omitting the second term when $U=0$. This $C$ satisfies $Cv=0$, $C^*u=0$ and $\|C\|_{\rm op}\le r$, which is all the argument above uses, even if its second singular value is smaller than $r$. So $y^*Gy\ge\|\mathcal T^*H\|^2\ge0$ for every admissible parameter set, $G\succeq0$, and $E_0=\theta D+G\succ0$ because $\theta>0$ and $D\succ0$.

Insert the bound into (3.4) and choose $y=\theta E_0^{-1}Z\xi$. The right side of (3.4) becomes at least $\theta\,\xi^*Z^*E_0^{-1}Z\xi$, and the right side of (3.3) is at least $\xi^*F\xi$, since $\|z\|=\|\xi\|$. $\square$

The steps (3.3)–(3.7) are sufficient conditions only. We do not claim that (3.7) is necessary for the theorem.

## 3.3 One determinant

Write $A_0=w^2\theta$ and $B_0=w^2\eta$, and form the $6\times6$ matrix and its determinant
$$D_6=\det\begin{pmatrix}3w^2E_0&3wZ\\ A_0wZ^*&B_0I_2\end{pmatrix}=81\,w^{12}\det(E_0)\det(F). \tag{3.8}$$
The Schur complement of the upper left block is $B_0I_2-A_0wZ^*(3w^2E_0)^{-1}3wZ=-w^2F$, which gives the second expression. After multiplication by these powers of $w$ (recall $\rho=2t/w$) the entries are polynomials in $t,c,h,r,s,p,\bar p,e,\bar e$. During the expansion all barred letters are separate indeterminates. Only even powers of $h$ occur in $D_6$; replacing $h^2$ by $1-c^2$, set
$$P=\frac{D_6}{6\,w^4(1-t)^4}.$$
The division is exact (checked by the programs of Section 4).

Write $p=m\zeta$ with $0\le m\le1$, $|\zeta|=1$, and $e=\sqrt{(1-s^2)(1-m^2)}\,\nu$ with $|\nu|\le1$, which by (3.5) covers all admissible $e$. Define
$$z_s=\sqrt{\frac{1-s}{1+s}},\quad z_m=\sqrt{\frac{1-m}{1+m}},\quad X_*=\max(z_s^2,z_m^2),\quad \lambda=\frac{\min(z_s,z_m)}{\max(z_s,z_m)},$$
with $\lambda=0$ if both are zero. Let $(n_1,n_2)=(12,8)$ when $z_s\ge z_m$ and $(8,12)$ otherwise. The computational statement used is:

**Computational result 5.** For $0<t\le5/12$, $0\le r/t\le3/2$, $0\le c,s,m\le1$, $|\zeta|=1$ and $|\nu|\le1$,
$$(1+X_*)^{n_1}(1+\lambda^2X_*)^{n_2}\,P\ \ge\ (1-X_*)^{20}\cdot216\,(1+r^2)^2(w-2t^2r^2)^2(1-t)^4\,\bigl|r\zeta(1+t)^2-tc^2(1+r\zeta)^2\bigr|^2. \tag{3.9}$$

Sections 3.4–3.6 describe the certificate for (3.9); Section 4 describes the programs that check it.

**Lemma 4.** Inequality (3.9) implies (3.7) for all admissible parameters with $0<c<1$, and hence Theorem 1.

*Proof.* Note $\sqrt2-1<5/12$, so (3.9) covers every $t$ in (3.1), and $r<t\sqrt{2/w}<3t/2$ when $\eta>0$. Fix $t$ and take first $0<c,s,m<1$ and $\operatorname{Im}\zeta\ne0$. Then $X_*<1$, and the right side of (3.9) is strictly positive: $w-2t^2r^2>0$, and if the last factor vanished then $\zeta^{-1}+2r+r^2\zeta=r(1+t)^2/(tc^2)$ would be real (divide the factor by $tc^2\zeta$, using $c>0$), whereas its imaginary part is $(r^2-1)\operatorname{Im}\zeta\neq0$ because $r<1$. Hence $P>0$ and, by (3.8) and $\det E_0>0$, $\det F>0$ for every $r$ in $(0,t\sqrt{2/w}]$, the other parameters fixed. At $r=t\sqrt{2/w}$ we have $\eta=0$ and $F=\theta Z^*E_0^{-1}Z$, which is positive definite because $Z$ has full column rank: its rows with indices $i=1$ and $i=3$ (counting from $0$), that is its second and fourth rows, are $(-\rho h,0)$ and $(0,-\rho hL)$, and $h>0$. Along the segment $E_0$ stays positive definite (Lemma 3), so $F$ depends continuously on $r$; its determinant does not vanish, so neither eigenvalue crosses zero, and $F\succ0$ on the whole segment. By continuity in $s,m,\zeta,\nu$ we obtain $F\succeq0$ also when $s$ or $m$ is $0$ or $1$ or $\zeta$ is real. Thus (3.7) holds, and by Lemmas 2 and 3 so does (2.1) whenever $0<u^*v<1$. If $r=s_2(A)=0$, apply this to $A+\varepsilon\,w_1w_2^*$ with unit vectors $w_1\perp u$, $w_2\perp v$ and let $\varepsilon\to0$; both sides of (2.1) are continuous in $A$. If $u^*v\in\{0,1\}$, replace $A$ by $A_\varepsilon=R_\varepsilon A$, where $R_\varepsilon$ is a unitary close to $I$ chosen so that $0<|(R_\varepsilon u)^*v|<1$; such a unitary exists for every $n\ge2$. The singular values, and hence $S(A)$, are unchanged, $R_\varepsilon u,v$ is a leading singular pair of $A_\varepsilon$, and $f_q(A_\varepsilon,B)\to f_q(A,B)$ as $\varepsilon\to0$. $\square$

## 3.4 The polynomial in angle form

The rest of the proof is the finite computation behind Computational result 5. No floating-point number or sampling decision enters it. Set $R=r/t$, $\nu=b_0e^{i\beta}$ and $\zeta=e^{i\alpha}$ with $b_0\in[0,1]$. Combining conjugate terms, $P/t^2$ is a sum of 47,438 integer terms (the angular expansion; before pairing conjugate terms the quotient has 79,815 monomials) of the form
$$N_0\,t^ic^jR^k\,s^am^b\,[(1-s^2)(1-m^2)]^{d_0/2}\,b_0^{d_0}\cos(u_0\alpha+v_0\beta). \tag{3.10}$$
A monomial $p^\ell\bar p^{L'}e^o\bar e^{O}$ gives $b=\ell+L'$, $d_0=o+O$, $u_0=\ell-L'$, $v_0=o-O$, up to reversing the signs of both frequencies; we keep the lexicographically nonnegative pair. There are 42 triples $(u_0,v_0,d_0)$, and $d_0\le6$, $u_0\le4$, $|v_0|\le3$, $i\le22$, $a+d_0\le12$, $b+d_0\le8$. The powers are nonnegative after the division by $t^2$ and the substitution $r=tR$ taken together. Both expansions in Section 4 check that $P$ is conjugate-symmetric, that the division by $6w^4(1-t)^4$ is exact, and the boundary identity
$$P\big|_{s=1,\ e=0,\ p=\zeta}=216\,(1+r^2)^2(w-2t^2r^2)^2(1-t)^4\,\bigl|r\zeta(1+t)^2-tc^2(1+r\zeta)^2\bigr|^2\quad\text{modulo } \zeta\bar\zeta-1 .$$

For the order $z_s\ge z_m$ substitute $s=(1-X_*)/(1+X_*)$ and $m=(1-\lambda^2X_*)/(1+\lambda^2X_*)$. This turns the square root in (3.10) into $4X_*\lambda/[(1+X_*)(1+\lambda^2X_*)]$. Clearing the denominators on the left of (3.9) gives a polynomial of degree at most 20 in $X_*$ and 16 in $\lambda$. Interchanging the roles of $s$ and $m$ gives the other order, with degrees 20 and 24.

For a variable $\zeta_0\in[0,1]$ of degree at most $n$, the homogeneous coefficient of index $k$ of a polynomial $P_1$ means $[Y^k]\,(1+Y)^nP_1\bigl(Y/(1+Y)\bigr)$; it multiplies $\zeta_0^k(1-\zeta_0)^{n-k}$ with no further binomial factor. If all these coefficients are nonnegative, so is $P_1$ on $[0,1]$. The convention applies in each coordinate. The coefficient of index zero in $X_*$, before restoring the factor $t^2$, is exactly the boundary identity above divided by $t^2$, while $(1-X_*)^{20}$, as a polynomial of degree 20 in $X_*$, has homogeneous coefficient 1 at index 0 and 0 at every other index. So the index-zero coefficient of the left side of (3.9) equals that of the right side, and it remains to show that the other indices contribute nonnegative amounts.

Take homogeneous coefficients in $12t/5$, $X_*$ and $\lambda$, and multiply by $12^{22}$. For $(c,R)$ use the four closed patches of Table 2 and Figure 2, with $x_0,y_0\in[0,1]$.

| Patch | $c$ | $R$ | Region covered | Degrees in $x_0$, $y_0$ |
|:---|:---|:---|:---|:---|
| A | $x_0$ | $x_0^2y_0$ | $0\le R\le c^2$ | 32, 12 |
| D | $x_0$ | $x_0(x_0+(1-x_0)y_0)$ | $c^2\le R\le c$ | 32, 12 |
| E | $x_0y_0$ | $y_0$ | $c\le R\le1$ | 10, 20 |
| C | $x_0$ | $1+y_0/2$ | $1\le R\le3/2$ | 10, 12 |

: The four patches covering $0\le c\le1$, $0\le R\le 3/2$. The degree bounds follow from $j\le10$, $k\le12$, $j+2k\le32$ and $j+k\le20$ in (3.10). Patch C carries the extra factor $2^{12}$.

![The four closed patches of Table 2 in the rectangle $0\le c\le1$, $0\le R\le3/2$, drawn exactly from their defining formulas: A below the parabola $R=c^2$ (dots), D between the parabola and the diagonal $R=c$ (forward hatching), E between the diagonal and $R=1$ (back hatching), C above $R=1$ (cross-hatching). Both axes are dimensionless.](figures/fig2_patches.pdf){width=62%}

There are $23\cdot2\cdot20\cdot4=3,680$ initial arrays, indexed by the coefficient index in $12t/5$, the order of $z_s,z_m$, the positive index in $X_*$, and the patch. Within an array the coordinates are the homogeneous indices of $x_0,y_0,\lambda$. Each entry is a function of $(b_0,\alpha,\beta)$ given by its 42 integer coefficients.

## 3.5 Sign tests for a function of the phases

For one entry $F_1(b_0,\alpha,\beta)$ the following sufficient tests for $F_1\ge0$ on the whole domain are tried in turn.

1. The constant coefficient is at least the sum of the absolute values of the other coefficients.
2. Let $S_0=F_1(1,0,0)$, $D_1=1-\cos\alpha$ and $D_2=1-b_0\cos\beta$. Each harmonic $H_0=b_0^{d_0}\cos(u_0\alpha+v_0\beta)$ satisfies $0\le1-H_0\le(u_0+d_0)(u_0D_1+d_0D_2)$. To see this, write $H_0$ as the real part of the expectation of a product of $u_0$ copies of $\zeta$ and $d_0$ independent unit random variables with mean $\nu$ or $\bar\nu$ (counts $o,O$ in (3.10)); each such mean is realized by two opposite phases with probabilities $(1\pm b_0)/2$. Telescope one minus the product, bound the squared modulus by the number of factors times the sum of the squared increments, and take half the expectation. For degree one the formula is exact. So $F_1\ge S_0-a_1D_1-a_2D_2$, where the positive coefficients are bounded this way and the signed degree-one coefficients are kept in $a_1,a_2$; since $D_1,D_2\le2$, it suffices that $S_0\ge2(\max(a_1,0)+\max(a_2,0))$.
3. Take the degree-six homogeneous coefficients in $b_0$: $b_0^{d_0}$ contributes $\binom{6-d_0}{j-d_0}$ at index $j$. Test each resulting trigonometric polynomial with $D=\tan(\alpha/2)$, $E=\tan(\beta/2)$: multiply by $(1+D^2)^{a}(1+E^2)^{b}$ with $(a,b)\in\{(4,3),(6,5),(7,7)\}$, using $e^{i\alpha}=(1+iD)^2/(1+D^2)$ and its analogue for $\beta$. By taking real parts the result is $\sum A_{ij}D^{2i}E^{2j}+\sum B_{ij}D^{2i+1}E^{2j+1}$. For each fixed $i+j$ order the monomials $D^iE^j$ by increasing $i$ and form the symmetric matrix with diagonal $2A_{ij}$ and entry $B_{ij}$ between positions $(i,j+1)$ and $(i+1,j)$. The sum of the quadratic forms is twice the polynomial. These tridiagonal matrices are certified positive semidefinite by exact elimination; at a zero coupling the elimination restarts, and a zero pivot followed by a nonzero coupling fails the test. Limiting phase values follow by continuity.

## 3.6 Groups of coefficients and subdivision

If multi-indices satisfy $a+b=2m$, the group $A\zeta_0^a+M\zeta_0^m+B\zeta_0^b$ in nonnegative homogeneous variables is nonnegative whenever $A,B\ge0$ and either $M\ge0$ or $M^2\le4AB$, by expanding $(\sqrt{A\zeta_0^a}-\sqrt{B\zeta_0^b})^2$. When the coefficients depend on the phases the condition is pointwise.

*Adjacent $X_*$ indices.* For the indices 0 and 1 in $12t/5$, the order $z_s\ge z_m$ and the patches E and C, first collect the entries at the index pairs $(18,0)$, $(19,1)$, $(20,2)$ in $(X_*,x_0)$, separately for each fixed $(y_0,\lambda)$ index. Use half of each outer entry and all of the central one. A lower bound for an unhalved outer entry is its constant coefficient minus the sum of the absolute values of the others, where on the right the nonnegative $b_0^2$ term is not subtracted; for the central entry the negative of the sum of absolute values suffices. The group test passes with the halved outer bounds. The residual arrays at these three $X_*$ indices are doubled to keep integers. No other step couples different initial arrays.

*Remaining groups.* The certificate gives one of four instructions at each node; the checker computes the array itself from (3.10).

* **P**: apply Section 3.5 to every active entry.
* **M**: a list of index pairs $a,b$ with integers $A,B\ge0$ and $W>0$. Subtract the group $(A,-W,B)$, checking the midpoint and $4AB\ge W^2$, and apply Section 3.5 to everything left, including entries involved in several subtractions.
* **I**: disjoint triples given by their outer indices. On an interval of $z=\cos\alpha$, bound each coefficient function below by keeping its constant and the terms $f\cos\alpha$, $g\,b_0\cos\beta$, $h_1b_0\cos(\alpha-\beta)$, subtracting absolute values of the other terms, and using $fz-\sqrt{g^2+h_1^2+2gh_1z}$ for the kept nonconstant terms (the real inner product with a vector of length at most one), with the smaller endpoint value of the linear term and the larger endpoint value of the radicand; the square root is rounded upward in integers. Starting from $[-1,1]$, bisect as needed down to step $1/4096$. The group test on the three lower bounds passes on every interval. Apply Section 3.5 to all remaining entries.
* **S**: a mask of $\lambda$ indices to subdivide; apply Section 3.5 to every other active entry. Split the retained polynomial on the axis $x_0$ or $y_0$: for a homogeneous variable $Y$ of degree bound $n$, the lower half uses $(2+Y)^nf\bigl(Y/(2+Y)\bigr)$ and the upper half $f(1+2Y)$. The halves cover the axis, and both children must pass, in this order.

The certificate covers the 3,680 roots in 4,790 nodes, with 555 subdivisions, 2,761 scalar groups and 6,154 interval groups. Every branch ends in nonnegative contributions. This proves (3.9) on the interior of the parameter box, hence on the closed box by continuity, and completes the proof of Theorem 1.

# 4. Verification

The archive's `verify/` folder contains the following files. They need Python 3.10 or later with `python-flint` (tested with 0.9.0 under Python 3.12.13), a C++20 compiler (tested with Apple clang 21.0.0), GMP with its C++ interface (tested with 6.3.0), and a 64-bit `long` (checked at compile time). Set `PYTHON` to an interpreter that has `python-flint`.

| File | What it does |
|:---|:---|
| `polynomial.py` | First exact expansion of $D_6$ in a polynomial ring over $\mathbb Z$, adding rows in order; checks exact division and the boundary identity; writes the 47,438 terms of (3.10). |
| `independent.py` | Second expansion, written separately: builds the matrix from the metric of $u,a,x$, scales columns instead of rows, removes odd powers of $h$ by a diagonal similarity with exponents $(0,1,1,0,0,1)$, and expands by complementary $3\times3$ minors. Same checks; writes the same terms. |
| `positive.cpp` | Generator of `certificate.txt` from the first expansion (search over groups and splits). |
| `witness_check.cpp` | Standalone checker. Reads only the second expansion and the certificate. Rebuilds every array with direct binomial weights, performs every subtraction and mask check, tests the tridiagonal forms in reverse order, and requires every root and both children of every split. The certificate says how to group and split, never what the coefficients are. |
| `certificate.txt` | The certificate (3,680 roots, 4,790 nodes). |
| `micro_test.py` | Exact rational checks on real slices of the test space, built from actual vectors and not from the expansions: the equality case, a slice where an earlier variant of the test fails (last test vector $a$ instead of $a+sx$, with the mixed term bounded differently), and positivity of the determinant along a full $r$ segment. |
| `stress.py` | Tries to break the result (below). |
| `run.sh` | Runs the two certificate routes. |

Commands, run in `verify/`, with their last lines of output:

| Command | Last line of output |
|:---|:---|
| `bash run.sh check` | CHECK OK: certificate.txt accepted by the standalone checker on the second derivation |
| `bash run.sh generate` | GENERATE OK: both derivations agree and the generator reproduces certificate.txt byte for byte |
| `"${PYTHON:-python3}" stress.py` | STRESS OK: bound confirmed exactly for every partner in 30 cases (27 explicit matrices), equality pair exact in 24 cases, 12 mutations rejected, 4 -O refusals |

The checker also prints: checked 4790 nodes, 2761 scalar and 6154 interval triples. 25425363 coefficient tests including 3492363 circle checks. Here a coefficient test is one application of the tests of Section 3.5 to one entry (group tests are not counted), and a circle check is an entry that needed test 3. All arithmetic in the certificate route is exact (GMP integers; `-ftrapv` traps signed overflow in machine-integer addition, subtraction and multiplication). Runtime: 7 to 17 minutes in total on one core of an Apple M5 Max, depending on machine load (observed: `run.sh check` 192 s to 523 s, `run.sh generate` 227 s to 438 s, `stress.py` 15 s to 33 s over several runs; the archived logs are runs of the final verifier sources from a fresh copy of the archive; allow up to half an hour on a slower machine).

`run.sh check` is the proof of Computational result 5: it runs the second expansion and the standalone checker. `run.sh generate` runs the first expansion, compares the two term lists byte for byte, and regenerates the certificate from the first expansion. The two expansions share no code.

`stress.py` does four things, each by assertion. (i) It checks the first inequality of (2.1), for every partner $B$, in 30 cases of a fixed $A$ and a fixed $t$: 26 explicit matrices $A$ of sizes 3, 4 and 5 with one value of $t$ each, and $\operatorname{diag}(2,1,1)$ at four values of $t$, by a route that shares no code with the certificate: for fixed $A$, $f_q(A,B)$ is a Hermitian form in $B$, so the first inequality of (2.1) for every partner $B$ at that fixed $A$ is the positive semidefiniteness of an $n^2\times n^2$ matrix; with $A=U\operatorname{diag}(s)V^*$ for $U,V$ unitary over $\mathbb Q(i)$ (Cayley transforms), rational singular values $s$ and rational $t$, this matrix has entries in $\mathbb Q(i)$, and its semidefiniteness is decided by exact elimination on its real form over $\mathbb Q$. The matrices include leading singular vectors close to orthogonal; $\operatorname{diag}(2,1,1)$ is the example of [3, §11]. (ii) Boundary cases: the identities (3.2) at six values of $t$ up to $0.4141$, monotonicity of $t\mapsto q$ at 414 sample points, and the equality pair of Section 2 in sizes 2 to 5. (iii) 12 mutations, all rejected: the constant lowered by $1/1000$ at the equality pair; $S(A)$ replaced by $s_1(A)^2$ at $A=\operatorname{diag}(1,t,0)$, which has an equality partner; the required lower bound in `micro_test.py` raised by $1/1000$; a damaged determinant in each expansion; each C++ program compiled with assertions disabled; and five damaged certificates (a zeroed allocation, the weight $W$ of a scalar group multiplied by 1000, a missing root, a duplicated interval triple, a wrong patch label). (iv) Every Python program refuses to run under `python -O`.

The checks in (i) confirm the first inequality only at the 30 pairs $(A,t)$ tested; they are a test of the statement, not part of the proof.

# 5. Scope and limits

- The theorem is proved for every real $q<-1$, every size $n\ge2$ and all complex $A,B$. For $q\ge-1$ the same inequalities are Theorem 1.4 of [2] and are not reproved here.
- We do not classify the pairs attaining equality for $q<-1$.
- The reduction (Lemmas 2–4) is proved on paper. The inequality (3.9) is established by an exact computation whose certificate is checked by a separate program on a separately derived polynomial. The proof was checked by AI referees; it has not been peer reviewed or formalized in a proof assistant.
- The inequalities (3.3)–(3.7) are sufficient conditions only.
- The journal version of [1] was not read; we read arXiv:2208.10005v1. The other sources were read in the versions cited, [4] from the PDF retrieved on 27 December 2026.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] D. Chruściński, G. Kimura, H. Ohno and T. Singal, One parameter generalization of BW inequality and its application to open quantum dynamics, arXiv:2208.10005v1 (2022). Published in Linear Algebra Appl. 656 (2023), doi:10.1016/j.laa.2022.09.022.

[2] J. Nicolas, A proof of the one-parameter Böttcher–Wenzel conjecture for $q\ge-1$ and for structured matrices when $q<-1$, Hexagon preprint 2612.00073v1 (30 November 2026), <https://hexagonmath.org/pdf/2612.00073v1>.

[3] T. Suzuki, Second compounds and the one-parameter Böttcher–Wenzel conjecture for $q<-1$, arXiv:2612.35172v1 (2026).

[4] Z. He, A one-sided Ky Fan commutator bound near the square-zero matrix unit, World Research State preprint WRS-P003638 v1 (2026), <https://worldresearchstate.com/research/papers/WRS-P003638/v/1/paper.pdf>.

[5] lefttosolve2/open-math-agents, pull request 141891 (merged 3 December 2026), file `proofs/arxiv-2208.10005.lean`, theorem `QBW.final`, at commit 867a409, <https://github.com/lefttosolve2/open-math-agents/blob/867a40960c67d92090c1102b95db9758996b44b0/proofs/arxiv-2208.10005.lean#L1985>.
