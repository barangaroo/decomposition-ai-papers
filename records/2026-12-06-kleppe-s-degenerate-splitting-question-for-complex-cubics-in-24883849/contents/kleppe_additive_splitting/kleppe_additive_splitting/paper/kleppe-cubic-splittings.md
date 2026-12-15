---
title: "Kleppe's degenerate-splitting question for complex cubics in five and eight variables (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "Independent researcher, Sydney, Australia · ORCID 0009-0005-2870-4637 · 5 December 2026 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amssymb}
  - \usepackage{mathtools}
---

# Abstract

In his 2005 thesis (arXiv:1307.3532), J. Kleppe asked whether every form $f$ of degree $d\ge 3$ is the specialization at $t=0$ of a polynomial family $f_t$ that splits, over the rational function field, into $\dim M_f$ nonzero forms in linearly independent sets of variables. Here $M_f$ is the algebra of matrices $A$ for which $A\nabla f$ is a gradient. He proved this for concise forms in at most four variables, found counterexamples in other formats, and listed six pairs (number of variables, degree) that he left undecided: $(5,3),(6,3),(7,3),(8,3),(5,4),(6,4)$. We decide two of them over $\mathbb C$. For $(8,3)$ the answer is negative: the concise cubic $F=xu^2+yuv+zv^2+a^3+b^3+c^3+uab+vbc$ has $\dim M_F=5$, but no polynomial family with any number of parameters specializing to $F$ splits into five summands, while a one-parameter family with four summands exists. The obstruction is a Koszul flattening of rank $58$. An $8$-variable cubic that splits into five blocks has symmetric border rank at most $9$, so the flattening rank of such a form is at most $6\cdot 9=54$. For $(5,3)$ the answer is positive for every concise complex cubic. The proof uses the algebra structure that an invertible polar induces, a short list of local algebras, and explicit degenerations. The remaining pairs $(6,3),(7,3),(5,4),(6,4)$ are not treated here. The finite computations (ranks, center dimensions, and the identities behind the explicit families) are done in exact rational arithmetic by attached scripts, with a second independent modular computation of the two numbers behind Theorem A. This note has not been peer reviewed.

# 1. Introduction and prior work

Work over $\mathbb C$. A form $f$ in $r$ variables is *concise* if its first partial derivatives are linearly independent, so that $f$ cannot be written in fewer variables after a linear change of coordinates. Following Kleppe [K, Definition 2.4], $f$ *splits regularly $m-1$ times* if $f=g_1+\dots+g_m$ with nonzero forms $g_i$ in linearly independent sets of variables; that is, the spaces of linear forms on which the $g_i$ depend are linearly independent. Kleppe [K, Definition 2.14] attaches to $f\in\mathbb C[x_1,\dots,x_r]_d$ the space
$$M_f=\{A\in \mathrm{Mat}_r(\mathbb C): \ A\nabla f=\nabla g \text{ for some form } g\},$$
where $\nabla f$ is the column of first partial derivatives. By [K, Lemma 2.13] this is equivalent to $A\cdot \mathrm{Hess}(f)$ being symmetric, and for $d\ge3$ the space $M_f$ is an algebra, commutative when $f$ is concise [K, Proposition 2.21]. Write $c(f)=\dim M_f$.

**Kleppe's question** [K, Question 4.1]. *Given $f$ of degree $d\ge3$, is there $f_t\in\mathbb C[t_1,\dots,t_n][x_1,\dots,x_r]_d$ with $f_0=f$ such that $f_t$ splits regularly $c(f)-1$ times over $\mathbb C(t_1,\dots,t_n)$?*

[K, Lemma 4.2] shows that $c(f)-1$ is an upper bound: if $f_t$ splits regularly $m$ times over $\mathbb C(t_1,\ldots,t_n)$, then $m\le c(f_0)-1$. Kleppe answers the question positively when $r\le4$ and $f$ is concise [K, Theorem 4.9]. He gives counterexamples when $r\ge5,d\ge5$, when $r\ge7,d=4$, and when $r\ge9,d=3$, and says that this leaves the six pairs $(r,d)\in\{(5,3),(6,3),(7,3),(8,3),(5,4),(6,4)\}$ [K, Remark 4.24]. A key positive tool is [K, Theorem 4.5]: if $M_f$ contains a nilpotent matrix $A$ with $A^{n}\ne0=A^{n+1}$, then $f$ is the specialization of a family that splits regularly $n$ times. Kleppe's question is posed without a flatness condition on the family [K, Remark 4.4], and so is everything here. Kleppe works with divided powers over a general field. Over $\mathbb C$ these can be replaced by ordinary polynomials.

**Related work.** Buczyńska, Buczyński, Kleppe and Teitler [BBKT] characterize the concise forms that are limits of direct sums (their Theorem 1.7). They show that concise forms of border rank $r$ are limits of direct sums with $r$ terms (Proposition 5.4). Huang, Lu, Ye and Zhang [HLYZ] study the center $Z(f)$ (equal to $M_f$ up to transposition; see §2) and show that it is not semisimple exactly when $f$ is a limit of direct sums of the shape in [BBKT]. Canino, Flavi and Jelisiejew [CFJ] (arXiv:2512.05215v1, Proposition 1.8 and Theorem 1.10) prove that a concise form whose centroid contains an element with minimal polynomial of degree $n$ is a limit of direct sums with $n$ summands. In §1.5 they also explain why a full classification of limits of direct sums is out of reach in general. Koide [Ko] classifies the concise symmetric cubics of minimal border rank in six variables and proves results on the minimal border rank locus through seven variables. Those results concern the case $c(F)\ge r$ of a related question, and we do not use them. None of these works addresses the six pairs above.

*Search statement.* On 5 December 2026 we searched arXiv, the web, and Zenodo (keyword queries on Kleppe, additive and degenerate splitting, and direct-sum limits). We also searched the full texts of the four works citing [K] that Semantic Scholar lists ([BBKT], [HLYZ], arXiv:1705.03452, arXiv:2210.03401), and of [CFJ], arXiv:2608.09952, arXiv:2503.01205, arXiv:2601.19558, arXiv:2603.23207 and arXiv:2601.03179 (works citing [BBKT]), for Kleppe's question and for degenerate splittings with more than two summands. OpenAlex records five works citing [K]. Four were identified on 5 December 2026 from the OpenAlex records of the citing works: W1607086676 = [BBKT], W3207554308 = [HLYZ], W2613009439 = arXiv:1705.03452, and W4388265736 = arXiv:2210.03401. On 6 December 2026 the OpenAlex citing-works listing for [K] worked again and gave the fifth, W7235813581: A. Sanyal, *Waring rank, Border rank and support concentration of partials*, MMath thesis, University of Waterloo, 2024 (hdl.handle.net/10012/21050). All five were searched in full text. In the thesis, [K] is used only to quote background on direct sum decompositions (Lemmas 1.4, 2.9, 2.12, 2.13, 2.17, 3.2, 3.5, Proposition 2.21, Theorems 3.7 and 4.5); the thesis does not mention Question 4.1 or Remark 4.24. We found no earlier treatment of the pairs $(5,3)$ or $(8,3)$. This is a report of our search, not a claim of priority.

# 2. Results

**Theorem A (the pair $(8,3)$).** Let
$$F=xu^2+yuv+zv^2+a^3+b^3+c^3+uab+vbc\in\mathbb C[x,y,z,u,v,a,b,c].$$
Then $F$ is concise and $c(F)=5$. For every $n\ge1$, no $f_t\in\mathbb C[t_1,\dots,t_n][x,\dots,c]_3$ with $f_0=F$ splits regularly $4$ (or more) times over $\mathbb C(t_1,\dots,t_n)$. There is $f_t\in\mathbb C[t][x,\dots,c]_3$ with $f_0=F$ that splits regularly $3$ times over $\mathbb C(t)$. In particular Kleppe's question has a negative answer for $(r,d)=(8,3)$, and together with [K, Remark 4.24] it has a negative answer for cubics in every number $r\ge 8$ of variables.

**Theorem B (the pair $(5,3)$).** For every concise cubic $F\in\mathbb C[x_1,\dots,x_5]_3$ there are $n\ge1$ and $f_t\in\mathbb C[t_1,\dots,t_n][x_1,\dots,x_5]_3$ with $f_0=F$ that splits regularly $c(F)-1$ times over $\mathbb C(t_1,\dots,t_n)$.

Combined with [K, Theorem 4.9], Kleppe's question has a positive answer for every concise complex cubic in at most five variables, and a negative answer for some concise cubic in each number $r\ge 8$ of variables. The pairs $(6,3)$, $(7,3)$, $(5,4)$ and $(6,4)$ remain undecided in this note.

The proofs combine hand arguments with finite exact computations, listed in §4. Every computation used in a proof is labelled **[V]** with its check identifier.

# 3. Proofs

## 3.1 Notation, the center, and a block lemma

For a cubic $F$ on $V=\mathbb C^r$ let $T$ be the symmetric trilinear form with $T(v,v,v)=F(v)$. Its *center* is
$$Z(F)=\{M\in\mathrm{End}(V):\ T(Mx,y,z)=T(x,My,z)\ \text{for all } x,y,z\}.$$
In coordinates, with $T_{jkl}=\partial_j\partial_k\partial_l F/6$, the condition $A\nabla F=\nabla G$ says that $\sum_j A_{ij}\partial_j\partial_k F$ is symmetric in $i,k$. This is exactly the condition $M=A^{\mathsf T}\in Z(F)$. Thus $Z(F)=M_F^{\mathsf T}$ and $c(F)=\dim Z(F)$. By symmetry of $T$, a map in $Z(F)$ can be moved between any two slots. For concise $F$ the map $A\mapsto G$ in Kleppe's definition is injective, so
$$c(F)=\dim\{G\in\mathbb C[x]_3:\ \partial_iG\in\langle\partial_1F,\dots,\partial_rF\rangle\ \text{for all } i\}. \tag{2.1}$$

**Lemma 1 (block lemma).** Let $f_t\in\mathbb C[t_1,\ldots,t_n][x_1,\dots,x_r]_d$ with $f_0$ concise, and put $K=\mathbb C(t_1,\dots,t_n)$. Suppose $f_t=G_1+\dots+G_k$ over $K$, where $G_i$ is a polynomial in the linear forms of a $K$-subspace $N_i$ of linear forms, and $\sum_i\dim N_i\le r$. Then the $N_i$ are linearly independent, and every $G_i$ is nonzero and concise on $N_i$. In particular $f_t$ splits regularly $k-1$ times over $K$.

*Proof.* The partial derivatives of $G_i$ span a space of dimension at most $\dim N_i$, so the span of the partials of $f_t$ has dimension at most $\sum_i\dim N_i\le r$. That span has dimension $r$ over $K$: the coefficient matrix of $\nabla f_t$ has an $r\times r$ minor that is a polynomial in $t$ and is nonzero at $t=0$ by concision of $f_0$. Hence every inequality is an equality. Each $G_i$ then has $\dim N_i\ge1$ independent partials, so it is nonzero and concise on $N_i$. Since $f_t$ is concise and depends only on linear forms in $\sum N_i$, we get $\sum_iN_i=(K^r)^*$, and $\sum\dim N_i\le r$ forces the sum to be direct. $\square$

## 3.2 Proof of Theorem A

*Conciseness and $c(F)\ge5$.* Conciseness is a direct check **[V: A1]**. In (2.1) take $G=F$ and the four binary cubics $u^3,u^2v,uv^2,v^3$. The partials of a binary cubic in $u,v$ are binary quadrics in $u,v$, and these lie in $\langle u^2,uv,v^2\rangle=\langle\partial_xF,\partial_yF,\partial_zF\rangle$. Its other partials vanish. These five cubics are independent, so $c(F)\ge5$.

*$c(F)\le5$.* The linear system $T(Me_j,e_k,e_l)=T(e_j,Me_k,e_l)$ ($j<k$, all $l$) in the $64$ entries of $M$ has rank $59$ over $\mathbb Q$ **[V: A2]**, so $c(F)=5$. A second computation, written separately, counts the cubics in (2.1) modulo $101$ and also gives $5$; a rank modulo $p$ is at most the rational rank, so it gives $c(F)\le5$ independently **[V: R2]**.

*The flattening.* Let $W=\langle e_u,e_v,e_a,e_b,e_c\rangle\subset V=\mathbb C^8$. For a cubic $G$ with trilinear form $T_G$ define
$$K_G:\ V^*\otimes\Lambda^2W\to V\otimes\Lambda^3W,\qquad e_j^*\otimes\omega\ \mapsto\ \sum_{i\in\{x,\dots,c\}}\ \sum_{k\in\{u,v,a,b,c\}} T_G(e_j,e_i,e_k)\, e_i\otimes(e_k\wedge\omega).$$
This is the Koszul flattening of Landsberg and Ottaviani [LO], applied after projecting the third factor onto $W$. It is an $80\times80$ matrix whose entries are linear in the coefficients of $G$. If $G=\ell^3$, then $T_G=\ell\otimes\ell\otimes\ell$ and $K_G(\alpha\otimes\omega)=\alpha(\ell)\,\ell\otimes(\bar\ell\wedge\omega)$, where $\bar\ell$ is the image of $\ell$ under the coordinate projection onto $W$. Hence $\operatorname{rank}K_{\ell^3}\le\operatorname{rank}(\bar\ell\wedge-:\Lambda^2W\to\Lambda^3W)\le\binom42=6$, and by linearity
$$\operatorname{rank}K_G\le 6s\quad\text{whenever $G$ is a sum of $s$ cubes of linear forms.}\tag{3.1}$$
For our $F$, $\operatorname{rank}K_F=58$ **[V: A3]**. Independently, a $58\times58$ minor of a separately constructed matrix for the same map is nonzero modulo $101$, so $\operatorname{rank}K_F\ge58$ **[V: R1]**.

*Small blocks.* For $m=1,2,3,4$ put $b(m)=1,2,4,5$. The map $\Phi_m:(\mathbb C^m)^{b(m)}\to S^3\mathbb C^m$, $(\ell_1,\dots,\ell_{b(m)})\mapsto\sum\ell_j^3$, has surjective differential at an explicit rational point. The point is the coordinate forms for $m=2$, and the coordinate forms together with their sum for $m=3,4$. The image of the differential is spanned by the products $\ell_j^2x_i$ **[V: A4]**; for $m=1$ the claim is trivial. By the submersion theorem, the image of $\Phi_m$ contains a nonempty Euclidean open subset of $S^3\mathbb C^m$.

*No five summands.* Suppose $f_t\in\mathbb C[t_1,\dots,t_n][x,\dots,c]_3$, $f_0=F$, splits regularly $k-1\ge4$ times over $K=\mathbb C(t_1,\ldots,t_n)$. Merging summands, we may take $k=5$. There is $g\in GL_8(K)$ such that the five summands are polynomials in five disjoint sets of the coordinates $g\,x$, of sizes $m_1,\dots,m_5\ge1$ with $\sum m_i\le8$. Hence every $m_i\le4$ and $\sum_ib(m_i)\le9$: the maximum over partitions of $5,6,7,8$ into five positive parts is $9$, attained by $(4,1,1,1,1)$ and $(3,2,1,1,1)$ **[V: A4]**. On a nonempty Zariski open set $U\subset\mathbb C^n$ the entries of $g$ and $g^{-1}$ and the coefficients of the summands are defined, so for $\tau\in U$ we get $f_\tau=\sum_iG_i(\tau)$ with $G_i(\tau)$ a cubic in $m_i$ of the coordinates $g(\tau)x$. Fix $\tau\in U$ and a $55\times55$ minor $\mu$ of $K_G$. On $\prod_iS^3\mathbb C^{m_i}$ the function $(H_1,\dots,H_5)\mapsto\mu\big(K_{\sum_iH_i(g(\tau)x)}\big)$ is a polynomial. It vanishes on the image of $\prod_i\Phi_{m_i}$, where $\sum_iH_i$ is a sum of at most $9$ cubes, by (3.1) since $6\cdot9=54$. That image contains a nonempty open set, so the polynomial is identically zero. Hence every $55\times55$ minor of $K_{f_\tau}$ vanishes for $\tau\in U$. These minors are polynomials in $\tau$, so they vanish identically, also at $\tau=0$. This contradicts $\operatorname{rank}K_F=58$. Thus no such family splits regularly $4$ or more times.

*Four summands.* Let $L=(u,\ v,\ u+v,\ u-v,\ u+2v)$ and $w=(3,-6,-3,-1,1)$. Then $\sum_iw_iL_i^3=0$. Put $H_1=(x-y/2)/(3w_1)$, $H_2=(z-y/2)/(3w_2)$, $H_3=y/(6w_3)$, $H_4=H_5=0$, so that $3\sum_iw_iL_i^2H_i=xu^2+yuv+zv^2$. With $L_i(t)=L_i+tH_i$ define
$$f_t=\underbrace{t^{-1}\big(w_1L_1(t)^3+w_2L_2(t)^3\big)+a^3+b^3+c^3+L_1(t)ab+L_2(t)bc}_{G_1}\ +\ \sum_{i=3}^5 \underbrace{t^{-1}w_iL_i(t)^3}_{G_{i-1}}.$$
Since $\sum_iw_iL_i^3=0$, $f_t$ has polynomial coefficients, and $f_0=F$ **[V: A5]**. Here $G_1$ depends on the five forms $L_1(t),L_2(t),a,b,c$, and each of $G_2,G_3,G_4$ on one form. Lemma 1 applies with $5+1+1+1=8$, so $f_t$ splits regularly $3$ times over $\mathbb C(t)$. (The eight forms are also checked to be independent **[V: A5]**.) $\square$

## 3.3 The algebra of an invertible polar

Let $F$ be a concise cubic on $V=\mathbb C^r$ whose Hessian determinant is not identically zero, and choose $e$ with $\mathrm{Hess}\,F(e)$ invertible. Then $Q(x,y)=T(e,x,y)$ is nondegenerate, since $\mathrm{Hess}\,F(e)=6\,T(e,\cdot,\cdot)$. Define a product on $V$ by $Q(xy,z)=T(x,y,z)$. It is commutative, it has unit $e$, and $Q$ is invariant: $Q(xy,z)=Q(x,yz)$.

**Lemma 2.** (a) Every $M\in Z(F)$ equals multiplication by $Me$. The map $M\mapsto Me$ identifies $Z(F)$ with the nucleus $N=\{a: (ax)y=a(xy)\ \forall x,y\}$. Moreover $N$ is a commutative associative unital subalgebra, the associator $(xy)z-x(yz)$ vanishes when any argument lies in $N$, and $\dim N\le r$. (b) $\dim N\ne r-1$. (c) If $\dim N=r$, then $V=N$ is associative, the functional $\lambda(a)=T(a,e,e)$ satisfies $T(x,y,z)=\lambda(xyz)$, and $\lambda(ab)=Q(a,b)$ is a perfect pairing. Hence $N$ is a Gorenstein algebra and $F(v)=\lambda(v^3)$.

*Proof.* (a) From $Q((Mx)y,z)=T(Mx,y,z)=T(x,My,z)=Q(x(My),z)$ we get $(Mx)y=x(My)$. Setting $x=e$ gives $My=(Me)y$. So $M=L_a$ with $a=Me$, and $M=0$ if $a=0$; hence evaluation is injective and $\dim N\le r$ once we identify the image. For $a=Me$ and any $x,y,z$,
$$\begin{aligned}Q(a(xy),z)&=T(a,xy,z)=T(Me,xy,z)=T(e,xy,Mz)=Q(xy,az)\\&=T(x,y,az)=T(x,y,Mz)=T(Mx,y,z)=Q((ax)y,z).\end{aligned}$$
Hence $(ax)y=a(xy)$. Conversely, if $a\in N$, then $T(L_ax,y,z)=Q((ax)y,z)=Q(a(xy),z)$ and $T(x,L_ay,z)=Q(x(ay),z)=Q((ay)x,z)=Q(a(yx),z)$, which agree, so $L_a\in Z(F)$. The algebra $Z(F)$ is commutative and closed under composition [K, Proposition 2.21], and $L_aL_b=L_{ab}$ on $e$, so $N$ is a commutative associative subalgebra. Using commutativity and invariance, the associator vanishes when $a\in N$ sits in any slot. (b) The associator is trilinear, vanishes when an argument lies in $N$, and satisfies $(xy)x-x(yx)=0$ by commutativity. If $V=N\oplus\mathbb Cv$, it is determined by its value on $(v,v,v)$, which is $0$. So $V$ is associative, every element lies in $N$, and $N=V$, a contradiction. (c) If $N=V$, then $T(x,y,z)=Q(xy,z)=Q((xy)z,e)=\lambda(xyz)$ and $\lambda(ab)=Q(ab,e)=Q(a,b)$. A finite commutative algebra with a perfect pairing of the form $\lambda(ab)$ has one-dimensional socle in each local factor, so it is Gorenstein. $\square$

If $N$ is not local, its primitive orthogonal idempotents $\varepsilon_1,\dots,\varepsilon_s$ ($s\ge2$) give $V=\bigoplus\varepsilon_iV$. For $i\ne j$ we have $T(\varepsilon_ix,\varepsilon_jy,z)=T(x,\varepsilon_i\varepsilon_jy,z)=0$, so $F=\sum_iF_i$ with $F_i$ the restriction of $F$ to $\varepsilon_iV$, and this is a regular splitting. Each $F_i$ is concise in $\dim\varepsilon_iV$ variables. A central $M$ commutes with the $\varepsilon_i$, so it preserves each $\varepsilon_iV$ and restricts to $Z(F_i)$; hence $c(F)\le\sum_ic(F_i)$.

## 3.4 Proof of Theorem B

Let $F$ be a concise cubic in $r=5$ variables.

**Case 1: the Hessian determinant vanishes identically.** If $F=\ell q$ is reducible, its Hessian determinant is not identically zero (Lemma 3 below). So $F$ is irreducible, and $V(F)\subset\mathbb P^4$ is not a cone because $F$ is concise. By Gondim and Russo [GR, Theorem 4.2(iv)], $F$ is projectively equivalent to $x_0x_3^2+2x_1x_3x_4+x_2x_4^2$, hence linearly equivalent to the Perazzo cubic $P=xu^2+yuv+zv^2$. We compute $c(P)=5$, and check that $P$ is concise with identically vanishing Hessian determinant **[V: B1]**. For the family, let $L_i=u+s_iv$ with $s_i=0,1,2,3,4$ and $(c_i)=(1,-4,6,-4,1)$, so that $\sum c_iL_i^3=0$; every $c_i$ is nonzero because any four of the $L_i^3$ are independent. The $L_i^2$ span the binary quadrics, so there are linear forms $H_i$ in $x,y,z$ with $3\sum c_iL_i^2H_i=P$. Then $f_t=t^{-1}\sum_ic_i(L_i+tH_i)^3$ has polynomial coefficients, $f_0=P$, and Lemma 1 gives five summands **[V: B1]**. This family realizes the border rank bound of Huang, Michałek and Ventura [HMV, Lemma 6.1] for their form $G_3$, which is $P$; their proof goes through tangent spaces and does not write down a family.

**Lemma 3.** A concise reducible cubic $F=tQ$ in $r\ge2$ variables has Hessian determinant not identically zero.

*Proof.* Use $t$ as a coordinate and $Y$ for the other $r-1$ coordinates, and write $Q=q(Y)+tL(Y)+\gamma t^2$. If $r_1,r_2$ are independent vectors of the radical of $q$ in $Y$-space, some nonzero combination $\rho$ satisfies $L(\rho)=0$, and then $\partial_\rho F=t(\partial_\rho q+t\,L(\rho))=0$, contradicting conciseness. So $q$ has corank at most one. If $q$ is nondegenerate, translate $Y$ by a multiple of $t$ to get $F=t\,q(Y)+\gamma' t^3$. Writing $q(Y)=Y^{\mathsf T}SY$, at $t=1$ the Hessian is $\begin{psmallmatrix}6\gamma'&2(SY)^{\mathsf T}\\2SY&2S\end{psmallmatrix}$ with determinant $\det(2S)\,(6\gamma'-2q(Y))\not\equiv0$. If $q$ has corank one with radical direction $h$, then $L(h)\ne0$ by the same argument. Translating gives $F=t\,q'(Y')+\beta t^2h$ with $q'$ nondegenerate on the complement $Y'$ and $\beta\ne0$. At $t=1$, expanding the Hessian along the $h$-row and $h$-column, which have the single nonzero entries $2\beta$ in the $t$-position, gives $\pm4\beta^2\det(2S')\ne0$. $\square$

**Case 2: an invertible polar.** Use §3.3 with $r=5$; then $\dim N\in\{1,2,3,5\}$ by Lemma 2.

*$N$ not local.* Then $F=\sum_iF_i$ with $s\ge2$ concise summands in at most four variables each, and $c(F)\le\sum c(F_i)$. By [K, Theorem 4.9] each $F_i$ is the specialization of a family $f^{(i)}$, in its own parameters, that splits regularly $c(F_i)-1$ times. Since the summands use disjoint variables, $\sum_if^{(i)}$ splits regularly $\sum_ic(F_i)-1\ge c(F)-1$ times, and by [K, Lemma 4.2] the count is exactly $c(F)-1$.

*$N$ local and monogenic*, that is $N=\mathbb C[\nu]$ with $\nu$ nilpotent of index $\dim N$. This covers $\dim N\le2$, the curvilinear case of length $3$, and Hilbert function $(1,1,1,1,1)$. The transpose of $\nu$ is a nilpotent element of $M_F$ with the same index, and [K, Theorem 4.5] gives a family that splits regularly $\dim N-1$ times.

*$N$ local with $\dim N=3$ and $\mathfrak m^2=0$*, $\mathfrak m=\langle r_1,r_2\rangle$. Let $U=\mathfrak mV$. It is $Q$-isotropic, since $Q(r_ix,r_jy)=Q(x,r_ir_jy)=0$. It contains $\mathfrak m=\mathfrak me$, so $\dim U\ge2$; an isotropic subspace for the nondegenerate form $Q$ on $\mathbb C^5$ has dimension at most $2$, so $\dim U=2$. Its orthogonal $U^\perp$ is the common kernel of $L_{r_1},L_{r_2}$, because $Q(r_iy,x)=Q(y,r_ix)$; so $\dim U^\perp=3$ and $U\subset U^\perp$. If $x\in U$ and $k\in U^\perp$, then $T(x,k,z)=0$: write $x=\sum r_iy_i$ and move each $r_i$ onto $k$. Choose $V=U\oplus\mathbb Cw\oplus Y$ with $U\oplus\mathbb Cw=U^\perp$ and $\dim Y=2$, and dual coordinates $x_1,x_2$ (on $U$), $z$, $y_1,y_2$. Since $T$ vanishes whenever one slot lies in $U$ and another lies in $U^\perp=U\oplus\mathbb Cw$, the only monomials containing $x_1$ or $x_2$ are $x_i$ times a quadratic monomial in $y_1,y_2$. So
$$F=x_1q_1(y)+x_2q_2(y)+D(y,z),$$
with $q_1,q_2$ binary quadrics that are independent by conciseness. The pencil $\langle q_1,q_2\rangle$ is a line in the plane of binary quadrics. It meets the conic of squares either in two points or tangentially. In the first case, after an invertible change of $x_1,x_2$, $F=x_1\ell_1^2+x_2\ell_2^2+D$ with $\ell_1,\ell_2$ independent. Then
$$f_t=\sum_{i=1}^2\frac{(\ell_i+tx_i)^3}{3t}+\Big(D-\sum_{i=1}^2\frac{\ell_i^3}{3t}\Big)$$
has polynomial coefficients ($=\sum_i(\ell_i^2x_i+t\ell_ix_i^2+t^2x_i^3/3)+D$), $f_0=F$, and its summands depend on $1+1+3$ forms, the last on $y_1,y_2,z$. Lemma 1 gives three summands. In the tangent case $F=x_1\ell^2+x_2\ell m+D$ with $\ell,m$ independent. Put $L_1=\ell$, $L_2=\ell+sm$, $X_1=x_1-x_2/(2s)$, $X_2=x_2/(2s)$ and $t=s^3$. Then $\sum_iL_i^2X_i=x_1\ell^2+x_2\ell m+\tfrac s2x_2m^2$, and the remaining terms $tL_iX_i^2$ and $t^2X_i^3$ are $O(s)$. So
$$f_s=\sum_{i=1}^2\frac{(L_i+tX_i)^3}{3t}+\Big(D-\sum_{i=1}^2\frac{L_i^3}{3t}\Big)\in\mathbb C[s][x,y,z]_3,\qquad f_0=F,$$
and Lemma 1 again gives three summands. Both identities are also checked on an instance **[V: B4]**.

*$N$ local with $\dim N=5$, not monogenic.* By Lemma 2(c), $N=V$ is a local Gorenstein algebra of length $5$ and $F(v)=\lambda(v^3)$ with $\lambda$ nonzero on the socle. Let $H$ be its Hilbert function. Embedding dimension $h_1=4$ would give $\mathfrak m^2=0$ and a socle of dimension $4$. $H=(1,2,2)$ would give $\mathfrak m^3=0$ and $\mathfrak m^2$ of dimension $2$ inside the socle. So $H=(1,3,1)$ or $H=(1,2,1,1)$.

* $H=(1,3,1)$. Here $\mathfrak m^3=0$, because $\mathfrak m^3\subsetneq\mathfrak m^2$ by Nakayama and $\dim\mathfrak m^2=1$. So $\mathfrak m^2=\mathbb Cs$ is the socle and $xy=\beta(x,y)s$ for $x,y\in\mathfrak m$. The form $\beta$ is nondegenerate on $\mathfrak m/\mathfrak m^2$, since a vector in its radical would lie in the socle. Diagonalizing gives a basis $1,a_1,a_2,a_3,s$ with $a_ia_j=\delta_{ij}s$.
* $H=(1,2,1,1)$. Here $\mathfrak m^4=0$ and $\mathfrak m^3\ne0$. Products of three elements of $\mathfrak m$ are combinations of cubes by polarization, so some $x$ has $x^3\ne0$. Then $x^2\notin\mathfrak m^3$, so $\mathfrak m^2=\langle x^2,x^3\rangle$. Choose $y$ with $x,y$ a basis of $\mathfrak m/\mathfrak m^2$, and subtract multiples of $x,x^2$ to get $xy=0$. Then $y^2\in\mathrm{ann}(x)\cap\mathfrak m^2=\mathbb Cx^3$, say $y^2=\gamma x^3$. If $\gamma=0$, then $y$ and $x^3$ span a two-dimensional socle, which is impossible. Rescaling $y$ gives the basis $1,x,x^2,x^3,y$ with $xy=0$ and $y^2=x^3$, and all other products are determined.

In both cases let $\lambda_0$ be the coefficient of the socle element ($s$, respectively $x^3$). Since $u\mapsto\lambda_0(u\,\cdot)$ is injective, it is bijective, so $\lambda=\lambda_0(u\,\cdot)$ for some $u$. This $u$ is a unit because $\lambda$ is nonzero on the socle. Units have cube roots, $u=\omega^3$: write $u=\alpha(1+n)$ with $\alpha\in\mathbb C^*$ and $n\in\mathfrak m$, and take $\omega=\alpha^{1/3}(1+n)^{1/3}$, a finite binomial series, and $v\mapsto\omega v$ is linear. Hence $F$ is linearly equivalent to $\lambda_0(v^3)$, which in the coordinates $v=w+\sum a_ie_i+bs$, respectively $v=w+ax+cx^2+bx^3+ey$, is
$$F_{131}=3w^2b+3w(a_1^2+a_2^2+a_3^2),\qquad F_{1211}=3w^2b+6wac+a^3+3we^2 \quad\text{[V: B2]}.$$
For $F_{1211}$, put $x_j=t^2s_j^2$, $y_j=t^3s_j^3$ with $(s_j)=(1,2,3,4,-\tfrac{12}{25})$, and choose $\nu$ spanning the kernel of the $5\times5$ system $\sum_j\nu_js_j^k=0$ for $k\in\{0,2,3,4,5\}$ (it is one-dimensional), normalized by $\sum_j\nu_js_j^6=1$. All $\nu_j$ are nonzero **[V: B3]**. Then
$$f_t=t^{-6}\sum_{j=1}^5\nu_j\,\big(w+ax_j+cx_j^2+bx_j^3+ey_j\big)^3 .$$
A monomial of $f_t$ carries $t^{2k+3l-6}\sum_j\nu_js_j^{2k+3l}$ when it collects $x$-weight $k$ and $y$-weight $l$. The exponents $2k+3l<6$ that occur are $0,2,3,4,5$, so their coefficients vanish. The exponent $6$ occurs only for $(k,l)=(3,0),(0,2)$, and these give exactly the four monomials of $F_{1211}$. Hence $f_t$ is polynomial and $f_0=F_{1211}$, with five one-form summands **[V: B3]**. For $F_{131}$ take the points $v_j=0,e_1,e_2,e_3,e_1+e_2+e_3$ in $\mathbb Q^3$, the weights $c=(2,-1,-1,-1,1)$ (so $\sum c_j=0$ and $\sum c_jv_j=0$), $\beta=(1/2,0,0,0,0)$, and
$$f_t=t^{-2}\sum_jc_j\,(w+t\,v_j\cdot a+t^2\beta_jb)^3 ,$$
which is polynomial with $f_0=3w^2b+3w\,a^{\mathsf T}Ma$, where $M=\sum_jc_jv_jv_j^{\mathsf T}$ is nonsingular (its entries are $0$ on the diagonal and $1$ off it) **[V: B3]**. A linear change of $a$ takes $a^{\mathsf T}Ma$ to $a_1^2+a_2^2+a_3^2$. In both cases Lemma 1 gives $5=c(F)$ summands.

These cases exhaust the local algebras of dimension $1,2,3,5$, and $\dim N=4$ is excluded by Lemma 2(b). This proves Theorem B. $\square$

# 4. Verification

All scripts are in `verify/` of the attached archive. They need Python 3 (3.9 or later) and the standard library only, and they use `fractions.Fraction` throughout (the modular replay uses integers modulo $101$). Every verdict line comes from an `assert`; the scripts refuse to run under `python -O`. They read no saved results, and they can be run from any directory, also in isolated mode (`python3 -I`).

| Command | Checks | Runtime |
|---|---|---|
| `python3 verify_eight.py` | A1 conciseness of $F$; A2 center equations rank 59/64, so $c(F)=5$, and a re-check that each null vector satisfies the system; A3 exact rank of the $80\times80$ flattening is $58$; A4 Jacobian rank of $\Phi_m$ is full for $m=2,3,4$, and the partition maximum is $9$; A5 the four-summand family has no pole, $f_0=F$, and the eight forms are independent at $t=1,1/7$ | 0.25 s |
| `python3 replay_modular.py` | R1 rank modulo 101 of the flattening, built from finite differences with complementary-wedge indexing, is $58$; R2 cubics with gradients in the gradient span of $F$ form a space of dimension 5 modulo 101, so $c(F)\le 5$ | 0.09 s |
| `python3 verify_five.py` | B1 Perazzo cubic: concise, Hessian determinant $\equiv0$ (symbolic), $c(P)=5$, five-cube family; B2 trace cubics computed from the multiplication tables (with associativity checked), concise, center dimension 5; B3 the two five-cube families; B4 the secant and tangent families on one instance; B5 two reducible normal forms (illustrative) | 0.08 s |
| `python3 mutation_test.py` | M1 changing $vbc$ to $vb^2$ in $F$ trips an assertion (center dimension 6); M2 a wrong target $F+a^3$ trips the specialization assertion; M3 corrupting the moment data trips the kernel assertion | 0.10 s |

Runtimes are wall-clock times of the fresh-unzip run in `logs/` (Python 3.9.6, Apple M5 Max, single thread). Expected final lines: `ALL ASSERTIONS HELD`, the replay's minor and dimension lines, and `ALL MUTATIONS CAUGHT`.

*What the code does not check.* It does not check the mathematical lemmas: Lemma 1, the rank bound (3.1), the submersion and density argument, Lemma 2, Lemma 3, the case analysis of local algebras, or the general secant and tangent identities, of which B4 checks only one instance. It also does not check the cited results [K, Lemma 4.2, Theorems 4.5, 4.9] and [GR, Theorem 4.2]. B5 is illustrative only. The two numbers on which Theorem A rests, $\operatorname{rank}K_F=58$ and $c(F)=5$, each have two independent computations (A3/R1 and A2/R2). Everything else in the tables has one exact computation.

# 5. Scope and limits

* Only the pairs $(5,3)$ and $(8,3)$ are decided here. The pairs $(6,3)$, $(7,3)$, $(5,4)$ and $(6,4)$ from [K, Remark 4.24] are not addressed, and no claim is made about them.
* Theorem B uses [GR, Theorem 4.2] for irreducible cubics in $\mathbb P^4$ with vanishing Hessian, and Kleppe's Theorems 4.5 and 4.9. We read their statements (arXiv:1312.1618v3; arXiv:1307.3532v1) but did not re-derive their proofs.
* The families are not required to be flat (as in [K, Remark 4.4]). We do not study the stronger flat version.
* Theorem A is computer-assisted: the proof needs $\operatorname{rank}K_F\ge55$ and $c(F)=5$, which come from exact computations (each done twice, by separately written code). All other steps are hand proofs. Specialists have not reviewed this note.
* OpenAlex records five works citing [K]; all five were searched in full text (see the search statement in §1). None treats the six pairs.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems (Anthropic Claude, OpenAI ChatGPT, Google Gemini); the author directed the work.

# References

[BBKT] W. Buczyńska, J. Buczyński, J. Kleppe, Z. Teitler. Apolarity and direct sum decomposability of polynomials. *Michigan Math. J.* 64 (2015) 675–719. doi:10.1307/mmj/1447878029. arXiv:1307.3314v4.

[CFJ] S. Canino, C. Flavi, J. Jelisiejew. Detecting direct sums of tensors and their limits. arXiv:2512.05215v1 (2025).

[GR] R. Gondim, F. Russo. On cubic hypersurfaces with vanishing hessian. *J. Pure Appl. Algebra* 219 (2015) 779–806. doi:10.1016/j.jpaa.2014.04.030. arXiv:1312.1618v3.

[HLYZ] H.-L. Huang, H. Lu, Y. Ye, C. Zhang. On centres and direct sum decompositions of higher degree forms. *Linear Multilinear Algebra* 70 (2022) 7290–7306. doi:10.1080/03081087.2021.1985057. arXiv:2009.12014.

[HMV] H. Huang, M. Michałek, E. Ventura. Vanishing Hessian, wild forms and their border VSP. *Math. Ann.* 378 (2020) 1505–1532. doi:10.1007/s00208-020-02080-8. arXiv:1912.13174v2.

[K] J. Kleppe. Additive splittings of homogeneous polynomials. PhD thesis, University of Oslo, 2005; arXiv:1307.3532v1 (2013).

[Ko] A. Koide. Polar defect and 111-sharpness of symmetric cubics through seven variables, with the six-variable orbit classification. Zenodo, 2026. doi:10.5281/zenodo.24102154.

[LO] J. M. Landsberg, G. Ottaviani. Equations for secant varieties of Veronese and other varieties. *Ann. Mat. Pura Appl.* 192 (2013) 569–606. doi:10.1007/s10231-011-0238-6. arXiv:1111.4567.
