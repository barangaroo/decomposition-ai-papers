---
title: "Exact ranks of direct sums of two counterexamples to Comon’s conjecture"
subtitle: "A minimum for two grids and a formula for prescribed spans"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · Version 2 · DOI: 10.5281/zenodo.25574273 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \setlength{\emergencystretch}{2em}
---

## Abstract

We determine both exact ranks of all direct sums formed from Lovitz's 27-variable tensor and a 25-variable tensor constructed here. Over every field of characteristic different from two each summand contributes a gap of one between weighted symmetric and ordinary rank. An irredundant cube expression spanning $c$ additional dimensions costs exactly $3c$ more terms. Shitov's November 2026 overview [7] reports a different nine-variable tensor with a linear gap on copies over the reals and complexes, and Li [11] proved ranks $10k$ and $11k$ for $k$ copies of a four-variable real tensor of order four. Shitov [10] reported order-three examples over every infinite field of characteristic other than two and three. Our result gives the exact ranks for the indicated two-grid tensors and mixtures, including over finite fields and fields of characteristic three. We also prove that 25 is the minimum for the specified two-grid model over algebraically closed fields of characteristic different from two and three. We use Shitov's method of adjoining matrices and control overlaps between the spans of roots of projected squares. We give a proof on paper. Lean checks the two local exclusions for the smaller tensor. Two programs cross-check finite identities and examples.

## Changes in version 2

Version 1 [9] (13 December 2026) has a defect in its account of prior work. Its search statement said "We did not locate an earlier all-copy symmetric rank formula or the 25-variable example", and its comparison covered only Lovitz's 27-variable example [2] and Li's calculations for copies of it [3]. It did not mention Shitov's November 2026 overview [7, §5.9]. That overview reports a nine-variable symmetric tensor of ordinary rank at most 17 and Waring rank 18 over $\mathbb R$ and $\mathbb C$, and for $k$ copies a gap between $\lceil k/2\rceil$ and $3k$. Version 1's title, "A 25-variable counterexample to Comon's conjecture", put the number of variables first. Its abstract presented the example as a change to Lovitz's 27-variable construction and the all-copy formula as "extending Li's calculation through three copies". A reader could take this to mean that 25 variables was the smallest reported example and that a gap growing linearly in the number of copies had not been reported before. Neither is true. Besides [7], version 1 also did not cite two further works. Li [11, Theorem 2.4] proved exact ranks $10k$ and $11k$ for $k$ copies of a real four-variable tensor of order four; this paper was among the search hits of version 1 but was not recognised as relevant. Shitov [10] reported order-three examples over every infinite field of characteristic other than two and three; among the fields of Theorem 1, only the finite fields and the fields of characteristic three were not covered by earlier reports. Version 1 also called the example of [1] "disputed"; it was shown to contain an error [12]. No theorem, proof, number or program of version 1 is wrong. The defect is the missing credit.

Version 2 changes the title to name the main result, the exact ranks of direct sums (Theorem 1), and the subtitle to name the two-grid minimum and the prescribed-span formula. It credits [7], [10] and [11] in the abstract and in new paragraphs of Section 1, which also say what we have and have not read of [7], of the accompanying collection [8] and of [10]. It replaces "disputed" by a reference to the erratum [12]. It adds Table 1 comparing the reported examples, Figure 1 showing the two grids, a search statement with a recheck dated 23 December 2026, a sentence in the scope paragraph saying that nothing here depends on [8], and references [7]–[12]. It removes a sentence citing an unpublished manuscript of the author. The statements and proofs of Theorems 1, 2, 6 and 11 and Lemmas 3–5 and 7–10 are unchanged word for word, as a line-by-line comparison of the two sources shows. The programs in `verify/` and the Lean files in `lean/` are byte-identical to version 1 (recursive `diff`), and they reproduce the same output.

## 1. Two rank questions

Throughout, $E$ is a field of characteristic different from two. Let $S^d V$ be the symmetric **tensors** in $V^{\otimes d}$, the invariants under permutation of the factors. Write $x^d=x^{\otimes d}$. Write $R$ for ordinary rank, the minimum number of products of three vectors, and $R_s$ for the minimum number of weighted cubes $c x^3$, with $c\in E$. A tensor is concise on its space if contractions in two slots span the whole space. The support of a symmetric tensor is the span of these contractions. It is the smallest space on which the tensor is supported.

Comon's question asks whether symmetry of a tensor permits a shortest expression that also respects symmetry. We use Shitov's method of adjoining symmetric matrices [1], in the two-grid construction of Lovitz [2]. Lovitz's Theorem 1.1 gives ranks 55 and 56 over the rationals, reals and complexes for a tensor in 27 variables. Li proved ordinary rank $55k$ for any number $k$ of copies and symmetric rank $56k$ for $k=2,3$ over the reals and complexes [3, Proposition 3.1 and Theorem 1.1]. Li's Open Problem 7.1 asks about unbounded gaps in order three over those fields. The specific example of [1] was later shown to contain an error [12], see [2, Section 1]; the method of [1] is unaffected. As reported by Lovitz [2, Section 1 and Table 1], Shitov [10] found order-three counterexamples of unspecified size over every infinite field of characteristic other than two and three. We could not read [10] itself and rely on that report. In order four, Li [11, Theorem 2.4] proved that $k$ copies of a real Hankel tensor in four variables have ordinary rank $10k$ and symmetric rank $11k$ over the reals, an exact gap of $k$.

![Schematic. The 17 grid vectors $w+l_i+n_j$ of the tensor $U$ in (2), drawn by their indices $(i,j)$ and not by their coordinates. Open circles are sector $a$ and filled squares are sector $b$. The two $3\times3$ grids share only the corner $w$, where $i=j=3$, since $l_3=n_3=0$. The sectors span $\langle w,d,a,g,h\rangle$ and $\langle w,d,b,p,q\rangle$ and meet in $\langle w,d\rangle$. Drawn from the TikZ source `paper/figures/figure1.tex`.](figures/figure1.pdf){width=50%}

Shitov's November 2026 overview [7, §5.9] reports a nine-variable symmetric tensor of ordinary rank at most 17 and Waring rank 18 over both $\mathbb R$ and $\mathbb C$. For $k$ copies it reports a rank gap between $\lceil k/2\rceil$ and $3k$. Thus a linear gap in order three over those fields was already reported, and [11] gives an exact linear gap in order four. The construction of [7] is in the accompanying collection [8], as cited in [7]. We use the account in [7] and have not checked that proof. Our question here is the exact cost for every mixture of two specified tensors, including the effect of a prescribed span, over every field of characteristic other than two. Among these fields, the ones not covered by [10] are the finite fields and the fields of characteristic three. Table 1 compares the reported examples.

| Source | Order | Variables per summand | Field | $R$ | $R_s$ | Copies |
|:------------|:-----|:-----------|:----------|:--------|:-----------|:---------|
| Shitov [1] | 3 | 800 | $\mathbb C$ | $\le903$ | $>903$ claimed$^{*}$ | — |
| Shitov [10]$^{\ddagger}$ | 3 | unspecified | infinite, char $\ne2,3$ | $<R_s$ | unspecified | — |
| Lovitz [2, Thm 1.1] | 3 | 27 | $\mathbb Q,\mathbb R,\mathbb C$ | 55 | 56 | one |
| Li [3, Prop 3.1, Thm 1.1] | 3 | 27 | $\mathbb R,\mathbb C$ | $55k$ | $56k$, $k\le3$ | $k$ copies of [2] |
| Shitov [7, §5.9]$^{\dagger}$ | 3 | 9 | $\mathbb R,\mathbb C$ | $\le17$ | 18 | gap in $[\lceil k/2\rceil,3k]$ |
| Li [11, Thm 2.4] | 4 | 4 | $\mathbb R$ | $10k$ | $11k$ | all $k\ge1$ |
| Theorem 1 | 3 | 25, 27 | char $\ne2$ | $52r+55s$ | $53r+56s$ | all mixtures with [2] |

Table 1. Reported symmetric tensors with ordinary rank $R$ below weighted symmetric rank $R_s$ (Waring rank over $\mathbb C$) that bear on this paper. The variables are counted for one summand. The row for Li [3] gives ordinary ranks for all $k$ and symmetric ranks for $k\le3$. For Theorem 1, $r$ copies of $U$ and $s$ copies of Lovitz's tensor are summed over any field of characteristic different from two. $^{*}$The example of [1] was shown to contain an error [12]; see [2, Section 1]. $^{\ddagger}$As reported in [2, Section 1 and Table 1]; we could not read [10]. $^{\dagger}$Unreviewed overview; its proof is in [8], which we have not read. The rows for [1]–[3] and [11] give statements read in those sources.

The proof below is self-contained and gives the exact ranks of sums of Lovitz's example and of mixtures with a smaller tensor. For instance four Lovitz summands have ordinary rank 220 and symmetric rank 224.

Let $U$ denote the tensor of Section 2 and $L$ the tensor of Lovitz, recalled in Section 4. Put $T_{r,s}=U^{\oplus r}\oplus L^{\oplus s}$ on disjoint spaces, and let $B_c(T)$ be the minimum length of an irredundant expression in weighted cubes whose vectors span a prescribed extension of the intrinsic space by $c$ dimensions. Irredundant means that no proper subfamily of the cubes spans the tensor.

**Theorem 1.** Over every field of characteristic different from two, for nonnegative integers $r,s,c$ with $r+s>0$,
$$
\begin{aligned}
 R(T_{r,s})&=52r+55s,\\
 R_s(T_{r,s})&=53r+56s,\\
 B_c(T_{r,s})&=53r+56s+3c.
\end{aligned}
$$

The gap equals $r+s$, even when a candidate decomposition mixes them. For one Lovitz summand the prescribed-span formula over the reals and complexes was proved in [6]. For two, [6] proves $111+3c\le B_c\le112+3c$ and only sketches, in Section 3.7 as indicated in Remark 7, that the upper value is the exact one. The proof here includes the field of three elements, where a construction using four distinct nonzero interpolation nodes cannot be used.

Our second question concerns how far the dimension can be reduced in this construction. Here is the precise family. Let
$$
 G=\{(s,t)\in E^3\oplus E^3:\textstyle\sum s_i=\sum t_i\},
 \qquad z_{ij}=(e_i,e_j),\quad 1\le i,j\le3 .
$$
Take two linear maps $G\to V$ with images spanning $V$ together. In each copy choose $\alpha,\beta\in E^3$ of sum zero, allowed to vary with the copy. Require that the images of $(\alpha,\beta)$ agree, with common value $d$. Call the images of $(\alpha,-\beta)$ in the two copies $a,b$. Let $K$ be spanned by the squares of the images of all grid points $z_{ij}$. Choose any basis $M_1,\ldots,M_m$ from these squares, with $m=\dim K$. Set
$$
 \mathcal B(v,x^2)=v\otimes x\otimes x+x\otimes v\otimes x+x\otimes x\otimes v,
$$
extending linearly in the matrix to give the sum of the three placements. Adjoin $m$ independent vectors $y_i$ to $V$. For any coefficients form
$$
 F=c_0d^3+c_1a^3+c_2b^3,\qquad
 T=F+\sum_{i=1}^m\mathcal B(y_i,M_i). \tag{1}
$$

**Theorem 2.** Over an algebraically closed field of characteristic different from two and three, if $R(T)<R_s(T)$ in (1), then $\dim V+m\ge25$. Equality is attained by $U$.

The restriction to (1) matters. No general lower bound of 25 variables for counterexamples is claimed. Theorem 2 permits arbitrary identifications, changes of the two pairs of weight vectors, and choices of the three coefficients. The proof in Section 5 shows how any further identification that could reduce the dimension below 25 permits a single cube after correction by the adjoined matrices.

The search for version 1 on 13 December 2026 covered arXiv, OpenAlex including citers and later works of the authors of [2,3], Zenodo, GitHub and the web. On 14 December, after version 1 was published, we found [7] on ResearchGate by following a MathOverflow answer of its author. A recheck on 23 December 2026 covered OpenAlex, zbMATH Open including its arXiv listings, TheoremSearch, Zenodo, GitHub and the web. The arXiv interface was rate-limited that day. The recheck found nothing further. The search log is in the archive. Version 1 [9] missed the earlier report [7, §5.9] and did not cite [10] and [11]; this version corrects these omissions. No priority is claimed.

## 2. A shared plane

Use a basis $w,d,a,b,g,h,p,q$ of an eight-dimensional space. In each of the two triples
$$
 (u,r,t)=(a,g,h),\qquad (b,p,q)
$$
put
$$
 x=(d+u)/2,\quad y=(d-u)/2,\qquad
 l=((x+r)/2,(x-r)/2,0),\quad n=((y+t)/2,(y-t)/2,0).
$$
Use the nine vectors $w+l_i+n_j$ in each sector, with the common corner $w$ counted just once. Let $\mathcal Z$ be the resulting set of 17 vectors. Figure 1 shows how they are arranged.

 Our example is
$$
 U=d^3+a^3+b^3+\sum_{z\in\mathcal Z}\mathcal B(y_z,z^2). \tag{2}
$$
All $y_z$ are independent and external to the eight-dimensional space.

Indeed in $G$ use $w=(e_3,e_3)$, $l_i=(e_i-e_3,0)$, $n_j=(0,e_j-e_3)$ for $i,j\le2$, and $\alpha=\beta=(1,1,-2)$. This gives $d=(\alpha,\alpha)$, $u=(\alpha,-\alpha)$ and the displayed grid. The two sectors meet in $\langle w,d\rangle$. Each grid spans its sector by taking differences. Its squares are independent by the rectangular cross block. Their span meets $S^2\langle w,d\rangle$ just in $\langle w^2\rangle$, since each of the two diagonal blocks of a grid combination is diagonal, and the off-diagonal entries at $12,13$ on that plane force the coefficients of $d^2$ and $wd$ to vanish. Here and below $uv=(u\otimes v+v\otimes u)/2$ for matrices. Thus the 17 squares are independent.

In any construction (1) the grid vectors span $V$. The square roots of any selected basis of their squares also span $V$, by taking matrix images. A covector killing the tensor kills these square roots by inspecting entries involving an adjoined vector. It then kills each adjoined vector by independence of the squares. This proves concision.

### Two short expressions

In sector $u$ write $z_{ij}=w+l_i+n_j$ and set
$$
 M_u=u^2-d^2=-2\sum_{i,j}\alpha_i\alpha_j z_{ij}^2 .
$$
The equality follows by summing the cross terms in $G$. For (1) the same computation uses $\alpha_i\beta_j$ in place of $\alpha_i\alpha_j$. With $F=d^3+a^3+b^3$ the two tensor identities are
$$
\begin{aligned}
 F&=(a+b+d)\otimes d\otimes d+a\otimes M_a+b\otimes M_b,\\
 F&=(a+b)^3/4+d^3+\mathcal B(a-b,M_a-M_b)/4 .
\end{aligned} \tag{3}
$$
In the ordinary expression absorb the corrections by changing $y_z$ in the first slot only. In the symmetric one change it in all three placements. Use
$$
 \mathcal B(v,z^2)=\big((z+v)^3-(z-v)^3\big)/2-v^3 . \tag{4}
$$
This gives $3\cdot17+1=52$ ordinary terms and $3\cdot17+2=53$ weighted cubes. The identities use only powers of two as denominators.

### Selectors and ordinary lower bounds

A selector triple consists of forms $f_1,f_2,f_3$ on $V$ with $M(f_i,f_j)=0$ for every $i\ne j$ and every $M\in K$, and $F(f_1,f_2,f_3)\ne0$. In (2), project each sector onto either coordinate triple of $G$. The choices agree on $w,d$. Each grid vector goes to an axis. With signs $\epsilon,\eta$ denoting the choices on the two sectors, the three rows evaluate the general pure part of (1) to
$$
 -2(c_0+\epsilon c_1+\eta c_2).
$$
For a nonzero coefficient triple at least one choice works, by taking differences. For (2) one may choose opposite signs.

We recall the substitution argument from [1–3]. For a direct sum with $m$ active adjoins in total, take a shortest ordinary expression. In each slot successively choose $m$ current terms whose factors project to a basis of the adjoined space, and retract onto the base fixing the base and killing those factors. This is possible by independence of the adjoined slices in that slot. Earlier retractions fix these slices since both other factors already lie in the base. At least $3m$ terms are removed. The residual differs from the sum of pure parts by terms with an adjoined matrix in a pair of positions. For each block with selectors, use selector $i$ in slot $i$, mapping the block to its own coordinate axis in a common target. Send the other blocks to zero. The result is diagonal with one nonzero entry per selected block. Its flattening gives one more ordinary term per selected block.

## 3. The local obstruction in eight variables

For a space $K\subseteq S^2V$ allow the correction space
$$
 \mathcal N(V,K)=\langle\mathcal B(v,M):v\in V,M\in K\rangle
       +\langle z^3:z^2\in K\rangle . \tag{5}
$$
Write $\equiv$ modulo this space. The last summand is redundant when three is invertible. In characteristic three it avoids division by three. For exclusions we work over the algebraic closure.

For the grids of (2) we allow the general pure part $F=c_0d^3+c_1a^3+c_2b^3$. Here $z^2\in K$ with $z\ne0$ forces $z$ onto a grid line. In fact the two private triples $a,g,h$ and $b,p,q$ have no cross terms in $K$. The vector must lie in a single sector. The other sector contributes only the common square $w^2$. Diagonality in both coordinate triples forces at most one nonzero entry in each, and equality of the two sums gives the claim.

### Thirteen tests

We specify linear functionals on symmetric tensors by giving their values on $Z^3$, where
$$
 Z=Ww+Dd+Aa+Bb+Gg+Hh+Pp+Qq .
$$
The prescription is formal. Each monomial in the eight capital letters denotes one ordered tensor entry with the indicated indices, without a multinomial coefficient. In particular differentiation of the test polynomial at $Z$ in direction $v$ evaluates the test on $\mathcal B(v,Z^2)$, even in characteristic three. Use
$$
 X=G^2-H^2,\quad Y=P^2-Q^2,\quad S=G^2+H^2+P^2+Q^2,\quad J=W-2D .
$$
The three pure tests are
$$
\begin{aligned}
 C_0&=4D(D^2+3A^2+3B^2)-2W(D^2+A^2+B^2)+JS-2AX-2BY,\\
 C_1&=4A(A^2+3B^2+3D^2-DW)-2AS+JX,\\
 C_2&=4B(B^2+3A^2+3D^2-DW)-2BS+JY .
\end{aligned} \tag{6}
$$
For signs $\sigma,\tau$ put $U_+=G,U_-=H,V_+=P,V_-=Q$. Use ten mixed tests
$$
\begin{aligned}
 &4ABD-BX-AY,\qquad WAB-BX-AY,\\
 &U_\sigma[2B(J-2\sigma A)-Y],\qquad V_\tau[2A(J-2\tau B)-X],\\
 &U_\sigma V_\tau(J-2\sigma A-2\tau B).
\end{aligned} \tag{7}
$$
These tests annihilate (5). To check this, both the value and the gradient of every displayed polynomial vanish at each grid vector. Up to scale it suffices to substitute the following three rows, in the coordinate order above,
$$
 (1,0,0,0,0,0,0,0),\quad (4,1,1,0,2,0,0,0),\quad (2,1,0,0,1,1,0,0).
$$
The other rows follow by interchanging sectors, changing individual lateral signs, and negating $a$ while interchanging $g,h$ or doing the same in the second sector. These operations permute the tests up to signs. For example at the middle row $J=2,X=S=4,Y=0$. The gradients of $C_0,C_1$ cancel term by term after collection, and the factor $2A(J-2\tau B)-X$ vanishes. The accompanying Lean proof expands all 17 rows individually. The values on $F$ are $4c_0,4c_1,4c_2$ and ten zeros.

**Lemma 3.** Suppose all three coefficients are nonzero. If a cube is equivalent to $F$ then $c_1^2=9c_0^2$ or $c_2^2=9c_0^2$. In particular the class of $d^3+a^3+b^3$ contains no cube.

**Proof.** Suppose $Z^3\equiv F$. If $A=0$, then $C_1=JX\ne0$ and the first mixed test forces $B=0$. Thus $C_2=JY\ne0$ and the two $U$ tests force $G=H=0$, a contradiction. By symmetry $AB\ne0$. The first two mixed tests give $W=4D$, so $J=2D$. At most one sign is active in each lateral pair, since two nonzero entries in one pair would force $8AB=0$.

If neither pair is active then $D=0$ and $C_0=0$. If only $U_\sigma$ is active, its test gives $D=\sigma A$. The first mixed test gives $X=4AD$, so $S=4A^2$. Then $C_1=12AB^2$ and $C_0=4DB^2$, giving the stated ratio. The other single pair yields the second ratio.

If both are active, the two active tests give $Y=4B(D-\sigma A)$ and $X=4A(D-\tau B)$. Substituting in $4ABD=BX+AY$ gives $D=\sigma A+\tau B$. Now $X=4\sigma A^2$, $Y=4\tau B^2$, $S=4(A^2+B^2)$, and $C_1=4A[B^2-(D-\sigma A)^2]=0$. This is impossible. When all three coefficients are one, the equality $1=9$ would force characteristic two. $\square$

**Lemma 4.** If $c_1c_2\ne0$ then $F$ is not equivalent to $\mathcal B(z,Z^2)$ for any $z$ with $z^2\in K$.

**Proof.** The zero direction is excluded by (6). Otherwise take a directional derivative along a grid vector at $Z$. Both private derivatives must be nonzero and the mixed derivatives zero. Scaling the direction does not affect this condition. Use the three representatives above.

* Along $w$ the mixed derivatives say every product of one of $A,G,H$ with one of $B,P,Q$ is zero. Thus $-4AD+X$ and $-4BD+Y$ cannot both be nonzero.
* Along $4w+d+a+2g$ the derivatives of the two initial mixed tests and the $G$ test, after rescaling, give
$$
 4B(A+D-G)-Y=4B(A-G)+BW-Y=4B(A+D)-2BW+Y=0.
$$
If $B=0$ then $Y=0$. Otherwise $W=4D$ and $G=2A$. In both cases the derivative of $C_2$, namely $2(12AB+4BD-4BG-2BW+Y)$, is zero.
* Along $2w+d+g+h$ the derivative of $C_2$ is $4B(4D-G-H-W)$. Hence $B\ne0$. The first two mixed derivatives give $2A-G+H=A-G+H=0$. Thus $A=0$, $G=H$, and the derivative of $C_1$ is zero. $\square$

## 4. Local tests for Lovitz's tensor

Use the rational construction in [2, Section 4]. In two copies of
$$
 G'=\{(s,t):2\textstyle\sum s_i+\sum t_i=0\}
$$
take $d=(\alpha,\alpha)$, $a_i=(\alpha,-\alpha)$ and $w_{irs}=(e_r,-2e_s)$ in copy $i$. Here $\alpha=(1,1,-2)$. Identify just the two copies of $d$, so the base has dimension nine. With $K$ the span of all 18 grid squares, use
$$
 F_L=d^3+a_1^3+a_2^3,\qquad
 L=F_L+\sum_{i,r,s}\alpha_r\alpha_s\mathcal B(y_{irs},w_{irs}^2).
$$
Changing the second triple by the factor $-1/2$ puts this construction in (1) up to scaling the adjoined vectors. There are 18 independent squares, since neither sector's span of squares contains $d^2$. The rectangular block separates the nine squares within each sector. Formula (3) holds with $M_{a_i}=\sum_{r,s}\alpha_r\alpha_s w_{irs}^2$. It gives 55 ordinary products and 56 cubes. The selector argument with opposite choices in the two sectors gives value $-2$, as in [3].

**Lemma 5.** The class of $F_L$ modulo (5) contains neither a cube nor $\mathcal B(z,Z^2)$ with $z^2\in K$.

**Proof.** In characteristic three $G'=G$ and $-2=1$. Identifying the two copies of $w_{i33}$ gives exactly the base of (2). This quotient carries $K$ into the space of squares of Section 2 and hence carries the correction space into its counterpart in Section 3. Lemmas 3 and 4 apply.

In the remaining characteristics we can use products in the symmetric algebra, identifying them with averaged products in tensors. Then (5) equals $VK$. We give the sector argument for cubes following [2]. In a single sector write $K_i=\langle w_{irs}^2\rangle$, $G'_i=E d\oplus E_i$, extending scalars when necessary. Projection $K_i\to S^2E_i$ is injective. A kernel element has form $d b$. By diagonality the three pairwise sums of the ratios $b_j/\alpha_j$ in either triple vanish. Thus $b=0$. Also if $b^2-\mu d^2\in K_i$, then $b$ lies on the line of $d$, of $a_i$, or of a grid vector. For $\mu\ne0$ the pairwise products of the same ratios equal $\mu$, forcing a constant triple of ratios in each half and the same square in both halves. For $\mu=0$ each triple has at most one nonzero coordinate. The equation of $G'$ gives the grid lines. In the full base a square in $K$ still comes from just one sector, by the absence of cross terms between $E_1$ and $E_2$ and the exclusion of $d^2$ in the other sector.

Suppose $h^3\equiv F_L$. Use three maps to the three-space. The map $R_1$ takes the second triple on sector one and the first on sector two. Reverse these choices for $R_2$. The map $R_3$ takes the negative second triple on both. All are well defined on the common line and map grid vectors onto axes. For each map the product of the coordinates of $R_i h$ must be $-2$ by testing at three distinct rows. This excludes $h$ in either sector alone, since one of $R_1,R_2$ is then the negative of $R_3$.

Write $h=\rho d+x+y$ with $0\ne x\in E_1,0\ne y\in E_2$. Compare the $E_1^2 E_2$ and $E_1 E_2^2$ components in $h^3-F_L\in VK$. Injectivity of the projection just proved forces the two cross contributions to be
$$
 3y(x^2+2d b_1+\mu_1d^2),\qquad 3x(y^2+2d b_2+\mu_2d^2)
$$
with the parenthesized matrices in $K_i$ and $b_i\in E_i$. Indeed expand along a basis of the opposite complement starting with the lone factor. All other coefficients project to zero. Comparing $d E_1 E_2$ gives $\rho xy=b_1y+xb_2$, so $b_1=t_1x$, $b_2=t_2y$ and $t_1+t_2=\rho$. Each of $x+t_1d,y+t_2d$ squares to a sector matrix plus a multiple of $d^2$. Neither is proportional to $d$. Hence $h$ is a sum of nonzero multiples of a grid vector or $a_i$ from each sector.

For two $a_i$ terms the first two maps give opposite vectors. For two grid terms the third map gives a zero coordinate. For a grid term in sector one and a multiple of $a_2$, the first and third maps give $b\alpha\pm 2\gamma e_s$ with $b\gamma\ne0$, whose coordinate products differ. Exchanging sectors covers the last case. Thus there is no cube.

In fact no representative is divisible by a grid vector $w=w_{1rs}$. On sector two let $C$ be the symmetric trilinear form with cubic $s_1s_2s_3-t_1t_2t_3$. It vanishes on any repeated grid vector, $C(d,d,d)=0$ and $C(a_2,a_2,a_2)=-4$. On sector one let $H$ have quadratic $s_p s_q/(\alpha_p\alpha_q)$ where $p,q$ are the two indices different from $r$. It kills $w$ in one slot, vanishes on any repeated grid vector and has $H(d,d)=1$. Extend $C$ symmetrically by
$$
 C(x,y,z)=H(x,y)C(d,d,z),\qquad C(x,z,z')=H(x,d)C(d,z,z')
$$
for $x,y$ in sector one and $z,z'$ in sector two, and set it zero on three sector-one arguments. The formulas agree on inserting the common $d$. This extension kills $VK$ and all cubics divisible by $w$, yet takes value $-4$ on $F_L$. The same argument exchanges sectors. $\square$

## 5. Minimality in the two-grid model

We now prove Theorem 2. In this section the field is algebraically closed of characteristic different from two and three. Ordinary products of forms can be used, so $\mathcal N(V,K)=VK$.

If $F\equiv0$, the two ranks in (1) are $3m$ by substitution and (4). If $F$ is equivalent to a cube but not to zero, both ranks are $3m+1$. Indeed an ordinary residual of zero after the three substitutions would give $F\in VK$ by symmetrization. This proves the lower bound and (4) gives the upper bound. Thus a gap requires the absence of any cube in the class.

The three classes $d^3,a^3,b^3$ must be independent. Otherwise $F$ is a combination of at most two of them. For any two underlying vectors $p,q$ we have $p^2-q^2\in K$ by the matrix identity preceding (3). Writing $x=p+q$, $y=p-q$ gives $xy\in K$. A binary cubic in $x,y$ reduces to a combination of $x^3,y^3$, hence to a single cube by taking roots. This also covers proportional vectors. In particular all $c_i$ are nonzero.

### Restricting the intersection

On an unprojected $G$ the cubic tests annihilating multiples of the nine grid squares are precisely the span of the two coordinate products $s_1s_2s_3$ and $t_1t_2t_3$. Here is a dimension check independent of the weights in (1). Use the fixed basis $w,d,u,g,h$ from one sector of Section 2, with $x=(d+u)/2$, $y=(d-u)/2$. In the quotient by the grid squares the relations are
$$
\begin{gathered}
 w^2=xy=yg=xh=gh=0,\qquad (x+2w)g=(y+2w)h=0,\\
 g^2=-x^2-4wx,\qquad h^2=-y^2-4wy .
\end{gathered}
$$
They follow by subtracting the corner square, then the row and column squares. Expanding $xg^2$ in two ways gives $x^3=-6wx^2$, and likewise $y^3=-6wy^2$. All cubics reduce to $wx^2,wy^2$, and the two coordinate products give independent tests. For later use $d^3=-6wd^2$ and $u^3=-6wdu$ in this quotient.

Return to the general data in (1). Independence of the three pure classes supplies global tests with arbitrary values on the three cubes. Restriction to each sector therefore gives its full two-dimensional space of tests. Each sector map is injective. Indeed every vector in its kernel is in the radical of both trilinear forms, so both coordinate triples of the vector are zero. Evaluating at the two local cubes also shows every coordinate of each $\alpha,\beta$ is nonzero.

Write $H$ for the intersection of the sector images. The space of pairs of local tests agreeing on $H$ has dimension at least three by the independent evaluations. The map from the four coefficients of a pair to the difference of restrictions has rank at most one, and rank at least one by evaluation on $d$. Normalize each coordinate form of the four triples by its nonzero value at $d$. Their four products now agree on $H$. By unique factorization the four triples on $H$ coincide up to permutations, since each factor is one at $d$. This gives a common injective map $H\to E^3$ because either original sector embeds by its two triples.

If $\dim H=1$, the intersection of the two spaces of quadrics is zero since neither contains $d^2$. Then $\dim V+m=9+18$. If $\dim H=2$, a common quadric is supported on $H$ and all its off-diagonal entries in the common triple vanish. At least two independent conditions result. Indeed choose two independent coordinate forms and take their products with the third nonzero form. Thus the common space has dimension at most one and $\dim V+m\ge8+17$.

### The full three-dimensional intersection

It remains to show that $\dim H=3$ permits a cube. The common triple now identifies $H$ with the entire diagonal three-space. On each normalized sector the single equation has identical left and right weights because it contains this diagonal. Rescale coordinates in all four triples by the weights in the first sector. The two equations become equality of sums in the first sector and equality of sums with weights $\kappa_1,\kappa_2,\kappa_3$ in the second, all weights nonzero.

Write $h(v)$ for a diagonal vector. Use $A(r)$ for the anti-diagonal $(r,-r)$ of the first sector, $\sum r_i=0$, and $B(s)$ for the second, $\sum\kappa_i s_i=0$. We have $d=h(p),a=A(p),b=B(p)$ for a common $p$ with all entries nonzero. Each choice of signs $\epsilon,\eta$ yields a triple projection
$$
 h(v)+A(r)+B(s)\longmapsto v+\epsilon r+\eta s .
$$
The product tests from the four projections take values $p_1p_2p_3(1,\epsilon,\eta)$ on the three cubes in order. They separate sums of sector cubics modulo $VK$, since each sector gives at most two dimensions and the common nonzero class $d^3$ belongs to both.

For $r$ of sum zero, $A(r)^2\equiv h(r)^2$ modulo $K$. Indeed this holds for $r=e_i-e_j$ by adding the squares of the grid vectors indexed by $ij,ji$ and using the two diagonal squares. Those three differences have squares spanning the symmetric square of the plane. For the second sector use the differences $e_i/\kappa_i-e_j/\kappa_j$ in the same computation. Subtracting the two grid squares in positions $12,21$ of the first sector also gives
$$
 h(1,1,0) A(1,-1,0)\in K.
$$
Consequently, for
$$
 Z=h(X,X,0)+A(R,-R,0)+B(u,v,1)
$$
with $\kappa_1u+\kappa_2v+\kappa_3=0$, the cube $Z^3$ is a sum of sector cubics modulo $VK$. A term using all three parts vanishes, and terms with a repeated anti-diagonal factor reduce by the square identities.

Put $C_i=c_i p_1p_2p_3$, $P=u+v$, $Q=v-u$. Multiplying out the four projected coordinate products shows that $Z^3\equiv F$ if
$$
 XP=C_0,\quad RQ=C_1,\quad X^2-R^2+(P^2-Q^2)/4=C_2,
$$
subject to the affine line
$$
 (\kappa_1+\kappa_2)P+(\kappa_2-\kappa_1)Q=-2\kappa_3 .
$$
On that line use $X=C_0/P$, $R=C_1/Q$. The rational function
$$
 C_0^2/P^2-C_1^2/Q^2+(P^2-Q^2)/4
$$
has a pole at each zero of $P$ or $Q$ since the zeros cannot coincide and $C_0C_1\ne0$. Neither function is identically zero. It also has a pole at infinity since the difference of the squares of the two line coefficients is $4\kappa_1\kappa_2\ne0$. Thus after subtracting $C_2$ and clearing denominators the resulting polynomial in a line parameter is nonconstant and has no forbidden root. Algebraic closure gives a solution, contradicting the absence of a cube. This proves the lower limit in Theorem 2. The equality case follows from Theorem 1. $\square$

## 6. A lower bound for sums with adjoined matrices

Return to any field of characteristic different from two. For a lower bound we extend scalars to its algebraic closure $\mathbb F$. Spanning and irredundance persist because they depend on ranks of matrices over the base field. We can then absorb weights into the vectors. Work with invariant tensors and the sum of placements $\mathcal B$ throughout.

Take $V=\bigoplus_{j=1}^k V_j$, $F_0=\sum_j F_j$ with $F_j\in S^3V_j$, and $K=\bigoplus_j K_j$ for arbitrary spaces $K_j\subseteq S^2V_j$. Give a space $Y$ of dimension $m$ a basis $e_1,\ldots,e_m$ and choose a list $M_1,\ldots,M_m$ spanning $K$, allowing zeros and repetitions. Put
$$
 T=F_0+\sum_{\nu=1}^m \mathcal B(e_\nu,M_\nu).
$$
Choose $q_j\in\{0,1,2\}$ as follows. The value zero is always allowed. For $q_j\ge1$ require a selector triple as in Section 2 on $V_j$. For $q_j=2$ require also that modulo $\mathcal N(V_j,K_j)$ the class of $F_j$ contain neither a cube nor a tensor $\mathcal B(z,x^2)$ with $z^2\in K_j$. All these tests are over $\mathbb F$.

**Theorem 6.** Every irredundant decomposition of $T$ in weighted cubes whose vectors span $V\oplus Y$ has length at least $3m+\sum_j q_j$.

No rank-one basis assumption on the matrix spaces is needed. The proof compares two estimates on the dimension of a space $W$ supporting a representative of $F_0$ modulo (5). A graph on the original blocks gives the lower estimate. To obtain the upper estimate we split a proposed decomposition using the squares of its projections to $Y$. We then count the components that could contribute one dimension more than their length permits.

### Support of a representative

First observe that a selector triple annihilates (5). For the extra cubes this follows since at most one selector can be nonzero on a vector whose square is in $K_j$. Also, a square in the direct sum $K$ is supported on one block, by its off-diagonal entries. Thus the extra cubes in the global correction space do not introduce cross terms.

For $q_j=2$, if a representative of $F_j$ is supported on a two-dimensional plane $D$, then
$$
 K_j\cap S^2D=0.
$$
Indeed over $\mathbb F$ a rank-two symmetric matrix on the plane has form $xy$ with $x,y$ independent. The identities $\mathcal B(x,xy)=\mathcal B(y,x^2)$ and $\mathcal B(y,xy)=\mathcal B(x,y^2)$ allow removal of both mixed entries. The remaining binary tensor is equivalent to one cube by taking cube roots. For a rank-one matrix $y^2$, remove $y^3$ and $\mathcal B(x,y^2)$. The remaining $A x^3+B\mathcal B(y,x^2)$ reduces to a cube if $A\ne0$, by expansion of a cube with $x$ coefficient a cube root of $A$. Otherwise it is of the second excluded type after rescaling. Both conclusions contradict the tests.

Let $Q\equiv F_0$ be supported on $W\subseteq V$. For each site $j$ put $T_j=W\cap V_j$, $h_j=\dim T_j$. Call a site thin when $q_j=2$ and $h_j=1$. Let $p$ count sites with $h_j=q_j>0$ and $K_j\cap S^2T_j\ne0$.

**Lemma 7.** For every such representative,
$$
 \dim W\ge\sum_j q_j+\sum_{h_j>q_j}(h_j-q_j)+p/2. \tag{8}
$$

**Proof.** The pure component $Q_{jjj}$ represents $F_j$. Terms on three distinct sites vanish and $Q_{jjt}\in K_j\otimes V_t$ for $t\ne j$. Contracting two slots on $j$ by any functional killing $K_j$ therefore gives a vector in $T_j$. Equivalently $Q_{jjj}(f)\in K_j$ for every local form $f$ killing $T_j$, by taking annihilators.

If $q_j>0$, each pair of selectors gives a vector in $T_j$ on which the remaining selector is nonzero. Hence $h_j\ge1$. At a thin site, with $T_j=\langle x\rangle$, all three selectors are nonzero on $x$, so $x^2\notin K_j$. There $Q_{jjj}$ uses at least three variables. Indeed, if supported on a plane $D$, all slices by forms killing $T_j$ would lie in $K_j\cap S^2D=0$, forcing a cube. Support on a line is already excluded.

Embed $Z=W/(\bigoplus_j T_j)$ in $\bigoplus_j(V_j/T_j)$. It contains no nonzero vector supported on one site, since the other components of a lift can be subtracted inside $W$. Join two sites when $Z$ contains a nonzero vector supported on that pair. In a connected component of $n$ sites, take one vector for each edge of a spanning tree. The $n-1$ vectors are independent by successively considering leaves.

When $j,t$ are in different components, any contraction of $Q$ at $j,t$ is zero in $Z$, since it is supported on that pair. Thus every matrix obtained by contracting the single $t$ slot of $Q_{jjt}$ has image in $T_j$ and belongs to $K_j$. At thin $j$ all such matrices vanish. It follows that double contractions on thin $j$ are supported on its graph component.

To prove (8) we need $Z$ to contribute one dimension per thin site and half a dimension per site counted by $p$. In a component with at least two sites that are not thin the tree suffices. With at most one such site and $n\ge2$, choose a thin leaf. The tree span projects to one dimension at that leaf. Double contractions there span at least two dimensions modulo the thin line by the local support bound. One of them supplies an extra vector in the same component. An isolated thin site is impossible by the same argument.

Nor can a site counted by $p$ be isolated. For $f$ killing $T_j$, we have $Q_{jjj}(f)\in K_j$. Each $Q_{jjt}$ has its repeated factors in $T_j$. Contracting by $f$ and another local form gives a vector supported on $j$ in $W$, so $Q_{jjj}(f)$ has image in $T_j$. Choose a complementary basis $v_i$ outside $T_j$ with corresponding duals $f_i$. Terms with at least two outside indices vanish. The terms with one outside index are exactly $\sum_i\mathcal B(v_i,Q_{jjj}(f_i))$. Removing them gives a representative on $T_j$. This contradicts the plane conclusion for $q_j=2$. For $q_j=1$ a cube on the line belongs to (5), contrary to the selector value. Distinct components supply independent subspaces, proving (8). $\square$

The factor $1/2$ is sharp. In two Lovitz blocks take $u_j=a_{1,j}$, $v_j=a_{2,j}$ and $s=v_1+v_2$. Put
$$
 Q=\sum_{j=1}^2(u_j^3+d_j^3)-s^3/2+\mathcal B(s,d_1^2+d_2^2)/2 .
$$
Then $Q-F_0=-\mathcal B(s,\sum_j(v_j^2-d_j^2))/2$ by expansion. Take $W=\langle u_1,d_1,u_2,d_2,s\rangle$. The three local vectors $u_j,v_j,d_j$ are independent in each block. Thus $\dim W=5$, $h_1=h_2=2$, and $p=2$ since $u_j^2-d_j^2\in K_j$.

## 7. Projected squares

We recall the connected product bound [4,5]. A family of nonzero products $a_i\otimes b_i$ is connected when it has no partition into two nonempty subfamilies whose spans are in direct sum. For a connected family its span has dimension at least
$$
 \dim\langle a_i\rangle+\dim\langle b_i\rangle-1.
$$

Here is the short argument. Choose a basis from the products, initially placing each basis product in its own class. For every other product merge the classes meeting its expansion. Maintain that the size of each class is at least the sum of its two factor dimensions minus one. Suppose $l$ classes merge. The partial sums of the expansion within them have matrix ranks $r_q\ge1$. Factor each partial sum minimally using its factor spaces. Concatenating the left factors and stacking the right factors gives a product of rank one. The losses of dimension in combining these two lists of factor spaces are at most the corresponding losses $\Delta_A,\Delta_B$ on merging the full classes. Indeed each kernel of summation on subspaces embeds in the larger kernel. Sylvester's rank inequality gives $1\ge\sum_q r_q-\Delta_A-\Delta_B$. Thus the losses total at least $l-1$, proving the invariant. Connectedness leaves one class. Factors of any product in the span lie in the spans of the corresponding basis factors, by taking contractions.

**Lemma 8.** For an irredundant spanning expression, (9)–(11) below hold. The matrix images span $D_C$ in each equality case of (10).

**Proof.** Write an expression of length $N$ with weights absorbed as a sum of cubes of $h_i=x_i+y_i$ in $V\oplus Y$. Separate the $n_0$ terms with $y_i=0$. Partition the remaining indices into connected components of the **squares** $y_i^2$, repeatedly separating direct sums. For a component $C$ define
$$
\begin{gathered}
 n_C=|C|,\quad Y_C=\langle y_i:i\in C\rangle,\quad r_C=\dim Y_C,\\
 H_C=\langle h_i:i\in C\rangle,\quad D_C=H_C\cap V,\quad b_C=\dim D_C .
\end{gathered}
$$
Then $\dim H_C=r_C+b_C$. The $Y_C$ need not be in direct sum. Since $T$ has zero entries with two or more $Y$ indices, and the square spans split,
$$
 \sum_{i\in C}y_i^2\otimes h_i=0. \tag{9}
$$
Projection gives $\sum_{i\in C}y_i^3=0$. If $b_C=0$ then a linear lift would give $\sum_{i\in C}h_i^3=0$, contrary to irredundance.

In $\mathbb F^{n_C}$ let $A,B$ be the row spaces of the $h_i,y_i$ on $C$, and $B^2$ the span of coordinatewise products of elements of $B$. Its dimension is the rank of the square family. Under the bilinear dot product (9) gives $B\subseteq A\subseteq(B^2)^\perp$. The connected product bound yields
$$
 n_C\ge\dim A+\dim B^2\ge3r_C+b_C-1 . \tag{10}
$$
Call $C$ critical when $n_C=3r_C+b_C-1$.

Choose a section $y\mapsto L_C y+y$ of $H_C\to Y_C$. Write $v_i=x_i-L_C y_i\in D_C$. Let $\mathcal M_C\subseteq S^2D_C$ be the image of
$$
 \lambda\longmapsto \sum_{i\in C}\lambda(y_i)v_i^2,\qquad \lambda\in Y_C^* .
$$
Replacing $v_i$ by $x_i$ gives the same matrices by (9). The difference $\sum_{i\in C}(x_i^3-v_i^3)$ lies in the span of $\mathcal B(V,\mathcal M_C)$, since only terms linear in $L_C y_i$ can survive in the sum. The matrices produced using the same $\lambda\in Y^*$ on all components give exactly $K$ after summing. Since $Y^*\to\bigoplus_C Y_C^*$ is injective by spanning, allowing independent functionals gives
$$
 K\subseteq\sum_C\mathcal M_C,\qquad
 e:=\dim\big((\sum_C\mathcal M_C)/K\big)\le\delta:=\sum_C r_C-m . \tag{11}
$$

For critical $C$ the images of matrices in $\mathcal M_C$ span $D_C$. Otherwise a nonzero functional on $D_C$ killing their images gives a row $u$ of its values on $v_i$ in $A$ outside $B$. Indeed the corresponding functional on $H_C$ restricts nontrivially to $D_C$. Then $uB$ is orthogonal to $A$, by testing against evaluations on the $v_i$ and on the $y_i$ using the matrix condition and (9). Equality in (10) gives $A^\perp=B^2$, so $(B+\mathbb F u)B=B^2$. The product columns for the enlarged first factor and the original second factor remain connected, since their row space has not changed and every subset of columns has unchanged rank. The connected bound gives $\dim B^2\ge(r_C+1)+r_C-1=2r_C$, contradicting equality in (10). $\square$

## 8. Overlap between components

There are two ways a critical component can lose one dimension in (10). Its cubic may reduce to fewer variables after correction. Its support may also meet a space already used by other components. We count the remaining components and keep track of diagonal matrix directions. The latter step allows characteristic three.

**Lemma 9.** Write $\ell=N-3m$. There is a representative $Q\equiv F_0$ supported on $W$ with
$$
 \dim W\le\ell+|\mathcal J|-(e-f), \tag{12}
$$
where $f$ is the dimension of the off-diagonal image of $\sum_C\mathcal M_C$. The family $\mathcal J$ constructed below consists of critical components with block diagonal matrix spaces and independent supports $D_C$ in $W$.

**Proof.** Choose $B_1,\ldots,B_e$ from the union of the matrix spaces to give a basis of their sum modulo $K$. Let $\mathcal E$ be the set of components supplying them, of size at most $e$. Put $U_0=\sum_{C\in\mathcal E}D_C$, so each $B_l$ is supported on $U_0$.

Start from the $n_0$ pure cubes and the component sums $\sum_{i\in C}v_i^3$. We may change any of the latter by elements of the span of $\mathcal B(V,\mathcal M_C)$ provided we restore at most $e$ terms $\mathcal B(z_l,B_l)$ at the end. This is because all such changes, including the initial section changes in Lemma 8, can be combined in the chosen basis modulo $K$. The restored terms are supported on $U_0+\langle z_1,\ldots,z_e\rangle$. Changes in $\mathcal N(V,K)$ need no restoration.

For critical components outside $\mathcal E$ make the following reductions before any selection.

* If $b_C=1$ and $\mathcal M_C\subseteq K$, remove the component cubic by (5) since the matrix space contains the square on that line. If $\mathcal M_C\not\subseteq K$, retain the line. In characteristic three one cannot simply convert its cube to a sum of placements against its square.
* If $b_C=2$, the matrix space contains a rank-two matrix. Indeed two independent rank-one symmetric matrices have a rank-two sum, and the images span $D_C$. The binary reduction in Section 6 leaves at most one cube, using just sums of placements.
* If $b_C=3$, $\mathcal M_C\subseteq K$ and the support is split across sites, reduce to two variables. In detail, the matrix images span $D_C$ and are block diagonal, so $D_C=\bigoplus_j(D_C\cap V_j)$. Each diagonal block of each matrix belongs to $K$ separately. In the split $2+1$ we obtain a rank-two matrix on the plane and a square on the line. For three lines add two independent squares to obtain a rank-two matrix. Thus there are coordinates $x,y,z$ on $D_C$ with $xy,z^2\in K$. Modulo (5) the only terms needed are
$$
 x^3,\quad y^3,\quad \mathcal B(z,x^2),\quad \mathcal B(z,y^2).
$$
The tensor $\mathcal B(y+z,(x+z)^2)$ gives the third class, and exchanging $x,y$ gives the fourth, since placements against $xy,z^2$ and the cube $z^3$ disappear. The two cubes on these vectors supply the other classes. This reduction uses only (5).

Among the remaining critical components outside $\mathcal E$, choose a maximal family $\mathcal I$ such that $U_0$ and all the selected $D_C$ form a direct sum. Keep the other component spaces as well. Each rejected critical component adds at most $b_C-1$ dimensions to that sum. Let $W$ be spanned by $U_0$, all unreduced component spaces, the supports after reduction, the $n_0$ pure vectors and the $z_l$. This space supports the resulting representative. Since $\ell-3\delta=n_0+\sum_C(n_C-3r_C)$,
$$
 \dim W\le \ell-3\delta+|\mathcal E|+e+|\mathcal I|. \tag{13}
$$
In fact noncritical components use at most $n_C-3r_C$ dimensions by (10). A critical one can exceed this allowance by one only in $\mathcal E$ or $\mathcal I$. The restored vectors cost at most $e$ more.

For the projection $P_j$ onto site $j$ as an endomorphism of $V$, let
$$
 \Psi(M)=(P_jM-MP_j^{\mathsf T})_{j=1}^k.
$$
Its kernel on symmetric matrices consists of the block diagonal ones. Write $f$ for the rank of $\Psi$ on $\sum_C\mathcal M_C$. In particular $f\le e$, since $\Psi$ kills $K$.

For $C\in\mathcal I$ and $M\in\mathcal M_C$ choose $B\in\langle B_l\rangle$ with $M-B\in K$. Every entry of $\Psi(M)=\Psi(B)$ lies in
$$
 (D_C\wedge V)\cap(U_0\wedge V)=D_C\wedge U_0 .
$$
The equality follows by extending bases of the disjoint subspaces. The last spaces are independent across the selected components, so at most $f$ components of $\mathcal I$ have a nonzero off-diagonal contribution. Let $\mathcal J$ be the remaining ones. Inserting $|\mathcal I|\le |\mathcal J|+f$, $|\mathcal E|\le e$ and $e\le\delta$ into (13) proves (12). $\square$

**Lemma 10.** For this $W$ and $\mathcal J$,
$$
 |\mathcal J|\le e-f+p/2+\sum_{h_j>q_j}(h_j-q_j). \tag{14}
$$

**Proof.** For $C\in\mathcal J$ the spanning property of the matrix images gives
$$
 D_C=\bigoplus_j D_{Cj},\qquad D_{Cj}=D_C\cap V_j\subseteq T_j .
$$
For $M\in\mathcal M_C$ its comparison matrix $B$ above is now block diagonal too. At each site $M_j-B_j\in K_j$ has image in $T_j$. The two images lie in $D_{Cj}$ and $U_0\cap V_j$ respectively, which are disjoint. Thus if $D_{Cj}\ne0$ there is a nonzero such difference there. In particular the site cannot be thin and if $h_j=q_j$ it is counted in $p$. If some $M_j\notin K_j$ then $B_j\ne0$, so $U_0\cap V_j$ has dimension at least one.

Take bases of all the spaces $D_{Cj}$ and give each $C$ total weight one on its basis vectors.

1. For $b_C=1$ give its sole vector weight one.
2. For $b_C\ge4$ distribute one uniformly.
3. For $b_C=3$ on a single site give each vector one third.
4. For $b_C=3$ split across sites, some $M_j\notin K_j$ by the reductions in Lemma 9. Choose such a site, give a vector there one half and each other vector one quarter.

These exhaust the possibilities. All the assigned basis vectors at a site are independent even together with a basis of $U_0\cap V_j$.

Consider first a site receiving no weight-one vector. A site of dimension one or two receives at most one half. Indeed a half-weight direction requires a dimension for $U_0$, leaving at most one assigned direction in that case. Otherwise each weight is at most one quarter because an unsplit three-dimensional space does not fit. At dimension three the total is at most one, since any half-weight direction requires at least one reserved dimension and in its absence each weight is at most one third. For $h_j\ge4$ the total is at most $h_j/2\le h_j-2$. These contributions are covered by the site surplus $h_j-q_j$ when positive, or by the half unit in $p/2$ when $h_j=q_j$.

Finally, a component of dimension one in $\mathcal J$ has its square supported on one site and outside $K$, by the line reduction. The number of distinct sites receiving such a vector is at most $e-f$. In fact choosing one such square per site gives independent classes modulo $K$ by the direct sum property. They lie in the kernel of the induced off-diagonal map on the $e$-dimensional quotient, which has dimension $e-f$. Each such site has at least one dimension reserved for $U_0$ and so receives total weight at most $h_j-1$, even if several weight-one vectors occur there. This costs at most one beyond the positive part of $h_j-q_j$, proving (14). $\square$

Combining (8), (12) and (14) gives $\ell\ge\sum_j q_j$, proving Theorem 6.

## 9. Exact ranks and extra dimensions

For $U$ and $L$ the selector triples and Lemmas 3–5 give $q_j=2$. Take $m=17r+18s+c$, using zero matrices for the $c$ passive variables. Theorem 6 gives the desired lower bound $53r+56s+3c$. A shortest intrinsic expression is irredundant and spans the intrinsic space by concision. Retraction onto this space shows that a larger ambient space cannot lower the rank. Equations (3)–(4) attain the intrinsic bound. The ordinary lower bound follows by the substitutions in Section 2, giving $52r+55s$, attained by (3).

For $c>0$ choose a triple of cubes representing one $\mathcal B(v,z^2)$ in this shortest expression, absorbing its nonzero coefficient into $v$. The vectors $v,z$ are independent. Write $v=\sum_{i=0}^c v_i$ where $v_1,\ldots,v_c$ are a basis of the extension directions. Thus $v_0,\ldots,v_c,z$ are independent. Replace that triple by $c+1$ triples from (4), one per $v_i$.

For each $i$ the three cubes of $z+v_i,z-v_i,v_i$ are independent and span exactly
$$
 \langle v_i^3,\mathcal B(v_i,z^2), z^3+\mathcal B(z,v_i^2)\rangle .
$$
Indeed the third generator is the half-sum of the two cubes of $z\pm v_i$, and (4) gives the second generator. The coordinates of types $v_i^3,v_i z^2,z v_i^2$ show independence both within and across these triples.

Their sum meets the original tensor space precisely in the line of $\mathcal B(v,z^2)$. To see this, the original vector space meets $\langle z,v_0,\ldots,v_c\rangle$ in $\langle z,v\rangle$. A tensor in the intersection is therefore binary. For $i\ne j$, entries of types $v_i v_i v_j$ and $z v_i v_j$ are zero in the sum of the triple spaces. In the binary expansion this eliminates $v^3$ and $\mathcal B(z,v^2)$ respectively. Now the entries $z v_i v_i$ vanish as well. These eliminate every third generator, including its $z^3$ contribution. The remaining line occurs by summing (4).

The original family was linearly independent by minimality. Its terms outside the replaced triple cannot span any nonzero vector of the intersection line. Thus the enlarged family is independent too. Every coefficient is necessary and the vectors span the extension. This proves Theorem 1 and finishes Theorem 2.

### Which coefficients produce a gap?

**Theorem 11.** Suppose $E$ has characteristic different from two and every element of $E$ has a cube root in $E$. For (2) replace the pure part by $F=c_0d^3+c_1a^3+c_2b^3$. The pair $(R,R_s)$ is
$$
\begin{cases}
 (51,51) & \text{if }(c_0,c_1,c_2)=0,\\
 (52,52) & \text{if the triple is nonzero and }
 c_0c_1c_2(c_1^2-9c_0^2)(c_2^2-9c_0^2)=0,\\
 (52,53) & \text{otherwise}.
\end{cases}
$$
Both ranks add for any direct sum of these tensors and copies of $L$. For every nonempty such sum $T$, the minimum irredundant length satisfies $B_c(T)=R_s(T)+3c$ for each integer $c\ge0$.

**Proof.** In the zero case use (4) and substitution. For a nonzero triple the selector argument always applies. For the ordinary upper bound in (3) use $c_0d+c_1a+c_2b$ in the initial factor and multiply the two corrections by $c_1,c_2$. Any combination of two of the three pure cubes is congruent to a cube using sums of placements alone. Indeed for the underlying $p,q$ use $x=p+q,y=p-q$ and remove both mixed terms against $xy=p^2-q^2$ as in Section 6. This gives the upper bound 53 generally and 52 when some coefficient is zero.

For nonzero coefficients satisfying $c_1=3\sigma c_0$, $\sigma=\pm1$, the characteristic is different from three. Choose $B^3=c_2$, $D=c_0/B^2$ and use $Z=Bb+Dv$ with $v=4w+d+\sigma a+2U$, where $U=g$ for $\sigma=1$ and $U=h$ for $\sigma=-1$. Thus $v$ is four times a grid vector. In the symmetric algebra modulo $VK$ the relations in Section 5 give
$$
 \mathcal B(v,b^2)\equiv3v d^2\equiv d^3+3\sigma a^3,
$$
since $d^3=-6wd^2$, $ad^2=a^3$ and $Ud^2=0$. The terms in $Z^3$ involving $v^2$ disappear, so $Z^3\equiv F$. These corrections are sums of placements since three is invertible. The other ratio follows by interchanging sectors. This gives the upper bound 52 on the remaining exceptional locus.

For lower bounds in any mixture take $q=0$ at a zero triple, $q=1$ at a nonzero exceptional triple and $q=2$ otherwise, using Lemmas 3 and 4. Theorem 6 gives the matching length for every such sum. The same split of an active triple works for extra directions. $\square$

## Verification and attribution

Theorems 1, 2, 6 and 11 have proofs on paper. They do not require a computation. The two-grid minimum assumes (1) over an algebraically closed field of characteristic different from two and three. Neither rank denotes a border rank.

Lean 4.34.1 with mathlib checks the local exclusion in Lemma 3 and the grid directions in Lemma 4. The interface in `lean/Challenge.lean` checks the types of `no_cube`, `ratios_of_cube` and `no_grid_square_product` against their explicit statements. The inputs are ordered eight-coordinate tensors, 17 grid vectors scaled by four and finite lists of arbitrary corrections against their squares and cubes. Scaling does not affect these tests. The argument that every square in $K$ comes from a grid line, the reduction to that finite list of directions, the minimum in Theorem 2 and the rank arguments are on paper. The formal checks use only the standard axioms listed in the archive, namely `propext`, `Classical.choice` and `Quot.sound`. They do not constitute a formal verification of the full rank theorem.

**Computational result 12.** The program `verify/check.py` compares the 52 ordinary products and 53 weighted cubes with an independently given table of slices after clearing denominators. All $25^3$ entries agree, including 774 nonzero entries.

**Computational result 13.** The program `verify/stress.py` independently recovers the grid vectors from coordinate triples, checks both matrix identities and expands the weighted expression. For zero, one and three extra dimensions it checks the decompositions of lengths 53, 56 and 62 over the rationals and the fields of sizes three and five, including independence and spanning. It checks correction-space codimension 13 in those fields. Over the two finite fields it enumerates all eight-coordinate vectors for (6) and the six mixed conditions used by Lemma 3, finding respectively 19 and 109 attainable coefficient triples. It also tests the triple spaces and their intersection in Section 9, the ternary reduction, the counting inequalities through size nine, 13 rejected mutations and refusal of optimized execution and import. These finite checks do not replace the general arguments.

The adjoin method goes back to Shitov [1]. We use the method without relying on the example in that paper, which was shown to contain an error [12], see [2, Section 1]. The sector construction and the original obstruction in Section 4 follow Lovitz [2]. Over the reals and complexes, once Lemma 3 excludes a cube, Lovitz's Theorem 3.2 also gives the single-copy lower bounds for $U$. Indeed symmetrizing any correction with an adjoined matrix gives a sum of placements in those fields. The selector and ordinary-rank arguments follow Li [3]. For the connected product inequality see [4,5]. The prescribed-span question and earlier results are in [6].

**How to verify.** From the unpacked directory run the following with Python 3.8 or later. The programs use `math.prod` and modular inverses through `pow`, both introduced in Python 3.8. The archived logs were recorded with Python 3.15.3, and the programs give the same output with Python 3.9.6. The programs use the standard library and require assertions. The recorded runs each took under two seconds with single-process arithmetic on an Apple M5 Max. See the logs for individual timings.

    python3 verify/check.py
    python3 verify/stress.py

The expected output is

\begingroup\scriptsize

    Both decompositions agree at all 25^3 entries, including 774 nonzero entries.
    Tested 53, 56 and 62 cubes over Q, F3 and F5, with quotient dimension 13.
    Coefficient triples attained by the nine tests over F3 and F5: 19 109
    Rejected 13 mutations and checked optimized execution and import refusal.

\endgroup

With `PACKAGE` set to the absolute unpacked path, run `lake env sh "$PACKAGE/lean/check.sh"` in the built mathlib project at the revision listed in the archive. The script checks the interface and reports axiom dependencies.

## Scope and limits

The local tests are formalized as specified above. The global rank arguments and the minimum within the two-grid family are on paper and need assessment from their proofs. The work was checked by AI referees and has not been peer reviewed. We read the summary in [7] and the catalogue entry of [8]. We could not retrieve the proof in [8], and no part of this paper depends on it. We could not read [10] or the text of the erratum [12] and cite them as reported in [2, Section 1 and Table 1] and by the publisher's record. We make no assertion about a minimum outside that family or about either border rank. The programs and formal proofs are original to this paper and MIT licensed. The separate dependencies are Lean and mathlib.

## AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex assisted with the research, proofs, formalization, programs, writing and checks.

## References

\raggedright

1. Yaroslav Shitov. *A counterexample to Comon's conjecture*. 2017. [arXiv:1705.08740v2](https://arxiv.org/abs/1705.08740v2).
2. Benjamin Lovitz. *A 27 x 27 x 27 counterexample to Comon's conjecture*. 2026. [arXiv:2609.28292v1](https://arxiv.org/abs/2609.28292v1).
3. Jianze Li. *The Comon Rank Gap of a Third-Order Symmetric Tensor Can Exceed One*. 2026. [arXiv:2610.01660v1](https://arxiv.org/abs/2610.01660v1).
4. Benjamin Lovitz and Fedor Petrov. *A generalization of Kruskal's theorem on tensor decomposition*. 2023. [doi:10.1017/fms.2023.20](https://doi.org/10.1017/fms.2023.20).
5. Diego Mirandola and Gilles Zémor. *Critical pairs for the Product Singleton Bound*. 2015. [arXiv:1501.06419v2](https://arxiv.org/abs/1501.06419v2).
6. Aditya Reddy Pullagurla. *Prescribed spans and extra variables in tensor and Waring decompositions*. 2026. [doi:10.5281/zenodo.24864802](https://doi.org/10.5281/zenodo.24864802).

7. Yaroslav Shitov. *Illusions of stolen science. II. Mathematicians*. Unreviewed preprint, November 2026, §5.9. [doi:10.13140/RG.2.2.28780.94080](https://doi.org/10.13140/RG.2.2.28780.94080).
8. Yaroslav Shitov. *Illusions of Stolen Science II — 24 Accompanying Mathematical Articles*. November 2026. Article 5.9, as cited in [7]. [doi:10.13140/RG.2.2.23118.63048](https://doi.org/10.13140/RG.2.2.23118.63048).
9. Aditya Reddy Pullagurla. *A 25-variable counterexample to Comon’s conjecture*. Version 1, 2026. [doi:10.5281/zenodo.25157615](https://doi.org/10.5281/zenodo.25157615).
10. Yaroslav Shitov. *Higher rank substitutions for tensor decompositions. II. Comon's conjecture*. ResearchGate preprint, 2024. As reported in [2, Section 1 and Table 1]. [doi:10.13140/RG.2.2.17574.13125](https://doi.org/10.13140/RG.2.2.17574.13125).
11. Jianze Li. *Rank Additivity and Comon's Conjecture for Real Hankel Tensors*. 2026. [arXiv:2611.13823v1](https://arxiv.org/abs/2611.13823v1).
12. Jan Draisma. *Erratum: A counterexample to Comon's conjecture*. SIAM Journal on Applied Algebra and Geometry 8(1):225, 2024. [doi:10.1137/23M1623781](https://doi.org/10.1137/23M1623781).
