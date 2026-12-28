---
title: "All $6\\times 6$ standardized Laplacians with eigenvalue $(1+2\\mathrm{i}/\\sqrt{3})/6$, a boundary point of their eigenvalue region (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "27 December 2026 · doi:10.5281/zenodo.25679590 · Preprint, not peer reviewed"
geometry: margin=1in
header-includes:
  - \usepackage{amssymb}
  - \usepackage{float}
  - \floatplacement{figure}{htbp}
---

# Abstract

A standardized Laplacian of order $n$ is a real $n\times n$ matrix with zero row sums and off-diagonal entries in $[-1/n,0]$; let $\Lambda_n$ be the set of all their eigenvalues. Chebotarev and Manjunath (arXiv:2612.39068v1, Section 11) exhibited a two-parameter family of order-six standardized Laplacians with the eigenvalue $z/6$, $z=1+2\mathrm{i}/\sqrt3$, and asked whether this point lies on the boundary of $\Lambda_6$ and whether the family contains every realization up to relabeling. We prove both: every standardized Laplacian of order six with eigenvalue $z/6$ is, after a simultaneous permutation of rows and columns, a member of their family, and $z/6\in\partial\Lambda_6$. The proof studies the convex hull of the six coordinates of an eigenvector. A sector bound leaves hulls with five or six vertices. With six vertices an oriented-area inequality in each row, summed over the six discrete Fourier modes, forces a unit directed cycle and then the family. Five vertices are excluded by an integer certificate: up to cyclic relabeling of the pentagon there are three generic sign tables, which cover every placement of the sixth coordinate through weak inequalities, and for each of them nonnegative integer combinations of the available quadratic inequalities are positive definite, after at most five six-way case splits. The certificate (28 positive definite matrices) is checked in exact integer arithmetic by two independent programs, one with real $12\times12$ matrices and one with Hermitian $6\times6$ matrices over $\mathbb{Z}[\sqrt{-3}]$. The question of continuation from the family, also asked there, is not addressed. Preprint, not peer reviewed.

# 1. Introduction and prior work

Let $L$ be a real $n\times n$ matrix whose rows sum to zero and whose off-diagonal entries lie in $[-1/n,0]$. Following [1] we call $L$ a *standardized Laplacian* and write $\Lambda_n\subset\mathbb{C}$ for the union of the spectra of all such matrices. As described in [1, Section 1], Agaev and Chebotarev inscribed a polygon $S_n$ in $\Lambda_n$ [2]; the polygon equals $\Lambda_n$ up to order four, and Chebotarev [3] proved strict inclusion for every $n\ge5$. Chebotarev and Manjunath [1] determined $\Lambda_5$ and classified the matrices realizing each nonreal boundary point of $\Lambda_5$.

In their final section [1, Section 11, pp. 26–27] they turn to order six. Put
$$z=1+\frac{2\mathrm{i}}{\sqrt3},\qquad \zeta=e^{-\pi\mathrm{i}/3},\qquad (Qv)_j=v_{j+1}\quad(\text{indices modulo }6).$$
They state that the point $z/6$ (at $t=1/3$ on the edge from $\lambda_1$ to $\lambda_2$ of $S_6$, in their notation) is realized by a four-chord matrix found by the second author [4, Proposition 5.2] (an unpublished manuscript, cited here as in [1]), which belongs to the two-parameter family
$$6L=I-Q+\operatorname{diag}(w)\,(I-Q^2),\qquad w_j=h+2\operatorname{Re}(\eta\zeta^j),\qquad h=\sqrt{1/9+|\eta|^2},\qquad \eta\in\mathbb{C},\quad 0\le w_j\le1, \tag{F}$$
containing the circulant ($\eta=0$, all $w_j=1/3$). They verify that every member of (F) has the eigenvalue $z/6$, and ask three questions [1, p. 27]: does this point lie on $\partial\Lambda_6$; does the family exhaust its realizations up to relabeling; and can continuation start from a family of realizations even when no single one is isolated? This paper answers the first two (Theorem 1). It does not address the third.

**Methods borrowed.** The sector bound of Lemma 1 is the argument written out by Chebotarev and Manjunath for order five [1, p. 18], specialised to the eigenvalue $z$. The converse part of Lemma 2 restates their verification [1, p. 27]. The necessity part of Lemma 2, Lemmas 3 to 6 and the certificate are ours.

**Earlier numerical evidence.** Chebotarev [6, Section 7, p. 8] computed the boundary of $\Lambda_6$ over the edge from $\lambda_1$ to $\lambda_2$ numerically: the computed boundary leaves the polygon and meets the edge line again, at a corner, at $0.3333\pm10^{-4}$, through a four-chord family, while the local threshold of [6, Theorem 7] equals $1/3$ for $n=6$ [6, p. 4]. At $1/3$ the circulant with all chord weights $1/3$ has the eigenvalue $z/6$, so this is the point studied here. Theorem 1 proves that it lies on $\partial\Lambda_6$.

**Prior work and search.** We searched arXiv, OpenAlex (including works citing [1]), Semantic Scholar, Crossref, zbMATH Open, Zenodo, DataCite, TheoremSearch, Hexagon and GitHub (code, issues and pull requests) on 27 December 2026, with the problem's source and the objects in words (for example "eigenvalue region of standardized Laplacians boundary" and "Laplacian matrix bounded off-diagonal entries eigenvalue region"). No work citing [1] was found. A Zenodo record of Li and Ji [5] states in its abstract a second-order inequality for circulant standardized Laplacians, strict above a chord-weight threshold; we read only the abstract, and it does not state the results proved here. We found no earlier proof of Theorem 1; this is not a claim of priority. The search log is in the archive.

![(a) The six eigenvector coordinates $v_0,\dots,v_5$ in the complex plane for the member of (F) with $\eta=\mathrm{i}/(\sqrt3\sqrt6)$, whose weights are $(1,2,2,1,0,0)/\sqrt6$ (the four-chord matrix of [4] as given in [1]); solid arrows are the edges $j\to j+1$ of weight $1$, dashed arrows the chords $j\to j+2$ of weight $w_j>0$, and $+$ marks the origin. Coordinates computed numerically for drawing; the eigenvector is normalised so that $v_0=1$. This illustrates Lemma 2: the hull is a hexagon and only these two steps carry weight. (b) Schematic: a pentagon with its five ears (the triangles on three consecutive vertices); the shading counts how many ears contain a point. Lemma 3 shows that an interior point lies in no ear, one ear or two adjacent ears.](figures/fig1_realization_and_ears.pdf){width=100%}

: Results on the point $z/6$ for order six. "Family" is (F).

| Source | Statement about $z/6$ for order six | Method |
|---|---|---|
| Chebotarev [6, Theorem 7 and Section 7] | Local threshold $1/3$; numerically computed boundary meets the edge at $0.3333\pm10^{-4}$ | second-order perturbation; numerical maximization |
| Manjunath [4], as cited in [1, p. 26] | The four-chord matrix with weights $(1,2,2,1,0,0)/\sqrt6$ realizes $z/6$ | not read |
| Chebotarev and Manjunath [1, pp. 26–27] | Every member of the family realizes $z/6$; questions: boundary, exhaustion, continuation | Fourier quotient, $2\times2$ determinant |
| This paper, Theorem 1 | $z/6\in\partial\Lambda_6$; every realization is a member of the family after relabeling | sector bound, Fourier sum, integer certificate |

# 2. Results

Throughout Sections 2 and 3, except in Theorem 1 and in the converse part of Lemma 2, $L$ is a standardized Laplacian of order six, $a_{ij}=-6L_{ij}\in[0,1]$ for $i\ne j$, and $v\in\mathbb{C}^6$ is a fixed vector with $v\ne0$ and $Lv=(z/6)v$. Then
$$zv_i=\sum_{j\ne i}a_{ij}(v_i-v_j)\qquad(i=0,\dots,5). \tag{1}$$
For complex numbers write $[a,b]=\operatorname{Im}(\bar a b)$, the signed area of the parallelogram on $a$ and $b$. Points $p,q,r$ are in *clockwise* order when $[p-q,p-r]<0$. The convex hull of the coordinates $v_0,\dots,v_5$ is called the hull of $v$.

**Theorem 1.** Up to simultaneous permutation of rows and columns, the standardized Laplacians of order six with eigenvalue $z/6$ are exactly the matrices (F). Moreover $z/6$ lies on the boundary of $\Lambda_6$.

The proof uses the following statements, proved in Section 3; Table 2 shows how they fit together.

**Lemma 1 (hull size).** Let $v\ne0$ with $Lv=(z/6)v$. Then zero lies in the interior of the hull of $v$, and the hull has five or six vertices.

**Lemma 2 (six vertices).** Let $v\ne0$ with $Lv=(z/6)v$. If the hull of $v$ has six vertices, then after relabeling the coordinates clockwise as $v_0,\dots,v_5$, the matrix is a member of (F). Conversely every member of (F) has the eigenvalue $z/6$.

**Lemma 3 (sign types).** Let $v\ne0$ with $Lv=(z/6)v$, and suppose the hull of $v$ has five vertices, labelled $0,\dots,4$ clockwise, and let $5$ be the remaining index. After a cyclic relabeling of $0,\dots,4$, there is one of three explicit sign tables $P$ (Section 3.3) such that for all distinct $i,j,k$: $[v_i-v_j,v_i-v_k]\ge0$ if $P(i,j,k)$ holds and $[v_i-v_j,v_i-v_k]\le0$ otherwise. Consequently the 30 forms
$$F_{ij}=\frac{6}{\sqrt3}\Big[v_i-v_j,\ zv_i-\sum_{k\ne i,j:\ P(i,j,k)}(v_i-v_k)\Big]\qquad(i\ne j)$$
are nonpositive at $v$.

**Lemma 4 (origin form).** Let $v\ne0$ with $Lv=(z/6)v$, suppose the hull of $v$ has five vertices, labelled as in Lemma 3, and let $D=\sum_{i=0}^{4}|v_i-v_{i+1}|^2$ (indices modulo 5). Then the form $F_*=\sum_{i=0}^4|v_i|^2-3D$ is nonpositive at $v$.

**Lemma 5 (six-way split).** Let $U,V$ be complex linear forms in $v$ and put $S=|U|^2+|V|^2$, $X=|U|^2-|V|^2$, $Y=2\operatorname{Re}(\bar UV)$, $Z=2\operatorname{Im}(\bar UV)/\sqrt3$. Then at every $v$ at least one of $2(4S+7X)$, $2(4S-7X)$, $2(4S+7Y)$, $2(4S-7Y)$, $2(S+3Z)$, $2(S-3Z)$ is nonpositive.

**Lemma 6 (certificate, computer-assisted).** For each of the three sign tables of Lemma 3, the tree recorded in `certificate.json` has the following property: along every branch the available forms (the 31 forms of Lemmas 3 and 4 and one form of Lemma 5 per split) have a nonnegative integer combination that is a positive definite quadratic form on $\mathbb{C}^6=\mathbb{R}^{12}$. The three trees have 1, 1 and 26 leaves and 0, 0 and 5 splits.

: Proof map.

| Step | Statement | Uses | Proved in |
|---|---|---|---|
| Lemma 1 | zero interior, 5 or 6 hull vertices | (1), sector bound [1, p. 18] | Section 3.1 |
| Lemma 2 | six vertices give (F); (F) realizes $z/6$ | (1), Fourier modes | Section 3.2 |
| Lemma 3 | three sign tables, forms $F_{ij}\le0$ | (1), ears of a pentagon | Section 3.3 |
| Lemma 4 | $F_*\le0$ | Lemma 1 (zero in hull) | Section 3.3 |
| Lemma 5 | one of six split forms $\le0$ | identity $X^2+Y^2+3Z^2=S^2$ | Section 3.4 |
| Lemma 6 | 28 positive definite leaves | exact computation | Sections 3.4, 4 |
| Theorem 1 | classification and boundary | Lemmas 1–6 | Section 3.5 |

# 3. Proofs

## 3.1 Hull size (Lemma 1)

The matrix $P=I-6L/5$ has nonnegative entries (its diagonal entries are $1-\tfrac15\sum_{j\ne i}a_{ij}\ge0$ because each row has five off-diagonal weights at most one) and row sums one, so it is stochastic. Hence for $t\ge0$ the matrix $e^{-6tL}=e^{-5t}e^{5tP}$ is nonnegative with row sums one. Applied to $v$ it gives $e^{-tz}v$, so each $e^{-tz}v_i$ is a convex combination of $v_0,\dots,v_5$. Choose $i$ with $v_i\ne0$. As $t$ runs over $[0,\infty)$, the argument of $e^{-tz}v_i$ takes every value, since $\operatorname{Im}z\ne0$. Three of these points with arguments $2\pi/3$ apart lie in the hull and contain zero in the interior of their triangle. So zero lies in the interior of the hull. In particular the hull is two-dimensional and has $m\ge3$ vertices; $m\le2$ is impossible.

Order the vertices clockwise with cyclic indices modulo $m$, and let $r_i>0$ be their moduli and $\theta_i$ the clockwise angle at the origin from vertex $i$ to vertex $i+1$. Since zero is interior, $\theta_i\in(0,\pi)$ and $\sum_i\theta_i=2\pi$. By (1), $-zv_i=\sum_ja_{ij}(v_j-v_i)$ is a nonnegative combination of vectors from $v_i$ to points of the hull, so it points into the closed half-plane bounded by the line through $v_i$ and $v_{i+1}$ that contains the hull. For a clockwise traversal this half-plane lies to the right of the directed side, so $[v_{i+1}-v_i,-zv_i]\le0$. Rotating so that $v_i=r_i$ and $v_{i+1}=r_{i+1}e^{-\mathrm{i}\theta_i}$, this reads $r_i\big(r_{i+1}\operatorname{Im}(e^{\mathrm{i}\theta_i}z)-r_i\operatorname{Im}z\big)\ge0$, that is,
$$\frac{r_i}{r_{i+1}}\le f(\theta_i),\qquad f(\theta)=\cos\theta+\frac{\sqrt3}{2}\sin\theta. \tag{2}$$
This is the sector bound of [1, p. 18] with $\operatorname{Re}\lambda/\operatorname{Im}\lambda=\sqrt3/2$. Each $f(\theta_i)$ is positive, so every $\theta_i$ lies in the interval $J\subset(0,\pi)$ where $f>0$, and on $J$ we have $(\log f)''=-1-(f'/f)^2<0$. Multiplying (2) over $i$ and using concavity of $\log f$,
$$0=\sum_i\log\frac{r_i}{r_{i+1}}\le\sum_i\log f(\theta_i)\le m\log f(2\pi/m).$$
So $f(2\pi/m)\ge1$. For $m=3$ and $m=4$ the mean $2\pi/m$ is at least $\pi/2$, and $f$ is decreasing on $[\pi/2,\pi)$ with $f(\pi/2)=\sqrt3/2<1$. Hence $m\in\{5,6\}$. $\square$

## 3.2 Six vertices (Lemma 2)

Relabel the coordinates so that $v_0,\dots,v_5$ are the six vertices in clockwise order (a simultaneous permutation of rows and columns). Put $d_j=v_j-v_{j+2}$. Since the six points are vertices of a convex hexagon, no three are collinear, and the sign of $[d_j,v_j-v_k]$ for $k\notin\{j,j+2\}$ is strict: it is positive for $k=j+1$ (the triple $j,j+1,j+2$ is clockwise) and negative for $k=j+3,j+4,j+5$ (the triple $j,j+2,k$ is clockwise). Taking $[d_j,\cdot\,]$ of row $j$ of (1), the term $k=j+2$ vanishes, so with $0\le a_{jk}\le1$,
$$[d_j,zv_j]=\sum_{k}a_{jk}[d_j,v_j-v_k]\le[d_j,v_j-v_{j+1}],\quad\text{that is}\quad [d_j,\ zv_j-(v_j-v_{j+1})]\le0, \tag{3}$$
with equality only if $a_{j,j+1}=1$ and $a_{j,j+3}=a_{j,j+4}=a_{j,j+5}=0$.

Write $v_j=\sum_{k=0}^5c_k\zeta^{jk}$. Then $d_j=\sum_kc_k\zeta^{jk}(1-\zeta^{2k})$ and $zv_j-v_j+v_{j+1}=\sum_kc_k\zeta^{jk}(z-1+\zeta^k)$, and by orthogonality of the six characters, the sum over $j$ of the left sides of (3) equals $6\sum_k|c_k|^2p_k$ with, for $\theta=k\pi/3$,
$$p_k=\operatorname{Im}\big(\overline{(1-\zeta^{2k})}\,(z-1+\zeta^k)\big)=\operatorname{Im}\Big((1-e^{2\mathrm{i}\theta})\big(\tfrac{2\mathrm{i}}{\sqrt3}+e^{-\mathrm{i}\theta}\big)\Big)=2\sin\theta\Big(\tfrac{2}{\sqrt3}\sin\theta-1\Big).$$
Thus $(p_0,\dots,p_5)=(0,0,0,0,2\sqrt3,2\sqrt3)$. The sum is nonnegative while each term of (3) is nonpositive, so $c_4=c_5=0$ and every row of (3) is an equality. Hence $a_{j,j+1}=1$, $a_{jk}=0$ for $k=j+3,j+4,j+5$, and with $w_j=a_{j,j+2}\in[0,1]$,
$$6L=I-Q+\operatorname{diag}(w)(I-Q^2),\qquad w_jd_j=(z-1)v_j+v_{j+1}. \tag{4}$$

Now $d_j=A\zeta^j+B\zeta^{2j}$ with $A=(1-\zeta^2)c_1$, $B=(1-\zeta^4)c_2$ (modes $0$ and $3$ drop out since $1-\zeta^0=1-\zeta^6=0$). The six vertices are distinct, so $d_j\ne0$, and $A,B$ are not both zero. Expand $w_j=\sum_ku_k\zeta^{jk}$. Then $h:=u_0\ge0$ is the mean of the $w_j$, $u_{6-k}=\bar u_k$ because $w$ is real, and $|u_1|=\big|\tfrac16\sum_jw_j\zeta^{-j}\big|\le h$. Since $(z-1+\zeta^k)/(1-\zeta^{2k})$ equals $1/3$ for $k=1$ and $-1/3$ for $k=2$, comparing modes $1,2,4,5$ on both sides of the second identity in (4) gives
$$A(h-\tfrac13)+B\bar u_1=0,\qquad Au_1+B(h+\tfrac13)=0,\qquad Au_3+Bu_2=0,\qquad A\bar u_2+Bu_3=0. \tag{5}$$
If $A=0$, the second equation gives $B=0$, which is excluded; so $A\ne0$, and then $|B|(h+\frac13)=|A||u_1|\le|A|h$ gives $|B|<|A|$. The last two equations give $|u_3|=\frac{|B|}{|A|}|u_2|$ and $|u_2|=\frac{|B|}{|A|}|u_3|$, so $u_2=u_3=0$. The first two equations have the nonzero solution $(A,B)$, so their determinant vanishes: $h^2-\frac19-|u_1|^2=0$. With $\eta=u_1$ this is $w_j=h+2\operatorname{Re}(\eta\zeta^j)$, $h=\sqrt{1/9+|\eta|^2}$, the family (F).

Conversely, let $w$ be given by (F), so $u_2=u_3=0$ and $h^2=1/9+|\eta|^2$. The first two equations of (5) then have a nonzero solution $(A,B)$; set $c_1=A/(1-\zeta^2)$, $c_2=B/(1-\zeta^4)$ and $c_4=c_5=0$. The equations for modes 4 and 5 hold since $u_2=u_3=0$. The equations for modes 0 and 3 read $\bar\eta A=zc_0$ and $\eta B=(z-2)c_3$ and determine $c_0,c_3$ since $z\ne0$ and $z\ne2$; here $d_j$ does not involve $c_0,c_3$. The resulting nonzero $v$ satisfies (4), so every member of (F) has the eigenvalue $z/6$. This converse restates the verification of [1, p. 27]. $\square$

## 3.3 Five vertices: sign tables and the origin form (Lemmas 3 and 4)

Let the hull vertices be $0,\dots,4$ in clockwise order, indices of hull vertices taken modulo 5, and let $5$ be the remaining index; $v_5$ lies in the closed pentagon. Call the triangle with vertices $r-1,r,r+1$ the *ear* with center $r$ (Figure 1(b)).

*Generic position.* First let $v_5$ lie in the interior of the pentagon and on none of its five diagonals. The diagonal through $r-1$ and $r+1$ strictly separates the corner $r$ from the vertices $r+2$ and $r+3$. An ear with center $s\notin\{r-1,r,r+1\}$, that is $s=r\pm2$, lies in the closed half-plane of this diagonal not containing $r$ (its vertices are $r+1,r+2,r+3$ or $r+2,r+3,r-1$; the vertices $r\pm1$ lie on the diagonal and $r+2,r+3$ beyond it), while the ear with center $r$ lies in the other closed half-plane. Since $v_5$ is off the diagonal, it cannot lie in the ears with centers $r$ and $r\pm2$ at once. So the centers of the ears containing $v_5$ are pairwise adjacent, and as three centers in a 5-cycle cannot be pairwise adjacent, they form one of $\varnothing$, $\{c\}$, $\{c,c+1\}$. After a cyclic relabeling of the hull vertices (which keeps them clockwise) the set is
$$\varnothing,\qquad\{0\},\qquad\{0,1\}.$$

For each of these three *types* define $P(i,j,k)$, for distinct $i,j,k\in\{0,\dots,5\}$, to be true exactly when $[v_i-v_j,v_i-v_k]>0$. This is determined by the type, as follows. The sign is invariant under cyclic permutation of $(i,j,k)$. For three hull vertices it is negative exactly for a clockwise triple, that is, when $j$ comes before $k$ on the clockwise way from $i$. Otherwise move the index $5$ to the last place. For $j=i+1$ the sign of $(i,j,5)$ is negative, because $v_5$ is strictly inside, to the right of the directed side from $i$ to $i+1$. For $j=i+2$ it is positive exactly when $v_5$ lies on the same side of the diagonal $(i,i+2)$ as $i+1$, that is, when $i+1$ is an ear center containing $v_5$. For $j=i+3$ and $j=i+4$, exchange $i$ and $j$ (which reduces to the cases $i+2$ and $i+1$) and change the sign. This gives the three sign tables; `check_hermitian.py` implements exactly these rules, and `check_real.py` reads the same tables off three explicit configurations.

*Arbitrary position.* For any position of $v_5$ in the closed pentagon, including the diagonals, the sides and the vertices (so $v_5$ may equal another coordinate), choose generic points converging to $v_5$. Some type and some cyclic relabeling occur for infinitely many of them, and by continuity, along this subsequence, the actual signs satisfy the weak form: $[v_i-v_j,v_i-v_k]\ge0$ if $P(i,j,k)$ and $\le0$ otherwise. This proves the first part of Lemma 3.

*The forms $F_{ij}$.* Taking $[v_i-v_j,\cdot\,]$ of row $i$ of (1), the term $k=j$ vanishes. For $k$ with $P(i,j,k)$ the bracket $[v_i-v_j,v_i-v_k]$ is $\ge0$ and $a_{ik}\le1$, and for the other $k$ it is $\le0$ and $a_{ik}\ge0$. So
$$[v_i-v_j,zv_i]=\sum_ka_{ik}[v_i-v_j,v_i-v_k]\le\sum_{k\ne i,j:\,P(i,j,k)}[v_i-v_j,v_i-v_k],$$
which is $F_{ij}\le0$. A tied term (bracket zero) contributes zero whichever sign the table assigns it. $\square$

*Lemma 4.* Fix a hull vertex $j$. The two vertices next to $j$ contribute their squared side lengths to $\sum_{i=0}^4|v_i-v_j|^2$. For each of the two vertices two steps away, $|v_{j\pm2}-v_j|^2\le2(|v_{j\pm2}-v_{j\pm1}|^2+|v_{j\pm1}-v_j|^2)$. Collecting terms, the five sides around the pentagon, starting with the side from $j$ to $j+1$, appear with coefficients $3,2,0,2,3$, all at most three, so $\sum_{i=0}^4|v_i-v_j|^2\le3D$. The function $u\mapsto\sum_{i=0}^4|v_i-u|^2$ is convex, so its maximum over the pentagon is attained at a vertex. Zero lies in the pentagon by Lemma 1, hence $F_*=\sum_{i=0}^4|v_i|^2-3D\le0$. $\square$

## 3.4 The split and the certificate (Lemmas 5 and 6)

*Lemma 5.* We have $X^2+Y^2+3Z^2=(|U|^2-|V|^2)^2+4|\bar UV|^2=S^2$. If $|X|<4S/7$, $|Y|<4S/7$ and $|Z|<S/3$ held at once, then $S>0$ and $S^2=X^2+Y^2+3Z^2<(\frac{32}{49}+\frac13)S^2=\frac{145}{147}S^2$, a contradiction. (If $S=0$ then $|X|\ge4S/7$ holds trivially.) Each of the three alternatives makes one of the six listed forms nonpositive: $X\ge4S/7$ gives $4S-7X\le0$, $X\le-4S/7$ gives $4S+7X\le0$, and similarly for $Y$ and $Z$. $\square$

*The certificate.* All forms used are Hermitian quadratic forms in $v\in\mathbb{C}^6$: $[a,b]$ with $a,b$ complex linear in $v$ is $v^*\frac{r^*s-s^*r}{2\mathrm{i}}v$ if $a=rv$, $b=sv$; $|U|^2$ and $\operatorname{Re}(\bar UV)$, $\operatorname{Im}(\bar UV)$ are of the same kind. A Hermitian form is positive definite exactly when the corresponding real quadratic form on $\mathbb{R}^{12}$ is.

The file `certificate.json` is a list of three trees, for the types $\varnothing$, $\{0\}$, $\{0,1\}$ in this order. At the root the available forms are the 30 forms $F_{ij}$ in lexicographic order of $(i,j)$, followed by $F_*$. An inner node has an entry `coeffs` $=[A,B]$ of two $2\times6$ integer arrays: row 0 of $A+\mathrm{i}\sqrt3B$ applied to $v$ gives $U$ and row 1 gives $V$. It has six children, in the order $2(4S+7X)$, $2(4S-7X)$, $2(4S+7Y)$, $2(4S-7Y)$, $2(S+3Z)$, $2(S-3Z)$; each child appends its form to the forms of its ancestors. A leaf has an entry `weights`, one nonnegative integer per available form ($31$ plus the depth). Lemma 6 asserts that at every leaf the weighted sum of the available forms is positive definite; Section 4 describes the two exact checks, and Table 3 gives the counts.

: The certificate. Minors are leading principal minors, all positive.

| Sign type (ear centers of a generic $v_5$) | Splits | Leaves | Real $12\times12$ minors | Hermitian $6\times6$ minors |
|---|---:|---:|---:|---:|
| none | 0 | 1 | 12 | 6 |
| $\{0\}$ | 0 | 1 | 12 | 6 |
| $\{0,1\}$ | 5 | 26 | 312 | 156 |
| total | 5 | 28 | 336 | 168 |

*Five vertices are impossible.* Suppose the hull of an eigenvector $v$ had five vertices. Relabel as in Lemma 3 and take the tree of the resulting type. At the root all available forms are nonpositive at $v$ (Lemmas 3 and 4). At each split, at least one child's form is nonpositive at $v$ (Lemma 5); follow such a child. This reaches a leaf at which every available form is nonpositive at $v$, so the weighted sum is nonpositive at $v\ne0$. That contradicts positive definiteness (Lemma 6). $\square$

## 3.5 Proof of Theorem 1

By Lemma 1 the hull of an eigenvector has five or six vertices, and five is impossible by Section 3.4. With six vertices, Lemma 2 shows that after a simultaneous permutation the matrix is a member of (F), and that every member of (F) has the eigenvalue $z/6$. This proves the classification.

For the boundary, $z/6\in\Lambda_6$ (take the circulant, $\eta=0$). Suppose $tz/6\in\Lambda_6$ for some real $t>1$, realized by $L'$. Then $L'/t$ has zero row sums, off-diagonal entries in $[-1/(6t),0]\subset[-1/6,0]$ and the eigenvalue $z/6$, so it is a member of (F) after relabeling. But members of (F) have entries $a_{j,j+1}=1$, while all edge weights of $L'/t$ are at most $1/t<1$. Hence $tz/6\notin\Lambda_6$ for every $t>1$; these points converge to $z/6$ as $t\to1$, so $z/6\in\partial\Lambda_6$. $\square$

# 4. Verification

The archive's `verify/` folder holds `certificate.json` (3,583 bytes) and three programs (Python 3.10 or later, standard library only). The two checkers use exact integer arithmetic only. Run in `verify/`; total time under ten seconds on an Apple Silicon Mac (single thread each; exact wall times are in `logs/`).

| Command | Last line of output |
|:-----------------|:-------------------------------------|
| `python3 check_real.py` | REAL OK: leaves per order type (no ear, one ear, two adjacent ears) = 1, 1, 26; 336 leading minors of 12x12 integer matrices, all positive |
| `python3 check_hermitian.py` | HERMITIAN OK: (leaves, six-way splits) per order type = (1, 0), (1, 0), (26, 5); 168 leading minors in Z[sqrt(-3)], all real and positive; scaled Fourier values 12p_k/sqrt3 = (0,0,0,0,24,24) |
| `python3 stress.py` | STRESS OK: both programs give the same form at all 28 leaves (2744 evaluations at 638 distinct vectors), rational LDL positive; 12000 generic and 150 tied placements match the sign rules; origin estimate on 1694 pentagons; covering on 20000 pairs; 15 exact family members, 45 perturbations rejected; 9 corruptions each rejected by both programs (18 rejections); 3 -O refusals |

**`check_real.py`** writes $v_j=x_j+\mathrm{i}\sqrt3\,y_j$ with real $x,y$. It rebuilds the three sign tables from three explicit integer configurations of six points, after checking that each is clockwise, that point $5$ is interior and off the diagonals, and that its ear centers are $\varnothing$, $\{0\}$, $\{0,1\}$. For each leaf it evaluates the weighted sum $f$ at $2e_i$ and $e_i+e_j$ in the twelve real coordinates, forms four times the Gram matrix (diagonal $f(2e_i)$, off-diagonal $(4f(e_i+e_j)-f(2e_i)-f(2e_j))/2$, with the division checked exact), and computes all twelve leading principal minors by fraction-free elimination with every division checked exact.

**`check_hermitian.py`** builds three times the Hermitian $6\times6$ matrix of each weighted sum with entries in $\mathbb{Z}[\sqrt{-3}]$, using the cyclic sign rules of Section 3.3 rather than coordinates, and computes its six leading principal minors by the permutation expansion; each must be real and positive. It also checks the Fourier values of Section 3.2, printed as $12p_k/\sqrt3=(0,0,0,0,24,24)$, and the ratios $\pm1/3$. Neither program uses floating point. Both require all six children at every split, and positive leading minors give positive definiteness by Sylvester's criterion.

**`stress.py`** checks that the two programs produce the same quadratic form at all 28 leaves (2,744 evaluations at 638 distinct vectors: at each leaf the 78 vectors $2e_i$, $e_i+e_j$ and 20 random integer vectors) and tests positive definiteness a third way, by exact $LDL^{\mathsf T}$ elimination over the rationals. It compares the sign rules with the actual orientations for 12,000 random interior placements of $v_5$ in three pentagons, and checks the weak signs at 150 tied placements (vertices, points on sides and diagonals, diagonal crossings). It tests the estimate of Lemma 4 on 1,694 configurations and the covering of Lemma 5 on 20,000 pairs. Over $\mathbb{Q}(\sqrt{-3})$ it finds 15 members of (F) with rational $h$ and checks exactly that $\det(zI-6L)=0$ for each, and that $\det(zI-6L)\ne0$ after each of three perturbations (raising all $w_j$ by $1/50$, lowering one cycle weight to $49/50$, adding a chord of weight $1/50$ from $2$ to $5$): 45 perturbations rejected. It checks the four-chord member $(1,2,2,1,0,0)/\sqrt6$ in floating point only (a sanity check, not part of the proof). It confirms that nine corruptions are each rejected by both checkers, 18 rejections in all: the leaf of the first tree reduced to the origin form alone, a dropped child, two swapped children, zeroed split forms, a negative weight, a missing weight, the origin form removed from every leaf, and two trees checked against the wrong sign table. It also confirms that all three programs refuse to run under `python3 -O`. Apart from the one floating-point sanity check, `stress.py` uses exact integer and rational arithmetic.

**What the programs check.** They check Lemma 6 completely, in exact arithmetic, and test (but do not prove) the finite geometric facts of Lemmas 3 to 5. Lemmas 1 to 5 and Theorem 1 are proved on paper above. `certificate.json` stores the tree and the integer weights; all forms, matrices and minors are recomputed. The certificate was found by a semidefinite feasibility search with rounding (`search/find_certificate.py`, which needs numpy, scipy and clarabel); its output is trusted only through the two checkers.

# 5. Scope and limits

- The theorem concerns the single point $z/6$ for order six. The rest of $\partial\Lambda_6$, other orders, and the continuation question of [1, p. 27] are not addressed.
- Lemmas 1 to 5 and Theorem 1 are proved on paper and were checked by AI referees, not peer reviewed and not formalised. Lemma 6 rests on the two exact programs.
- The manuscript [4] of Manjunath was not read; it is cited as in [1]. Of [5] only the abstract was read, and of [2] and [3] only the statements quoted in [1]. Of [6] we read Theorem 7 (p. 4) and Section 7 (pp. 7–9).
- Numerical libraries were used to find the certificate and to draw Figure 1(a); neither is used in the proof.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] P. Chebotarev and H. Manjunath, The eigenvalue region of standardized Laplacians of order five and its boundary realizations, arXiv:2612.39068v1 (23 December 2026).

[2] R. Agaev and P. Chebotarev, On the spectra of nonsymmetric Laplacian matrices, Linear Algebra Appl. 399 (2005), 157–168, doi:10.1016/j.laa.2004.09.003. Cited as in [1].

[3] P. Chebotarev, Digraph Laplacian spectra: The 2005 polygon conjecture fails for all orders above four, arXiv:2610.14100v4 (2026). Cited as in [1].

[4] H. Manjunath, A Karpelevič-type analysis of the boundary of the eigenvalue region of standardized Laplacians, unpublished manuscript, version 4, 15 December 2026. Cited as in [1]; not read.

[5] R. Li and J. Ji, The Second-Order Threshold for Standardized Laplacian Eigenvalues, Zenodo (2026), doi:10.5281/zenodo.24073838. Abstract only.

[6] P. Chebotarev, How the eigenvalue region of standardized Laplacians leaves the 2005 polygon, arXiv:2611.02249v1 (2026).
