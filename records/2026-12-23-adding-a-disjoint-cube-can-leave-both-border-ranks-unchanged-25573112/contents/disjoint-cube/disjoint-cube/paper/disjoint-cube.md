---
title: "Adding a disjoint cube can leave both border ranks unchanged (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "14 December 2026 · DOI 10.5281/zenodo.25573112 · Preprint, not peer reviewed"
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
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\Z}{\mathbb Z}
 - \newcommand{\br}{\underline{\mathrm R}}
 - \newcommand{\bs}{\underline{\mathrm R}_{\mathrm s}}
 - \newcommand{\rk}{\mathrm R}
 - \newcommand{\srk}{\mathrm R_{\mathrm s}}
 - \newcommand{\Span}{\operatorname{span}}
 - \newcommand{\im}{\operatorname{im}}
 - \newcommand{\diag}{\operatorname{diag}}
 - \newcommand{\one}{\mathbf 1}
 - \newcommand{\Sym}{\operatorname{Sym}}
 - \newcommand{\bk}{\mathcal K}
 - \newcommand{\cD}{\mathcal D}
 - \newcommand{\cU}{\mathcal U}
 - \newcommand{\cR}{\mathcal R}
---

## Abstract

A cubic $F$ in $28$ variables can have ordinary and symmetric border rank $29$ and keep both ranks on adding the cube of a new variable. We give a zero-one symmetric tensor over $\C$ and a different construction that works simultaneously over $\R$ and $\C$. Unlike the summands of border ranks six and two in the example of Schönhage, one summand here has border rank one. Strict subadditivity holds with every nonzero partner of the appropriate kind. For $k$ positive copies the two border ranks are $28k+1$, whereas ordinary and symmetric rank are $63k$. The upper bound comes from vanishing moments. For the lower bound, a shorter approximation would omit a point from a finite set of squares. Its mixed entries then force a linear map that the remaining points exclude. Lean 4 checks the complex example and its partner inequalities. The real construction uses exact calculations with a polynomial of degree $16$. The formula for copies without a partner is proved on paper.

## 1. The question

Write $\br$ for border rank and $\bs$ for symmetric border rank, also called border Waring rank for forms. We work over $\R$ or $\C$ in finite dimensions with the ordinary topology on the entries. The first rank is the least number of products $a\otimes b\otimes c$ whose sums can approximate a tensor arbitrarily closely. The second uses only cubes $a^{\otimes3}$ and applies to symmetric tensors. Scalar weights can be absorbed by taking cube roots in either field. Removing approximation gives ordinary rank $\rk$ and symmetric rank $\srk$. All direct sums place the two tensors on disjoint spaces in each factor.

Buczyński, Postinghel and Rupniewski [1, Problem 2] attribute to Landsberg the question whether adjoining a nonzero summand on three one-dimensional complex spaces always increases border rank over $\C$. Projection and subadditivity leave just two possibilities, an increase by one or no increase. Schönhage [3], as discussed in [1, §1], gave summands of border ranks six and two with joint border rank seven. The construction reviewed in [4, §2.4] has ranks $(a+1)(b+1)$ and $ab$, with joint rank one above the former, all in border rank. For small complex formats [1, Theorem 1.4] gives additivity if every dimension of the entire sum is at most four.

A companion paper [7, Theorem 1] gives a negative answer over $\C$ in format $27\times12\times12$ with symmetry in the last two factors. The present example is symmetric in all three factors. It also gives a negative answer for symmetric border rank. In both problems we allow a summand that is just a cube. Over $\C$ the ordinary border rank result includes an arbitrary nonzero Hankel partner of order three, as in Li's question [2, Open Problem 11.1]. His complex additivity theorem for pairs of Hankel tensors [2, Theorem 2.4] has a hypothesis on both summands.

Our approach to constructing a direct sum by degeneration is related to [6, Theorem 17]. Here we use a common vector in all three slots of each term, with two different powers of the parameter. In the lower bound we use the classical passage from a tensor to its slices [5, Theorem 2.5]. The slices in the present argument contain rectangular blocks linking the two coordinate spaces. This requires a different obstruction from the one in [7]. Section 8 adapts the counting of limiting points in [7, §7] and proves an estimate for the linked blocks at different scales. For ordinary rank we use substitution as in Shitov [8, Lemma 5] and Lovitz [9, Lemma 3.4]. We include direct proofs of all the needed rank arguments.

Searches on 14 and 23 December 2026 included arXiv, Zenodo, GitHub and the web. We searched for symmetric border rank, Waring rank in disjoint variables, rank-one summands and real direct sums. OpenAlex supplied individual records but rate limited the initial citation queries. We make no claim of priority.

Figure 1 shows the set $B$ and the coordinate blocks of the tensor in (1) defined in Section 2. Table 1 places the results next to the direct-sum results cited above.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact structure of the complex example of Theorem 1. Left: $G=\Z/29\Z$ splits into $H=B+B$ ($21$ residues, open circles; the dots mark $B\subset H$), the $7$ residues $-B$ (shaded) and $0$ (square). Right: the three kinds of first-slot slices of $F+s^3$ on the $29$ coordinates ordered as $x$, $z$, $s$. A slice at $z_h$ lies in the $7\times7$ block of the letters; a slice at $x_a$ lies in the two rectangular blocks linking letters and $z$ variables; the slice at $s$ is a single entry (circled). Drawn from $B$ and formula (1) by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

| Source | Field | Summands | Border rank of the sum |
|:-------------|:------|:----------------|:--------------|
| Schönhage [3], as discussed in [1, §1] and [4, §2.4] | $\C$ | border ranks $(a+1)(b+1)$ and $ab$; smallest case $6$ and $2$ | one above the former; smallest case $7$ |
| Buczyński–Postinghel–Rupniewski [1, Theorem 1.4] | $\C$ | every dimension of the whole sum at most four | additive |
| Li [2, Theorem 2.4] | $\C$ | two Hankel tensors, with a hypothesis on both | additive |
| Companion [7, Theorem 1] | $\C$ | $27\times12\times12$, symmetric in two factors; one product | $28$, unchanged |
| Theorem 1 | $\C$ | zero-one symmetric cubic $F$ in $28$ variables; one cube $s^3$ | $\br=\bs=29$, unchanged |
| Theorem 2 | $\R$ and $\C$ | real cubic in $28$ variables; one cube $s^3$ | $\br=\bs=29$, unchanged |
| Corollary 3 | as in Theorems 1, 2 | $k$ copies of $F$; any nonzero $S$ | at most $28k+\br(S)<k\br(F)+\br(S)$ |
| Theorem 4, Proposition 5 | as in Theorems 1, 2 | $k$ copies of $F$, no partner | $\br=\bs=28k+1$; ranks $\rk=\srk=63k$ |

Table: Direct sums in order three. The first three rows are the cited results; the companion row is the author's earlier example; the last four rows are proved here. "Unchanged" means that the border rank of the sum equals that of the larger summand.

## 2. Results

All coordinates of the following tensor are given by one addition table. In $G=\Z/29\Z$ put
$$
 B=\{1,7,16,20,23,24,25\},\qquad H=B+B=G\mathbin{\backslash}(\{0\}\cup(-B)).
$$
In particular $B\subset H$ and $|H|=21$. Use separate coordinate spaces for $B$ and $H$. The entry at two indices $a,b$ from $B$ and one index $h$ from $H$, in any order, is one if $a+b=h$ and zero otherwise. Every other entry is zero. In polynomial notation the tensor is
$$
 F=3\sum_{a,b\in B}x_a x_b z_{a+b}.
 \tag{1}
$$
The sum uses ordered pairs. Let $s$ denote a new variable.

**Theorem 1.** Over $\C$ the zero-one symmetric tensor in (1) satisfies
$$
 \br(F)=\bs(F)=\br(F+s^3)=\bs(F+s^3)=29.
 \tag{2}
$$

**Theorem 2.** There is a real cubic in $28$ variables satisfying (2) both over $\R$ and after complexification. The real construction is given in Section 7.

The two examples come from the same criterion. We give both because (1) is short, and its Fourier formula uses complex numbers. In fact it cannot give (2) over the reals, as shown in Section 6.

**Corollary 3.** Use either example over a field specified in its theorem. Let $S$ be any nonzero three-tensor over this field. For $k\ge1$ we have
$$
 \br(F^{\oplus k}\oplus S)\le 28k+\br(S)< k\br(F)+\br(S).
 \tag{3}
$$
If $S$ is symmetric the same inequalities hold with $\bs$ throughout. In each case the first inequality is an equality when the first flattening of $S$ has rank equal to the border rank in use. In particular, adjoining $q\ge1$ separate cubes in new variables to $k$ copies gives both border ranks $28k+q$. The two border ranks of $F^{\oplus k}$, divided by $k$, tend to $28$.

*Proof from (2).* Take an approximation to $S$ by sums of $\br(S)$ products. In each sum pair one product with $F$. Separate linear maps on the factors send the added cube in (2) to that product. For a sum of cubes in the symmetric case, use the same map in all three factors. This gives the first inequality at $k=1$ by closedness of the set with the stated rank bound. Individual terms of the approximation can have unbounded norms. Iterate with a nonzero partner and use (2) for strictness.

The rank of the first flattening is the dimension of the space spanned by the slices in the first slot. It is additive on direct sums and bounds either border rank from below by closedness of matrix rank at most a given integer. In both examples it equals $28$ by Lemma 6 below. This gives the equalities. Taking $q=1$ and projecting away the cube gives the normalized limits. $\square$

**Theorem 4.** For either construction and the same fields,
$$
 \br(F^{\oplus k})=\bs(F^{\oplus k})=28k+1
 \qquad(k\ge1).
 \tag{4}
$$
Over $\C$ this holds also for a mixture of $k$ blocks of the two kinds.

**Proposition 5.** Let $T$ be any of the sums of $k$ blocks in Theorem 4. Then
$$
 \rk(T)=\srk(T)=63k,\qquad
 \rk(T\oplus S)=63k+\rk(S)
$$
for every three-tensor $S$ over the same field.

We will prove Proposition 5 directly after the construction. Theorem 4 needs additional work beyond the two limits in Corollary 3. It is not enough to apply a lower bound separately at each copy, since approximating products can mix the copies.

## 3. A set of points and its moments

Take a space $V$ of dimension $v\ge4$. Let $p_1,\ldots,p_r$ span $V$ and represent distinct projective points. Use nonzero weights $\omega_i$ satisfying
$$
 \sum_i\omega_i=1,\qquad
 \sum_i\omega_i p_i^j=0\quad (j=1,2,3).
 \tag{5}
$$
Powers of vectors denote tensor powers. Let
$$
 \bk=\Span\{p_i^2\}\subset\Sym^2 V,\quad
 h=\dim\bk=r-v-1,\quad
 \binom{v+1}{2}-h<2v-3.
 \tag{6}
$$
We require two further conditions over $\C$, passing to the complexification when the data are real.

* The only projective squares in $\bk$ are those of the given points.
* At each of them the tangent space of the affine cone of squares meets $\bk$ just in the scaling line. Equivalently, for each label $p$, if $p\otimes u+u\otimes p$ lies in $\bk$ then $u$ is proportional to $p$.

In our examples $v=7$, $h=21$ and $r=29$. We retain letters to display the roles of these dimensions. With $M_1,\ldots,M_h$ any basis of $\bk$, and $z_1,\ldots,z_h$ a basis of another space $Z$, define
$$
 F=\sum_{j=1}^h \operatorname{place}(z_j,M_j)\in\Sym^3(V\oplus Z),
 \tag{7}
$$
where each term sums the three placements of $z_j$ against $M_j$. Changing the basis of $\bk$ amounts to an invertible transformation on $Z$.

**Lemma 6.** Under these hypotheses the first flattenings of $F$ and $F+s^3$ have ranks $r-1$ and $r$. The two symmetric border ranks are at most $r$. The slice space of $F$ has exactly $r$ projective rank-one matrices, with no projective tangent directions in that space.

*Proof.* Choose $q_i\in Z$ with $\sum_i\omega_i p_i^2\otimes q_i=\sum_j M_j\otimes z_j$, possible by spanning. Direct expansion gives
$$
  t^{-3}\sum_i \omega_i (p_i+t s+t^3 q_i)^3
       \longrightarrow F+s^3 .
 \tag{8}
$$
The three negative powers vanish by (5). The only terms of weight three are the three placements and the added cube. Project away $s$ for the smaller tensor.

In the order $V,Z$ the slice space is
$$
 W=\left\{\begin{pmatrix} M & D(x)\\ D(x)^t&0\end{pmatrix}:
 M\in\bk,\ x\in V^*\right\},\quad D(x)=[\,M_jx\,]_{j=1}^h .
 \tag{9}
$$
For nonzero $x$, the image of $D(x)$ contains all $x(p_i)p_i$. At least two are nonzero by spanning and (5), so $D(x)$ has rank at least two. The flattening ranks follow. A symmetric matrix of rank one is proportional to a square and must lie in the first block by (9). Its classification is therefore one of our hypotheses.

The tangent space to the full rank-one cone at $p^2$ consists of $p\otimes u+w\otimes p$. In $W$ each mixed block of such a tangent has rank at most one, so is zero. Symmetry in the first block then puts this tangent in the tangent space to the squares, and the second hypothesis gives the claim. $\square$

*Proof of Proposition 5.* Choose a basis of $\bk$ among the squares $p_i^2$. Each corresponding polynomial $3p_i^2 z_j$ is a sum of three weighted cubes since
$$
 6p_i^2 z_j=(p_i+z_j)^3-(p_i-z_j)^3-2z_j^3 .
$$
This gives $3hk$ as an upper bound on both ranks without the partner.

Over $\C$ the ordinary rank formula is a direct specialization of [8, Lemma 5]. Adjoin the independent squares in each slot to $S$ padded with zeros. Every permitted modification projects to $S$, and zero modification attains $\rk(S)$. For completeness the following argument works over both fields. Start with any exact expression in products for $T\oplus S$. The first factors project onto a spanning family in the sum of the $k$ spaces $Z$ because the first-mode $Z$-slices are independent. Select $hk$ products whose first factors project to a basis. Project the whole first space along those factors onto the sum of the $V$ spaces and the first space of $S$. This kills the selected products. Since each changed term of (7) has its other two indices in $V$, the $Z$-slices in the second and third modes are still unchanged. Perform the same operation in the second and then in the third mode, each time eliminating at least $hk$ further products. Projecting the remainder to the partner spaces gives $S$, because every term originating in (7) still has its two $V$ factors. Thus at least $3hk+\rk(S)$ products were needed. Concatenating the upper bounds and using $3h=63$ proves the assertions. $\square$

## 4. Deleting one point

For the rest of the lower bound work over $\C$. A complex lower bound applies over $\R$. Let $I$ be the set of all labels except one, and write $p$ for the omitted vector. Let $C$ be the span of the coordinate rows of the $p_i$ on $I$, and $J$ the span of their pointwise products. Write $\cD=J^\perp$ under the bilinear pairing on $\C^I$ without conjugation. Define
$$
 \cU(f)(d)=\sum_{i\in I}d_i f_i p_i
 \quad(f\in\C^I,\ d\in\cD).
 \tag{10}
$$

**Lemma 7.** We have $\dim C=v$, $\dim J=h$, $C\subset J$, $1\notin J$, and $\ker\cU=C+\C1$. Every coordinate occurs in the support of some element of $\cD$. Suppose $A:\cD\to V^*$ is linear and
$$
 (d\mapsto M A(d))\in\im\cU
 \qquad\text{for every } M\in\bk'
 \tag{11}
$$
on a subspace $\bk'\subset\bk$ of codimension at most one. Then $A=0$. All these statements also hold when $I$ consists of all $r$ labels.

*Proof.* First take all labels and denote the two row spaces by $C_*,J_*$. They have dimensions $v,h$. Under the weighted bilinear pairing with weights $\omega_i$, the space $J_*$ annihilates $1,C_*$ by (5), and the constant is independent of $C_*$ by the mean. Consequently $J_*$ is the entire weighted annihilator of $\C1+C_*$ by (6). This gives $C_*\subset J_*$, again by (5). It also gives a well-defined linear map
$$
 \rho:\bk\to V,\qquad \rho(p_i^2)=p_i,
$$
since each coordinate row of the points is a linear combination of the rows of the squares. The space $\C1+C_*$ contains no point mass since every $p_i^2$ is nonzero. Nor does $J_*$, by its pairing with $1$.

Deletion preserves the dimensions of $C_*,J_*$. On the remaining labels the constant still lies outside $J$. In fact if a function in $J_*$ were one off the missing label, pairing with $C_*$ would force its value to be one there as well, contradicting its weighted sum. In the deleted case we can identify $\cD$ with $V^*$ by
$$
 d_i(x)=\omega_i x(p_i-p).
 \tag{12}
$$
Indeed these weights annihilate $J$ by (5), the differences span $V$ by the weighted mean and spanning, and $\dim\cD=v$. This proves the support assertion. On all labels the annihilator consists of the arrays $\omega_i(x(p_i)+c)$ for $x\in V^*,c\in\C$.

Identify linear maps $V^*\to V$ with matrices, putting the input index first. In (12) the image of (10) is
$$
 \cR=\{M-p\otimes\rho(M):M\in\bk\}.
 \tag{13}
$$
Indeed its generators are nonzero multiples of $(p_i-p)\otimes p_i$. The map in (13) has kernel $\C p^2$ since $M$ is symmetric. The same observation gives $\cR\cap (p\otimes V)=0$. On the full set the image instead consists of the pairs $(M,\rho(M))$. The two ranks of (10) are therefore $h-1$ upon deletion and $h$ without deletion. Its kernel contains $C+\C1$ by the multiplication rule and $C\subset J$. The dimensions give equality.

### Excluding a nonzero map

In the deleted case write $A$ under (12) as the transpose of $L:V\to V$. Then (11) says that $(L\otimes1)\bk'\subset\cR$. Let $\pi:V\to V/\C p$ be the quotient. Projecting both legs and alternating kills $\cR$. Hence the vectors
$$
 \pi Lp_i\wedge\pi p_i
 \tag{14}
$$
over **all** labels span at most a line. If one is nonzero, all the nonzero ones have the same two-dimensional support. Thus the corresponding $p_i$, together with $p$, lie in a subspace of dimension at most three.

The given projective points are the common zeros of the quadrics annihilating $\bk$. There are at most two on any projective line, since three would force the whole line. There are at most four in any projective plane. Indeed five with no three collinear impose five independent conditions on conics, by separating each point from the others with a product of two lines. At most one independent conic could then vanish at all five, giving infinitely many common zeros on the plane. It follows that (14) is supported on at most three labels besides $p$, where it is zero. Each coordinate of (14) belongs to $J_*$. Its weighted pairing with $C_*$ vanishes, impossible for a nonzero function on at most three linearly independent points. Thus (14) vanishes everywhere.

For $p_i\ne p$ write $Lp_i=\lambda_i p_i+\mu_i p$. The class of $Lp_i\otimes p_i$ modulo $\cR$ is represented by $(\lambda_i+\mu_i)p\otimes p_i$. The classes span at most a line by (11), and $p\otimes V$ injects into the quotient. Hence at most one class besides that of the omitted label is nonzero. All class coordinates belong to $J_*$, so the same support argument kills all classes, including the omitted one. In particular
$$
 Lp\otimes p=M-p\otimes\rho(M)
$$
for some $M\in\bk$. Thus $M$ is a symmetric tangent at $p^2$, so is proportional to $p^2$. This gives $Lp=0$ and $\mu_i=-\lambda_i$.

The vectors $p_i-p$ span $V$ and are eigenvectors of $L$. If $L\ne0$, let $E$ be a nonzero-eigenvalue eigenspace of dimension $e$, and $U$ the sum of the others. We have $p\in U$ and every point belongs to $U$ or to $p+E$. If $U=\C p$, no other label belongs to $U$, so all points lie in $p+E$, contradicting the weighted mean in (5). Otherwise $1\le e\le v-2$. The image of $\bk$ in $\Sym^2(V/\C p)$ has dimension $h-1$, since the kernel consists of tangents and is the scaling line. The image has zero cross terms between $E$ and $U/\C p$. Therefore
$$
 \binom{v+1}{2}-h\ \ge\ v-1+e(v-1-e)\ \ge\ 2v-3,
$$
contradicting (6). This proves (11) forces $A=0$.

For the full set, restrict (11) to $d$ vanishing at a specified label. This gives exactly the deleted calculation at that label. Two different such hyperplanes span the full annihilator by its formula above. Hence $A=0$ also on the full set. $\square$

## 5. A limit of product bases

**Lemma 8.** For any configuration satisfying the hypotheses of Section 3, (7) and its enlargement by $s^3$ have both border ranks equal to $r$.

*Proof.* By Lemma 6 only the ordinary lower bound for (7) remains. Suppose sums of $r-1$ products converge to $F$. The $r-1$ first-mode slices remain independent sufficiently far along the sequence by a nonzero minor. Thus their spans $W_\nu$ tend to $W$, with the $r-1$ products from the last two slots forming bases of $W_\nu$. In particular every limit of a convergent sequence of elements of $W_\nu$ belongs to $W$.

Take projective limits of these products along a subsequence. All lie among the $r$ points in Lemma 6. No two coincide. Indeed, normalize both products at a shared nonzero entry and divide their difference by its norm. A subsequential limit is nonzero with zero at the normalizing entry. It belongs to $W$ and to the rank-one tangent space, the latter by taking the differences of the two-by-two minor equations. This contradicts Lemma 6. We therefore have precisely the situation of Section 4 with one point omitted.

Rescale the factors to have respective limits $p_i,p_i$ in the old space $V$ and zero in the new space $Z$. This is possible by using a nonzero old entry as a chart. Write $a_i,b_i$ for their old components and $u_i,w_i$ for their new ones, suppressing $\nu$ on these vectors. Choose $h$ entries of the old square block that are coordinates on $\bk$. The corresponding products of rows on $I$ form a basis of $J$ in the limit. By an invertible minor, lift $d\in\cD$ linearly to $d_\nu\to d$ making these same $h$ entries zero in
$$
 P_\nu(d)=\sum_{i\in I}d_{\nu,i}(a_i+u_i)\otimes(b_i+w_i).
$$
For example correct the weights in the $h$ columns of a nonsingular minor, without changing the others. The maps lifting $d$ are injective for large $\nu$, so $\delta_\nu=\|P_\nu\|$ is positive by independence. Use any fixed Euclidean norms. Take a subsequential limit of $P_\nu/\delta_\nu$. It is a map of norm one into $W$ with zero selected entries. By (9) its entire old square block vanishes and its upper right block is $D(A d)$ for a nonzero linear map $A:\cD\to V^*$.

Define
$$
 \cU_\nu(f)(d)=\sum_{i\in I}d_{\nu,i}f_i a_i .
$$
These operators tend to $\cU$. On each of the $v$ moving old rows of the $b_i$ their values are $o(\delta_\nu)$, by the old square block. On the $h$ moving rows of the $w_i$ divided by $\delta_\nu$ their values converge to $d\mapsto M_j A(d)$.

Choose a fixed complement to $C$ in $\C^I$ and project onto it along the moving old rows of the $b_i$. The projections and the coefficients of the subtracted rows remain bounded as operators, since the rows in the limit are independent. Apply these projections inside $\cU_\nu$ to the coordinate vectors and the $h$ rescaled new rows. The subtracted coefficients have orders $O(1)$ and $O(1/\delta_\nu)$ respectively, so all output limits are unchanged. The complement has dimension $h$. Closedness of matrix rank at most $h$ gives
$$
 \dim(\im\cU+\{d\mapsto M A(d):M\in\bk\})\le h.
$$
Since $\dim\im\cU=h-1$, condition (11) holds. Lemma 7 contradicts $A\ne0$. This argument imposes no relative rate of convergence on any two rows. $\square$

## 6. The cyclic cubic

**Lemma 9.** The cubic (1) arises from the hypotheses of Section 3 over $\C$.

*Proof.* Index the points by $i\in G$, and put
$$
 \zeta=\exp(2\pi\mathrm i/29),\quad
 p_i=(\zeta^{ai})_{a\in B},\quad \omega_i=1/29,\quad
 M_h=[\one_{a+b=h}]_{a,b\in B}.
$$
Here we use $h$ as a frequency index. Distinct characters are independent and the ratios of coordinates 24 and 25 distinguish all labels. Since $0$ lies in none of $B,B+B,B+B+B$, character orthogonality gives (5). The expansion $p_i^2=\sum_{h\in H}\zeta^{hi}M_h$ and Fourier inversion give (6) with $\bk=\Span\{M_h\}$. Indeed the $21$ nonempty masks have disjoint supports. We can take $q_i=(\zeta^{-hi})_{h\in H}$ in (8).

For a square $w^2$ in $\bk$, the following equalities come from the repeated sums.
$$
 \begin{aligned}
 w_1^2&=w_7w_{24},& w_{23}^2&=w_1w_{16},& w_{25}^2&=w_1w_{20},\\
 w_7^2&=w_{20}w_{23},& w_{16}^2&=w_7w_{25},& w_{20}^2&=w_{16}w_{24},\\
 w_{24}^2&=w_{23}w_{25}.&&&&
 \end{aligned}
 \tag{15}
$$
Each one is $w_a^2=w_{7a}w_{24a}$. Multiplication by seven cycles through $B$, so a nonzero solution has full support. Set $w_1=1$. In the six variables with indices $7,16,20,23,24,25$ the first six equations have exponent matrix
$$
 \begin{pmatrix}
 -1&0&0&0&-1&0\\
 0&-1&0&2&0&0\\
 0&0&-1&0&0&2\\
 2&0&-1&-1&0&0\\
 -1&2&0&0&0&-1\\
 0&-1&2&0&-1&0
 \end{pmatrix}.
$$
Its absolute determinant is $29$. In the torus each equation says that the Laurent monomial with the indicated exponents is one. Unimodular changes of variables and equations reduce the matrix to Smith normal form, giving exactly $29$ solutions. All are simple, also seen by differentiating in logarithmic coordinates. The projective $p_i$ already supply them and satisfy the last equation too. This gives both square conditions. $\square$

Lemmas 8 and 9 prove Theorem 1. The number of real points explains a field restriction here. Complex conjugation exchanges labels $i$ and $-i$, so the only real projective rank-one matrix in $W$ is at $i=0$. In the slice space for $F+s^3$ there is just one more, the added square. Both have only scaling as tangent intersection, since cross-block entries of tangents must vanish. A real approximation by $29$ products for the enlarged tensor would have to give $29$ distinct such points by the argument in Lemma 8. Thus the real ordinary border rank of the enlargement is strictly larger than $29$.

## 7. A real configuration

The real construction uses two sets of fifteen vectors with equal sums of cubes. We begin with the sets coincident. We find a real point where the linearization loses one rank, and then separate the pairs while keeping exact equality of sums.

### Data and finite calculations

In dimension eight, take the following rows in order as $u_0,\ldots,u_{13},a,b$, and let $u_{14}=a+t b$.

\begingroup\small

     1  0  0  0  0  0  0  0
     1  6  6 -7 -6 -6 -2  6
     1 -5  4  5  3  6 -3 -3
     1  2 -4  2 -7  2  3 -5
     1 -1  3 -1  5  4  6  1
     1 -2  1  7  0  1 -3  7
     1 -7  6 -7 -2  0  7 -2
     1  7 -1 -1  7  7  1 -5
     1  1 -5 -4 -4 -7 -5 -2
     1 -5 -5  1  1 -2  1  3
     1  1 -5  7  0  5 -1  4
     1  1  7  7  5 -2  5  2
     1 -2 -2  6  0 -5  5 -1
     1  4  4  0  3  1 -4  0
     1 -3  7  0  1  1  6  5
     0 -2  3  7  0  7  7  0

\endgroup

Use the linear map
$$
 J(t)w=\left.\frac{d}{d\epsilon}\right|_{\epsilon=0}
          \sum_{i=0}^{14}(u_i+\epsilon w_i)^3,\qquad P(t)=\det J(t).
 \tag{16}
$$
The output coordinates are entries of a symmetric tensor on weakly increasing triples of indices, in lexicographic order. The input coordinates are ordered by $i$ and then by position $0,\ldots,7$. Thus $J$ is $120$ by $120$. Only its last eight columns depend on $t$, with degree at most two.

At a corank-one specialization take any kernel generator $w$. Let $x_i,y_i$ be the last seven coordinates of $u_i,w_i$. For $k\ge1$ define $A_k$ on homogeneous polynomials $f$ of degree $k$ in seven variables by
$$
 A_k f=\left(f(y_0),\ (f(x_i))_{i=1}^{14},\
                  (\partial_{y_i} f(x_i))_{i=1}^{14}\right).
 \tag{17}
$$
Let $Q$ be the kernel of $A_2$. Let $L_5$ be the span of all products of members of $Q$ with cubics.

**Computational result 10.** The signs of $P(0),P(1)$ are negative and positive. Modulo $79$ its coefficients in increasing order are
$$
 (26,40,66,73,46,23,23,14,25,64,6,42,76,27,37,69,2).
$$
This polynomial is irreducible of degree $16$. At $t=9167$ modulo $10007$ we have
$$
 \begin{aligned}
 \operatorname{rank}J&=119,& \operatorname{rank}[J\mid J'w]&=120,\\
 \operatorname{rank}A_1&=7,& \operatorname{rank}A_2&=21,\\
 \operatorname{rank}A_4&=29,& \dim L_5&=433.
 \end{aligned}
 \tag{18}
$$

*Verification.* The file `verify/check.py` evaluates the two integer determinants by fraction-free elimination. It interpolates $P$ at $0,\ldots,16$ modulo $79$. Write $p=79$. Modulo $P$ we have $X^{p^{16}}=X$, and $P$ is coprime to $X^{p^8}-X$. This proves irreducibility, since every proper divisor of 16 divides 8. The program computes $w$ by elimination and the last column of the augmented matrix using $J(t+1)-J(t-1)=2J'(t)$. It forms the rows (17) in the monomial basis. There are seven kernel quadrics. Multiplication by the 84 cubic monomials gives a matrix with 588 rows and 462 columns for the last calculation. Section 9 describes a second check. $\square$

### From the reductions to a real deformation

**Lemma 11.** For any real zero $t_0$ of $P$ in $(0,1)$ the matrix $J(t_0)$ has corank one. With one nonzero coordinate of its kernel generator $w$ fixed at one, there are real analytic $t(\tau),w(\tau)$ through $t_0,w$ satisfying
$$
 \sum_i (u_i+\tau w_i)^3=\sum_i(u_i-\tau w_i)^3
 \tag{19}
$$
for all sufficiently small $\tau$, with $u_i$ evaluated at $t(\tau)$.

*Proof.* Computational result 10 gives a real zero by the sign change, and irreducibility over $\mathbb Q$ by reduction of full degree. The zero is simple. Thus $J$ has corank one there, since otherwise all cofactors would vanish. Also $J'(t_0)w$ is outside the image of $J(t_0)$ by the derivative of the determinant, using the rank-one adjugate at $t_0$.

Consider the equation
$$
 J(t)w+\tau^2\sum_i w_i^3=0
 \tag{20}
$$
in $t$ and the other 119 coordinates of $w$. The derivative in these unknowns at $\tau=0$ is invertible. Indeed removing the column indexed by the fixed nonzero coordinate leaves a basis of the image, which the $t$ derivative supplements. The real analytic implicit function theorem applies. Multiplying (20) by $2\tau$ and expanding gives (19). $\square$

**Lemma 12.** For all sufficiently small nonzero real $\tau$ the data of Lemma 11 give a configuration over $\R$ satisfying the hypotheses of Section 3 with $(v,h,r)=(7,21,29)$.

*Proof.* Normalize the thirty vectors in (19) at their first coordinate, which tends to one. Attach to each its original first coordinate cubed, with the plus or minus sign of that column in the difference of (19). Subtract the last seven coordinates of the normalized plus vector at $i=0$ from the last seven coordinates of every normalized vector. This is one common linear shear using the first coordinate. It preserves vanishing of the signed sum of cubes. The plus vector at zero is now $(1,0)$. Remove it, divide the remaining weights by the negative of its weight and let the remaining seven-coordinate parts be the $p_i$. Expanding in powers of the first coordinate gives (5), with all weights nonzero.

The matrices in (17) describe limits of evaluations at these $29$ points. Multiply the minus vector's seven-coordinate part at zero by $-1/(2\tau)$ before evaluating. It tends to $y_0$. For each other pair keep the plus evaluation, and take the difference of evaluations divided by $2\tau$ as the second row. Its limit is the derivative at $x_i$ in the direction $y_i-w_{i,0}x_i$, since normalization subtracts this radial term and the common translation cancels. Adding $k w_{i,0}$ times the value row restores the derivative along $y_i$ by homogeneity. These invertible row operations at nonzero $\tau$ give the limit $A_k$.

We detail why one modular computation suffices here. Over $\mathbb Q(t_0)$ a polynomial expression in $t_0$ cannot vanish if its reduction at the root modulo $10007$ is nonzero. Indeed its integral numerator would be divisible by the primitive part of $P$ by Gauss's lemma. The primitive part also vanishes at the modular root, as the augmented rank in (18) gives a simple root there and hence the content is a unit modulo $10007$. The argument extends to rational expressions with denominators nonzero in the reduction. Use a 119-minor nonzero in (18) to choose $w$ by elimination. Changing its scale has no effect on the ranks of the value and derivative matrices or on their kernels, since this just rescales rows. Thus the ranks of $A_1,A_2,A_4$ at $t_0$ are at least $7,21,29$.

The same lower bounds hold after deformation for small nonzero $\tau$ by continuity of minors. In particular the points span and degree four separates them, so they are nonzero and projectively distinct. By (5) the rows of the coordinates of their squares annihilate the independent constant and seven coordinate rows in the weighted pairing. This gives the reverse bound $21$ for the dimension of their square span, also bounding the rank of $A_2$ in the limit by $21$. We now know the exact rank in degree two in the reduction, at the real root, and after deformation.

Use a 21-minor still nonzero modulo $10007$ to choose the kernel quadrics in (17). The same reduction argument gives $\dim L_5\ge433$ at the real root. The kernel basis moves continuously by the fixed minor, so the products of quadrics through the deformed points with the cubics span at least $433$ dimensions. They span at most $462-29=433$, since degree four separates the points and multiplication by a linear form nonzero at all of them shows the same in degree five. Hence these products give **every** degree-five form vanishing at the points.

After complexification this excludes extra common zeros of the quadrics. For each point choose a quartic interpolator equal to one there and zero at the others on the chosen representatives. At a putative extra common zero some interpolator is nonzero. Otherwise, every quartic would vanish there, since any quartic vanishing at the labels already vanishes there by its linear multiples. Multiply the nonzero interpolator by a linear form vanishing at its label and nonzero at the extra point to obtain the contradiction in degree five. At each label, multiply its interpolator by any linear form vanishing at that label. The differentials of these products exclude every tangent direction except scaling. This gives both conditions on squares by duality between the square span and its vanishing quadrics. The final inequality of (6) is $7<11$. $\square$

Lemma 8 now gives Theorem 2. This argument uses the local branch in (20). It does not use a numerical solution of the equation or an estimate of the size of its interval of existence.

## 8. Many copies

We prove Theorem 4 over $\C$. The real case follows by this lower bound and the real upper bound. The upper bound $28k+1$ follows as in Corollary 3 by pairing with a cube and projecting it away, also for a mixture. Suppose now that $\br(T)=28k$. As in Lemma 8 we obtain a sequence $W_\nu$ tending to
$$
 W_*=\bigoplus_{b=1}^k W_b
$$
with a basis of $28k$ products $x_l\otimes y_l$ at each stage. The $W_b$ are as in (9). Each projective rank-one point of $W_*$ lies in just one block. The tangent argument remains valid since cross-block entries in $W_*$ vanish. By subsequences and rescaling, $x_l,y_l$ tend to the same point vector at one label of one block, with no repeated pair of block and label.

A block with $29$ labels has one more than its flattening dimension. We show how to replace such a collection of labels by one label in another block. This also works with $28$ labels. Each new label must be different from the ones already present there. We keep the original products and their rescalings in a tree so that this reasoning applies repeatedly. A single application requires controlling mixed entries such as $D(x)$ in (9) even at nodes far below the root.

### Data at a node

At an ordinary node $b$ use the old space $V_b$ from one block. Take either $28$ or $29$ different labels there. Use $C_b,J_b,\cD_b,\cU_b$ on these labels from Lemma 7. To test for a duplicate we also allow a special root using just the line in $V_b$ of a proposed repeated point, in a basis starting with that point vector. Take two children there with the same limiting coordinate one. Its spaces $C_b=J_b$ consist of constants on two labels, and $\cD_b$ is the line of zero-sum pairs. The kernel of (10) at this root is just the constants.

The leaves of a tree are distinct original products. Each child of a node is either a leaf or the root of another such tree. Each child corresponds to one label at its parent. Distinct internal nodes use different blocks, and the special node can occur only at the root. Denote the leaf set by $I$ and the leaves under $b$ by $I_b$. The term **internal coordinates** refers only to the old spaces of the nodes, with just the chosen line for a special root. All other coordinates are **exterior**, including every $Z_b$ in (9).

Allow bounded nonzero complex weights $a_l,b_l$ on each leaf and $\alpha_c,\beta_c$ on each node, depending on $\nu$. At the root use $\alpha=\beta=1$. Let $X_c,Y_c$ have columns $x_{l,c}/a_l,y_{l,c}/b_l$ in the internal coordinates at $c$. Call the corresponding exterior arrays $X,Y$. We use trees satisfying the following three conditions.

1. For a strict descendant $b$ of $c$, both $\alpha_b/\alpha_c$ and $\beta_b/\beta_c$ tend to zero.
2. The two arrays $\alpha_b X_b,\beta_b Y_b$ tend to the same matrix. It has the point at each label repeated on all leaves under that child and is zero off $I_b$. Both $X,Y$ tend to zero.
3. If $b$ is strictly below $c$, outside the child of $c$ containing $b$ the entries of $X_b$ are $O(1/|\alpha_c|)$ and those of $Y_b$ are $O(1/|\beta_c|)$.

Old labels of original products at a common block give such a tree with one node and unit weights. Condition 3 is needed when several trees have already been joined.

**Lemma 13.** Let $\widetilde C$ be the span of the limiting internal rows in condition 2, and $\widetilde J$ the span of their products. They are the direct sums of $C_b$ and $J_b$ respectively over the nodes, after repeating functions on the leaves under each child and extending them by zero outside $I_b$. The limiting internal rows are independent. With pointwise multiplication,
$$
 \{f:f\widetilde C\subseteq\widetilde J\}
     =\widetilde C+\C1 .
 \tag{21}
$$
For a special root the constant already belongs to $\widetilde C$. For any node $b$, the map $r_b$ taking sums over each of its children maps $\widetilde{\cD}=\widetilde J^\perp$ onto $\cD_b$.

*Proof.* Work from children to root. Products across disjoint subtrees vanish. Across nested nodes they are multiples of a deeper row, in the deeper product space by Lemma 7. On an ordinary subtree the constant is outside the product space by induction, since it is outside the root $J_b$ and cannot be supplied on an ordinary child by that child's product space. This proves the direct sums and independence.

No $J_b$ contains a point mass, by the support assertion of Lemma 7 and the two-label description. Consequently a member of $\widetilde J$ supported on one child subtree of the root must belong to that child's product space. Indeed the root contribution could only be supported on that child, since no other child can cancel a nonzero constant. Apply the left side of (21) to rows on each child separately. Induction and subtraction of child rows leave a function constant on each child. Testing at the root now gives the kernel in Lemma 7, or the constants at the special root. The reverse inclusion follows from $\widetilde C\subseteq\widetilde J$ and the product definition.

The direct sum description of $\widetilde J$ shows that $d\in\widetilde{\cD}$ exactly when all its child sums belong to the respective $\cD_b$. To extend prescribed child sums at one node, propagate their total up the tree. At each ancestor any required value on a given child is possible by full support. Complete the assignment downwards. Any ordinary node can realize a prescribed total, since $1\notin J_b$. This proves surjectivity. $\square$

### Comparing the mixed and exterior entries

Select $h$ entries on each ordinary old square block giving coordinates on $\bk_b$, and the single line entry if needed. Their limiting row products in condition 2 form a basis of $\widetilde J$ by Lemma 13. Lift $d\in\widetilde{\cD}$ linearly to $d_\nu\to d$ killing these moving row products, by a fixed nonzero minor as in Lemma 8. Set
$$
 P_\nu(d)=\sum_{l\in I}\frac{d_{\nu,l}}{a_l b_l}\,x_l\otimes y_l,\qquad
 \delta=\|P_\nu\|.
 \tag{22}
$$
The selected entries of $P_\nu$ vanish, since for each one the node multiplier $\alpha_b\beta_b$ used in condition 2 is common and nonzero. We have $\delta>0$ eventually by independence and Lemma 13. We use $P_{\nu,\mathrm{out}}$ for projection of the output to the square on exterior coordinates.

**Lemma 14.** With the three conditions on the tree we have
$$
 \delta=O(\|P_{\nu,\mathrm{out}}\|).
 \tag{23}
$$

*Proof.* Otherwise take a subsequence with $\|P_{\nu,\mathrm{out}}\|=o(\delta)$ and $P_\nu/\delta$ tending to a map $P$ of norm one into $W_*$. At an ordinary node $b$ the vanishing selected entries leave only the mixed blocks of (9). Write the upper right block as $D_b(A_b d)$ for $A_b:\widetilde{\cD}\to V_b^*$. Other blocks vanish by the exterior projection, except possibly the block with a special root. In this block vanishing modulo the chosen line in both factors means that the matrix lies in the tangent space at that rank-one point. Lemma 6 and the selected line entry force this block to vanish too.

We need to control the right array $Y$ at several scales. Choose the following moving basis of functions on the leaves.

* Use all rows of $\beta_bY_b$ for the internal nodes. For an ordinary root include the single constant row $1$.
* At each node $c$ take a basis of a fixed complement $F_c$ to $C_c+\C1$ in the functions on its children. For each basis function use a row supported on $I_c$. On each child separately multiply the function value by a linear combination of the rows of $\beta_cY_c$ tending to one there. Such a combination exists with fixed coefficients depending on the child, since its limiting point is nonzero.

These rows converge to a basis. Indeed split the functions on each ordinary subtree into its internal rows, the complementary rows from all its nodes and one constant. Inductively the constants of its children are split at its root into $C_c,F_c$ and one constant. At a special root the same split uses only $C_c,F_c$. It follows that the moving basis has a bounded inverse.

Express the rows of $Y$ in this basis. All coefficients tend to zero. For an ordinary root choose a Hermitian projection $Q_\nu$ of corank one on the exterior space killing the column of coefficients of the constant row. If this column vanishes choose any such projection. At a special root use the identity. Pass to a limit $Q$ of the same rank. In $Q_\nu Y$ write $G_c$ for the coefficient matrix on $F_c$, with rows indexed by exterior coordinates. Define
$$
 \gamma=\max\left(\delta,\ \max_c\|G_c\|/|\alpha_c|\right).
$$
Take limits $a=\lim\delta/\gamma$ and $g_c=\lim G_c/(\alpha_c\gamma)$ along a subsequence. At least one of $a,g_c$ is nonzero.

Consider
$$
 \gamma^{-1}X_b\diag(d_\nu)(Q_\nu Y)^t .
 \tag{24}
$$
This is a block of $P_\nu(d)/\gamma$ with projection in the right factor. We compute the same limit by expanding the right rows in the moving basis. Pairing $X_b$ against any moving internal row with weights $d_\nu$ gives a column of $P_\nu(d)$ times a bounded $\beta_c$. These terms tend to zero after division by $\gamma$ and multiplication by the coefficients, which are $o(1)$.

For a complementary row from $F_c$ evaluate its pairing with $X_b$ **before** multiplying by its coefficient and dividing by $\gamma$.

* For $c=b$, multiplication by $\alpha_b$ gives in the limit $\cU_b(f)(r_b d)$ for the basis function $f$ on the children. This follows from condition 2.
* If $c$ lies strictly below $b$, the pairing is $O(1/|\alpha_b|)$ by condition 2. Its contribution in (24) vanishes by condition 1. For disjoint subtrees let $l$ be their lowest common ancestor. The bound is $O(1/|\alpha_l|)$ by condition 3, and again the contribution vanishes.
* If $c$ is a strict ancestor of $b$, on the child containing $b$ the complementary row agrees with a fixed linear combination of moving internal rows at $c$. Subtract this combination on **all** leaves. Its contribution vanishes by the internal row estimate. The remainder is bounded and zero on the child containing $b$. Its pairing is $O(1/|\alpha_c|)$ by condition 3. Thus the contribution of this row vanishes whenever $g_c=0$.

We can now proceed from root to leaves. Assume $g_c=0$ for every strict ancestor of $b$. For an ordinary $b$, contract the limit of (24) with any exterior functional $\xi$, in coordinates a column acting by transpose. The result is
$$
 a\,M_b(Q^t\xi) A_b d=\cU_b(f_\xi)(r_b d),\qquad
 M_b(\eta)=\sum_{j=1}^h\eta_{b,j}M_{b,j},
 \tag{25}
$$
where $\eta_{b,j}$ uses the $Z_b$ coordinates, and $f_\xi$ has coefficient row $\xi^t g_b$ in the basis of $F_b$. The matrices $M_b(Q^t\xi)$ fill a subspace of codimension at most one in $\bk_b$, since the map without $Q^t$ is onto. When $r_b d=0$ we obtain $a A_b d=0$ by Lemma 6, since for a nonzero vector of $V_b^*$ the images under $\bk_b$ span at least two dimensions. Thus $a A_b$ factors through $r_b$. By surjectivity and (25) the induced map satisfies (11). Lemma 7 gives $a A_b=0$ and then $g_b=0$ by the choice of complement. For a special root the left side of the limiting equation is zero, and the kernel on two labels gives $g_b=0$ directly.

Induction kills every $g_b$, so $a\ne0$. But then $P=0$ since every $A_b=0$. This contradicts its norm and proves (23). $\square$

### Extracting a label

**Lemma 15.** A tree satisfying conditions 1–3 cannot have a special root. A tree with an ordinary root can supply a label at an exterior block, retaining its leaves and internal nodes for later combinations.

*Proof.* Subtract from the exterior rows of $X,Y$ their orthogonal projections onto the respective moving internal row spans. These are ambient shears tending to the identity. In fact use the bases given by $\alpha_b X_b$ and $\beta_b Y_b$. The coefficients tend to zero by condition 2 and independence. In the original coordinates the coefficients are multiplied by the bounded node weights. Apply the shears to all products, preserving the limiting space $W_*$ and the three conditions.

Use $\epsilon,\eta$ for the new norms of $X,Y$. In (22) the exterior square is $X\diag(d_\nu)Y^t$. Thus $\delta=O(\epsilon\eta)$ by Lemma 14, and both norms are eventually positive. Divide each exterior array by its own norm and take limits of norm one. The rows of each limit are orthogonal in the Hermitian sense to $\widetilde C$. Pairing a normalized exterior row against a scaled internal row from the other side with weights $d_\nu$ tends to zero. In fact the pairings are bounded by constants times $\delta/\epsilon$ or $\delta/\eta$ for fixed $d$, by (22) and bounded node weights. Hence the limiting exterior rows multiply $\widetilde C$ into $\widetilde J$ by bilinear double annihilation.

At a special root (21) now contradicts norm one. At an ordinary root the limiting arrays are $u1^t,v1^t$ modulo internal rows, with $u,v\ne0$. Choose $d\in\widetilde{\cD}$ with sum one, possible since the constant is outside $\widetilde J$. The matrices $P_\nu(d)/(\epsilon\eta)$ stay bounded. In any subsequential limit their exterior square equals $uv^t$, since $d$ kills the other products by $\widetilde C\subset\widetilde J$. The projection of $W_*$ to the exterior square consists of the direct sum of $W_b$ from the unused blocks, extended by zeros on the $Z$ spaces of the internal blocks. Thus $u=\lambda p_i,v=\mu p_i$ for a common label in one unused block, by Lemma 6.

Remove the internal parts of the two normalized limits by further shears tending to the identity, using coefficients of order $\epsilon,\eta$ in the scaled bases. Multiply all left leaf and node weights by $\lambda\epsilon$ and the right ones by $\mu\eta$. This leaves the scaled internal rows unchanged, and the new exterior arrays converge to the same $p_i$ on every leaf. This is what it means for a tree to supply the label. $\square$

### Joining trees and counting

At a block take $28$ or $29$ distinct labels, each supplied by an original product or a tree. Require disjoint sets of leaves, disjoint sets of internal blocks and a destination outside those blocks. Join them at that block as a new root, using the weights from Lemma 15 and unit weights for original leaves and the new root. To test a repeated label, join just the two occurrences at a special root instead.

These operations give conditions 1–3. Indeed the incoming root weights tend to zero and the supplied limits give the new root rows. On leaves of other incoming trees, a previously internal coordinate is exterior to those trees and hence bounded after their term divisions. This yields condition 2 including the zeros off a subtree, and condition 3 for the new root. The previous bounds inside each incoming subtree persist since all its weights on a given side received a common multiplier. Outside such a subtree the bound just given suffices also for condition 3 at its earlier nodes, whose weights stay bounded.

For the repeated-label test retain earlier constituents of a tree after they have supplied their labels. We check that their data remain valid. A shear on a disjoint set of internal blocks has source coordinates exterior to the retained tree and changes its columns divided by its leaf weights by $o(1)$. In a shear on a larger tree containing it, earlier internal rows are unchanged. The exterior changes divided by an earlier leaf weight tend to zero because the source rows scaled by the current node weights are bounded after division by the current leaf weights, the shear coefficients in these scaled bases tend to zero, and the ratios of current to earlier leaf weights stay bounded. This includes the last shears in Lemma 15. The estimates also preserve condition 3, since the node weights are bounded. Only finitely many such operations and subsequences are used.

Start with all blocks active and $28k$ labels. While an active block has $29$ labels, combine them and use Lemma 15 to obtain one new label. Remove that block from the active set. The label must go to another active block. Indeed an internal destination is excluded. Any other previously removed block had all $29$ labels when processed, and the matching occurrence there lies in a disjoint branch. It would give the impossible special root. For the same reason the new label differs from every label at its active destination.

Each step removes $28$ active labels in total. Disjointness is maintained by replacing the consumed inputs by the single tree containing them. We cannot process the last block, which would have no destination. Thus a positive number of active blocks remain, all with exactly $28$ labels.

Process one of them using its $28$ labels. Its destination must be another active block, which now has $29$ labels. Process that block including the incoming tree and continue at each new destination. Every block on this chain is internal to the growing tree. The blocks removed before the chain had all labels and remain excluded by the duplicate test whenever exterior to the tree. Each step therefore needs another unused active block, impossible in a finite set. This proves Theorem 4. $\square$

## 9. How to verify

We searched for small cyclic sets with $B+B$ omitting exactly $\{0\}\cup(-B)$ and with the doubled labels admitting other representations. For real examples we used (19) to work with coincident pairs first. In both cases only the displayed data are needed to check the result. No claim here depends on exhausting a search.

**Computational result 16.** In (8) for the cyclic example with its added cube, the limit agrees with the prescribed tensor on all $24389$ ordered coordinates, of which $148$ are nonzero. The six relations used in Section 6 give index $29$.

*Verification.* The first program uses total degree in $t$ and the sum of the character indices. For each ordered coordinate it tests for the absence of negative terms after summation and checks the constant coefficient. The nonzero entries consist of three placements for each ordered pair from $B$ and one more for the cube. It also computes the determinant of the relation matrix over the integers. $\square$

**Computational result 17.** The second calculation gives the same cyclic count and index, excludes all 126 nonempty proper supports in (15), confirms the sign change in (16) and gives (18) at $t=7684$ modulo $10009$. The determinant polynomial is irreducible also modulo $107$.

*Verification.* The second program reduces the character sums using $1+X+\cdots+X^{28}$ and uses permutation expansion for the exponent matrix. In the real construction it computes directional derivatives by exact centered differences with steps one and two, returning twelve times the derivative. It computes the signs by integer row operations, dividing out common factors. For the polynomial test it projects out the 112 fixed rows in the transpose of (16). The annihilator has dimension eight over each test field. Pairing the other rows with its basis gives an eight-by-eight determinant proportional to $P$ by a nonzero constant. This calculation uses subset expansion and finite differences for interpolation. For each of $p=79,107$ the Sylvester matrix of this degree-16 polynomial and its derivative has full rank. On the quotient ring by the polynomial the linear map $g\mapsto g^p-g$ has rank 15. Its kernel has one dimension per distinct irreducible factor by the Chinese remainder theorem and the fixed field of Frobenius. This proves the assertion. For (18) the code uses exponent vectors for monomials, a different order of elimination and the transposed product matrix. $\square$

From the unpacked archive use Python 3.8 or later with assertions enabled. Only the standard library is needed.

    python3 verify/check.py
    python3 verify/stress.py

The expected output is

\begingroup\scriptsize

    The 24389 entries agree, with 148 nonzero and exponent index 29.
    Opposite determinant signs at 0 and 1. Degree 16, irreducible modulo 79.
    The ranks at 9167 modulo 10007 are 119, 120, 7, 21, 29 and 433.
    Cyclotomic traces and 126 excluded supports agree.
    Irreducible modulo 79 and 107. The ranks agree at 7684 modulo 10009.
    Rejected 19 mutations and checked optimized execution and import refusal.

\endgroup

Both programs use one process for the arithmetic and each took under five seconds locally on an Apple M5 Max. Individual timings are in `logs/`. The second program includes 19 negative controls, with changes to exponents, labels, input rows, reductions and tangent directions. It checks refusal of optimized execution and import. The programs read the array of Section 7 from `verify/rows.txt` and recompute the matrices and ranks. They do not check the arguments on limits.

### Lean 4

The formal proof checks Theorem 1 over $\C$ independently of the Python calculations. In `lean/Literal.lean` the theorem `literal_rank` uses the closure of sums of actual cubes for each upper bound, and excludes all smaller numbers of products with three independent factors. The array in `Example.lean` uses the two index sets of (1) with zero at every other type of triple. In `Challenge.lean` the exact types are checked against the solution declarations. These include both equalities, the zero-one condition before enlargement, symmetry, the negative answers for a cube, the ordinary partner formula and the symmetric partner inequality of Corollary 3 for (1), the diagonal equalities, bounds for copies and the ordinary normalized limit. The symmetric partner statement takes the value of the partner's symmetric border rank as a hypothesis. The two normalized limits follow on paper from the bounds.

Here are some differences in the proofs. The formalization uses the field of germs of complex sequences along a free ultrafilter. Finite limits after division by a largest entry follow from compactness of a closed disk. A matrix with independent limiting columns stays injective in the field of germs, and coefficients of combinations tending to zero tend to zero. For the latter, divide by a largest coefficient and use independence after reduction. Instead of the fixed complement of Lemma 8, dual Fourier tests remove the old rows. One more row accounts for the constant direction of $\ker\cU$ and the other rows give (11). To treat (14) directly, three consecutive frequencies force a nonzero component to have support at least four. If these points together with the omitted point lay in a three-space, after dividing by the character of index 25, the coordinates at indices $25,24,23,20,1$ would be $1,z,z^2,z^5,z^{-5}$ with $z=\zeta^{-i}$. Both $z^5$ and $z^{-5}$ would agree with quadratics on at least five nodes. Their product would be identically one by interpolation, impossible since fifth powers separate these nodes. The formal proof finishes by comparing Fourier coefficients. Its internal lemmas are specialized to (1).

Use Lean 4.34.1 in a built mathlib checkout at the commit

    d13f23b723b8a846827a245b89c10fc7d3f11612

Set `PACKAGE` to the absolute path of the unpacked directory. In the mathlib checkout run

    lake env sh "$PACKAGE/lean/check.sh"

The script builds in a fresh temporary directory with three threads per invocation. A local run took about 66 seconds. Compare the output to `lean/axioms.log`. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Prepending `CHECK_FRESH=1` also replays imported declarations with the Lean kernel and takes several more minutes.

## 10. Scope and limits

Theorem 1 concerns the complex numbers. Theorem 2 gives real examples by an implicit function argument, with no assertion of rational coefficients. We do not claim minimality in the number of variables. The partner estimates need not be equalities by the arguments given unless the extra hypothesis or another matching lower bound is available. Proposition 5 asserts additivity with arbitrary partners only for ordinary rank.

The real obstruction for the cyclic enlargement, the general moment criterion, the construction in Section 7, Proposition 5 and the finite formula in Theorem 4 are outside the Lean proof. In particular, the argument with several scales in Section 8 requires evaluation from the paper. The preprint has had AI checks and has not been peer reviewed. The historical comparison with [3] uses [1, §1] and [4, §2.4]. We did not consult the full original paper [3]. The Python programs and Lean sources are supplied under the MIT license. Parts of the formalization adapt the author's code from [7], especially the definitions, limits and partner arguments. Lean and mathlib are separate dependencies.

## 11. AI disclosure

Text and code were produced with substantial help from AI systems. The author directed the work. OpenAI Codex was used in finding the examples, developing and testing the proofs, writing the formalization and preparing the manuscript.

## References

\raggedright

1. Jarosław Buczyński, Elisa Postinghel and Filip Rupniewski. *On Strassen's rank additivity for small three-way tensors*. 2019. [arXiv:1902.06582v2](https://arxiv.org/abs/1902.06582v2).
2. Jianze Li. *Rank and Border Rank Additivity of Complex Tensors with a Hankel Summand*. 2026. [arXiv:2610.24982v1](https://arxiv.org/abs/2610.24982v1).
3. Arnold Schönhage. *Partial and Total Matrix Multiplication*. SIAM Journal on Computing, 1981. [doi:10.1137/0210032](https://doi.org/10.1137/0210032).
4. Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek and Jeroen Zuiddam. *Border rank non-additivity for higher order tensors*. 2021. [arXiv:2007.05458v2](https://arxiv.org/abs/2007.05458v2).
5. Jarosław Buczyński and J. M. Landsberg. *Ranks of tensors and a generalization of secant varieties*. 2012. [arXiv:0909.4262v5](https://arxiv.org/abs/0909.4262v5).
6. Josh Alman and Baitian Li. *Asymptotic Rank Speedup Theorems, Revisited*. CCC 2026, LIPIcs 383, article 36. [doi:10.4230/LIPIcs.CCC.2026.36](https://doi.org/10.4230/LIPIcs.CCC.2026.36).
7. Aditya Reddy Pullagurla. *Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)*. 2026. [doi:10.5281/zenodo.25544784](https://doi.org/10.5281/zenodo.25544784).
8. Yaroslav Shitov. *A counterexample to Comon's conjecture*. 2017. [arXiv:1705.08740v2](https://arxiv.org/abs/1705.08740v2).
9. Benjamin Lovitz. *A 27 x 27 x 27 counterexample to Comon's conjecture*. 2026. [arXiv:2609.28292v1](https://arxiv.org/abs/2609.28292v1).
