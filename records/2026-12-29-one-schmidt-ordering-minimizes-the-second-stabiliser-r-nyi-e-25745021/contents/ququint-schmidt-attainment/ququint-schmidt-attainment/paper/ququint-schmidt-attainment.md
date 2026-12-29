---
title: "One Schmidt ordering minimizes the second stabiliser Rényi entropy for two five-level systems"
subtitle: "A computer-assisted proof of the non-local magic formula"
date: "29 December 2026"
author: "Aditya Reddy Pullagurla · decomposition.ai"
doi: "10.5281/zenodo.25745021"
---

**Abstract.** We determine the minimum second stabiliser Rényi entropy of every pure state of two five-level systems under arbitrary local unitaries. In decreasing order of Schmidt amplitudes, the permutation $(0,1,3,4,2)$ gives an attaining diagonal state. The largest possible minimum is $\log(27/11)$, attained precisely at the uniform rank-three spectrum. Newton obtained the ordering, the upper bound $\log(27/11)$, a comparison for two-level rotations and strict local optimality. Yang proved that this bound is the maximum over spectra. To treat the whole orbit, we use the two-dimensional odd relative coordinate of each exterior pair of eigenvectors. One certificate controls a quadratic form on the ten resulting vectors. Another bounds the fourth Weyl moment by that form plus a spectral polynomial. We give two exact verifiers, a quantitative loss estimate and the equality cases.

# The question

Five nonnegative Schmidt amplitudes determine the local-unitary orbit. Their cyclic order matters. Can a change of bases improve on the best permutation?

We answer Hypothesis 1, Eq. (35) of Busoni, Gargalionis, Wallace and White [1] at $N=5$. Newton [3, Theorem 2] proved the upper bound in Eq. (48), and Yang [5] proved that it is attained. We determine the minimum at every fixed spectrum.

| Source | Setting | Conclusion |
|:---|:---|:---|
| Busoni et al. [1] | Two five-level systems | Aligned formula and numerical tests |
| Yu [2] | Primes $p\ge5$, restricted support | Sparse-support comparisons and local results |
| Newton [3] | Dimension five | Best ordering, upper bound, two-plane bound, local optimality |
| EDGE Public [4] | Four equal amplitudes with one smaller | Global attainment for this family |
| Yang [5] | Dimension five | Attained endpoint, phases on permutation supports, local optimality |
| Theorems 1 and 6 | Every spectrum at five | Full orbit and all minimizers |

**Table 1.** In the two-plane comparison, each party acts on a single coordinate plane and may apply phases elsewhere. Newton also proves global attainment at every odd prime for one elevated amplitude above a constant background [3, Theorem 6], and strict local optimality on every nonconstant orbit at five [3, Theorem 7]. We use his four-copy reduction and spectral bound. Yang also gives the reduction, and treats the flat rank-three orbit that realizes the endpoint.

# Formula and proof strategy

All logarithms are natural. Put $F=\mathbb F_5$, $\omega=\exp(2\pi i/5)$ and
$W_{a,b}|j\rangle=\omega^{b(j+a/2)}|j+a\rangle$. Indices and phase exponents are in $F$. Represent a normalized pure state by its coefficient matrix $X$, so that $|X\rangle=\sum X_{ij}|i,j\rangle$. Define
$$
 P(X)=\frac1{25}\sum_{v,w\in F^2}
       |\langle X|W_v\otimes W_w|X\rangle|^4,\qquad
 \mathcal M(X)=\min_{U,V\in SU(5)}-\log P(UXV^T).
$$
For $x\in F^4$ define $r(x)=\tfrac12(\sum_i x_i){\bf 1}-x$. For nonnegative $a=(a_j)_{j\in F}$ write
$$
 F_5(a)=\sum_{x\in F^4}\prod_{i=1}^4 a_{x_i}a_{r(x)_i}.
$$

**Theorem 1.** For every such $X$, let $\lambda_0\ge\cdots\ge\lambda_4\ge0$ be its singular values and set
$$
 a_*=(\lambda_0,\lambda_1,\lambda_3,\lambda_4,\lambda_2),
 \qquad F_*=F_5(a_*).
$$
Then $\mathcal M(X)=-\log F_*$. The range is $[0,\log(27/11)]$. Its upper endpoint occurs exactly for squared singular values $(1/3,1/3,1/3,0,0)$, and its lower endpoint exactly for product and maximally entangled states.

![The two cycles of the attaining order. Read the amplitude labels clockwise from the top. The signs will be coordinates of the exterior pairs.](paper/figures/ordering.pdf){width=94%}

**Strategy.** Lemma 2 reduces the question to positive matrices. Lemma 3 assigns vectors to their eigenbases. The two finite comparisons, Lemmas 4 and 5, give
$$
 P(M)=G(M)\ \le\ S(\lambda)+B(\lambda,v)\ \le\ F_*
 \qquad (M\succeq0).
$$
Section 8 proves the range. Section 9 uses the slack in the certificate to describe the minimizing states.

\newpage

# Four identical copies

For operators on one subsystem we write $R|x\rangle=|r(x)\rangle$. This is a real symmetric involution, since $r$ fixes the constant vector and acts by negation on its orthogonal complement over $F$. In this section the polynomial expressions need no normalization.

**Lemma 2 (four-copy reduction of Newton [3]).** Write
$|X\rangle=(U\otimes V)\sum_j\lambda_j|j,j\rangle$ with unitary $U,V$. For $T=U,V$ set $M_T=T\operatorname{diag}(\lambda)T^\dagger$. Then
$$
\begin{split}
 P(X)&\le\frac{G(M_U)+G(M_V)}2,\\
 G(M)&=\operatorname{tr}(R M^{\otimes4}R M^{\otimes4})=P(M)
 \quad\text{for Hermitian }M,\qquad
 G(\operatorname{diag} a)=F_5(a).
\end{split}
$$

**Proof.** For $d=(1,1,-1,-1)^T$, the operator
$$
 \frac15\sum_{a,b} W_{a,b}^{\otimes2}\otimes(W_{a,b}^\dagger)^{\otimes2}
$$
moves $x$ to $x+ad$ with a sum of phases $\omega^{b(d^Tx+2a)}$. Summing over $b$ leaves $a=-d^Tx/2$. The permutation interchanging slots 1 and 2 and interchanging slots 3 and 4, applied after this map, gives $r$. Applying the slot permutation on both subsystems fixes four identical copies. Thus $P(X)$ is the expectation of $R\otimes R$ on those copies, grouped by subsystem. For a Hermitian coefficient matrix this expectation is the stated trace. On a diagonal it is the defining sum for $F_5$.

Put $K_T=(T^\dagger)^{\otimes4}RT^{\otimes4}$ and $w_x=\prod_i\lambda_{x_i}$. The expectation is real and equals
$$
 \sum_{x,y}w_xw_y(K_U)_{xy}(K_V)_{xy}.
$$
Pairing $T$ with $\bar T$ instead gives the sum with $|(K_T)_{xy}|^2$, namely $G(M_T)$. In particular the exact loss is
$$
 \frac{G(M_U)+G(M_V)}2-P(X)
 =\frac12\sum_{x,y}w_xw_y|(K_U)_{xy}-\overline{(K_V)_{xy}}|^2 .
 \tag{1}
$$
Nonnegative weights prove the comparison, including when some amplitudes vanish. A scalar phase adjusts each determinant to one without changing purity. $\square$

Equivalently, one can compute $G(M)$ as $25^{-1}\sum_{s,t}|\operatorname{tr}(M W_s M W_t^\dagger)|^4$. This follows by writing the original expectation in matrix form and using that transposition permutes Weyl labels. This is the expression used in the independent computation.

\newpage

# Eigenvectors on the edges of a graph

Choose orthonormal eigenvectors $u_0,\ldots,u_4$ of $M$ in spectral order. Transform two copies by the permutation of labels
$$
 |x,y\rangle\longmapsto |c,d\rangle,\qquad c=(x+y)/2,\qquad d=(x-y)/2 .
$$
Swapping the copies negates $d$. Each unit vector
$\xi_{ij}=(u_i\otimes u_j-u_j\otimes u_i)/\sqrt2$ therefore belongs to the center space tensored with the odd relative space. The latter has ordered basis
$$
 \frac{|1\rangle-|-1\rangle}{\sqrt2},\qquad
 \frac{|2\rangle-|-2\rangle}{\sqrt2}.
$$

For a two-by-two matrix $A$ let
$$
 \boldsymbol b(A)=(A_{11}-A_{22},\ A_{12}+A_{21},\ i(A_{12}-A_{21})).
$$
Then $\boldsymbol b(A)\cdot \boldsymbol b(B)=2\operatorname{tr}(AB)-\operatorname{tr}(A)\operatorname{tr}(B)$ with the bilinear dot product. Set $v_{ij}=\boldsymbol b(\operatorname{tr}_c|\xi_{ij}\rangle\langle\xi_{ij}|)$ and $v_{ji}=v_{ij}$.

**Lemma 3.** These vectors are real, of norm at most one, and $\sum_{j\ne i}v_{ij}=0$ for every $i$. In the computational eigenbasis with order $a_*$ they are the signs of Figure 1 times $(1,0,0)$.

**Proof.** The reduced matrix is positive of trace one, so its squared Bloch norm is $2\operatorname{tr}(A^2)-1\le1$. For fixed $i$ the sum of the pair projectors is the restriction of $P_i\otimes I+I\otimes P_i$ to the antisymmetric subspace, with $P_i=|u_i\rangle\langle u_i|$. The coordinate transformation sends
$$
 W_{a,b}\otimes W_{s,t}\ \longmapsto\
 W_{(a+s)/2,b+t}\otimes W_{(a-s)/2,b-t}.
 \tag{2}
$$
By expanding $P_i$ in the Weyl basis, the center trace of either summand is the identity on the odd space. Only its scalar coefficient $1/5$ survives, multiplied by five. The vector of the sum is zero. For computational positions at distance $\pm2$ the relative coordinate has magnitude one modulo sign, giving the positive sign. At distance $\pm1$ it has magnitude two, giving the negative sign. $\square$

Define
$$
 D_{rs}=\sum_{i<j}(\lambda_i^r\lambda_j^s+\lambda_j^r\lambda_i^s)v_{ij}.
$$
It is also $\boldsymbol b$ of the center trace of the odd restriction of
$M^r\otimes M^s+M^s\otimes M^r$, by diagonalization on the exterior pairs. This shows that the expression is independent of choices within repeated eigenspaces.

\newpage

# A spectral polynomial and the ordering inequality

Let $e_k$ be the elementary symmetric functions in the five amplitudes. Write $(a,b,c,d,f)=(e_1,e_2,e_3,e_4,e_5)$ for this section, and $p_4=\sum_i\lambda_i^4$. Define
$$
\begin{aligned}
 S={}&p_4^2+8(a^2-2b)c^2+d(40b^2-16a^2b-28ac+144d)\\
     &+f(8a^3+40ab-300c).
\end{aligned} \tag{3}
$$
Put $U=D_{11}, V=D_{12}, W=D_{13}, X'=D_{14}, Y=D_{24}$. Juxtaposition between vectors in the next display means the dot product.
$$
\begin{aligned}
 B={}&(2a^2 b-4b^2+8ac-2d)U^2-(4a^3+16c)UV\\
 &+(10a^2-6b)UW-6aUX'+4UY\\
 &+(3a^2+12b)V^2-18aVW+12VX'+3W^2 .
\end{aligned} \tag{4}
$$
On the aligned basis, $S+B$ reproduces the moment. The same decomposition works for both comparisons.

**Lemma 4 (ordering).** For any vectors satisfying the constraints of Lemma 3, $S+B\le F_*$. Equality holds for the sign pattern in Figure 1.

**Proof.** List edges in lexicographic order $01,02,03,04,12,13,14,23,24,34$. The vertex equations have rank five, since $r_i+r_j=0$ on every edge implies $r=0$. Hence the edge list is $Ny$ for its last five vectors $y$, where
$$
 N=\begin{pmatrix}N_0\\ I_5\end{pmatrix},\qquad N_0=\begin{pmatrix}0&0&1&1&1\\1&1&0&0&1\\-1&0&-1&0&-1\\0&-1&0&-1&-1\\-1&-1&-1&-1&-1\end{pmatrix}.
$$
The scalar vector $y_*=(-1,1,1,-1,-1)^T$ gives the attaining signs. Let $g_i=\lambda_i-\lambda_{i+1}$ with $\lambda_5=0$. Write $B=\sum_m g^m B_m(y)$ over degree-eight monomials in $g$. For every $m$ the file `certificates/ordering.json` gives the identity
$$
 B_m(y)=\sum_e d_{me}\|(Ny)_e\|^2-\sum_j t_{mj}\|w_{mj}^T y\|^2,\quad
 d_{me},t_{mj}\ge0,\quad w_{mj}^T y_*=0 . \tag{5}
$$
Every term in (5) is a scalar quadratic form applied coordinatewise. Thus $B_m(y)\le\sum_e d_{me}=B_m(y_*)$. The exact check gives (5) at 396 nonzero and 99 zero coefficients and $S+B(\lambda,Ny_*)=F_*$. Since the gaps are nonnegative, summing proves the assertion. Section 10 specifies both finite checks. $\square$

\newpage

# Weyl coordinates for the matrix inequality

Write $M=\sum_{v\in F^2}z_v W_v$, so $z_v=\operatorname{tr}(W_v^\dagger M)/5$ and $\bar z_v=z_{-v}$. Write $z^{(r)}_v$ for the coefficients of $M^r$. For $v=(a,b)$ let $T_v$ be the compression of $W_{a,2b}$ to the odd relative space and let $n_v=\boldsymbol b(T_v)$, using the map of Section 4. With $\det(v,w)=a t-b s$ for $w=(s,t)$, the Weyl product law is
$$
 W_vW_w=\omega^{-\det(v,w)/2}W_{v+w}.
$$
The parity operator $J|j\rangle=|-j\rangle$ satisfies $JW_uJ=W_{-u}$ and $\operatorname{tr}(JW_u)=1$. Hence $T_v=T_{-v}$ is Hermitian and $n_0=0$. By (2),
$$
 D_{rs}=10\sum_v z^{(r)}_v z^{(s)}_{-v}\, n_v .
 \tag{6}
$$
Indeed the center trace requires opposite Weyl labels and contributes five. The two orders of $r,s$ give equal sums.

For $v,w\ne0$ we have $\operatorname{tr}(T_v)=-1/2$. Inserting $(I-J)/2$ in the product gives
$$
 \operatorname{tr}(T_vT_w)=
 \tfrac54\bigl({\bf1}_{v=w}+{\bf1}_{v=-w}\bigr)
 -\tfrac12\cos(2\pi\det(v,w)/5).
$$
The two terms with one parity insertion give the two opposite phases. The other two terms are Weyl traces at the sum and the difference. In particular
$$
 4 n_v\cdot n_w=
 \begin{cases}
  5 & w=\pm v,\\
  -5 & w=\pm2v,\\
  -\sqrt5 & \det(v,w)=\pm1,\\
  \sqrt5 & \det(v,w)=\pm2 .
 \end{cases} \tag{7}
$$

Since $r$ is orthogonal, conjugation by $R$ on a tensor of four Weyl operators applies $r$ to their labels, separately on shift and clock coordinates. Consequently
$$
 G(M)=625\sum_{u\in(F^2)^4}\prod_{i=1}^4 z_{u_i}z_{-r(u)_i}.
 \tag{8}
$$
Equations (3), (4), (6) and (8) express $S+B-G$ as an octic. Its coefficients belong to $\mathbb Z[h]$ with $h=\omega+\omega^{-1}=(\sqrt5-1)/2$. We next exhibit a positive representation on the matrix cone.

\newpage

# The exact positive representation

Write $\mathcal A$ for the following average on polynomials. Substitute $z_v\mapsto\chi(v)z_{gv}$, taking all 25 additive characters of $F^2$ and all 240 linear maps $g$ with determinant $\pm1$. These substitutions preserve positivity of $M$. Indeed, permuting Weyl labels and multiplying by a character gives a unital, adjoint-preserving linear map. By the product law it preserves products or reverses them according to the determinant. Both operations preserve positivity by factorization, and preserve the spectrum by traces of powers. The inverse relabeling in the coefficient substitution has the same determinant sign.

Concretely, put $k=g^{-1}$. The substitution is the linear map $\Phi(W_u)=\chi(ku)W_{ku}$. The product law gives $\Phi(W_u)\Phi(W_w)=\omega^{-\det(k)\det(u,w)/2}\Phi(W_{u+w})$. This equals $\Phi(W_uW_w)$ if $\det k=1$ and $\Phi(W_wW_u)$ if $\det k=-1$. Also $\Phi(I)=I$ and $\Phi(W_u)^\dagger=\Phi(W_{-u})$. Hence $\Phi(M^r)=\Phi(M)^r$ for every $r$, so $z^{(r)}_v\mapsto\chi(v)z^{(r)}_{gv}$, and every spectral quantity is unchanged. This covers $S$ and the elementary symmetric functions in (4). In (6) the characters cancel, since $\chi(v)\chi(-v)=1$. Reindexing by $w=gv$ replaces $n_v$ by $n_{kw}$. Each term of (4) is a dot product $D_{rs}\cdot D_{r's'}$, so by (6) only the numbers $n_v\cdot n_w$ enter. By (7) and $n_0=0$ these depend only on whether $w=\pm v$ or $w=\pm2v$, and otherwise on $\det(v,w)$ up to sign. The map $k$ preserves these relations because $\det(kv,kw)=\pm\det(v,w)$. Thus $B$ is invariant. In (8) the characters contribute $\chi\bigl(\sum_iu_i-\sum_ir(u)_i\bigr)=1$, because $\sum_ir(u)_i=\sum_iu_i$. Applying $g$ to each label commutes with $r$, so reindexing by $u\mapsto gu$ shows that $G$ is invariant. Therefore $S+B-G$ is invariant under every substitution in $\mathcal A$. Each character average keeps exactly the monomials whose labels sum to zero.

**Lemma 5 (matrix comparison).** For $M\succeq0$ let
$$
 J_0(M)=\sum_{\{[v],[w]\}:\,\det(v,w)\ne0}|z_v|^4|z_w|^4,
 \qquad [v]=\{v,-v\}.
$$
The sum takes unordered pairs of nonzero antipodal classes once. Then
$S+B-G(M)\ge(6/5)J_0(M)$.

**Proof.** The file `certificates/squares.json.gz` gives six real Gram matrices $H_j$ and columns of polynomials $f_j$. The degrees, sizes and multipliers $\mu_j$ are
$$
\begin{array}{c|rrrrrr}
 j&1&2&3&4&5&6\\ \hline
 \deg f_j &4&4&3&3&2&2\\
 \text{label sum}&(0,1)&0&(0,1)&0&(0,1)&(0,1)\\
 \text{size}&780&740&85&80&5&10\\
 \mu_j&1&1&e_2&e_2&e_1 e_3&e_4 .
\end{array}
$$
One additional term uses the third exterior power. For an unordered linearly independent pair $m=(u,v)$ of Weyl labels let $z_m=z_u z_v$. Index 480 columns by $(m,I)$ where $I$ is a three-element subset of $F$ whose sum equals the shift coordinate of $u+v$. Define the matrix
$$
 L_{(m,I),(n,K)}=\bar z_m z_n\,\det M[I,K],
$$
with rows and columns of each minor in increasing order. It is positive because it is the pullback of $\bigwedge^3 M$ under the map sending each coordinate vector to $z_m|I\rangle$. The latter exterior power is positive by diagonalizing $M$. The file `certificates/projection.json.gz` specifies a Hermitian projection $\Pi$ of rank 360 on the 480-dimensional coordinate space indexed by these pairs.

\newpage

The coefficient and sign certificates give
$$
\boxed{\displaystyle
 S+B-G(M)=\mathcal A\left[
 12000\sum_{j=1}^6\mu_j f_j^\dagger H_j f_j
 +600z_0\operatorname{tr}(\Pi L)
 \right],\qquad H_j\succeq10^{-4} I .}
 \tag{9}
$$
Section 10 gives the encodings and exact tests for (9). The trace is nonnegative since $\operatorname{tr}(\Pi L)=\operatorname{tr}(\Pi L\Pi)$. Each multiplier is nonnegative, including $z_0=\operatorname{tr}(M)/5$. The column $f_2$ contains the distinct monomials $z_v z_{-v}z_w z_{-w}$ in $J_0$. Their squared moduli sum to $J_0$, invariant under the averaging. Retaining these squares and the stated lower bound on $H_2$ proves Lemma 5. $\square$

**Role of the matrix term.** The eigenvalue comparison needs the order-sensitive polynomial $B$. The remaining polynomial has zeros at all matrices supported on a commuting line of Weyl labels. This forces restrictions on any positive representation. The matrix $L$ brings in the off-diagonal three-by-three minors while keeping positivity on the required cone. Its entries need not be nonnegative individually.

# The value and its endpoints

**Proof of Theorem 1.** Each $M_T$ in Lemma 2 has spectrum $\lambda$. Apply Lemmas 5 and 4 to each of them to obtain $P(X)\le F_*$. Every state with that spectrum has the same bound. The diagonal $a_*$ attains it by Lemma 2. This proves the minimum formula.

We reproduce Newton's bound [3, Theorem 2]. Put $q=\sum_i\lambda_i^2$ and $g=(a,b,c,d,e)$ in gap coordinates. The table covers the orthant for $27F_*-11q^4$. In $a\le d+e$ the dividing plane here is $a=d$. Yang [5, A011, p. 2] uses $a=e$.
$$
\begin{array}{c|l}
 a\ge d+e & a=u+d+e\\
 d\le a\le d+e & a=d+u,\quad e=u+v\\
 a\le d & d=a+u
\end{array}
$$
In each case the exact expansion gives 494 positive coefficients out of 495, the exception being zero at $c^8$. As the pure eighth powers of all the other variables occur, equality requires $g=(0,0,c,0,0)$. Normalization gives the claimed rank-three spectrum.

For a normalized state, orthogonality of the two-party Weyl basis makes the sum of squared expectation moduli 25. Each modulus is at most one. Hence $P\le1$, with equality only when each modulus is zero or one. On the attaining diagonal the expectations of $W_{0,b}\otimes I$ are the Fourier coefficients of the probabilities. A nonconstant character has distinct values, so modulus one forces a point mass. Otherwise all nontrivial coefficients must vanish, giving the uniform distribution. Both spectra give $F_*=1$ directly. Continuity on the connected ordered spectrum gives the whole range. $\square$

\newpage

# Which states minimize the entropy?

A one-site Clifford is a unitary permuting the Weyl operators up to phases. Two states are locally Clifford equivalent if one can be obtained from the other by such operations on the two sites, allowing a global phase. These operations preserve $P$.

**Theorem 6.** For normalized $X$, let $A=(XX^\dagger)^{1/2}$ and $C=(X^\dagger X)^{1/2}$. Then
$$
 F_*-P(X)\ge \tfrac35\bigl(J_0(A)+J_0(C)\bigr).
 \tag{10}
$$
Equality $P(X)=F_*$ holds exactly for states locally Clifford equivalent to
$$
 \sum_{j\in I} a_j t_j |j,j\rangle,\qquad
 |t_j|=1,\quad I=\{j:a_j>0\},
$$
where $a=a_*$ is the fixed order from Theorem 1. There is no further condition on $t$ for rank at most three. For rank four let $e$ be the missing coordinate. The conditions are
$$
 t_{e+s}^3 t_{e+2s}=t_{e-s}^3 t_{e-2s}\qquad (s=1,2).
 \tag{11}
$$
At full rank take every $t_j=1$. Repeated positive amplitudes require no change.

**Meaning of the loss.** For $M=A,C$ let $q_\ell=\sum_{[v]\subset\ell,\,v\ne0}|z_v|^2$ on each of the six Weyl lines. Write $q=\sum_\ell q_\ell$ and $d=q-\max_\ell q_\ell$. Then $10d$ is the least squared Frobenius distance from $M$ to a matrix diagonal in a Weyl eigenbasis, by orthogonality. Each line has two antipodal classes. Thus
$$
 J_0(M)\ \ge\ \tfrac14\sum_{\ell<k}q_\ell^2 q_k^2
 \ \ge\ \tfrac1{60}\left(\sum_{\ell<k}q_\ell q_k\right)^2
 \ \ge\ \tfrac1{240}q^2 d^2
$$
by Cauchy–Schwarz and $\sum_\ell q_\ell^2\le q(q-d)$. In particular, (10) bounds this distance whenever the purity is near its maximum.

**Proof.** We have $M_U=A$ and $M_V=C^T$. Transposition permutes Weyl labels by a linear reflection and preserves $J_0$. Thus (10) follows from (1) and Lemmas 4 and 5. If $P(X)=F_*$, the nonzero Weyl labels of each positive marginal square root lie on a single line, allowing just the origin. A one-site Clifford sends each such line to the clock axis. Indeed, diagonal phases $\omega^{k j^2/2}$ send $(a,b)$ to $(a,b+ka)$, and the Fourier transform interchanges shift and clock axes up to sign. These unitaries, and also their complex conjugates, are Cliffords. Thus both marginal square roots can be made diagonal by local Cliffords.

\newpage

In those bases write $X=T E$, with $E=C$ diagonal, $T$ unitary and $TET^\dagger=A$. Such a $T$ is obtained by extending the polar isometry arbitrarily between kernels. Let $I$ be the support of $E$. We can use the diagonal entries of $E$ as the Schmidt amplitudes in (1), since the order there is arbitrary. Equality in (1), with the identity on the second system, says precisely
$$
 \langle x|(T^\dagger)^{\otimes4}RT^{\otimes4}|y\rangle
   =\langle x|R|y\rangle\qquad (x,y\in I^4).
 \tag{12}
$$
Both marginal scores equal $F_*$ since their average attains its upper bound. Thus the order on the diagonal of $E$ is optimal.

Taking $x=y=(j,j,j,j)$ in (12) gives expectation one of $R$ on four copies of $T|j\rangle$. Such a unit vector $u$ is a Weyl eigenvector. In fact the expectation is $\tfrac15\sum_v|\langle u|W_v|u\rangle|^4$ by the same slot calculation as in Lemma 2. The sum of squared moduli is five, so some nonidentity Weyl expectation has modulus one. Conversely an eigenvector of a nonidentity Weyl operator gives expectation one, since its line contributes all five squared moduli.

An eigenvector of a Weyl operator with nonzero shift has full coordinate support by the cyclic shift equation. If $|I|<5$, every occupied column of $T$ lives in the coordinate support of $A$, so it is a coordinate ray. At full rank, orthogonal Weyl eigenvectors belong to the same line basis. To see this, the spectral projectors of $W_v$ for $v\ne0$ are $5^{-1}\sum_{k=0}^4\omega^{-kj}W_{kv}$ for $j\in F$. Each has trace one. The trace of the product for independent labels is $1/5$ by Weyl orthogonality. A further Clifford on the left therefore makes all occupied columns coordinate rays. This preserves (12) since the slot average defining $R$ commutes with the fourfold tensor power of a Clifford.

Write $T|j\rangle=t_j|\tau(j)\rangle$ on $I$. If $x,r(x)\in I^4$, equation (12) forces
$$
 r(\tau x)=\tau r(x),\qquad
 \prod_{k=1}^4 t_{x_k}=\prod_{k=1}^4 t_{r(x)_k}.
 \tag{13}
$$
For the resulting permutation support we recover the affine and phase conditions of Yang [5]. The injection $\tau$ agrees on $I$ with an affine permutation of $F$. This is immediate on at most two labels. Every three-element subset of $F$ has a unique midpoint among its elements. Indeed there are five choices of midpoint and two unordered nonzero step pairs, and distinct midpoints would imply $3(a-b)=0$ for distinct labels. For a triple $(a,b,c)$ with $2a=b+c$, the tuple $(a,a,b,c)$ is reflected to $(a,a,c,b)$. Hence $\tau$ preserves the midpoint. This gives an affine extension on three labels. On four labels write the set as $F\setminus\{e\}$. The tuple $(e+1,e+1,e+1,e+2)$ reflects to $(e-1,e-1,e-1,e-2)$, so the images of two distinct labels determine the other two just as for the affine map. On all five labels the same argument using $(a,a,a,b)$ gives preservation of every midpoint, hence affinity by additivity after subtracting $\tau(0)$.

\newpage

Affine permutations are Cliffords. We can undo $\tau$ on the first site and make the matrix diagonal. Every optimal diagonal of amplitudes is an affine relabeling of $a_*$, as shown just below. A simultaneous affine relabeling thus gives the claimed order. Now (12) reduces to the phase condition in (13), since all other entries on both sides are zero. At full rank it also implies that the diagonal unitary of phases maps the uniform vector to a Weyl eigenvector. For a Weyl label $(a,b)$ with $a\ne0$, its recurrence has constant-modulus solutions proportional to $\omega^{u j^2+v j}$ for some $u,v\in F$. Indeed the ratio at $j+a$ and $j$ is a linear phase in $j$, and $2a$ is invertible. Such a diagonal phase is a Clifford. Conversely a positive diagonal in an attaining order gives equality. This proves the full-rank assertion.

For a proper support, consider the multiplicities when $x,r(x)\in I^4$.

* A constant tuple, a tuple with two copies of each of two labels, or one with all four labels distinct keeps its multiset. In the last case the reflection fixes the missing point.
* For $(a,a,b,c)$ with three distinct labels, put $m=(b+c)/2$. If $m=a$ the multiset is unchanged. Otherwise $a$ reflects to the fourth point $m$. To stay in a four-point support, $b,c$ must map to themselves as a pair, as the reflection exchanges $a,m$. It cannot fix both. Exchanging them would give $2a=b+c$, a contradiction.
* For $(a,a,a,b)$ with $a\ne b$, the two reflected labels are $(a+b)/2,(3a-b)/2$. They and the original labels are four distinct points. Their missing point is $e=2a-b$. Writing $s=b-a$ gives precisely (11), with negative steps repeating the same conditions.

Thus (11) is necessary and sufficient in rank four, and the phases are free below that rank. These conditions on the ordered diagonal imply $P(X)=F_*$ by (1).

**Order ties.** Permuting the five spectral variables in the polynomial identity of Lemma 4 shows that $F_5$ for any order equals $S+B$ for its corresponding signs. For these signs (5) writes the difference from $F_*$ with nonnegative gap coefficients, since all edge lengths are one. Vanishing depends only on which gaps vanish. Replace positive gaps by one and test the $32$ binary patterns. For each pattern the set of attaining vectors is exactly
$$
 \{ (a_{*,uj+v})_{j\in F}: u\in F^\times,\ v\in F\}.
$$
Both checks compare the sets exactly. The second loops through all $32\cdot120$ choices using the autocorrelation formula of Section 10. This finishes Theorem 6. $\square$

**Example.** On labels $1,2,3,4$ take $t=(\zeta,\zeta^7,1,1)$ with $\zeta=\exp(\pi i/5)$. The exponents in (11) agree modulo ten. Replacing $7$ by $6$ breaks the relation. At equal amplitudes on this support the former gives the maximum purity on the orbit and the latter gives a strictly smaller value.

\newpage

# Verification

All three data files are JSON, with gzip compression for the two matrix files. The programs use integers, rationals and algebraic numbers. Floating-point optimization played a role in constructing the data only.

## Ordering and endpoint checks

The ordering file uses each sorted string of eight indices as the monomial in the five gaps. Its two lists are the nonzero edge coefficients $(e,d_{me})$ and the pairs $(w_{mj},t_{mj})$ from (5). Edge indices start at zero. Omitted strings denote a zero matrix. The Python verifier substitutes $\lambda_i=\sum_{j\ge i}g_j$ into (3)–(4) and compares twice the symmetric matrices of the two forms at every monomial. It also compares $S+B$ at the attaining signs with the reflection sum. The other verifier tests the scalar forms on the five coordinate vectors and their ten pairwise sums. These determine a symmetric matrix by polarization. It checks the attaining signs separately.

For that second check it suffices to evaluate at all nonnegative integer gap vectors summing to eight. Eliminate the last gap and expand a polynomial of degree at most eight in the products of binomial polynomials $\binom{g_i}{k_i}$ for the other four gaps. Evaluation at the corresponding integer points, in order of total degree, is triangular with unit diagonal. Equality on that grid implies equality on the sum-eight hyperplane, then everywhere by homogeneity. The aligned expression used there is
$$
 \sum_{s,t\in F}\left(\sum_{j\in F} a_j a_{j+s} a_{j+t} a_{j+s+t}\right)^2.
$$
Indeed, only equal shifts contribute on the diagonal. For each shift $s$ the Fourier fourth power of $j\mapsto a_j a_{j+s}$, summed over frequencies and divided by five, is the sum of squared cyclic autocorrelations by orthogonality.

For the endpoint bound in Section 8 one verifier multiplies polynomials on each cone. The other uses mixed finite differences. For a homogeneous octic $H$ and a word of eight variable indices $m_1,\ldots,m_8$ the coefficient of the corresponding monomial is
$$
 \frac{1}{\prod_j n_j!}
 \sum_{I\subseteq\{1,\ldots,8\}}(-1)^{8-|I|}
 H\left(\sum_{i\in I}\mathbf e_{m_i}\right), \tag{14}
$$
where $n_j$ is the multiplicity of $j$ and $\mathbf e_j$ a coordinate vector. Inclusion-exclusion retains just products using all eight increments. There are $\prod_j n_j!$ assignments yielding the specified monomial.

\newpage

## The two matrix files

Encode $(a,b)$ by $5a+b$ in $\{0,\ldots,24\}$. A degree-$k$ term lists its labels and two integers giving the coefficient $a+bh$. For the six scalar blocks, each polynomial in the file is the sum of its listed terms. An upper-triangular list in row order gives the coefficients $u_{ij}$, starting with the entire top row. Let $d$ be the scale and $D$ the correction denominator of that file. The sparse corrections $a_{ij},b_{ij}$ are indexed by position in the same list, starting at zero, and default to zero.

The real symmetric matrix is specified by
$$
 (2-{\bf1}_{i=j})(H_\ell)_{ij}
   = u_{ij}/d + (a_{ij}+b_{ij}h)/D\qquad(i\le j).
$$
One positivity test uses an integer triangular factor as a proposal. After subtracting its scaled product, each residual diagonal exceeds the absolute off-diagonal row sum plus the row bound for the corrections and $10^{-4}$. This is tested with arbitrary-precision integers, bracketing $h$ by integer square roots. The independent test rounds the whole matrix down in quadratic-form order using a diagonal allowance for the row errors. At each Schur elimination a division costs less than one unit per entry. Subtracting the remaining order in units on each diagonal makes this a lower bound by diagonal dominance. All pivots of the lower bounds are positive. This establishes the required bounds on the original matrices.

For the projection file order the pairs $(m,I)$ by the label sum of $m$ in the encoded order, then by sorted $m$ lexicographically, then by sorted $I$ lexicographically. Four integer arrays divided by the common denominator $860706000$ specify $\Pi$ in the basis $1,\omega,\omega^2,\omega^3$. Both procedures check conjugate symmetry, idempotence and trace exactly using $1+\omega+\cdots+\omega^4=0$.

## Checking the octic identity

Regard $z_v$ as formal variables, replacing conjugates by $z_{-v}$. To compare invariant polynomials it suffices to compare the sums of coefficients on every orbit of monomials of label sum zero. Indeed, a character average deletes all others, and an invariant polynomial has a single coefficient on an orbit. The sum on the orbit is unchanged by averaging over its permutations. The enumeration has 420732 neutral monomials in 2045 orbits. Both checks include the zero coefficients.

The Python check extracts the left side of (9) for one representative per orbit. It uses (6)–(8), Newton identities for elementary functions, and the average of left and right multiplication by $M$ for each successive power of $M$. The latter replaces the Weyl phase by its cosine. On the right it expands the six quadratic forms and the minors in $L$. A shear $(a,b)\mapsto(a,b+a)$ shortens the last sum. Its change to a minor coefficient is the phase $\omega^{\sigma(I)-\sigma(K)}$ with $\sigma(I)=\sum_{i\in I}i^2/2$. This follows from $M_{ij}=\sum_b\omega^{(i+j)b/2} z_{i-j,b}$. The checker tests that the corresponding projection entry supplies the inverse phase and that the reduced orbits have size five.

The C++ check instead polarizes $S+B$ by (14) at sums of Weyl matrices. This polynomial evaluation uses principal determinants and the two-by-two odd restrictions of the tensor powers in Section 4. The dot product there is bilinear even at a non-Hermitian evaluation. The extension is legitimate because the formulas for powers and restrictions are polynomial in $M$, with no conjugation of its entries.

\newpage

For $G$ the independent check expands the original $625$ absolute fourth powers of Weyl traces. The ordered pairs of operator labels fall into eleven families under determinant-one changes of labels. The Weyl product law preserves all phases under these transformations, so one expansion times the family size gives the same orbit sums. On the right the C++ program expands the full ordered sum of $480^2$ pairs of projection indices without a shear reduction. It computes the elementary factors in the Gram terms by direct sums of principal minors.

## How to check

With the supplied files in one directory, the commands below run the two checks and a separate set of stress tests. The dependencies and file formats are listed in `README.md` of the archive, [doi:10.5281/zenodo.25745021](https://doi.org/10.5281/zenodo.25745021).

~~~sh
python3 checks/verify.py
python3 independent/recheck.py
python3 stress.py
~~~

The checks confirm the ordering, the uniform bound, all positive matrices required in (9), and equality of the coefficient lists. They do not establish the analytic reductions on their own. Each full check ran in less than a minute on an Apple M5 Max during development. The stress tests include four corrupted certificates, complex phases, rank-deficient spectra, partial coordinate maps and refusal of optimized Python.

# Scope and attribution

The comparison is for the cyclic Weyl operators on each local space of dimension five, pure states and the second stabiliser Rényi entropy. The argument gives no conclusion for larger primes. On 29 December 2026 we searched arXiv, citation indexes, Zenodo, GitHub, the web and public formal-mathematics repositories for the question and related formulations. Table 1 includes special cases from that search. This search cannot establish public priority.

This is a preprint by Aditya Reddy Pullagurla, decomposition.ai. The paper, certificates and verifiers are archived at [doi:10.5281/zenodo.25745021](https://doi.org/10.5281/zenodo.25745021). OpenAI Codex developed the mathematical argument, text and code under his direction. The proof is computer-assisted and has not undergone journal peer review.

## References

[1] G. Busoni, J. Gargalionis, E. N. V. Wallace and M. J. White. *Analytic formulae for non-local nonstabiliserness in bipartite systems of qutrits and ququints*. [arXiv:2603.09155v2](https://arxiv.org/abs/2603.09155v2), 2026; Phys. Rev. A **114**, 042414 (2026), [doi:10.1103/jh55-rmc6](https://doi.org/10.1103/jh55-rmc6). Hypothesis 1, Secs. III–IV and Appendix A.

[2] Y. Yu. *Schmidt attainment on sparse Weyl supports and local optima in odd prime dimension*. Zenodo, 28 November 2026. [doi:10.5281/zenodo.24628516](https://doi.org/10.5281/zenodo.24628516).

[3] T. Newton. *Schmidt Attainment for Two Qutrits and Exact Non-Local Magic Bounds for Two Ququints*. Zenodo, 15 December 2026. [doi:10.5281/zenodo.25217808](https://doi.org/10.5281/zenodo.25217808). Theorems 1–3, 6 and 7, and the four-copy reduction in Lemma 4 (Weyl moment).

[4] EDGE Public (GitHub repository LUOLINGc325/EDGE-Public). *Spectral control and exact attainment of nonlocal stabilizer entropy in odd Weyl systems*. Manuscript 460, revision 31ec5576, Supplement A, Sections 1, 5.2 and 6. <https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/prime-seven-schmidt-attainment/paper.md>. Accessed 29 December 2026.

[5] Y.-G. Yang. *Nonlocal stabilizer entropy in dimensions three and five*. Entry PC-PCE-01-031 of *Problems and Counterexamples*, Volume I, version 1.0.0, GitHub repository yangyangguang1991-tech/problems-and-counterexamples-01, revision fc00ea2d, 27 December 2026. Entry: <https://github.com/yangyangguang1991-tech/problems-and-counterexamples-01/blob/fc00ea2da3026757e4995d3fdd2b01c97e3011dd/entries/031/README.md>. Manuscript A011, pp. 1–5: <https://github.com/yangyangguang1991-tech/problems-and-counterexamples-01/blob/fc00ea2da3026757e4995d3fdd2b01c97e3011dd/entries/031/papers/A011/paper.tex>. Ordering and local maximum: <https://github.com/yangyangguang1991-tech/problems-and-counterexamples-01/blob/fc00ea2da3026757e4995d3fdd2b01c97e3011dd/entries/031/ORDERING.md>. Phases on permutation supports: <https://github.com/yangyangguang1991-tech/problems-and-counterexamples-01/blob/fc00ea2da3026757e4995d3fdd2b01c97e3011dd/entries/031/PHASES.md>.
