---
title: "The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "13 December 2026 · doi:10.5281/zenodo.25135691 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
---

# Abstract

Fix positive integers $n,q$, an integer $b\ge 0$ and $0\le\epsilon<1$. Let $R(n,b,q,\epsilon)$ be the least rank of a rational matrix $Z$ such that $I_n=Z+G+E$ with $2^bZ$ integral, $G\in 2^q\mathbb Z^{n\times n}$ and $\|E\|_F\le\epsilon\sqrt n$. OpenAI's preprint *Arithmetic tensor geometry* (Theorem 2.1) proves a lower bound for this quantity and for every flattening of a product of shared indices. We determine $R$ in two regimes. For $b>0$ and $d=\gcd(b,q)$, if $(4^d-1)^{-1/2}\le\epsilon<\min\{n^{-1/2},\,2^{d/n}-1\}$ then $R=\lceil nq/(b+q)\rceil$. In this window the value can exceed the rounded-up OpenAI bound, for example $3$ against $2$ at $n=3$, $b=2$, $q=6$. For fixed $\epsilon\in(0,1)$, as $n,q\to\infty$ with $b/q\to\lambda\in[0,\infty)$, $R/n\to(1-\epsilon^2)/(1+\lambda)$, so the OpenAI bound is asymptotically sharp. The upper bounds come from an explicit triangular construction over $\mathbb Z/2^{b+q}$. The lower bound in the window is a determinant argument. We then ask when a single approximation of a product of shared indices attains the unrounded value $\rho n_A$, with $\rho=q/(b+q)$, on several cuts $A$ at once. When the denominator $p$ of $\rho$ is prime, this happens if and only if some label is split in the same way by every requested cut and has size divisible by $p$. For composite $p$, divisibility of the product of such sizes is necessary. It is also sufficient when $p$ is a power of two, when $\rho\in\{1/p,1-1/p\}$, and for every $p\le 13$, where two cases use matrices checked by computer. We also find the three-party, four-symbol Pareto frontier of flattening ranks, and give two counterexamples that limit the classification. The proofs are on paper. Exact-arithmetic Python and C++ programs check the constructions and one exhaustive finite case. Preprint, not peer reviewed.

# 1. Introduction and prior work

A *product of shared indices* assigns to each label $e$ a size $s_e$ and a set $S_e$ of parties. Each party in $S_e$ holds a copy of an index in $\{0,\dots,s_e-1\}$, and the tensor $Y$ has entry $1$ when all copies of every label agree and $0$ otherwise. A cut $A$ splits the parties into two nonempty sides. The flattening $Y_A$ has rank $n_A=\prod s_e$ over the labels whose support meets both sides. After deleting zero rows and columns and permuting, $Y_A$ is an all-ones matrix tensored with $I_{n_A}$ (OpenAI, Section 2, which also cites Zhou, Lemma 2.26).

OpenAI's preprint [OAI] studies approximations
$$
Y=Z+G+E,\qquad Z\in 2^{-b}\mathbb Z\ \text{entrywise},\quad G\in 2^q\mathbb Z\ \text{entrywise},\quad \|E\|_F\le\epsilon\|Y\|_F, \tag{1}
$$
which arise from a field trace in arithmetic tensor geometry. Its Theorem 2.1 ("Rank under a norm error and a divisible error", p. 6 of the 11 December 2026 edition) states that for any cut of flattening rank $r$,
$$
\operatorname{rank} Z_A\ \ge\ (1-\epsilon^2)\,r\,\frac{q-\log_2\!\bigl(1+\epsilon/\sqrt{1-\epsilon^2}\bigr)}{q+b}. \tag{2}
$$
The preprint does not discuss whether (2) is attained. We determine the minimum exactly in a window of errors and asymptotically for every fixed $\epsilon$. In the window the exact value comes from a determinant bound (Section 3.2) that can be stronger than (2). For example, at $n=3$, $b=2$, $q=6$ and $\epsilon=15^{-1/2}$ the right side of (2) is about $1.98$, while $R=3$. Bound (2) is sharp in the limit of Theorem 2. We also study the stronger requirement that one approximation be optimal on several cuts at once.

**Related constructions.** Anguas, Dopico, Hollister and Mackey [ADHM] construct triangular matrix polynomials with prescribed invariant factors. Section 3.4 shows that their result gives a second proof of the upper bound in the limiting law (Theorem 2). It does not give explicit error constants or the exact value at finite $n$.

**Search statement.** We found no earlier determination of $R$, exact or asymptotic, and no earlier criterion for simultaneous attainment. We searched on 13 December 2026: arXiv and Zenodo (DataCite) for seven phrasings of the objects in words; GitHub code and pull requests for the source's theorem label and title, together with the issues and pull requests of the repository that hosts [OAI]; Semantic Scholar and Crossref for works citing [ADHM]; and the web. OpenAlex returned HTTP 429 (rate limit) to every request, so its keyword and citation channels were replaced by the Semantic Scholar and Crossref fallbacks. The logs are in the archive. This is not a claim of priority.

**Notation.** Throughout, $D=2^b$, $M=2^{b+q}$, $d=\gcd(b,q)$, $\rho=q/(b+q)=a/p$ in lowest terms. Ranks are over $\mathbb Q$. A *feasible* $Z$ is one for which $G,E$ satisfying (1) exist.

# 2. Results

**Theorem 1 (one cut, exact window).** Let $b,n,q\ge 1$ and $(4^d-1)^{-1/2}\le\epsilon<\min\{n^{-1/2},\,2^{d/n}-1\}$. Then $R(n,b,q,\epsilon)=\lceil nq/(b+q)\rceil$. The upper bound $R\le\lceil nq/(b+q)\rceil$ holds for every $\epsilon\ge(4^d-1)^{-1/2}$. At $\epsilon=0$, $R=n$ for all $b\ge0$.

**Theorem 2 (limiting law).** Fix $0<\epsilon<1$. If $n,q\to\infty$ and $b/q\to\lambda\in[0,\infty)$, then $R(n,b,q,\epsilon)/n\to(1-\epsilon^2)/(1+\lambda)$.

**Corollary 3 (one cut of a product).** Theorems 1 and 2 hold with $I_n$ replaced by any flattening, of rank $n=n_A$, of a product of shared indices, with the relative error $\|E\|_F\le\epsilon\|Y\|_F$.

For Theorems 4–6 fix $h\ge2$ parties, labels with $s_e\ge 2$, and $N=\prod_e s_e=\|Y\|_F^2$. Let $\mathcal F$ be a nonempty set of cuts with $L=\max_{A\in\mathcal F}n_A$, and assume
$$
(4^d-1)^{-1/2}\ \le\ \epsilon\ \le\ \frac{1}{2\sqrt{NL}}. \tag{3}
$$
Since $\log 2>1/2$, (3) gives $\epsilon\le 1/(2n_A)<\min\{n_A^{-1/2},2^{d/n_A}-1\}$, so by Corollary 3 each cut separately has minimum $\lceil\rho n_A\rceil$. Theorems 4 and 5 and Proposition 7 assume (3); Theorem 6 uses only its own hypothesis. Call $A$ *saturated* by $Z$ if $\operatorname{rank}Z_A=\rho n_A$. This forces $p\mid n_A$. A label is *common* to $\mathcal F$ if every cut in $\mathcal F$ splits $S_e$ into the same two nonempty sets (either orientation). Let $R_{\mathcal F}$ be the product of the sizes of the common labels (empty product $1$).

**Theorem 4 (simultaneous saturation).** Assume (3) and $b,q\ge1$.

(i) If some feasible $Z$ saturates every cut in $\mathcal F$, then $p\mid R_{\mathcal F}$.

(ii) If some common label has $p\mid s_e$, then some feasible $Z$ saturates every cut in $\mathcal F$.

(iii) Let $p$ be prime. Then simultaneous saturation is possible if and only if some common label has size divisible by $p$. If (3) holds with $L$ the largest flattening rank over all cuts, the largest number of cuts that one feasible $Z$ saturates is $\max\{2^{h-|S_e|}: p\mid s_e,\ |S_e|\ge2\}$ (zero if there is no such label).

(iv) If $h\ge3$ and $\mathcal F$ is the set of all cuts, then $R_{\mathcal F}=1$. Thus even when $p\mid n_A$ for every cut, so that every separate minimum $\rho n_A$ is attained, no single $Z$ attains all of them.

**Theorem 5 (composite denominators).** Under (3), $p\mid R_{\mathcal F}$ is also sufficient for simultaneous saturation in each of these cases: $p$ is a power of two; $a\in\{1,p-1\}$; $p\le 13$. More generally it is sufficient whenever $1-X^p$ has a divisor $g\in\mathbb Z[X]$ of degree $p-a$ with $g(0)=1$ and coefficients in $\{0,\pm1\}$. The cases $p=9$, $a\in\{2,4,5,7\}$ and $p=10$, $a\in\{3,7\}$ use six explicit $\{0,\pm1\}$ matrices whose required properties were checked by exact computation (Section 4).

**Theorem 6 (one label on all parties).** Let a single label of size $n\ge2$ be shared by all $h\ge3$ parties, and assume $\epsilon\le 1/(2n)$. If a feasible $Z$ saturates one cut, then $\operatorname{rank}Z_{A'}\ge n$ for every other cut $A'$. If moreover $\rho n=n-1$, the minimum over feasible $Z$ of $\max_A\operatorname{rank}Z_A$ is exactly $n$.

**Proposition 7 (a frontier).** For the three-party diagonal tensor with $n=4$, $b=q=18$ and $151031811/274877906944\le\epsilon^2\le 1/64$ (in particular $\epsilon=1/32$), each flattening separately has minimum rank $2$. The set of Pareto-minimal rank triples of feasible $Z$ is $\{(3,3,3)\}$ together with the three permutations of $(2,4,4)$. The minimum of the largest rank is $3$.

**Computational result 8 (binary threshold).** For the three-party diagonal tensor with $n=2$ and $b=q=3$, the smallest relative error $\epsilon$ for which some feasible $Z$ has rank one on all three cuts is $1/\sqrt2$. Within $\epsilon\le1/4$, the upper end of (3), no feasible $Z$ has rank one on two or more cuts.

**Two limits on extending Theorem 4.** (a) *Rounded minima.* For one label of size $3$ on three parties, $b=15$, $q=10$ and $\epsilon=1/8$, (3) holds, $R_{\mathcal F}=1$ for the set of all cuts, and $\rho n_A=6/5$ is not an integer, so no cut can be saturated. The separate minima are $\lceil 6/5\rceil=2$, and the cyclic construction of Section 3.8 with $t=5$ attains rank $2$ on all three cuts with squared relative error $3148801/1610612736<1/64$. So no divisibility criterion of the type in Theorem 4 governs simultaneous attainment of rounded minima. (b) *Large errors.* Computational result 8 shows that above the window the obstruction disappears. For $n=2$, $b=q=3$ it disappears at $\epsilon=1/\sqrt2$, while (3) ends at $1/4$.

# 3. Proofs

## 3.1 The construction behind Theorem 1

Let $m=b+q$ and $k=\lfloor nb/m\rfloor$, so $n-k=\lceil nq/m\rceil$. Work in the free module over $\mathbb Z/M$ with one basis vector ("coordinate") per index $1,\dots,n$, used in order. We emit vectors $x_1,\dots,x_n$ while maintaining an active coordinate $g$, an integer $1\le a\le m$, and a formal $\mathbb Z$-combination $u$ of earlier $x_j$ with $2^ag=u$ in the module. Start with the first coordinate, $a=m$, $u=0$. At step $i$:

* If $a\ge b$: emit $x_i=2^{a-b}g$ and record $Dx_i=u$. If $a>b$, continue with $(a,u)\leftarrow(a-b,\ x_i)$. If $a=b$, the coordinate $g$ is *finished*, and we continue with the next coordinate, $a=m$, $u=0$.
* If $a<b$: let $h$ be the next coordinate. Emit $x_i=g+2^qh$ and record $Dx_i=2^b g=2^{b-a}u$. The coordinate $g$ is finished. Continue with $(g,a,u)\leftarrow(h,\ a+q,\ 2^ax_i-u)$; the invariant holds since $2^{a+q}h=2^a(x_i-g)$.

Each step lowers the remaining exponent budget by $b$ out of $m$ per coordinate, so after $n$ steps exactly $k$ coordinates are finished. Write the recorded relation of step $i$ as $\sum_jA_{ij}x_j=0$ with $A_{ii}=D$. Then $A$ is an integer lower triangular matrix with diagonal $D$.

*Size of the off-diagonal entries.* The coefficients of $u$ have distinct absolute values $2^j$, with $j$ a nonnegative multiple of $d$, $j<b$, and $j<a$ whenever $a<b$. This holds after a reset ($u=0$ or $u=x_i$ with exponent $0$), and the update in the second case appends the exponent $a<b$ to exponents below $a$. All exponents are multiples of $d$ because $a$ stays in $d\mathbb Z$. In the first case row $i$ of $A/D$ has off-diagonal entries $\mp2^{j-b}$. In the second case they are $\mp2^{b-a+j}/D=\mp2^{j-a}$. Either way they have distinct absolute values in $\{2^{-d},2^{-2d},\dots\}$, so each row of $I_n-A/D$ has squared norm at most $\sum_{t\ge1}4^{-td}=1/(4^d-1)$.

*Dropping the rank.* Let $X$ be the $n\times k$ matrix over $\mathbb Z/M$ whose $i$th row is $x_i$ restricted to the finished coordinates. Then $AX\equiv0\pmod M$. Let $P$ be the set of steps at which a coordinate was finished. The vector $x_i$ for $i\in P$ has coefficient $1$ at the coordinate it finishes, and otherwise only $2^q$ at the next coordinate. Thus $X_P$ is unit upper triangular, hence invertible over $\mathbb Z/M$, and $A_{:,P}\equiv -A_{:,P^c}X_{P^c}X_P^{-1}\pmod M$. Let $B$ be $A$ with each column in $P$ replaced by an integer lift of this combination of the columns in $P^c$. Then $B\equiv A\pmod M$ and $\operatorname{rank}B\le n-k$. Equality holds because the columns in $P^c$ are columns of a triangular matrix with nonzero diagonal. Set
$$
Z=B/D,\qquad G=(A-B)/D\in(M/D)\mathbb Z^{n\times n}=2^q\mathbb Z^{n\times n},\qquad E=I_n-A/D .
$$
Then $I_n=Z+G+E$, $2^bZ$ is integral, $\operatorname{rank}Z=\lceil nq/(b+q)\rceil$ and $\|E\|_F^2\le n/(4^d-1)\le\epsilon^2n$.

## 3.2 The lower bound in Theorem 1

Let $C=I_n-E=Z+G$ for a feasible decomposition. Since $\|E\|_{\mathrm{op}}\le\|E\|_F\le\epsilon\sqrt n<1$, $C$ is invertible. By the inequality of arithmetic and geometric means on the squared singular values,
$$
0<|\det C|\le(\|C\|_F/\sqrt n)^n\le(1+\epsilon)^n<2^d .
$$
Let $r=\operatorname{rank}Z$ and expand $\det C$ by multilinearity in the rows, taking each row from $Z$ or from $G$. Terms with more than $r$ rows from $Z$ vanish. A term with $j\le r$ rows from $Z$ lies in $2^{q(n-j)-bj}\mathbb Z\subseteq2^{q(n-r)-br}\mathbb Z$. If $q(n-r)-br>0$, this exponent is a positive multiple of $d$ and $|\det C|\ge2^d$, a contradiction. Hence $r\ge nq/(b+q)$. This is the determinant argument of [OAI, Theorem 2.1] applied to an invertible block. At $\epsilon=0$, $Z=I_n-G$ is integral and congruent to $I_n$ modulo $2$, so it has rank $n$. $\square$

## 3.3 Theorem 2 and Corollary 3

*Lower bound.* The right side of (2), divided by $n$, tends to $(1-\epsilon^2)/(1+\lambda)$.

*Upper bound.* Fix $0<\eta<\epsilon^2$ and keep $K=\lceil(1-\epsilon^2+\eta)n\rceil$ coordinates; on the others put $Z=G=0$ and $E=1$ on the diagonal, which costs $n-K\le(\epsilon^2-\eta)n$ in squared error. If $\lambda>0$, choose a rational $0<u/v<\lambda$ and set $t=\lceil q/v\rceil$. For large $q$, $b'=ut\le b$ and $q'=vt\ge q$. Apply Section 3.1 on the kept block with precisions $(b',q')$. Then $2^bZ$ is integral, $G\in2^{q'}\mathbb Z\subseteq 2^q\mathbb Z$, $\gcd(b',q')\ge t$, and the squared error on the block is at most $K/(4^t-1)\le\eta n$ for large $q$. The rank is $\lceil Kv/(u+v)\rceil$. Let $n,q\to\infty$, then $u/v\uparrow\lambda$ and $\eta\downarrow0$. For $\lambda=0$ keep the identity on the block.

*Corollary 3.* After deleting zero rows and columns, $Y_A$ consists of disjoint copies of $I_{n}$, $n=n_A$. Copying a matrix witness into every copy (zeros elsewhere) preserves rank, the two arithmetic conditions and the relative error. Conversely, for any feasible decomposition some copy carries squared error at most $\epsilon^2 n$ by averaging, and restricting $Z_A$ to that copy does not increase its rank. $\square$

## 3.4 Comparison with [ADHM]

For coprime $u,v$ let $l=u+v$. [ADHM, Theorem 3.1, p. 68], applied to data whose only irreducible factor $X$ has degree one, gives a triangular $l\times l$ polynomial matrix over $\mathbb Q$ of degree $u$ with $u$ invariant factors $X^l$ and $v$ invariant factors $1$, whose off-diagonal entries have degree below $u$ (strictly regular, so the leading coefficient is invertible). Its determinant is a nonzero multiple of $X^{ul}$, so each diagonal entry is a constant times $X^u$. After normalizing and conjugating by a diagonal matrix of powers of a common denominator, the coefficients are integral. Every minor of order $v+1$ is divisible by $X^l$, and some minor of order $v$ has nonzero constant term of $2$-adic valuation $h$. Evaluating at $X=2^t$ with $t>h$ and using the determinantal divisors of the Smith form, the Smith entries after index $v$ are divisible by $2^{lt-h}$. Replacing them by zero and dividing by $2^{ut}$ gives a rank-$v$ witness with divisible error in $2^{vt-h}\mathbb Z$ and relative error $O_{u,v}(2^{-t})$. This gives the upper bound of Theorem 2 by the same block argument. It does not give the explicit constant $1/(4^d-1)$ or the value at finite $n$ in Theorem 1.

## 3.5 Saturated cuts are rigid

Let $Z$ be feasible under (3), $C=Y-E=Z+G$, and $A$ a saturated cut with $n=n_A$.

**Lemma 9 (perturbed minors).** Let $S$ be a square submatrix of $Y_A$ of order $m\le L$ whose columns have norm at most $1$, and $S'$ the corresponding submatrix of $C_A$. Then $|\det S'-\det S|\le e^{1/2}-1<1$. The same holds for rows.

*Proof.* Expand $\det(S-E_S)$ by multilinearity in the columns. By Hadamard's inequality the difference is at most $\prod_j(1+\|E_j\|)-1\le\exp(\sqrt m\|E\|_F)-1$, and $\sqrt m\,\|E\|_F\le\sqrt L\,\epsilon\sqrt N\le1/2$. $\square$

**Lemma 10 (integral minors).** Every minor of order $n$ of $C_A$ is an integer.

*Proof.* Expand by rows as in Section 3.2. Terms with more than $\rho n$ rows from $Z_A$ vanish, and a term with $j\le\rho n$ such rows lies in $2^{q(n-j)-bj}\mathbb Z$ with $q(n-j)-bj\ge0$. $\square$

A row of $Y_A$ is *valid* if, on its side, all copies of each label agree; its *type* is the tuple of values of the labels split by $A$. Valid columns are defined the same way. Invalid rows and columns of $Y_A$ are zero, and a valid row and valid column meet in a $1$ exactly when their types agree. Pick one valid representative row and column of each type. The corresponding submatrix of $Y_A$ is $I_n$. Let $T$ be the corresponding submatrix of $C_A$. By Lemmas 9 and 10, $\det T$ is an integer within distance $<1$ of $1$, so $\det T=1$.

**Lemma 11 (support).** $C_A$ vanishes at every entry whose row or column is invalid. Every entry in a valid row and valid column equals the entry of $T$ at the same pair of types.

*Proof.* Fix the representative columns and replace one representative row by an arbitrary row $w$. Every row of the target still has norm at most $1$. By Lemmas 9 and 10 the new minor is an integer within distance $<1$ of the target minor, which is $1$ if $w$ is valid of the replaced type and $0$ otherwise. Replacing each representative in turn and using Cramer's rule with $\det T=1$, the restriction of $w$ to the representative columns equals the row of $T$ of the type of $w$, or is zero if $w$ is invalid. The transposed argument handles columns. For a valid row $w$ and an arbitrary column, include $w$ among the representatives and apply the column statement. This covers every pair with a valid row, and by transposition every pair with a valid column. For an invalid row and an invalid column, replace a representative row and the representative column of the same type. The two new lines vanish on the remaining representatives by the previous step. So the new minor equals $\pm$ their intersection entry times the complementary principal minor of $T$. The new minor is an integer within distance $<1$ of the target minor $0$, so it is $0$. The complementary principal minor is nonzero by Lemma 9 (its target is an identity, or the empty determinant $1$), so the intersection entry vanishes. $\square$

## 3.6 Proof of Theorem 4

*(i) Necessity.* Suppose $Z$ saturates every cut in $\mathcal F$, and fix $A\in\mathcal F$. Consider a label $e$ split by $A$ into copies $P$ and $Q$. By Lemma 11 applied to $A$, at every nonzero entry of $C$ the copies in $P$ agree and the copies in $Q$ agree. If $e$ is not common, some $A'\in\mathcal F$ either does not split $S_e$ or splits it into sets other than $\{P,Q\}$. In both cases one side of $A'$ contains a copy from $P$ and a copy from $Q$, and Lemma 11 applied to $A'$ makes them agree at every nonzero entry of $C$. Hence at every nonzero entry all copies of $e$ agree. Therefore $T$ is block diagonal, after reordering, with $n/R$ blocks $H$ of size $R=R_{\mathcal F}$, indexed by the values of the non-common split labels.

Each block satisfies $|\det H-1|<1$ by Lemma 9, and $\det H$ is dyadic. The product of the block determinants is $\det T=1$. A dyadic number in $(0,2)$ has nonpositive $2$-adic valuation, and the valuations sum to $0$, so each $\det H$ is an odd integer in $(0,2)$, that is, $\det H=1$.

For a finite abelian $2$-group $U$ annihilated by $M$, let $\gamma(U)=\dim_{\mathbb F_2}U/2U$. Lifts of an $\mathbb F_2$-basis of $U/2U$ generate $U$ (expand successively modulo $2U,4U,\dots,MU=0$), so $|U|\le M^{\gamma(U)}$. Also, $\gamma$ is additive on direct sums. Let $U_H$ be the image of the integer matrix $DH$ in $(\mathbb Z/M)^R$, spanned by its columns. The column lattice of $DH$ has index $|\det DH|=D^R$ in $\mathbb Z^R$, so $|U_H|\ge M^R/D^R=2^{qR}$ and $\gamma(U_H)\ge\lceil qR/(b+q)\rceil=\lceil\rho R\rceil$. The column image of $DT$ modulo $M$ is $\bigoplus_HU_H$. Since $DG\equiv0\pmod M$, it is also the image of the corresponding integer submatrix of $DZ_A$. That submatrix has rank at most $\operatorname{rank}Z_A$, so its column lattice, and hence the image, is generated by at most $\operatorname{rank}Z_A$ vectors. Therefore
$$
\frac nR\lceil\rho R\rceil\ \le\ \gamma\Bigl(\bigoplus_HU_H\Bigr)\ \le\ \operatorname{rank}Z_A=\rho n,
$$
which forces $\rho R\in\mathbb Z$, i.e. $p\mid R$.

*(ii) Sufficiency.* Let $e$ be common with $p\mid s_e$. Insert the matrix witness of Section 3.1 for $n=s_e$ (rank $\rho s_e$, relative squared error at most $1/(4^d-1)\le\epsilon^2$) between the two groups of copies of $e$, oriented by a fixed reference cut, and keep every other label as in $Y$. The decomposition is the tensor product of the matrix decomposition with the indicator of all other labels, so the arithmetic conditions and the relative error are preserved. Every cut in $\mathcal F$ sees the inserted matrix or its transpose, padded by zeros, tensored with an identity of size $n_A/s_e$, so its rank is $\rho n_A$.

*(iii)* For prime $p$, $p\mid R$ means $p$ divides some common size. A family of saturated cuts has a common label $e$ with $p\mid s_e$ and $|S_e|\ge2$. All its cuts split $S_e$ the same way, and the $h-|S_e|$ other parties then choose sides freely, giving at most $2^{h-|S_e|}$ cuts. Conversely the family of all these cuts has $e$ common, so (ii) applies. Under the stated choice of $L$, (3) covers this family.

*(iv)* For $h\ge3$ and any label with $|S_e|\ge2$, some cut puts all of $S_e$ on one side, or splits it differently from a given cut. So no label is common to all cuts, and $p\ge2$ does not divide $1$. $\square$

## 3.7 Proof of Theorem 5

Assume $p\mid R_{\mathcal F}$. Factor the sizes of the common labels into primes and choose prime digits (possibly several from one label) whose product is $p$. This is a local relabeling of each label's index. Order the chosen digits as a mixed-radix expansion of words $0,\dots,p-1$, and leave all other digits and labels unchanged. Fix a reference cut. Every cut in $\mathcal F$ sees a $p\times p$ matrix $H$ placed on the chosen digits with some subset of the digits exchanged between rows and columns (a partial transpose), since different common labels may be reversed independently, tensored with the remaining structure. It therefore suffices to find a matrix $B$ with:

1. $B_{ii}=1$, all entries in $\{0,\pm1\}$, and $B_{ij}=0$ whenever $(j-i)\bmod p>p-a$;
2. every partial transpose of $B$ with respect to the chosen digits, including $B$ itself, has rank $a$.

Given $B$, set $H_{ij}=2^{d(i-j)}B_{ij}$. Writing $i-j$ as a sum of digit contributions shows that the scaling is a product of digitwise row and column scalings, so every partial transpose of $H$ has the same rank as the corresponding partial transpose of $B$. If $i>j$ and $B_{ij}\ne0$, then $i-j\ge a$ and $H_{ij}\in2^{q}\mathbb Z$; put these entries, negated, into $G$. If $j>i$ and $B_{ij}\ne0$, then $j-i\le p-a$ and $H_{ij}$ has denominator dividing $2^{d(p-a)}=2^b$; put these entries, negated, into $E$. Then $I_p=H+G+E$ with $\|E\|_F^2\le\sum_{k=1}^{p-a}(p-k)4^{-dk}<p/(4^d-1)\le\epsilon^2p$. Tensoring as in Section 3.6(ii) gives rank $\rho n_A$ on every cut in $\mathcal F$.

*Circulant case.* If $g\mid 1-X^p$ has degree $p-a$, $g(0)=1$ and coefficients in $\{0,\pm1\}$, put $B_{ij}=[X^{(j-i)\bmod p}]\,g$. Property 1 is immediate. $B$ is a polynomial in the cyclic shift, whose eigenvalues are the $p$ distinct $p$th roots of unity, and exactly $p-a$ of them are roots of $g$, so $\operatorname{rank}B=a$. Exchanging one digit between row and column replaces $j-i$ by $j-i-2(j_\delta-i_\delta)w_\delta$, where $w_\delta$ is the digit's place value. Complementing that digit in both indices ($x_\delta\mapsto r_\delta-1-x_\delta$) has the same effect, and complementing is a simultaneous permutation of rows and columns. So every partial transpose of $B$ is permutation-equivalent to $B$.

*Choices of $g$.* For $a=1$, $g=1+X+\dots+X^{p-1}$; for $a=p-1$, $g=1-X$. For $p=2^k$, $1-X^p=(1-X)\prod_{j<k}(1+X^{2^j})$, and the product of $1+X^{2^j}$ over the binary digits of $p-a$ has coefficients in $\{0,1\}$. For $p=12$ and $a=7,5$ use $(1-X^3)(1+X^2)$ and $(1-X)(1+X^6)$, both dividing $(1-X^6)(1+X^6)$. Prime $p$ is Theorem 4(ii). Composite $p\le13$ not yet covered are $p=9$ with $a\in\{2,4,5,7\}$ and $p=10$ with $a\in\{3,7\}$. For $p=10$, $a=3$ no circulant works, since the irreducible factors of $1-X^{10}$ over $\mathbb Q$ have degrees $1,1,4,4$ and none of their products has degree $7$.

*The six block matrices.* For $p=9$ use digits $(3,3)$ and for $p=10$ digits $(2,5)$; the leading digit indexes blocks. The file `verify/products.py` (function `blocks`) lists the rows of the first block row as strings over $\{+,-,0\}$, and each subsequent block row rotates the block columns one step. The block at $(u,v)$ depends only on $v-u$ modulo the leading radix, so exchanging the leading digit acts like complementing it in both indices, a permutation. Exchanging both digits transposes $B$. So the four partial transposes have at most two distinct ranks, those of $B$ and of the partial transpose in the second digit. Property 1 and rank $a$ of all four partial transposes are checked by exact rational elimination in `products.py`, and again with Gram-matrix ranks in `stress.py`. These checks are part of the proof for these six cases. $\square$

## 3.8 Proofs of Theorem 6 and Proposition 7

*Theorem 6.* Let $A$ be saturated and $A'\ne A$. Then $A'$ splits one side of $A$; transposing if needed, index the rows of $T$ by the label value on that side. By Lemma 9 each diagonal entry $T_{ii}$ satisfies $|T_{ii}-1|<1$ (an order-one minor), and it is dyadic, so its $2$-adic valuation is at most $0$. In the flattening $C_{A'}$ the $n$ positions of the diagonal entries lie in distinct rows and columns. All other intersections of those rows and columns are entries of $C$ whose label copies disagree on the side of $A$ that $A'$ splits, so they vanish by Lemma 11. Thus $C_{A'}$ contains a diagonal $n\times n$ submatrix whose entries have valuation $\le0$. Multiply each of its rows by the inverse of its diagonal entry, which lies in $\mathbb Z_{(2)}$ (the rationals with odd denominator). The corresponding submatrix of $Z_{A'}$ becomes congruent to $I_n$ modulo $2$ over $\mathbb Z_{(2)}$, since $G$ contributes multiples of $2^q$ and $q\ge1$. So it has rank $n$. If $\rho n=n-1$ and no cut is saturated, every cut has rank $\ge\lceil\rho n\rceil=n-1$ and $\ne n-1$, hence $\ge n$. If some cut is saturated, the others have rank $\ge n$. In either case $\max_A\operatorname{rank}Z_A\ge n$, and $Z=Y$ attains $n$.

*A cyclic construction.* For $n\ge3$ and $t\ge1$ let $x=2^{-t}$, $b=3t$, $q=(n-1)t$, and with indices modulo $n$,
$$
v_i=e_i-xe_{i+1}\ (0\le i<n-1),\qquad v_{n-1}=e_{n-1}-x^{-(n-1)}e_0,\qquad Z=\sum_iv_i^{\otimes3}.
$$
The $v_i$ span an $(n-1)$-dimensional space, since $\sum_i x^{i}v_i=0$ telescopes and $v_0,\dots,v_{n-2}$ are independent. Their squares $v_i\otimes v_i$ are linearly independent because each has its own mixed coordinate $e_i\otimes e_{i+1}$. Hence all three flattenings of $Z$ have rank $n-1$. In $v_{n-1}^{\otimes3}$ every term except $e_{n-1}^{\otimes3}$ has coefficient divisible by $2^{q}$, and these go into $G$. In the other cubes every term except $e_i^{\otimes3}$, namely the mixed terms and the diagonal term $-x^3e_{i+1}^{\otimes3}$, has denominator dividing $2^{b}$. These terms have pairwise disjoint supports, and they go into $E$. The squared relative error is $\epsilon_0^2=\frac{n-1}n\bigl((1+4^{-t})^3-1\bigr)$.

*Proposition 7.* Take $n=4$, $t=6$, so $b=q=18$, $\rho=1/2$, $d=18$, and $\epsilon_0^2=151031811/274877906944<1/1024$. Condition (3) reads $(4^{18}-1)^{-1/2}\le\epsilon\le1/8$. If a feasible $Z$ saturates a cut (rank $2$), Theorem 6 gives rank $\ge4$, hence exactly $4$, on the other two. If it saturates no cut, every rank is $\ge\lceil2\rceil=2$ and $\ne2$, hence $\ge3$. The one-cut witness (Theorem 4(ii) with $\mathcal F=\{A\}$) gives $(2,4,4)$. The cyclic construction gives $(3,3,3)$ when $\epsilon\ge\epsilon_0$. These are the only Pareto-minimal triples. $\square$

## 3.9 Computational result 8

For $b=q=3$ multiply by $8$: with $F=8E$, $A=8Z$ integral and $A\equiv8Y-F\pmod{64}$. A rational integer array of rank one across a cut factors as a primitive integer column times an integer row (Bézout). Two independent exhaustive searches establish the result.

1. `verify/binary_minors.cpp` visits all $70{,}554{,}353$ integer arrays $F\in\mathbb Z^{2\times2\times2}$ with $\|F\|^2\le64$. For each, it divides $8Y-F$ and the modulus by their common power of two $c$, which creates an odd pivot, and tests on each cut whether all columns are proportional to the pivot column modulo $64/c$ via $2\times2$ minors. This test is necessary for a rank-at-most-one lift on that cut, and sufficient on a single cut. No array with $\|F\|^2<64$ passes all three cuts, even allowing a separate lift on each cut. At $\|F\|^2=64$ exactly two residues pass, each a single $8$ at position $000$ or $111$, and each lifts to a feasible $Z$ of rank one on every cut (keep one diagonal entry). Since $\|Y\|_F^2=2$, the squared relative error is $64/(64\cdot2)=1/2$.
2. `verify/stress.py` (a) enumerates the $21{,}697$ integer arrays $F$ with $\|F\|^2\le8$ (that is, $\epsilon\le1/4$) and, for each cut, intersects the $96$ primitive directions modulo $64$ allowed by the four columns. It finds that $21{,}673$ residues allow rank one on no cut, $8$ per party allow it only on the cut separating that party, and none allows it on two or more cuts. (b) Without any error bound, it minimizes the distance modulo $64$ from $8Y$ to all products of residues over the $96^2$ ordered pairs of normalized directions in the last two factors. The minimum squared distance is $64$.

Both searches use only integer arithmetic. They classify residues; the lifting statements above are proved by hand.

# 4. Verification

All programs are in `verify/` and use exact integer or rational arithmetic. Python 3.9 or later with the standard library, and a C++17 compiler, are required. Timings are on an Apple M5 Max laptop, single thread.

| Command (run inside `verify/`) | Checks | Time |
|---|---|---|
| `python3 check.py` | Theorem 1 witnesses for all $1\le n\le13$, $1\le b,q\le12$ (1872 cases) and three larger cases: integrality, error recovered by centered reduction mod $2^{b+q}$, error at most $n/(4^d-1)$, rank $\lceil nq/(b+q)\rceil$ | 0.2 s |
| `python3 simultaneous.py` | 900 single-cut witnesses on 3–5 parties (saturated cut has rank $\rho n$, all others $\ge n$); 140 cyclic witnesses (exact error formula, ranks $n-1$); the point $(3,3,3)$ | 0.7 s |
| `python3 products.py` | Theorem 5 witnesses on 100 cuts, including all orientation subsets for digits $(3,3)$ and $(2,5)$ and an extra overlapping label | 0.05 s |
| `python3 stress.py` | Section 3.9(2); frontier witnesses and 40 partial transposes by Gram-matrix ranks; the two examples of Section 2; 19 corrupted inputs; refusal under `-O` | 0.4 s |
| `./minors` (built from `binary_minors.cpp` with `c++ -std=c++17 -O3`) | Section 3.9(1) | 1.0 s |

Expected last lines, in the same order:

```
(17, 18, 84) rank 14 relative error squared
    16781319/584115552256
n=4, b=q=18: (3, 3, 3) relative squared error
    151031811/274877906944
100 product cuts checked
Binary residuals: {(): 21673, (1,): 8, (2,): 8, (4,): 8}
    rank-one threshold squared: 1/2
70554353 arrays, minimum cost passing all three cuts 64,
    only the two single-entry residues
```

(Lines are wrapped here for width.)

Every reported success follows an `assert` (or, in C++, a thrown exception on failure). The Python scripts raise an error when run with assertions disabled (`python3 -O`), since `-O` would remove the checks; `stress.py` confirms this refusal. The mutation tests in `stress.py` include rank changes that preserve residues, residue changes that preserve rank, malformed indices and supports, corrupted signed arrays, and a polynomial that does not divide $1-X^{10}$; each is rejected. Fresh-unzip logs are in `logs/`.

The programs check constructions (upper bounds) and the finite searches of Section 3.9, and for $p\in\{9,10\}$ the properties of the six block matrices. They do not check the lower-bound proofs of Theorems 1, 4 and 6, which are on paper.

# 5. Scope and limits

- Theorem 4 concerns saturation, i.e. the unrounded value $\rho n_A$, inside the window (3). Section 2 shows that rounded minima and larger errors behave differently. The general minimum of the largest flattening rank when saturation is impossible is not determined, except in Theorem 6 and Proposition 7.
- Sufficiency of $p\mid R_{\mathcal F}$ for composite $p$ is open beyond the cases of Theorem 5 (the first open denominators are $14$, $15$ and $18$, with suitable numerators).
- The results concern flattening ranks. They do not determine tensor rank, border rank, or the planar wire cost studied in [OAI].
- Theorem 1 requires $b\ge1$ and the stated window, which is nonempty only for $n<4^d-1$. Outside it, Theorem 2 gives the asymptotics but not exact finite values.
- An independent AI referee read every proof, reran all programs and ran its own mutation tests. It found no mathematical error. The proofs have not been checked by human experts, peer reviewed or formalized in a proof assistant.
- [OAI] is an unrefereed preprint; we use only its Theorem 2.1, whose proof we read and which Section 3.2 reproves in the case needed. [ADHM, Theorem 3.1] was read in the authors' posted version; Section 3.4 is a comparison and is not used elsewhere. Zhou's Lemma 2.26 is mentioned as cited in [OAI] and was not read.
- Code: MIT licence. Text: CC BY 4.0.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems (including OpenAI Codex and Anthropic Claude); the author directed the work.

# References

[ADHM] L. M. Anguas, F. M. Dopico, R. Hollister, D. S. Mackey. Quasi-triangularization of matrix polynomials over arbitrary fields. *Linear Algebra and its Applications* 665 (2023), 61–106. doi:10.1016/j.laa.2023.01.023.

[OAI] OpenAI. Arithmetic tensor geometry. OpenAI Math Release preprint, December 11, 2026 edition, <https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf> (repository commit 0a7d702).
