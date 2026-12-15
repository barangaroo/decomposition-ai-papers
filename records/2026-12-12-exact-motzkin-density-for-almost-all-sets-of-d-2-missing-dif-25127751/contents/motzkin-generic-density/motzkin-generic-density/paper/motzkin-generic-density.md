---
title: 'Exact Motzkin density for almost all sets of $d+2$ missing differences in $\mathbb Z^d$'
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '12 December 2026 · doi:10.5281/zenodo.25127751 · Preprint, not peer reviewed'
geometry: margin=2.55cm
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \setlength{\emergencystretch}{2em}
---

# Abstract

For fixed $d\ge 1$, choose $d+2$ integer vectors in the box of radius $B$ in dimension $d$. Outside a proportion $O_d(B^{-1/20})$, the largest upper density of a set avoiding the given differences equals the best minimum distance to zero achieved by a circle character. A periodic set attains it. For triples in dimension one a result of Davis and GPT-6.2 Astra covers every triple of distinct positive integers. In dimension two our earlier preprint [4] treats families of four vectors and a bounded enumeration. We give a uniform proof for typical inputs in every dimension by averaging integral grids before estimating the cost of paired steps. The proof uses no computer search.

# 1. Introduction and prior work

For a tuple $D$ of vectors in $\mathbb Z^d$, let $\delta(D)$ denote the supremum of the upper densities of sets $E$ with $(E-E)\cap D=\varnothing$. Upper density here is the limsup of the occupied fraction in the centered integer boxes $[-n,n]^d$. Write $\|x\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer. A circle character $x\mapsto\theta\cdot x\bmod 1$ suggests a packing. Take the inverse image of a half-open interval of length
$\min_{a\in D}\|\theta\cdot a\|_{\mathbb R/\mathbb Z}$.
The images of any two points in this packing have circular separation strictly less than this length. We ask when the best such construction is optimal. The maximum of the minimum distance is the *kappa value*, studied for Motzkin's problem in $\mathbb Z$ since Cantor and Gordon [5] (as cited in [1, Remark 6.3]), and the construction above shows that it is a lower bound for the density; Candela, Chamizo and Córdoba prove the analogous lower bound on the circle [1, Theorem 6.2]. For three integer differences, equality is a conjecture of Haralambis [6], stated as Conjecture 3 in Liu and Robinson [7].

Candela, Chamizo and Córdoba [1, Questions 2.8 and 2.10, v4] ask about rationality and periodic attainment for quotients by relation lattices. They establish periodic attainment in relation ranks one and $r-1$ for $r$ differences. With $r=d+2$ differences spanning dimension $d$, the relation rank is two. For $d\ge2$ it belongs to neither of these two regimes. For $d=1$ the relation rank is $2=r-1$, so [1, Section 5] gives periodic attainment but no formula for the value.

Davis and GPT-6.2 Astra [2] prove the character formula for three distinct positive integer differences. We use their idea of orienting a dual graph to extract integral periods. Our earlier preprint [3] treats up to three missing differences generating an infinite subgroup. For four planar differences, [4] gives the formula on specific families, on generating inputs of radius at most three by computation, and on sufficiently large odd dilations of a fixed relation lattice under a slack hypothesis. The last result keeps the shape fixed. Here the relation lattice varies with the integer tuple, and the proof permits a small exceptional proportion with no restriction on the input shape.

The main construction uses two directions in the plane of relations. One gives a supporting line at an optimal character. The other separates an opposite-sign parity point. Rounding either direction to a finite grid can destroy the equality sought. We round both at random, preserving their means. On each grid the required word positions are integral, and the pair counts balance in expectation. This gives an exact upper bound. Counting the kernels where the construction may fail then gives the theorem.

A search on 12 December 2026 of arXiv, OpenAlex including citations to [1] and later work of its first author, Zenodo, GitHub and the web found no earlier proof of the density-one assertion for $d\ge2$. Some automated arXiv searches failed and were supplemented by direct literature searches. Priority remains provisional.

# 2. Result

**Theorem.** Fix an integer $d\ge1$, let $B$ tend to infinity through positive integers and put $r=d+2$. Among all ordered $r$-tuples $D$ from $[-B,B]^d\cap\mathbb Z^d$, all but $O_d(B^{dr-1/20})$ satisfy
$$
\boxed{\displaystyle
\delta(D)=\max_{\theta\in(\mathbb R/\mathbb Z)^d}\min_{a\in D}\|a\cdot\theta\|_{\mathbb R/\mathbb Z}.}
$$
Here $\delta(D)$ is the supremal upper density of subsets of $\mathbb Z^d$ with no difference in $D$. In the equality cases a rational character and a consecutive interval of residues in its finite cyclic image attain the optimum. The same conclusion on the proportion holds for unordered sets by removing repetitions and dividing by $r!$. In particular there are $O(B^{8-1/20})$ possible exceptions for four differences in the plane, even counting sets that generate proper sublattices. The exceptional count is an upper bound. In dimension one the three-distance proof [2] already covers all distinct positive triples.

# 3. Proof

## 3.1. Relation coordinates and the character formula

First, a rational maximizing character exists for every tuple, including rank-deficient ones. On $[0,1]^d$ the objective is piecewise affine on a finite rational polyhedral subdivision, obtained by cutting at integer and half-integer pairings and then comparing the affine pieces. A maximum occurs at a rational vertex. Write $\kappa$ for the maximum in the theorem. If the image of the character has order $q$, then $q\kappa$ is integral. Pulling back the residues $0,\ldots,q\kappa-1$ divided by $q$ gives a packing of density $\kappa$, since the cosets of a finite-index subgroup have equal densities. For a zero step the interval is empty.

View $D$ as a $d\times r$ step matrix. Discard rank-deficient matrices, at cost $O_d(B^{dr-1})$, by vanishing of the first maximal minor. For a fixed nonzero polynomial this counting bound follows by induction on the number of variables. Except where its leading coefficient in the last variable vanishes there are only boundedly many roots per fiber.

The integer kernel now has rank two. Take a basis as rows of $M$. The quotient by the row lattice is the subgroup generated by the steps. An invariant random packing in the ambient group restricts to an invariant random packing there with the same density. Conversely every character of the subgroup extends. Indeed for an integral basis matrix $U$ with columns a basis of the subgroup, take the unique real solution of $U^T\theta=\alpha$ for representatives of the prescribed values on its basis. Rational values extend rationally.

Write $m_i$ for the columns of $M$. Set $\sigma=\sum m_i$, $N(u)=\sum |u\cdot m_i|$ and
$$
\rho=1-2\kappa=\min_{w\in\sigma+2\mathbb Z^2}\max_{u\ne0}\frac{|u\cdot w|}{N(u)} .
$$
Indeed the character values on the steps can be written as $(1-c_i)/2$ with $|c_i|\le1$. The period condition is $Mc\equiv\sigma\pmod{2\mathbb Z^2}$. The least infinity norm realizing w is its gauge in the polygon $M[-1,1]^r$, giving this formula by support lines. The inner maximum can use a facet normal. Such a normal is perpendicular to a nonzero column, since a supporting direction with all pairings nonzero exposes only one point of the polygon. The minimum is attained since the polygon is bounded and $c=\mathbf1$ is feasible. For $\rho=0$ use parity. The upper bound $1/2$ follows by translating along a forbidden step.

For any independent set average its translates along boxes realizing the upper density and take a subsequential limit on finite patterns. This gives an invariant random independent set with that density (compare [1, Lemma 2.2] for the equivalence of the density notions). The same argument works along a Følner sequence. Write $h=1-2\Pr(f(0)=1)$ for such a law with indicator $f$. For $x\in\mathbb Z^r$ denote its image in the quotient by $\bar x$. Use the bit $f(\bar x)$ complemented for odd coordinate sum. Its probability of a change $p(b)$ under displacement $b$ is independent of $x$. We use
$$
p(e_i)=h,\qquad p(e_i+e_j)+p(e_i-e_j)\le 2h\quad(i\ne j).
$$
The first identity holds because the two endpoints cannot both be occupied. For the second, on a coordinate square with zero, one or two occupied corners, the number of disagreements on its diagonals is respectively zero, one or zero. It is at most two minus the number occupied. Take expectations. Reversing a word preserves $p$.

## 3.2. A sufficient condition

A letter denotes one coordinate step and its column in the relation matrix. Signs can be reversed because avoiding a difference excludes its negative. Let one column, indexed by $Y$, be $m_Y=(C,-D_0)$ with $C,D_0>0$. Assume both row sums are odd and write
$$
u=(D_0,C)/(C+D_0),\qquad v=(1-\beta,-\beta),\quad 0\le\beta\le1.
$$
Put $S=\max_i\|m_i\|_\infty$, $K=N(u)$ and $T=1024r^2\sqrt S$.

**Lemma.** If
$$
\min(C,D_0)\ge T,\qquad u\cdot m_i\ge T\ (i\ne Y),\qquad K-N(v)\ge T. \tag{1}
$$
Then $h\ge1/K$. In particular this gives equality when $\rho=1/K$. Note that (1) gives $u\cdot m_i>0$ for $i\ne Y$, and $u\cdot m_Y=0$, so $u\cdot m_i\ge0$ for every column; this is used below. The use of two directions is adapted from the determining pairs of [4, Lemma 5], and the frame in which a parity point becomes $(1,1)$ from [4, Section 4.5]; here $v$ maximizes the gauge of $(1,-1)$ and need not belong to a determining pair.

**Allocating real counts.**

Let $H_i=(u+v)\cdot m_i/2$, $V_i=(u-v)\cdot m_i/2$. Think of $H$ and $V$ as total word displacements in the two edge directions, before scaling. We have
$$
(H_Y,V_Y)=(b,-b),\quad b\ge T/2,\qquad
\sum_i\min(H_i,V_i)=(K-N(v))/2.
$$
Reserve $T/(2r)$ positive single steps in each direction on each letter other than $Y$. This leaves the sum of minima nonnegative and the sum of the two entries of each letter nonnegative. Thus if one entry of a letter is $-t<0$, its other entry is at least $t$. Distribute each demand $t$ among letters with positive remaining minima, taking at most the minimum from any such letter in total. For each portion $a$ assigned to donor $i$ and recipient $j$, put $a$ copies of $e_i-e_j$ in the direction with the negative entry of $j$ and $a$ copies of $e_i+e_j$ in the other. Fill the remaining nonnegative entries with positive singles. Letter $Y$ has no singles since its two entries cancel.

At each assignment take the largest possible portion. Each assignment exhausts a donor or a recipient, so at most $r$ pairs are used in each direction, counting types. A donor $X$ supplies at least $b/r$ to $Y$. Thus in each direction the $r-1$ singles together with $e_X\pm e_Y$ (plus horizontally, minus vertically) form a unimodular basis of moves whose counts are all at least $T/(2r)$. The inverse takes the signed $Y$ entry as the pair count, subtracts that count from the $X$ entry and leaves the other entries alone.

**Rounding the directions and words.** All random choices of grids and words are independent of the random packing. Set $L=\lceil\sqrt S\rceil$, $A=2L$. Round $u_2$ and $\beta$ independently to neighboring multiples of $1/L$ with unchanged expectations. Write the results $c/A,e/A$, so $c,e$ are even and $0\le e\le A$. Moreover $0<c<A$: by (1), $C,D_0\ge T$ and $C+D_0\le 2S$, so $T/(2S)\le u_2\le 1-T/(2S)$, and $T/(2S)=512r^2/\sqrt S\ge 1/L$, so the rounded value lies in $[1/L,1-1/L]$. Put $a=A-c$, $j=(e-c)/2$. Use the square grid with period basis
$$
P=(c+j,j),\qquad Q=(-j,a-j),\qquad n=\det(P,Q)=(ae+c(A-e))/2>0.
$$
Write $u'=(a,c)/A$, $v'=(A-e,-e)/A$. Define $H',V'$ using these rounded directions. For each coordinate the change in either total is at most $2S/L$. Assign to each lifted vertex $(i,k)$ the integral position obtained by flooring each coordinate of
$$
(A/n)(iH'+kV')+\xi
$$
with one uniform vector $\xi\in[0,1)^r$ common to the grid. Indeed $AH'=(a-j)M_{1,*}-jM_{2,*}$ and $AV'=jM_{1,*}+(c+j)M_{2,*}$. The period increments are exactly the two rows of $M$.

On a positive edge start with the continuous counts for its direction multiplied by $A/n$. Randomly round the nonbasis pair counts to adjacent integers preserving their means, using one choice per torus edge and periodic copies. Now use the inverse basis to choose the $r$ basis counts to obtain the exact displacement of the floored positions. These counts are integral. They remain nonnegative. After multiplying by $n/A$, the difference between the exact displacement and the displacement from the preliminary counts (basis counts still real) is bounded coordinatewise by
$$
2S/L+(r+1)n/A\le(4r+6)\sqrt S,
$$
using one floor error, at most $r$ count errors and $n\le A^2$; these bounds are in the units of the continuous counts, i.e. after multiplying the per-edge counts by $n/A$. There are at most $r-1$ nonbasis pair types in each direction, since each assignment exhausts a donor or a recipient. The basis inverse increases the maximum error by a factor of at most two, to $(8r+12)\sqrt S$, which is less than the reserve $T/(2r)=512r\sqrt S$. In particular this rounding works on every outcome.

For each direction the expected **total** counts are $A$ times the original continuous counts. Precisely, condition on the grid, that is, on the rounded directions (hence on $n$) and on $\xi$, and let $N_t$ be the total number of moves of type $t$ over all $n$ edges of one direction on the torus. For nonbasis moves, each of the $n$ edges carries a mean-preserving rounding of $A/n$ times the continuous count, so the conditional expectation of $N_t$ given the grid is exactly $A$ times the continuous count, whatever $n$ is. The total displacements are $AH',AV'$ by summing the periodic floor errors, so their expectations are $AH,AV$. Uniqueness in the fixed basis proves the assertion for all other counts. In particular the expected plus and minus counts of every pair agree, even when individual tori are unbalanced.

**Forcing disagreements.** The bits at the grid positions complement under $P$ and $Q$. For every realization, mark the edges with disagreeing bits on the torus. Around each face there is an even number of marked incidences, because the bit returns to its value around a face. Orient the marked dual edges by Euler circuits. Their signed crossings define a periodic integral cochain on the primal grid, closed by balance at each dual vertex, of absolute value one exactly on the marks. Being closed on the simply connected grid $\mathbb Z^2$, its integral along a path depends only on the endpoints, and by periodicity the integral from $x$ to $x+P$ (or $x+Q$) does not depend on $x$. These periods $p_1,p_2$ are odd since modulo two the integral tracks the bits, which complement under $P$ and $Q$. Let $U,V_0$ be its horizontal and vertical cochain sums on the torus. Summing the period paths over all $n$ starting points gives
$$
(c+j)U+jV_0=np_1,\qquad -jU+(a-j)V_0=np_2.
$$
Hence $U=(a-j)p_1-jp_2$ and $V_0=jp_1+(c+j)p_2$. If $p_1,p_2$ have the same sign take the absolute value of the sum, otherwise of the difference. The bounds are respectively $a|p_1|+c|p_2|$ and $(A-e)|p_1|+e|p_2|$, both at least $A$. Thus there are at least $A$ disagreements.

Condition first on the grid and words, then average. The random packing is independent of the grid and the words and its law is translation invariant, so given the grid and the words the probability of disagreement between the endpoints of an edge is at most the sum of the change probabilities $p(t)$ of its constituent moves, and the conditional expected number of disagreements is at most $\sum_t N_t\,p(t)$. Taking expectations over the grid gives at most $\sum_t \mathbb E[N_t]\,p(t)$. The expected number of disagreements is at most $hAK$ by the union bound along the edge words and the pair inequality applied after averaging. Indeed each single contributes one unit of signed coordinate sum, and a balanced plus and minus pair contributes two units together. The sum of all coordinates of $H+V$ is $K$. Consequently $A\le hAK$, proving the lemma.

## 3.3. Normalization and the exceptional matrices

We may assume $\rho>0$. Choose a minimizing $w$ and an active primitive facet normal $u_0$ with $u_0\cdot w>0$. If this pairing is one, the odd relation $M^Tu_0$ has length $1/\rho$ and complements the bit, giving $1\le h/\rho$ directly. Otherwise $w$ is primitive: $\sigma\not\equiv 0\pmod 2$ since $\rho>0$, so $w\equiv\sigma$ has an odd entry and any common divisor of its entries is odd, and dividing by an odd divisor preserves the coset and decreases the gauge. Choose integral $x$ with $x\cdot w=1$, $z=(-w_2,w_1)$ and shear $x$ by $z$ to write $u_0=kx+l z$ with $k=u_0\cdot w$ and $0<l<k$ by primitivity. Use row coefficients $x,x+z$ as a new unimodular basis. The transformations of the polygon and parity coset are the same. Now $w$ becomes $(1,1)$ and the active direction normalized by $k$ has new coordinates $(1-l/k,l/k)$. Both are positive. A nonzero column it annihilates can therefore be signed as $m_Y=(C,-D_0)$ with both magnitudes positive. This gives exactly $u$ of Section 3.2 and $K=1/\rho$. Sign the other columns for nonnegative pairings with $u$. The parity coset is unchanged under these sign choices.

The parity point $(1,-1)$ has gauge at least $\rho$. Choose a maximizing facet normal $v$ signed to pair positively with it. Since $|v\cdot(1,1)|\le\rho N(v)\le v\cdot(1,-1)$, its coordinates have signs $+,-$ allowing zeros. Normalize their difference to one. Then $N(v)\le K=1/\rho$ and $v$ annihilates a nonzero column other than $Y$.

Since $h\ge \rho$ is exactly the required upper bound for every invariant law, any exception fails at least one inequality of (1). In a box of normalized matrices of height at most $R$, there are at most
$$
O_r(R^{2r-1/2}\log(2R))
$$
such matrices. We can use threshold $1024r^2\sqrt R$. A small $C$ or $D_0$ costs at most $O_r(R^{2r-1/2})$ choices. A small projection of another column costs the same since one coefficient of $u$ is at least $1/2$, leaving $O_r(\sqrt R)$ choices of that component once the other entries are fixed.

For the gap, the set to count is $0\le K-N(v)<T$; the lower bound holds since $v$ maximizes the gauge of $(1,-1)$, so $N(v)\le K$. Fix $Y$, the column $W$ annihilated by $v$, and the signs; each of the $O_r(1)$ choices of labels and signs determines $u$ and $v$ once $m_Y$ and $m_W$ are given. Since $r\ge3$ there is a further column $m_Z$. Write $K-N(v)=\sum_i\big(u\cdot m_i-|v\cdot m_i|\big)$. On the region $v\cdot m_Z\ge0$ the $Z$ term is $(u-v)\cdot m_Z$, and $(u-v)_2=C/(C+D_0)+\beta\ge C/(C+D_0)$; on the region $v\cdot m_Z<0$ it is $(u+v)\cdot m_Z$, and $(u+v)_1=D_0/(C+D_0)+1-\beta\ge D_0/(C+D_0)$. In the first case vary the second entry of $m_Z$, in the second the first entry, with all other entries fixed. Within each sign region (an interval of values of the varied entry) $K-N(v)$ is affine in that entry with slope at least $\min(C,D_0)/(C+D_0)$ in absolute value, so $0\le K-N(v)<T$ holds for $O_r(1+T(C+D_0)/\min(C,D_0))=O_r(1+R^{3/2}/\min(C,D_0))$ values. For fixed $C,D_0$ this leaves $2r-3$ free entries. Summing uses
$$
\sum_{1\le C,D_0\le R}\frac1{\min(C,D_0)}\le 2R\sum_{k\le R}\frac1k=O(R\log(2R)).
$$

## 3.4. Counting step matrices without a generation hypothesis

Put $L_0=B^{d/2}$ and $\eta=B^{-1/40}$. All constants below may depend on $d$. Use Euclidean lengths. For an actual step matrix let $\Lambda$ be its integer kernel, and $\Gamma=\Lambda^\perp\cap\mathbb Z^r$ the saturated lattice containing its rows. Their covolumes coincide, say $\Delta$. Indeed extend a basis of the primitive kernel to a unimodular basis of $\mathbb Z^r$. Orthogonal projection of the complementary vectors gives a basis of the projection of $\mathbb Z^r$ into the row space. Its covolume is $1/\Delta$ by multiplying volumes, and its dual in that space is exactly $\Gamma$ by integrality of inner products with all of $\mathbb Z^r$. Thus $\Delta\ll B^d$ since the step rows generate a full rank sublattice of $\Gamma$.

For each fixed kernel supporting at least one such matrix, the number of possible matrices is at most
$$
O_d\big((B^d/\Delta)^d\big). \tag{2}
$$
To see this, fix one such matrix. Its $d$ rows of length $O_d(B)$ span the real row space. Rounding the coefficients of any vector in that basis gives a point of $\Gamma$ at distance $O_d(B)$. Thus a nearest-point cell of $\Gamma$ lies in a ball of radius $O_d(B)$. Such cells tile up to ties of measure zero, with volume $\Delta$ each by integration over a fundamental domain. The cells about possible rows fit in another ball of radius $O_d(B)$, giving $O_d(B^d/\Delta)$ choices per row. This uses no assumption that the step rows themselves are a lattice basis.

Take a shortest kernel vector $a$ and a basis mate $b$ with projection onto its direction of length at most $|a|/2$. Such a mate exists by primitivity and subtraction of multiples of $a$. Then $|a|\le |b|$ and $\Delta\asymp |a||b|$. For dyadic lengths $|a|\in[H,2H)$ and $|b|\in[J,2J)$ there are at most
$$
O_d(H^r J^{r-1} H)
$$
possible bases. For each $a$, choose a coordinate with $|a_i|\ge |a|/\sqrt r$. Fixing the other entries of $b$ leaves $O_d(H)$ choices for this one, by $|a\cdot b|\le |a|^2/2$. Multiplication by (2) gives at most
$$
O_d(B^{d^2}H^3 J)
$$
step matrices in this range. Sum first over dyadic $J\ll L_0^2/H$, then over dyadic $H\le\eta L_0$. This discards all matrices with $|a|\le\eta L_0$ at cost $O_d(B^{dr}\eta^2)$.

On the remainder $\Delta\gg\eta^2 L_0^2$, $|b|\ll L_0/\eta$. The normalized rows have length $O_d(|b|)$ by the shear estimate below. Explicitly the smaller singular value of the original basis map is $\gg |a|$, so testing a parity representative in $\{0,1\}^2$ gives $\rho\ll 1/|a|$. The gauge-minimizing $w$ has $|w_i|$ at most $\rho$ times the one-norm of row $i$. Hence $N((-w_2,w_1))\ll\rho|a||b|\ll |b|$, and $1/\rho\ll |b|$ since $w$ is nonzero. Each normalized row is obtained with a coefficient vector equal to the normalized active normal plus at most one copy in absolute value of $(-w_2,w_1)$.

Apply the normalized box count at $R\asymp L_0/\eta$ and multiply by $O_d(\eta^{-2d})$ from (2), allowing the finitely many column signs and permutations. Relative to $B^{dr}=L_0^{2r}$ this costs at most
$$
O_d\big(B^{-d/4}\eta^{-(4d+7/2)}\log(2B)\big)
=O_d(B^{-1/20})
$$
since $-d/4+(4d+7/2)/40\le-1/16$ for $d\ge1$. Adding the discarded matrices proves the result.

# 4. Verification

The proof is analytic and combinatorial. It requires no stored certificates, floating-point computations or formal software. In the rounding step the number of edges changes with the rounded directions. The total displacement on each direction is obtained before averaging, so the factor $n$ cancels even when different grids have different orders. In the counting step the use of the saturated perpendicular lattice in (2) accounts for tuples generating proper sublattices.

The archive contains an illustrative script, `verify/sanity.py` (standard-library Python, exact arithmetic, about 1 minute on an Apple M5 Max), which is not part of the proof. It checks two combinatorial steps on small cases: on every grid of Section 3.2 with $A\le6$, exhaustively over all bit patterns that complement under $P$ and $Q$, the minimum number of disagreeing edges is exactly $A$ (11 grids); and $p(e_i)=h$ and the pair inequality hold for the uniform translate of every independent set of the unit-step graph on the tori $\mathbb Z/m_1\times\mathbb Z/m_2$, $2\le m_1,m_2\le5$ (34,719 sets). `verify/mutation.sh` checks that dropping the complementing condition, or the factor $2$ in the pair inequality, makes the script fail.

# 5. Scope and limits

The estimate concerns a fixed dimension and growing boxes. It gives no classification of the exceptional inputs. It leaves open whether equality holds for every four-element set generating the integer plane. The argument has not been formalized or peer reviewed.

# 6. AI disclosure

Aditya Reddy Pullagurla directed the research. OpenAI Codex contributed to the mathematical argument, exploratory computations, drafting and independent AI checks.

# References

[1] Pablo Candela, Fernando Chamizo and Antonio Córdoba. *On sets with missing differences in compact abelian groups*. [arXiv:2408.09301v4](https://arxiv.org/abs/2408.09301v4).

[2] Cinna Davis and GPT-6.2 Astra. [*Haralambis’s conjecture on three missing differences*](https://itsdavis.com/solved-conjectures/results/haralambis-three-differences/proof/). Online proof, November 2026, unrefereed.

[3] Aditya Reddy Pullagurla. *The Motzkin density of at most three missing differences generating an infinite subgroup of a compact abelian group equals the character bound $\kappa$ (discrete core formalized in Lean 4)*. Zenodo, 2026. [doi:10.5281/zenodo.25078174](https://doi.org/10.5281/zenodo.25078174).

[4] Aditya Reddy Pullagurla. *Exact Motzkin densities for four missing differences in $\mathbb Z^2$*. Zenodo, 2026. [doi:10.5281/zenodo.25118332](https://doi.org/10.5281/zenodo.25118332).

[5] David G. Cantor and Basil Gordon. *Sequences of integers with missing differences*. Journal of Combinatorial Theory, Series A 14 (1973), 281–287. <https://doi.org/10.1016/0097-3165(73)90003-4>. Cited as in [1].

[6] N. M. Haralambis. *Sets of integers with missing differences*. Journal of Combinatorial Theory, Series A 23 (1977), 22–33. <https://doi.org/10.1016/0097-3165(77)90076-0>. Cited as in [1] and [7].

[7] Daphne Der-Fen Liu and Grant Robinson. *Sequences of integers with three missing separations*. European Journal of Combinatorics 85 (2020), 103056, <https://doi.org/10.1016/j.ejc.2019.103056>; [arXiv:1611.03940v2](https://arxiv.org/abs/1611.03940v2).
