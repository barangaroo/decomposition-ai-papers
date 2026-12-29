---
title: "The minimum over local unitaries of the second stabilizer Rényi entropy of bipartite qubit states with equal Schmidt coefficients"
subtitle: "Every Schmidt rank, arbitrary qubit bipartitions and all minimizers"
date: "29 December 2026"
author: "Aditya Reddy Pullagurla · decomposition.ai"
doi: "10.5281/zenodo.25747806"
---

**Abstract.** Consider a pure state of two qubit registers, of any sizes, whose $R$ nonzero Schmidt coefficients are all equal. We determine the minimum of its second stabilizer Rényi entropy over all local unitaries, for every rank $R$. The minimum is $-\log_2(f(R)/R^4)$, where $f(R)$ counts the affine cubes of binary labels below $R$ and obeys a two-term binary recursion. It is attained by the state that pairs the first $R$ binary labels on the two sides. Up to local Clifford operations and a global phase, this is the only minimizer. This proves the equal-coefficient case of Sierant's Conjecture 1 for every rank and every qubit bipartition. Earlier results covered ranks at most eight on arbitrary registers, rank nine on at most four qubits per side, powers of two, and ranks $2^n-2$ and $2^n-1$ on two registers of $n$ qubits each. The proof combines cube identities for the stabilizer purity with an induction on dimension and rank. An exhaustive exact-arithmetic interval computation excludes the remaining scalar cases. Two independently written programs perform it.

# The question and the answer {-}

For a bipartite pure state, the nonlocal stabilizer entropy is the smallest stabilizer Rényi entropy over local unitaries. On qubits this minimum is conjectured to be attained by the computational-basis representative, which assigns the Schmidt coefficients in decreasing order to matching binary labels. The conjecture was proposed in [9, 10, 11] and is stated as Conjecture 1 of Sierant [1]. We prove this for flat spectra, where all nonzero Schmidt coefficients are equal, at every rank and for registers of any sizes. We also describe all minimizers.

**Theorem 1.** Let $d,e$ be powers of two and $1\le R\le\min(d,e)$. Among unit vectors in $\mathbb C^d\otimes\mathbb C^e$ of Schmidt rank $R$ whose nonzero Schmidt coefficients are equal, the minimum second stabilizer Rényi entropy is
\[
                -\log_2\big(f(R)/R^4\big).
\]
The minimizers are exactly the local Clifford images, up to global phase, of
$R^{-1/2}\sum_{0\le i<R}|i,i\rangle$, using binary order. In particular this allows unrestricted complex local unitaries and either number of unused local qubits. For a power of two $a$ and $0\le b\le a$ the evaluation rules are
\[
 \begin{split}
 f(0)&=g(0)=0,\qquad f(a)=a^4,\quad g(a)=a^3,\\
 f(a+b)&=a^4+14a g(b)+f(b),\qquad
 g(a+b)=a^3+6ab^2+g(b).
 \end{split}                                                     \tag{1}
\]

For example $f(3)=45$, so the minimum at rank three is $\log_2(9/5)$. At every power of two the minimum is zero, attained by stabilizer states. Figure 1 shows the minimum for $R\le128$.

![The minimum second stabilizer Rényi entropy $-\log_2(f(R)/R^4)$ of a flat Schmidt spectrum of rank $R$, computed exactly from (1). It vanishes at the powers of two. Each interval between consecutive powers repeats the previous profile at twice the scale, with smaller corrections from (1).](paper/figures/minimum.pdf){width=96%}

| Source | Spectra | Registers | Conclusion |
|:---|:---|:---|:---|
| Qian and Wang [2] | rank two | two qubits | minimum over local unitaries |
| Franchini and Giampaolo [11] | all spectra | one qubit on one side | conjecture holds |
| Sierant [1, Theorems 1, 2] | dyadic staircases; rank at most six | arbitrary | conjecture holds |
| Xiao [3] | rank seven | arbitrary | conjecture holds |
| Yu [4]; Kang [12] | all spectra | three qubits per side | conjecture holds |
| Singh [13] | at least $d-2$ equal amplitudes, zeros counted | two registers of dimension $d$ | conjecture holds (research note) |
| Saturnboots [5] | rank at most eight | arbitrary | conjecture holds (preprint) |
| Yang [6] | ranks eight and nine | at most four qubits per side | conjecture holds (repository entry) |
| Theorem 1 | flat, every rank | arbitrary | minimum and all minimizers |

**Table 1.** Earlier exact results on Sierant's conjecture. Flat spectra of power-of-two rank are dyadic staircases. Flat ranks at most eight are covered by [5], and rank nine on at most four qubits per side by [6]. The row [13] contains the flat ranks $2^n-2$ and $2^n-1$ on two registers of exactly $n$ qubits. Theorem 1 is new for flat ranks of nine or more that are not powers of two, except rank nine with at most four qubits per side and ranks $2^n-2$, $2^n-1$ on two $n$-qubit registers, and for the description of all minimizers at every rank.

**Dependencies.** The proof uses three companion results, archived with this paper at [doi:10.5281/zenodo.25747806](https://doi.org/10.5281/zenodo.25747806) in the folder `companions/` (one subfolder each, listed in `README.md`), each with its own proof and exact verifiers: the sharp fourth Pauli moment of contractions [A], optimal pairing with a flat leading block [B], and flat ranks that are differences of two powers of two [C]. We use from [C] the cube formula (4), the Bell decomposition before (8), and the inverse and opposite-frame arguments there, which follow Yu [4, Rounds 5 and 6]. Eighth-root subadditivity of the stabilizer purity, a triangle inequality of Gowers type, also appears as Theorem 1 of Ximing Wang [7] and is used in Yu [4, Round 5]. We prove the required form below. The scalar inequalities use an exhaustive integer calculation. Section 11 specifies the domains and the replay.

# Moments and conventions

For unsigned Hermitian Paulis on qubits (tensor products of $I,X,Y,Z$), set
\[
 P(\psi)=\frac1{de}\sum_{R_1,R_2}
       \langle\psi|R_1\otimes R_2|\psi\rangle^4,\quad
 \Phi_d(N)=P(\operatorname{vec}N),\quad
 \Gamma_d(N)=\frac1d\sum_S|\operatorname{Tr}(NS)|^4.
\]
Vectorization uses the entries as coefficients. The entropy on unit vectors is $-\log_2 P$. The operator $F_R$ projects onto the first $R$ labels. We first prove the following.

**Theorem 2.** For every power of two $d$ and every orthogonal projection $E$ of rank $R$ on $\mathbb C^d$,
\[
       \Phi_d(E)\le f(R),                                          \tag{2}
\]
with equality only on the Clifford conjugates of $F_R$. Clifford unitaries permute the Paulis up to signs.

We often choose a unit $a$ which is a power of two. With this unit, write $\mathrm{tr}=\operatorname{Tr}/a$, $D=d/a$, and suppress the dimension on $\Gamma=\Gamma_d/a^3$, $\Phi=\Phi_d/a^4$. Thus $\Gamma(X)=D^{-1}\sum|\mathrm{tr}(XS)|^4$. All Schatten norms use $\mathrm{tr}$, so $H(X)=\Phi(X)^{1/8}\le\|X\|_2$ by Pauli Parseval. When taking a block in half the space or changing operators the unit stays fixed, with $D$ adjusted to the new dimension.

On $V=\mathbb F_2^3$ take the unit vector
\[
  \Theta_d=d^{-2}\sum_{u:V\to\mathbb F_2^{\log_2 d}\,\mathrm{affine}}
                          \bigotimes_{i\in V}|u(i)\rangle .
\]
Use conjugation at vertices with odd coordinate sum, denoted by $[i]$. Write $T_J(X)$ for $D^4$ times the expectation in $\Theta_d$ of $\bigotimes_i X_i^{[i]}$, with $X_i=X$ on $J$ and $I$ elsewhere. We use different inputs in the same expression as needed. Write $T_j$ for the average over the $j$-subsets. The cube identity is $T_8(X)=\Phi(X)$. Indeed at a fixed shift the fourth power of the absolute Walsh sum for the Pauli expectation has two conjugates. Summing frequencies forces four input labels with zero sum and their four translates, with opposite conjugations on the translate. This gives the affine cube sum on each register with parity as stated. This is the expansion of the expectation above.

An affine basis and its complement each specify the whole map. Thus the marginal on a basis is maximally mixed, and Cauchy across the two bases bounds a full contraction by $\prod_i\|X_i\|_2$ in modulus. The marginal on a plane is $d^{-4}\sum_S S^{\otimes4}$. The four labels sum to zero and maps agreeing on the other plane can differ here by a common translation. The resulting matrix entries equal $d^{-3}$ precisely in that case. On a plane and one more vertex the marginal is the product of that marginal and $I/d$, since the three remaining vertices specify the other plane. Conjugation signs of a Pauli cancel around a plane. Thus for a positive contraction $E$ of trace $r$ we have
\[
  T_j=D^{4-j}r^j\ (j\le3),\qquad T_4=(4r^4+D\Gamma(E))/5,\qquad
  T_5=r\Gamma(E).                                                \tag{3}
\]
Here 14 of the 70 four-sets are planes, the others are bases, and each five-set contains exactly one plane.

Define
\[
 W(E)=28T_6(E)-8T_7(E)+T_8(E).
\]
On the outcomes of the eight binary tests $E^{[i]},I-E^{[i]}$, the weight for $k$ successes, before scaling by $D^4$, is
$\binom{k}{6}-\binom{k}{7}+\binom{k}{8}$. It is zero up to five, then $1,6,21$. It increases with $k$ and is at most $21\binom{k}{5}/56$. Consequently $0\le W(E)\le21r\Gamma(E)$ and $W$ is monotone for the positive semidefinite order. To see the latter, changing one test upwards changes the expectation by a sum of products of positive operators weighted by successive differences. Similarly $\Phi$ is monotone on positives. For Hermitian arguments the four-copy operator $D^{-1}\sum S^{\otimes4}$ is positive, since after scaling it is a group average. This gives monotonicity of $\Gamma$ on positives as well. Binomial expansion gives
\[
 \Phi(I-E)=D^4-8D^3r+28D^2r^2-56Dr^3+56r^4+
                       14(D-4r)\Gamma(E)+W(E).                    \tag{4}
\]
The values of $\Gamma$ and $T_j$ for $j\ge5$ are preserved on fixing extra leading bits to zero on the support, as the measured positions contain a basis fixing those bits on both maps. Simultaneous Clifford coordinate changes preserve these tests. For the changes used here, affine relabelings preserve maps. Single-bit phase acts trivially with the stated conjugations, since the weights on the two parity planes differ by a multiple of four for an affine bit. Hadamard fixes the uniform superposition on the self-dual linear code of 16 affine words. These gates allow any signed nonscalar Pauli to be sent to $Z$ on the first bit.

# Profiles and induction

On a diagonal projection in binary order the plane and cube counts are $g,f$. In units one they count respectively zero-sum quadruples and affine cube maps taking values below the rank. Splitting on the leading bit gives (1) since a nonconstant affine bit is the indicator of a plane and there are 14 such words. Scaling the rank by a power of two multiplies the counts by its third and fourth powers. Extend $g,f$ to nonnegative dyadic arguments by this rule, and to real arguments by continuity. Indeed both increase weakly and
\[
 g(y)-g(x)\le 4y^2(y-x),\qquad f(y)-f(x)\le 8y^3(y-x)
                 \quad(0\le x\le y).                             \tag{5}
\]
Count a changed vertex and complete it to an affine basis. In the chosen units the values at rank $r=R/a$ are exactly the scaled ones. We have $g(y)\le y^3,\ f(y)\le y^4$ by keeping a basis, and $g(y)\ge y^4/h$ for $y\le h$ a power of two by the identity Pauli. The latter includes dyadic powers below one. In a space of size $h$, complementation followed by reversing the order gives
\[
         g(h-y)=( (h-y)^4-y^4)/h+g(y)                             \tag{6}
\]
since only the identity coefficient changes in magnitude.

We use the fourth moment theorem, Theorem 1 and (4) [A] for
\[
   \Gamma(A)\le g(\mathrm{tr}A),\quad 0\le A\le I,\qquad
   g(y+z)\ge g(y)+g(z).
                                                                    \tag{7}
\]
At integral physical rank equality on a projection forces Clifford conjugacy to the prefix. The trace theorem uses a fractional final coordinate, whose value is bounded by our continuous extension. In (1) unwind all complete leading bits. For the final remainder $y$ smaller than the physical mesh $m=1/a$, the fractional contribution is $y^4/m\le g(y)$. Superadditivity follows first at dyadic inputs by common scaling, then by continuity.

We induct on physical dimension, and within that on physical rank in increasing order. The zero projection is automatic. At dyadic rank (a power of two) the sorted unit state is a stabilizer of purity one. Equality forces a stabilizer by Parseval because each squared expectation must be zero or one. Its reduced states are normalized code projections by partial trace of the signed group average. A code projection here means the common fixed space of commuting signed Paulis with no negative identity. Simultaneous Pauli elimination makes it a binary subcube.

Now let $a<R<2a$, with $a$ a power of two. Use unit $a$, put $r=1+t=R/a$, $p=f(r)$ and suppose $\Phi(E)\ge p$. If $0<t\le1/16$, the small tail theorem, (3) and the equality argument [B] gives (2). In that bound take the shorter list to be $R-a$ ones. The shorter positive orbit in dimension $d$ satisfies (2) by rank induction, and its sharp $\Gamma$ and equality follow from (7). These are all the shorter-list optima needed in that dimension. Below we use the two ambient cases $D\ge4$ and $D=2$. In the latter, if $u=1-t$ is a power of two, put $E'=I-E$, $\delta=g(u)-\Gamma(E')$. The prefix of size $u$ is a binary affine subspace. Its hit set on an affine cube is empty or an affine flat, so has no size five, six or seven. Thus $W_{\rm prefix}=21T_5=21u g(u)$ by the exact weights in Section 1. The complement is a translate of the required prefix. By (4) we have $0\le14(2-4u)\delta\le W(E')-W_{\rm prefix}\le-21u\delta$, since $u\le1/2$. This forces the prefix orbit by (7). In larger registers the computation in Section 6 includes $t=1/2$ directly.

In half the dimension the induction hypothesis gives for any positive contraction of scaled trace $y$ an upper bound $\widehat f(y)$ for $\Phi$, the linear interpolation between adjacent points of the physical grid. Indeed $\Phi=H^8$ is convex by Section 3, so at fixed trace one can move two interior eigenvalues to an endpoint until only one remains, then interpolate in the last entry. Any coarser dyadic grid of mesh a multiple of $1/a$ also gives an upper bound when used instead. On an aligned cell $[i m,(i+1)m]$ unwind the set bits of $i m$ in (1), with $0\le v\le m$ left over. The formula is a nonnegative sum of constants, linear and quadratic functions with nonnegative coefficients, and multiples of $g(v),f(v)$. Every term is below the chord of its endpoints since $g(v)\le v^3,\ f(v)\le v^4$. Interpolating on a finer grid preserves this upper bound. We keep the physical mesh for differences from $f(r)$ at a grid endpoint.

# Analytic tools

**Reflection.** Split the cube into parallel planes paired by translation by an odd vector outside the plane direction. Such a vector exists since odd vectors span $V$. The matrix of $\Theta_d$ in this split is $P_4/d$ where $P_4=d^{-2}\sum_S S^{\otimes4}$ is a real orthogonal projection. Its entries are $1/d$ inside the classes of zero-sum quadruples differing by common shifts, zero elsewhere. For products $X,Y$ on the two planes the expectation is $\operatorname{Tr}(P_4 X P_4 Y^T)/d^2$. Hilbert–Schmidt Cauchy bounds the modulus by the geometric mean of the expectations on $(X,\bar X)$ and $(\bar Y,Y)$. The translation reverses parity. Applying this successively on the three coordinate splits with the respective coordinate translations bounds the full multilinear expression in modulus by $\prod_i H(X_i)$, because each final leaf has identical inputs before parity conjugation. Expansion of $H(X+Y)^8$ now proves the triangle inequality. Homogeneity and positivity away from zero follow from the Pauli definition.

**Four-copy bounds.** In an orthonormal basis use the nonnegative diagonal weights of $\frac1d\sum S^{\otimes4}$ divided by $a^3$ in our units. Every three-site marginal has weights $1/a^3$ by partial trace. For a positive $B$ the weighted sum of the product of its four eigenvalues is $\Gamma(B)$. Hölder on four triples gives
\[
            \Gamma(B)\le(\mathrm{tr}B^{4/3})^3.                   \tag{8}
\]
If $E$ is a projection and $Y=ESE$ has squared norm $b_S=\mathrm{tr}(Y^2)$, diagonalize $Y$ on its support within $E$ and restrict the weights to the four copies of $E$. Their sum is $\Gamma(E)$. Take absolute eigenvalues. The product of four is the product of the four triple products of squares each raised to $1/6$. Hölder with the remaining exponent $1/3$ gives $\Gamma(Y)\le b_S^2\Gamma(E)^{1/3}$. By expansion in Paulis,
\[
 \Phi(E)=\frac1{Da^2}\sum_S\Gamma(ESE),\qquad
 b_S=D^{-1}\sum_T\chi(S,T)\,\mathrm{tr}(ET)^2,\qquad
 \frac1{Da^2}\sum_S b_S^2=\Gamma(E),
\]
where $\chi$ is the commutation sign. Indeed the first averaging factor is $1/(ad)$ after dividing the physical eighth and fourth moments by $a^4$ and $a^3$. For the third identity the Walsh matrix has squared row norm $d^2$. Transposing a Pauli on one register only contributes a sign. Thus with $q=r/D$ and $\gamma=\Gamma(E)/r^3$,
\[
          \Phi(E)/r^4\le \gamma^{4/3},\qquad q\le\gamma\le1.       \tag{9}
\]
The bounds on $\gamma$ use the identity Pauli in $\Gamma(E)$ and the trace bound with Parseval respectively. In the row average for $\Phi$ the identity row contributes $\gamma/(Da^2r)$ after division by $r^4$. We use the uniform bound on all rows.

**Stabilizer inverse.** We use the proof in transfer, section on fidelity [C]. For squared overlap at most $J$ with every stabilizer, where $.854\le J\le1$, a unit vector has purity at most
\[
 B_*(J)=1-4J(1-J)(2J-1)^2.
\]
If the purity is at least $b>3/4$ some squared overlap is at least
$K(b)=(1+\sqrt{(1+\sqrt{4b-3})/2})/2$.
The derivation there gives the threshold $(1+1/\sqrt2)/2<.854$. Stabilizers have flat dyadic Schmidt rank. Two distinct stabilizer rays have overlap modulus at most $1/\sqrt2$ by taking the trace of the product of their group averages. Different signed groups either have an incompatible common sign or have intersection of size at most half the group.

# Splitting an orthogonal projection

Take a signed nonscalar Pauli maximizing the trace against the projection, and send it to $Z$ on the first qubit. For a projection of trace $r$ at most $D/2$ write
\[
 E=\begin{pmatrix}A&C\\ C^*&B\end{pmatrix},\quad
 s=\mathrm{tr} B,\quad c=\mathrm{tr}(CC^*),\quad \alpha=r-2s.
\]
The smaller blocks act in dimension $D/2$. Factor $E=VV^*$ with $V$ isometric and split $V$ into block rows. Their Gram matrices sum to the identity. In the resulting principal-angle bases the entries of $B,A$ on $ar$ labels are $d_i,1-d_i$ with $0\le d_i\le1$, and the singular values of $C$ are $\sqrt{d_i(1-d_i)}$. There is room for those labels on both sides. Thus
\[
 0\le s\le r/2,\quad 0\le c\le s(1-s/r),\quad
 x=\mathrm{tr}A^2=r-s-c,\quad y=\mathrm{tr}B^2=s-c,\quad
 \ell=y-s^2/r .
\]
The last quantity is the sum of squared centered $d_i$ divided by $a$. On any $ak$ of the labels their sum in units $a$ differs from $ks/r$ by at most $\sqrt{k(r-k)\ell/r}$ by centering both lists and applying Cauchy.

For any split the squared traces of the two anticommuting Pauli branches sum to $2Dc$ by Parseval, and each is at most
$m=\min(\alpha^2,4\|C\|_1^2)\le\min(\alpha^2,4rc)$.
The two commuting branches at $S$ have traces $A_S\pm B_S$ with $A_S=\mathrm{tr}(AS)$ and similarly for $B$. Hence $|A_S|+|B_S|\le\alpha$ at nonscalar $S$. We use
\[
 \begin{split}
 \Gamma(E)&\le r^4/D+\alpha^2(r-r^2/D-2c)+2cm,\\
 \Gamma(E)&\le\Gamma(A)+\Gamma(B)+6s^2 x+2cm.
 \end{split}                                                       \tag{10}
\]
The second line follows by expanding the two fourth powers and bounding $|B_S|\le s$. Also $\Gamma(B)\le s^2y$. A sum of squares of nonnegative entries with mass $v$ and cap $M$ is at most
\[
 S(v,M)=nM^2+(v-nM)^2,\qquad n=\lfloor v/M\rfloor
\]
by shifting mass to caps. Use zero at $M=0$. This upper envelope increases with both arguments.

To use individual caps $X,Y$ for the two nonscalar block traces, let
\[
 L(X,Y,\alpha)=\max_{0\le b\le X,\,0\le h\le Y,\,b+h\le\alpha}
       \left(b^2+h^2+\frac{4b^2h^2}{b^2+h^2}\right),
\]
taking zero at the origin. It bounds the ratio of the sum of the two fourth powers to the sum of their squares. The objective increases coordinatewise. Trim $X,Y$ to $\alpha$. If both allow $\alpha/2$, use $\alpha^2$. Otherwise take the larger value at $(X,\min(Y,\alpha-X))$ and $(\min(X,\alpha-Y),Y)$. On the cut edge the expression is convex in $bh$ (substitute $b^2+h^2=\alpha^2-2bh$), and the product is monotone on either side of the midpoint. This proves the formula.

We also use a cube bound for a general positive contraction in blocks $A,C,C^*,B$. Let $A_8,B_8$ bound $\Phi(A),\Phi(B)$ and $M_8$ bound any two parallel planes with four inputs $A$ and four $B$. We may take
\[
 M_8=\min\{\sqrt{A_8 B_8},\ \mathrm{tr}(A)\Gamma(B)\}
\]
by reflection and by keeping only the $B$ plane and one outsider. Write $G_C=(\mathrm{tr}|C|^{4/3})^3$. Then
\[
 \begin{split}
 \Phi(E)&\le A_8+B_8+14M_8+16c^4\\
 &\quad+28\left[\min\{c^2\sqrt{A_8},\mathrm{tr}(A)G_C\}
       +6\min\{c^2\sqrt{M_8},\mathrm{tr}(B)G_C\}
       +c^2\sqrt{B_8}\right].
 \end{split}                                                       \tag{11}
\]
We may use any valid $M_8$ in this inequality. Expand the first bits of the two maps in the cube. They are independent affine bit words, and the remaining contraction has the normalization of the smaller dimension. For matching words we get the first three terms. Complementary words cost $16c^4$ in total by the basis bound. The 224 other pairs differ on a plane, with respectively $28,168,28$ cases having four, two or zero $A$ on the other plane. Reflection duplicates the latter plane and duplicates the off-diagonal plane at cost at most $c^4$ before the geometric mean. In the case of two $B$ their copies and originals form a plane.

For the second options inside the minima, apply polar decomposition and Cauchy on the four off-diagonal sites, leaving the other positive factors in both forms. This replaces those sites by positive absolute values of $C$ or $C^*$, with conjugations as prescribed. Drop all remaining factors except one $A$ or one $B$, which are contractions. The plane and one outsider rule, Hölder over Pauli traces and (8) give the stated bounds. All word counts also appear in `verify/patterns.py`.

# Support at the large block

In this section $D\ge4$, $r=1+t$ and the split is of $E$ itself. Let $e$ be the sum, divided by $a$, of the smallest $a$ of the $d_i$. Let $P=p^{1/8}$. We have
\[
 e\ge \max(0,s-t,s/r-\sqrt{t\ell/r}),\qquad
 H(A)\le P-\tfrac12(P+\sqrt{P^2-1})e .                             \tag{12}
\]
For the second bound take $F$ to be the projection on the $ar$ labels and let $v$ be the largest $d_i$ in the first $a$. If $v=0$ use $A\le F$. Otherwise
\[
 A\le(1-v)F+vY,\qquad
 Y=\operatorname{diag}((1-d_i/v)_+)
\]
on these labels and zero elsewhere. We have $\mathrm{tr}Y=1-e/v$. Induction gives $H(F)\le P$, while $H(Y)\le\sqrt{1-e/v}$. Use the triangle inequality and $P-y\ge(P+\sqrt{P^2-1})(1-y^2)/2$ for $0\le y\le1$, by completing the square. The first bound is the centered-sum estimate and the capacity of the other labels.

For the stabilizer inverse take
\[
 J_0=\max\big(.854,(r-s)^2/(2x),1/(2x)\big),\qquad
 J=\min(1,\max(J_0,(1-e)^2/x)).
\]
Then $\Phi(A)\le x^4 B_*(J)$. Indeed the overlap with a flat rank $ak$ state is bounded by the sum of the top $ak$ eigenvalues in our units, divided by $\sqrt{kx}$, by the singular value trace bound. For $k\le1/2$ use $A\le I$, at $k=1$ use $1-e$, and for $k\ge2$ use the full trace. This also implies that if $\Phi(A)/x^4\ge b>3/4$ and $K(b)>J_0$, then $e\le1-\sqrt{xK(b)}$.

A further estimate uses a support functional of $H$ at $A$ in the real space of Hermitian matrices. Write it as $\mathrm{tr}(g_0\,\cdot)$, with value $H(A)$ at $A$ and bounded by $H$ everywhere. Such a positive $g_0$ is given by the gradient, since $A\ne0$ and the polynomial $\Phi$ has nonnegative derivatives in positive directions at a positive argument. We have $\mathrm{tr}g_0^2\le1$ since $H\le\|\cdot\|_2$. Retain the highest $ar$ eigenvalues in $G$, setting the rest to zero. Put
\[
 v=\mathrm{tr}G,\qquad U=\mathrm{tr}G^2,\qquad
 \eta=\text{sum of the top }a\text{ eigenvalues of }g_0\text{ divided by }a.
\]
By induction applied to spectral projections, each initial sum of $ak$ eigenvalues in these units is at most $f(k)^{1/8}$. In particular $v\le P,\ \eta\le1$. Pair ordered eigenvalues of $A$ and $G$ by the trace inequality and center on the $ar$ labels. Then
\[
             H(A)\le (1-s/r)v+\sqrt{\ell(U-v^2/r)}.              \tag{13}
\]
We can always use $U\le1$. When $t\le1/2$ and $v\ge1$ we also have
\[
 U\ \le\ \max\big\{.94,\ .94+\tfrac{32}{55}(\eta-.925),\
                          .972+\tfrac75(\eta-.98)\big\}.         \tag{14}
\]

Here is the argument for (14). Suppose $U>.94$. Since $H(G)\ge\mathrm{tr}(g_0G)=U$, the normalized vector for $G$ has purity at least $U^4>(.94)^4>B_*(.91)$. Thus some stabilizer has squared overlap greater than $.91$. Its scaled Schmidt rank must be one.

* If it were $k\ge2$, the squared overlap would be at most $P^2/(2U)\le f(3/2)^{1/4}/(2U)<.91$.
* For $k\le1/2$ the first $ak$ eigenvalues must sum to at least $\sqrt{.91 k U}$ after scaling. Their share of squared norm is then at least $.91$. By Cauchy, $v\le\sqrt U(\sqrt{.91 k}+\sqrt{.09(r-k)})\le\sqrt{.455}+.3<1$. The maximum occurs at the least allowed squared share since $k/r\le1/2$, and increases with $k$ up to $1/2$.

A flat stabilizer of scaled rank one is represented by a partial isometry with code projections on the two sides, with the usual complex conjugation on one support. This follows by tracing out the other register in its stabilizer group average. For a positive $G$, Cauchy bounds its pairing with the partial isometry by the geometric mean of its pairings with these two projections. Hence there is a rank $a$ code projection $\Pi$ with
\[
               .9<\sqrt{.91\,U}\le\mathrm{tr}(g_0\Pi)=Y\le\eta.
\]
The normalized vector for $\Pi$ is itself a stabilizer by the Clifford normal form of a code. Let $Q$ be the unit Hilbert–Schmidt direction of $g_0-Y\Pi$, if nonzero. For $0<z\le.41$, the normalized vector for $\Pi+zQ$ has maximum squared stabilizer overlap $1/(1+z^2)$. The ray of $\Pi$ attains it, and every other ray has unnormalized overlap at most $1/\sqrt2+z$ by the triangle inequality. More precisely if the overlap with $\Pi$ is $c'\le1/\sqrt2$, orthogonality to $\Pi$ bounds the numerator by $c'+z\sqrt{1-(c')^2}\le(1+z)/\sqrt2<1$. The inverse bound applies, since $1/(1+.41^2)>.854$. It gives
\[
 Y+z\sqrt{\mathrm{tr}g_0^2-Y^2}
       \le H(\Pi+zQ)\le(1+14z^4+z^8)^{1/8}\le1+7z^4/4 .
\]
For zero residual use $\mathrm{tr}g_0^2=Y^2$. Otherwise take $z^4=4(1-Y)/21$, taking a limit at $Y=1$. We obtain
\[
 U\le Y^2+\frac{16}9\sqrt{21/4}\,(1-Y)^{3/2}.
\]
The right side is convex. At $.9,.925,.98,1$ it is at most $.94,.94,.972,1$ respectively by squaring. The resulting piecewise linear upper bound increases weakly, so $Y\le\eta$ proves (14).

For each aligned $0<w<t$, concavity of partial sums of ordered eigenvalues gives
\[
           \eta\le\frac{t f(1+w)^{1/8}-wv}{t-w}.                \tag{15}
\]
An upper estimate for this expression may use a larger $t$ if $v\ge f(1+w)^{1/8}$. Otherwise the right side even after replacement is at least one, enough by $\eta\le1$. Insert any of the bounds in each line of (14) and then take the minimum within that line. This gives simple forms $U\le A_0-B_0 v$, with $B_0\ge0$. The maximizer of
\[
          h v+\sqrt{l(A_0-B_0v-v^2/r)}\quad(v\le P)
\]
is obtained by taking the smaller of $P$ and
$r h\sqrt{(A_0+r B_0^2/4)/(r h^2+l)}-rB_0/2$ for $h>0,l\ge0$. This follows by completing the square and applying Cauchy. It is safe to take a positive part in the square root if a branch has no feasible point. In the $v\le1$ branch use $U\le1$ and cap $v$ at one.

# Excluding loss for $D\ge4$

Put $q=r/D$, $\mu=\alpha^2/r^2$ and $\gamma=\Gamma(E)/r^3$. We first have $s<r/4$. Otherwise $\mu\le1/4$ and (10) gives $\gamma\le q+(1-q)/4\le1/4+3r/16$. On $1\le r\le2$ the mesh comparison in Section 11 gives
\[
          (1/4+3r/16)^4 < \big(f(r)/r^4\big)^3,
\]
contrary to (9) and $\Phi(E)\ge p$.

Suppose $s>0$ and set $j=c/s$. We have $0\le j\le1-s/r$. Use $m=\min(\alpha^2,4rc)$ and set
\[
 G_1=g(r-s)+s^2(y+6x)+2cm,\quad
 \gamma_0=\mu-2(c/r)(\mu-4c/r)_+,\qquad W_0=p/r^4.
\]
By (7), (9) and (10) we need $G_1^4\ge p^3$ and $\gamma\le\gamma_0+(1-\mu)q$. Thus $D\ge16$ is excluded whenever $(\gamma_0+(1-\mu)r/16)^4<W_0^3$.

**Smaller ambient dimensions.** For $D=4,8$ we strengthen the estimates. The anticommuting branches have total squared trace $2Dc$. In the commuting branches, after removing the two entries $r,\alpha$, the total is $v_0=D(r-2c)-r^2-\alpha^2$. Thus
\[
 C_D=S(v_0,\alpha^2),\qquad
 G_D=\min\{G_1,(r^4+\alpha^4+C_D+S(2Dc,m))/D\},\qquad
 \gamma\le G_D/r^3 .
\]
For $D=4$ we may replace $C_D$ here by $\min\{C_D,L(X,s,\alpha)v_0\}$, where $X=2-2e-r+s$. Indeed the absolute nonscalar traces of $A$ are at most $X$, since each signed half has scaled dimension one and collects trace at most $1-e$. We require $(G_D/r^3)^4\ge W_0^3$.

**Six tests.** In the cube expression drop the tests on one pair of vertices separated by a coordinate direction. The test operator increases because $0\le E\le I$. Pair the other six vertices in this same direction, with opposite parities in each pair, as in the Bell expansion of Section 7. A coordinate direction is odd, so no transpose occurs, and for every $D$ each of the three pairs contributes $\mathrm{tr}(ERER)/D=b_R/D$ for the associated Pauli $R$. Averaging over the $d^2$ Paulis $R$, where $b_R/D$ is unit-free, gives
\[
 \frac{\Phi(E)}{r^4}
 \le q^{-4}\frac1{d^2}\sum_S (b_S/D)^3
 =q^2\sum_{i,j}z_i z_j z_{i+j},\qquad
 z_i=\mathrm{tr}(ES_i)^2/r^2.                                    \tag{9a}
\]
Indeed $b_S/D=q^2\sum_i\chi(S,i)z_i$, so the last equality is character orthogonality. This argument uses no bound for the smaller register. We have $z_0=1$, $\sum_{i\ne0}z_i=h=1/q-1$, $0\le z_i\le\mu$ off zero and
$V=\sum_{i\ne0} z_i^2=\gamma/q-1$. Write $\mathcal T$ for the sum of the products on distinct unordered zero-sum triples of nonzero labels. The sum in (9a) is $1+3V+6\mathcal T$.

Take upper bounds $m_0\in[\mu,1]$ and $H\ge h$. The quantity $3m_0 V+6\mathcal T$ increases weakly in each weight. Add mass up to $H$, extending the binary group by zero coordinates if necessary. At fixed total this quantity is convex along transfers between any two nonzero labels $i,j$, since the quadratic coefficient is $6(m_0-z_{i+j})\ge0$. Transfer to an endpoint until every entry but at most one is zero or $m_0$. With $N=\lfloor H/m_0\rfloor$, $w=H-Nm_0$, put
\[
 L_n=(b-1)(b-2)/6+(n+1-b)(n-b)/2,\qquad b=2^{\lfloor\log_2(n+1)\rfloor}.
\]
The maximum number of zero-sum triples on $n$ distinct nonzero binary labels is $L_n$. To prove this include zero and count ordered solutions of $i+j+k=0$. Of these $1+3n$ have a zero entry. For a fixed nonzero difference, split the group into pairs differing by it, with representatives in the hyperplane where its highest set bit is zero. In each singly occupied pair move the chosen element to that representative. For three prescribed occupied quotient classes summing to zero, the number of ordered lifts is unchanged if any class is full, since the lift of a full position is determined by the other two. This holds also for repeated classes, since the three positions are independently chosen. With three singleton classes there is one solution after moving. Thus the count never decreases. Zero remains present. If the set is not an initial interval, taking the difference between a missing smaller label and a present larger label strictly reduces the sum of the labels. Iteration gives the prefix. Its first $b$ labels form a subgroup and each pair in the remaining coset has its sum in that subgroup, giving the formula.

Interpolate the one possible partial entry between zero and $m_0$ for the distinct triples. With $V_0=\min\{S(H,m_0),(G_D/r^3)/q-1\}$, the necessary inequality is
\[
 W_0\le q^2\left(1+3m_0 S(H,m_0)+3(1-m_0)V_0
         +6m_0^2\{m_0L_N+w(L_{N+1}-L_N)\}\right).                 \tag{9b}
\]
This uses the concentrated weights only for $3m_0V+6\mathcal T$. The remaining $3(1-m_0)V$ uses the independent second-moment bound. Concentrating $\mathcal T$ alone would not be justified. We use this test only at $m_0>0$, $H<32m_0$.

**A second six-test bound for $D=4$.** Call the distinguished nonzero label $Z$, so $z_Z=\mu$. In the anticommuting class the total mass is $u=8c/r^2$ and each entry is at most $m/r^2$. In the commuting class outside $0,Z$ the mass is $v=4/r-1-\mu-u$. Partition these latter labels into pairs $\{i,i+Z\}$. Each pair has mass at most
\[
 \begin{aligned}
 M_0&=\frac{2}{r^2}\max\{B^2+\min(H_1,\alpha-B)^2,\
                      H_1^2+\min(B,\alpha-H_1)^2\},\\
 B&=\min(X,\alpha),\qquad H_1=\min(s,\alpha).
 \end{aligned}
\]
Indeed the two traces are $A_S\pm B_S$ up to signs. Use the caps $X,s$ and $|A_S|+|B_S|\le\alpha$. The maximum of the sum of two squares over this clipped rectangle is achieved at one of the indicated endpoints, by monotonicity and convexity.

Enlarge the pair cap to $M=\max(\mu,M_0)\le2\mu$. Use this test only when $v\le2M$. Define
\[
 \begin{aligned}
 A_0(l)&=S(l,\mu)+2\mu^2(l-\mu)_+\quad(0\le l\le2\mu),\\
 G&=\max\{A_0(\min(v,M))+A_0((v-M)_+),\ S(v,\mu)+2\mu^2(v-2\mu)_+\}.
 \end{aligned}
\]
We claim the additional necessary condition
\[
 W_0\le q^2\big(1+3\{\mu^2+G+\mu u^2+(1-\mu)S(u,m/r^2)\}\big).       \tag{9c}
\]

Every distinct triple meeting the anticommuting labels uses two of them. Each such pair has just one possible third weight, bounded by $\mu$. This includes the triples whose third label is $Z$ or lies in a commuting class; they are bounded by $\mu$ independently of $G$. If $U$ is the sum of squares on these labels, their contribution to $V+2\mathcal T$, counting all those triples, is at most $U+\mu(u^2-U)$. This accounts for the last two terms. We prove that the other contributions, apart from $z_Z^2$, are bounded by $G$.

Call the commuting pairs modulo $Z$ classes, omitting $\{0,Z\}$. Keep $z_Z=\mu$ fixed. On the remaining commuting entries the objective is convex along any transfer as before, since the quadratic coefficient for $V+2\mathcal T$ is $2(1-z_{i+j})$. Use only the individual cap $\mu$, class cap $M$ and total mass $v$ on those entries. Within each class one can transfer to an endpoint. Then, whenever two distinct classes of mass strictly below $M$ both have entries strictly between zero and $\mu$, transfer between two such entries until an individual or class constraint binds. Keep the classes reaching $M$ fixed. At each step take an endpoint not decreasing the objective. This process terminates, since an individual entry becomes fixed at zero or $\mu$ or an entire class becomes fixed. Hence each full class has weights $\mu,M-\mu$, and apart from the full classes there is at most one entry strictly between zero and $\mu$.

* If $v\le M$, the class cap is redundant. At most two entries need be nonzero, with possible triple using $Z$. Their sum of squares plus twice the triple contribution is at most $A_0(v)$.
* If $v>M$ and a class is full, its own contribution including the triple with $Z$ is $A_0(M)$. The remaining mass $l=v-M\le M$ has at most two nonzero entries after concentration, of sizes $\min(l,\mu),(l-\mu)_+$. Any further triple must use both, since the two class labels and $Z$ already complete every pair among themselves. There is at most one such extra triple, of weight at most $\mu^2(l-\mu)_+$. This gives $A_0(M)+A_0(l)$. If $v=2M$ there may be two full classes; this is the case $l=M$ of the same bound.
* Suppose $v>M$ and there is no full class. Write $v=n\mu+b$, $0\le b<\mu$. There are $n$ entries of size $\mu$ and at most one of size $b$, besides $Z$. Two entries of size $\mu$ cannot be mates modulo $Z$. Here $1\le n\le4$ since $v\le 2M\le4\mu$. For $n=1$ the two entries cannot be mates either since $v>M$. For $n=2$ the three full weights including $Z$ do not form a triple, and with the possible extra label there is at most one triple, of weight at most $\mu^2 b$. For $n=3$ at most one triple lies in the four full weights including $Z$, and there are at most two triples in five labels. Thus the sum of the triple products is at most $\mu^3+\mu^2 b$. At $n=4$ use the same five-label bound $2\mu^3$. These are the terms $\mu^2(v-2\mu)_+$ in the second alternative. The small line counts follow from $L_n$ above.

This proves (9c). To exclude all $D\ge4$ at once by these tests, we either use the common $G_1$ test, or exclude $D\ge16$ and separately exclude $D=8$ and $D=4$ by any applicable test. The next bounds are again common to all three ranges.

Now take $A_8$ to be the best available upper bound from $\widehat f(r-s)$, (12), the stabilizer inverse and (13)–(15), with $B_8=y^4$. Use (11) in this form. Set $u=1-j$, $M=\min(\sqrt{A_8}u^2,(r-s)s u)$ and let $G$ bound $G_C/s^2$. Initially $G=rj^2$ by (8) and Hölder on at most $ar$ singular values. Then
\[
 \begin{split}
 p&\le\Phi(A)+s^2 R_0,\\
 R_0&=s^2(u^4+16j^4)+14M+28\big(
    \min(j^2\sqrt{A_8},(r-s)G)
       +6s\min(j^2\sqrt M,G)+j^2 y^2\big).
 \end{split}                                                      \tag{16}
\]
If $b=p-s^2R_0>0$, with $\eta_0=P+\sqrt{P^2-1}$, (12) gives
\[
 \frac es\le\frac{2(P-b^{1/8})}{s\eta_0}
            \le\frac{sR_0}{4\eta_0 b^{7/8}} .
\]
Include also the inverse bound on $e$ from Section 5 using $b/x^4$. At physical $a=4$ with $t=1/4$, $1/2$ or $3/4$, the $d_i$ outside the smallest four sum to $4(s-e)$ and include a largest entry. Hence $y\le4(s-e)s$. We use this improvement only at actual $a=4$.

Given any upper bound $T$ on $e/s$, the sum of the first $a$ squared singular values of $C$ in these principal-angle coordinates, divided by $as$, is at most $T$. It is also bounded by $T(1-sT)$ if $sT\le1/2$ by Cauchy. Call the bound $T'$. Splitting the power sum in (8) between the first $a$ and last $at$ terms gives
\[
      G_{\rm new}=(w^{2/3}+t^{1/3}(j-w)^{2/3})^3,
      \qquad w=\min(T',j/r).                                    \tag{17}
\]
Indeed the expression increases up to $j/r$ and then decreases. Its constrained maximum increases in $t,j,T'$ separately. The calculation can thus repeat (16) with a smaller $G$ whenever available.

To include boxes incident on $s=0$, take a power of two $h\le t\le2h$ and $s\le h/12$. In every use $h$ lies on the physical grid. Write $z=t-h$. We have
\[
       p-\widehat f_{\rm physical}(r-s)
                 \ge84h s^2\max(1,z/s).                         \tag{18}
\]
For $s\le z$ use (1) at the two adjacent physical ranks and interpolate the gain $14\cdot6h(z^2-(z-s)^2)\ge84h z s$. If $s\ge z$, the gain is at least $84hz^2+14h^2(s-z)$ by $g(h)-g(h-u)\ge h^2u$ for $0\le u\le h$ (use $g(h-u)\le(h-u)^3$). This is at least $84hs^2$ since $s+z\le h/6$. This estimate involves the physical interpolant only, regardless of any coarser grid used for $A_8$. Since the boxes incident on $s=0$ rely on (18) alone, `verify/stress.py` also checks (18) exactly in rational arithmetic at every grid value of $t$ for meshes $1/16$ to $1/256$.

The exact comparison in Section 11 excludes every box by the detection tests, an inconsistent bound on $e$, or $p>A_8+s^2 R_0$ or $84h\max(1,z/s)>R_0$ where (18) applies. Hence $s=0$. Then $B=C=0$ and induction in half the dimension gives the value and rigidity. The deleted fixed bit can be restored by a Clifford embedding of the prefix.

# Detection in the smallest register

Suppose $D=2$ and $1/16\le t\le5/8$. Split $H_0=I-E$, of trace $u=1-t$, by the procedure of Section 4. Write the blocks of $E$ as $I-L,C,C^*,B$ with $s=\mathrm{tr} L,\ c=\mathrm{tr}CC^*$, so the larger block of $H_0$ is $I-B$ and the smaller is $L$. Then
\[
 \begin{gathered}
 0\le s\le u/2,\quad c\le s(1-s/u),\quad \alpha=u-2s,\quad
 \ell=s-c-s^2/u,\quad y=t+s,\\
 x=\mathrm{tr}(I-L)^2=1-s-c,\qquad v=\mathrm{tr} B^2=t+s-c .
 \end{gathered}
\]
The eigenvalues of $L$ are the $d_i$ on $au$ labels with the rest zero. Those of $B$ are the same $d_i$ together with $at$ ones. Write $H=\Gamma(H_0)$. The crude detection bound is $2H\le u^4+\alpha^2(2u-u^2)$.

Use the eight tests of $H_0$ in the cube. With $q=u/2$, the expectation of $\binom{k}{i}/\binom8i$ for the count $k$ of successes is $q^i$ for $1\le i\le3$. For $b$ contained planes the expectations of $(\binom k4-b)/56$, $b/14$, $\binom k5/56$, $\binom k6/28$ are respectively $q^4,H/8,qH/8,T_6(H_0)/16$. By the following table
\[
  n p/16\le n\,\Pr(k=0)
  \le n-a_1q-a_2q^2-a_3q^3-a_4q^4+(K-L_1q)H/8+J\,T_6(H_0)/16 . \tag{19}
\]
\[
 \begin{array}{r|rrrr|rrr}
 n&a_1&a_2&a_3&a_4&K&L_1&J\\\hline
 3&19&-49&63&-33&7&10&0\\
 9&58&-154&210&-119&28&42&0\\
 5&33&-91&133&-84&21&35&0\\
 2&16&-56&105&-84&21&42&0\\
 1&8&-28&56&-56&14&35&0\\
 5&34&-98&154&-112&28&70&15\\
 1&8&-28&54&-48&12&36&9\\
 1&8&-28&56&-56&14&50&15
 \end{array}
\]
Replace each monomial and test by its indicated statistic in the upper bound. Direct substitution for all subsets gives at least $n1_{\{k=0\}}$. This is the dual test in the finite verification. To evaluate the upper bounds we may replace $K-L_1q$ by its positive part.

**The six-site estimate.** Pair cube vertices along the omitted direction, taking the omitted two as one pair. In the real Bell basis
$b_{h,k}=d^{-1/2}\sum_i (-1)^{k\cdot i}|i,i+h\rangle$ the vector is
$d^{-1}\sum_{h,k} b_{h,k}^{\otimes4}$ with consistent pair orientations, by summing frequencies. Choose representatives on an affine plane transverse to the difference direction. The empty pair makes all terms diagonal. For an odd direction, each remaining pair gives the expectation $\mathrm{tr}(H_0 R H_0 R)/D$ for the associated Pauli $R$. For an even direction one of the two $H_0$ is transposed in that trace, giving a possible extra sign on each squared coefficient in its Walsh expansion. This follows from vectorization of the Bell vector, which agrees with the Pauli up to a scalar phase and normalization. Thus after averaging the three products in $R$ and taking absolute values in the Walsh expansion, both cases give
\[
 \frac{T_6(H_0)}{16}\ \le\
 q^6\sum_{i,j} z_i z_j z_{i+j},\qquad
 z_i=\frac{\mathrm{tr}(H_0 S_i)^2}{u^2}.                          \tag{20}
\]
The labels are unsigned binary Pauli labels, $z_0=1$, $h=\sum_{i\ne0}z_i=1/q-1$ and $z_i\le m=(\alpha/u)^2$ there.

If $h<7m$, write $N=\lfloor h/m\rfloor$, $w=h-Nm$, and let $L_0,\ldots,L_7=0,0,0,1,1,2,4,7$. The sum in (20) is at most
\[
   1+3 S(h,m)+6m^2\{mL_N+w(L_{N+1}-L_N)\}.                       \tag{21}
\]
It equals one plus three times the sum of nonzero-index squares plus six times the weighted sum over distinct unordered zero-sum triples. Along a transfer of mass between indices $i,j$ the quadratic coefficient of the **whole** expression is $6(1-z_{i+j})\ge0$. Hence it is enough to saturate all but at most one. Among at most seven nonzero labels the number of contained triples is bounded by the displayed list. At each label other labels are paired by adding it, so the degree is at most $\lfloor(N-1)/2\rfloor$. For four labels two different triples need at least five labels. For five labels three triples require at least six because pairwise intersections have size at most one. These facts give all the entries. Interpolating the single fractional weight proves (21). One may increase $h$ and raise $m$ up to one before applying it, by monotonicity of the original polynomial and adding unused binary coordinates as needed. No separate concentration bound for the distinct triples is used.

**Refinement using the blocks.** Put $\beta=v-y^2$, $l=s-c-s^2$ and let $m$ now cap the absolute nonscalar traces of $B$. We may take $m=\min(\alpha,y)$ and, for $t\le1/2$, also use the smaller of this and
\[
          t(1-s/u)+\sqrt{(1-2t)\ell/u}.
\]
Indeed the top scaled half of the spectrum of $B$ sums to at most
$T=t+(\tfrac12-t)s/u+\sqrt{(\tfrac12-t)\ell/(2u)}$ by Section 4, and $2T-y$ gives the bound. With
\[
  g_B=\min\{g(y),y^2v,y^4+S(\beta,m^2)\},\quad
  A_c=S(4c,\min(\alpha^2,4uc))/2,\quad H_1=(u^4+\alpha^4)/2+A_c
\]
we have $\Gamma(B)\le g_B$ and the following three upper bounds on $H$:
\[
 \begin{split}
 &(u^4+S(2u-u^2-4c,\alpha^2))/2+A_c,\\
 &H_1+L(m,s,\alpha)(\beta+l),\\
 &H_1+g_B-y^4+(6m^2+s^2)l .
 \end{split}                                                      \tag{22}
\]
Here $L(m,s,\alpha)$ is the numerical function of Section 4. The nonscalar squared traces of $B,L$ sum separately to $\beta,l$ since the blocks have scaled dimension one. On those labels $I-B$ has traces of the same magnitude as $B$. Thus the first two bounds count the anticommuting and commuting mass as in (10). For the third bound expand the paired fourth powers, using $6m^2$ on the mixed coefficient and $s^2$ on the remaining squares of the smaller block.

# Block comparison in the smallest register

For $s\le1/4$ take
\[
 \begin{split}
 A_8&=\min\left\{1+s D_A,\ x^4 B_*\!\left(
   \min(1,\max(.854,(1-s)^2/x,1/(2x)))\right)\right\},\\
 D_A&=-8+28s-42s^2+21s^3 .
 \end{split}
\]
The polynomial comes from (4) applied to $L$ with $D=1$, $W(L)\le21s\Gamma(L)$ and $\Gamma(L)\le s^3$. The other bound comes from the inverse with rank one and ranks at most half in our units. For $B_8$ start with $v^4$. If $t\le1/2$ we may improve by using
\[
 v^4 B_*\big(\min(1,\max(.854,1/(4v),y^2/v,2T^2/v))\big),
\]
where $T$ is from Section 7, considering scaled ranks at most $1/4$, one and $1/2$.

Use the minimum of $\sqrt{A_8 B_8}$, $(1-s)g_B$ and
\[
                        (1-4s)g_B+6s^2v^2                        \tag{23}
\]
for $M_8$. For the last bound keep the $B$ plane and use second-order inclusion-exclusion on the four $I-L$ sites. A single $L$ costs exactly $s\Gamma(B)$. For two $L$ take the direction joining them in the Bell computation. The other two omitted sites form a pair in this direction. Each of the two $B$ pairs has expectation at most $v$ by Cauchy in scaled dimension one. Averaging the $L$ pair over the complete Bell basis gives $s^2$. This proves (23) for every plane. For the cost of off-diagonal terms we take the first options in (11).

We also use difference bounds
\[
  B_8\le f(t)+sD_f,\qquad \Gamma(B)\le g(t)+sD_g                  \tag{24}
\]
where a smaller $B_8$ can always replace an upper bound. Set $z=1/2-t$.

* For $z\ge0,\ s\le z$ take $D_f=1,\ D_g=4y^2$. If $0\le z\le1/12$ use also $D_f=1-7z+28z^2+56z^3$. For $s\le z$ one may also take $D_g=1-6z+3s+4(3z^2-3zs+s^2)$. These follow from (5), (6) and
\[
 f(1/2-z)=1/16-z+7z^2-28z^3+56z^4+(7-56z)g(z)+W_z,             \tag{25}
\]
where $W_z$ is $W$ on a prefix of size $z$ and increases weakly. This formula follows from (4) by a translation of the complement. For an increment $0<d'\le z$ of $t$, the change of the $g$ term is at most $56d'z^3$. The first three nonconstant polynomial terms divided in difference by $d'$ give $1-7(2z-d')+28(3z^2-3zd'+d'^2)$, bounded by their value at $d'=z$ when $z\le1/12$ by convexity and the endpoint comparison. The fourth power term can only decrease. Both endpoints used for interpolating $\widehat f(y)$ are between $t$ and $1/2$, so the increment bound gives (24) by induction. The $D_g$ bound from (6) is used at the real input $y$.
* For $1/2<t\le5/8$ we have $1/a\le1/8$. Use $k=y-1/2+1/8$, $D_f=28k^2+8k^3$ and $D_g=-6z+3s+4(y-1/2)^2$. This follows from (1), (5) and interpolation, since both grid endpoints lie at most at $y+1/8$. The program includes the endpoint $t=1/2$ of this interval by closure only. That rank follows from the complement argument in Section 2.

For $s>0$ set $j=c/s$. Combining (11), (23) and (24), using $\sqrt{M_8}\le xv$ and $\sqrt{A_8}\le\min(1,x^2)$, we can exclude a parameter set if
\[
 D_A+D_f+14((1-4s)D_g-4g(t)+6sv^2)
    +s\left[28j^2(\min(1,x^2)+6xv+v^2)+16j^4s^2\right]<0 .       \tag{26}
\]
Indeed this bounds $(\Phi(E)-p)/s$ from above. In the two ranges $[1/16,31/64]$ and $[1/2,5/8]$ the calculation excludes all positive losses by (19), (26) or $\Phi(E)<p$ directly in (11). Losses above $1/4$ use only (19) with the crude cap on $H$.

**The narrow interval $0<z\le1/64$.** First $s<.9z$. Otherwise at $s_0=.9z$, $a_0=u-2s_0$, $h=2u-u^2$ we have $h-3a_0^2=17z/5-73z^2/25\ge0$, so
\[
            H\le (u^4+3a_0^4+(h-3a_0^2)^2)/2 .
\]
This relaxes the cap and saturates three entries, bounding the remaining squares by the square of their sum. The fourth row of (19) fails. Use
$p\ge1+14(1/8-z+3z^2-4z^3)+1/16-z+7z^2-28z^3+56z^4$ by (6),(25). The left side minus the right side is then at least
\[
  z(21/160-11907z/1600+107121z^2/4000
                   -327761z^3/10000+70581z^4/5000)>0 .
\]
The constant exceeds both negative contributions combined.

Write $\lambda=s/z$, $b=1-\lambda$, $j=c/s$, $d_1=-6+3\lambda+4z(3-3\lambda+\lambda^2)$, $g_1=-1+3z-4z^2$. Then $D_g=1+zd_1$ is available, $g(t)\ge1/8+zg_1$. In (26) use $\sqrt{M_8}\le1/\sqrt8$ since $\Gamma(B)\le y^3\le1/8$ and $\sqrt{B_8}\le v^2\le1/4$. Cancel the constants and divide by $z$ to get the upper bound
\[
 \begin{split}
 R_1={}&\lambda(28-42s+21s^2)-7+28z+56z^2\\
       &+14(d_1(1-4s)-4\lambda-4g_1+6\lambda v^2)\\
       &+\lambda[28j^2(1+6/\sqrt8+1/4)+16j^4s^2]
 \end{split}
\]
on $(\Phi(E)-p)/(sz)$. For an alternative put
\[
 k=1+(t/u)\lambda-\sqrt{2\lambda(1-j-s/u)/u},\qquad d_2=k(1-zk).
\]
The nonscalar traces of $B$ are bounded by $1/2-zk$, whose square is $M=1/4-zd_2$. Also $\beta=1/4-j\lambda z-z^2 b^2$. The sum of squares after capping is at most $M^2+(\beta-M)^2$, even when $\beta<M$. Thus $\Gamma(B)-g(t)\le zK_1$ where
\[
 K_1=-b/2+3zb^2/2-2z^2b^3+z^3b^4-d_2/2+zd_2^2
        +z(d_2-j\lambda-z b^2)^2+1-3z+4z^2 .
\]
This is the expansion of $y^4+M^2+(\beta-M)^2-(1/8+zg_1)$. Replacing the change of $\Gamma(B)$ in (23) now yields
\[
        (\Phi(E)-p)/z\le R_2=\lambda z R_1
                       -14(1-4s)(\lambda(1+zd_1)-K_1).
\]
The cover uses $R_1<0$ or $R_2<0$ everywhere, including any cells incident on the limiting parameters $s=0,z=0$.

For the whole range in Section 7 we are left with $s=0$. Then the blocks are $I,B$ with $B$ a projection of trace $t$. We have
$\Phi(E)=1+14\Gamma(B)+\Phi(B)$ by the word expansion. Equations (1), (7) and dimension induction give (2). Equality forces $B$ to be a Clifford conjugate of the prefix by (7). Apply the same change in both blocks, leaving the identity fixed. This proves rigidity.

# Comparing small complements

Let $D=2$, $5/8\le t<1$, and take the complementary projection $E'=I-E$ of trace $1-t$. If this is a power of two, Section 2 applies. Otherwise write $1-t=b(1+z)$ with $b$ the leading power of two, $0<z<1$. We have either $b\le1/8$ or $b=1/4$ and $z\le1/2$. Now change the unit to $ab$, so $D'=2/b$ is the full scaled dimension, $x=1+z$ is the trace of $E'$, and the earlier hypothesis means $\Phi(I-E')\ge f(D'-x)$. Write
\[
    \delta=g(x)-\Gamma(E'),\qquad W_*=W(F_{abx}).
\]
The prefix for $I-E'$ is the translated complement of $F_{abx}$. By (4),
\[
 14(2/b-4x)\delta\le W(E')-W_*.
\]
Using $W(E')\le21x\Gamma(E')$ yields
\[
          \delta\le b D_*/(28-35 b x),\qquad D_*=21xg(x)-W_* .    \tag{27}
\]
The value of $W_*$ can be evaluated in scaled dimension two since the occupied labels fit there. By (4) and (1)
\[
 D_*=16-64x+112x^2-112x^3+56x^4+(28-35x)g(x)-f(1-z).
\]
Using (4) for $f(1-z)$ with $W_z\ge0$ gives $D_*\le21(z+2z^2-2z^3-(1-z)g(z))$. Alternatively discard $f(1-z)$ and use $g(z)\ge z^4$. Thus
\[
 \frac{D_*}z\le\min\left\{21(1+2z(1-z)-(1-z)z^3),
       \frac{1-z}z(35z^4-14z^3+84z^2+14z+1)\right\}.            \tag{28}
\]

Split $E'$ as in Section 4, writing $w$ for the trace of the small block $B$, $c=\mathrm{tr}CC^*$, $\alpha=x-2w$. Put $d_0=x-w$, $h=d_0-c$. Thus $\mathrm{tr}A^2=h$. First $w<z$. Otherwise use the first bound of (10) with the cap $m=\alpha^2$ and evaluate at $w=z$, since $w\le x/2$. It gives
\[
 \delta/z\ge1-2b+(7-4b)z-(1+2b)z^2+z^3,
\]
contradicting (27)–(28), as checked on $z\le1/4$ and $z\ge1/4$ separately.

Let $F$ be the projection onto all $abx$ principal-angle labels of $A$ in the half register, so $A\le F$. Monotonicity and the smaller-dimensional induction applied to $I-F$ give
\[
 W(A)\le W(F)\le W_*+14(1/b-4x)\delta_F,\qquad
 0\le\delta_F=g(x)-\Gamma(F)\le g(x)-\Gamma(A).
                                                                    \tag{29}
\]
Here the sign of the coefficient is retained. If $w=0$, then $C=0$ and $W(E')=W(F)$, $\delta=\delta_F$. Comparison forces $\delta=0$. By (7), $E'$ is Clifford conjugate to its prefix, and translation of the complement proves (2) including rigidity.

Assume $w>0$. Write $j=c/w$, $\lambda=w/z$ and let $U$ bound $\|C\|_1^2/w$, starting with $U=xj$. By (10)
\[
 \Gamma(E')-\Gamma(A)\le w^2 C_0,\quad
 C_0=w(1-j)+6h+8jU .
\]
For $W$ we have
\[
 W(E')-W(A)\le w^2 R,\quad
 R=28(w^2+3d_0^2+11d_0 w)+14d_0w+16j^4w^2+336xjU .              \tag{30}
\]
Here is the count. Expand the two affine bit words also on the unmeasured positions, using identities there. Unequal bits must be measured. For matching words the contributions to $W$ are nonnegative, since in the smaller space these are eight binary tests, with $A$ or $B$ according to the word. Omit the all-$A$ word. Bound each by the sum over six-site terms, using the weight at $k$ from Section 1. For each six-set the all-$B$ contribution costs at most $w^4$. Three nonconstant words have two measured $B$ and allow a basis with two $B$ and two $A$. The other eleven allow a basis with three $B$ and one $A$. This gives the first bracket of (30). The term $14d_0w$ is harmless surplus. Complementary words give only the full cube, costing $16c^4$.

For a difference plane, the remaining plane contributes the sum of all pair products of the tests minus all triple products plus the full product. It is a positive operator bounded by $3/4$ times the sum of the four individual tests, since the weights are $\binom k2-\binom k3+\binom k4=(k-1)_+$ for $0\le k\le4$. Polar Cauchy on the difference plane as in (11), now retaining that positive operator on the other plane, allows this bound. The plane costs at most $\|C\|_1^2 c$ by the trace bound on $\Gamma$ and Hölder. Each of the 14 plane choices has 16 first words, the second then being fixed. The traces on the four matching sites sum over those words to $32x$. This gives $14\cdot(3/4)\cdot32 x c\|C\|_1^2$, as required.

For $b\le1/8$ use $\delta_F\le\delta+w^2 C_0$ in (29). For $b=1/4$ use the nonpositive sign and $\delta_F\ge0$. By (27) and (29)–(30) we need
\[
 \frac{\delta}{w^2}\le T=
 \begin{cases}
    \max(C_0,R/112+(1-x/2)C_0),&b\le1/8,\\
    R/(56(2-x)),&b=1/4 .
 \end{cases}                                                      \tag{31}
\]
Indeed for the first branch the expression $bR/14+(1-4bx)C_0$ is affine in $b$.

# Excluding complementary loss

Put $g_*=1+6z^2+z^4\le g(x)$, $J=-3+z(3-z(1-z))=(g_*-x^3)/z$, $m=\min(\alpha^2,4wU)$. We use three lower bounds
\[
 \begin{split}
 \delta/z &\ge J+(4-2xb)x\lambda d_0+2j\lambda(\alpha^2-m),\\
 \delta/z &\ge J+\lambda[4xd_0+\alpha^2(1+j)-bd_0^2(2x-3w)-w C_0],\\
 \delta/(wz)&\ge (12-6w)(1-\lambda)+6jw\lambda-8j\lambda U .
 \end{split}                                                       \tag{32}
\]
The first comes from (10). In the second, use
$\Gamma(A)\le b d_0^4+\alpha^2(h-bd_0^2)$, since the nonscalar traces of $A$ have magnitude at most $\alpha$ and the block dimension is $1/b$. Then subtract the cost $w^2 C_0$. For the third, use $\Gamma(A)+\Gamma(B)\le g(x-w)+g(w)$ and $g(x)-g(x-w)-g(w)\ge6(z^2-(z-w)^2)$ by (1),(7), followed by the mixed and anticommuting costs $6w^2h+8jw^2U$. The lower bounds decrease with $b$ where it occurs. Thus $b=1/8$ is sufficient in (27) and (32) for smaller powers too.

To improve $U$, let $e$ be the sum of the smallest scaled unit of the $d_i$ as in Section 5, now in unit $ab$. Thus $0\le e\le w/x$. The same clipping argument as in (12), applied to the norm $\Gamma^{1/4}$, gives
\[
            \Gamma(A)^{1/4}\le g(x)^{1/4}-3e/4 .
\]
Indeed $\Gamma(Y)\le(\mathrm{tr}Y)^3$, $g(x)\ge1$ and $(1-e/v)^{3/4}\le1-3e/(4v)$. Consequently $g(x)-\Gamma(A)\ge 3e(1-3w/4)^3$ by the difference of fourth powers. We get
\[
          e/w\le w(T+C_0)/(3(1-3w/4)^3).                         \tag{33}
\]

In the $b=1/4$ branch, the half register has scaled dimension four. Two different nonscalar Pauli traces of $A$ have absolute values summing to at most $2M$, where
\[
                       M=\max(d_0/\sqrt2,1-e).
\]
For anticommuting Paulis the signed sum has operator norm $\sqrt2$. For commuting ones the simultaneous positive eigenspace with chosen signs has scaled dimension one, so it collects trace at most $1-e$.

Let $\beta=4h-d_0^2$ be the squared mass of the nonscalar traces of $A$. If $H_1$ bounds $\delta/z$, their fourth-power sum is at least
\[
              V_0=4(g_*-zH_1-w^2 C_0)-d_0^4.
\]
If $V_0>\alpha^4$ we need $\beta>\alpha^2$ by the individual cap. If the largest trace magnitude is at most $M$, then $V_0\le\beta M^2$. If it is $v_0>M$, then
\[
     V_0\le v_0^4+(\beta-v_0^2)(2M-v_0)^2 .
\]
This polynomial is convex in $v_0\ge M$ (second derivative $24Mv_0+2\beta-8M^2$). Also $\alpha\le d_0\le2M$. Thus one of the endpoints $M,\alpha$ suffices and
\[
 M\ge\min\left\{\sqrt{V_0/\beta},\
               (\alpha+\sqrt{(V_0-\alpha^4)/(\beta-\alpha^2)})/2\right\}.
                                                                    \tag{34}
\]
When this lower bound is greater than $d_0/\sqrt2$, it bounds $1-e$ from below. If necessary one can weaken the second denominator to $\beta$.

Given an upper bound $E_0\le1/x$ for $e/w$, Cauchy on the two groups of singular values gives the following admissible update
\[
        U_{\rm new}=
   \left(\sqrt{E_0(1-wE_0)}
                +\sqrt{(1-E_0)(z-w+wE_0)}\right)^2 .             \tag{35}
\]
For the exact ratio $e/w$ this is the square of the bound for $\sum_i\sqrt{d_i(1-d_i)}/(ab\sqrt w)$. It increases up to $1/x$ since $\sqrt{d(1-d)}$ is concave and the two group means approach each other. Compare (27), (31) with (32), and repeat using (33)–(35). The interval computation excludes every positive $w$, completing the induction.

# Finite proof and conclusion

The accompanying programs use exact arithmetic and require assertions. The scalar inputs in all tables are rational, including decimal constants. The replay commands are in `README.md` of the archive.

1. Check the finite counts in Sections 4, 7 and 9, the endpoint polynomial, the comparisons for $w\ge z$, and the constants in Sections 5 and 6. For $p/r^4>.43$ check $100 f(i)>43(i+1)^4$ for $1024\le i<2048$ and use monotonicity. For the exclusion of $s\ge r/4$ in Section 6 use the same mesh and verify $(f(i)/(i+1)^4)^3>(1/4+3(i+1)/16384)^4$ throughout.
2. Cover the following products of intervals by subdivision. All boxes are closed. The third coordinate is $j\in[0,1]$, with its necessary upper bound from the squared centered sum. At zero loss only continuity of the scalar comparisons divided by the loss is needed. The proof uses these comparisons for positive loss only.

| Mode | First variable | Second | Exclusion | Leaves | Depth |
|---|---|---|---|---:|---:|
| 1 | $t$ as below | $s\in[0,1/2]$ | §6 | 204856 | 29 |
| 2 | $t$ in $[\tfrac1{16},\tfrac{31}{64}]$ or $[\tfrac12,\tfrac58]$ | $s\in[0,1/2]$ | §§7–8 | 828348 | 37 |
| 3 | $z\in[0,1]$ | $\lambda\in[0,1]$ | §§9–10, $b\le1/8$ | 1838 | 24 |
| 4 | $z\in[0,1/2]$ | $\lambda\in[0,1]$ | §§9–10, $b=1/4$ | 82897 | 26 |
| 5 | $z\in[0,1/64]$ | $\lambda\in[0,.9]$ | §8, narrow interval | 5628 | 20 |

**Table 2.** The five interval covers. Leaves and depth are those of the primary program `verify/cover.cpp`, 1123567 leaves in total. The independent program in `verify/second/` uses its own subdivision and covers the same domains in 554514 leaves. Counts serve only as a reproduction check.

In mode 1 take physical $a=2,4,8,16$ separately, with every grid value of $t\in[1/16,1)$. For $a=32,64$ take the odd numerators on the respective grids, since coarser values have been checked at $a=16$ or larger without using the special $a=4$ bound. For every $a\ge128$ cover the full interval $[1/16,1]$ in 15 initial cells of length $1/16$, using mesh $1/128$ for the chord bound. At $a=1$ the only case is the power rank. In (15) use aligned $w\in\{1,2,3,4\}/16$ with $w+1/128\le t_{\max}$, using the argument after (15) if $w<t$ and otherwise the trivial bound $\eta\le1$. More explicitly, when $t\le w$, $v\le f(1+w)^{1/8}$, so the displayed ratio evaluated at $t_{\max}>w$ is at least one. For (13) one may increase $r,\ell,P,1-s/r$ to their separate upper bounds before maximization.

The integer check in `verify/cover.cpp` uses outward rounding to multiples of $2^{-40}$. Integer products and scaled numerators are formed in signed 128-bit arithmetic with checks on ranges. A root estimate is corrected until two consecutive grid points bracket the root by exact integer powers. Only these inequalities enter the proof. Positive parts at square roots and terms such as residual masses are taken where the underlying argument is nonnegative, or to implement upper bounds by positive parts. The profile table stores (1) on the mesh $2^{-16}$. Finer endpoint values follow by unwinding (1) until the residual is zero or smaller than $2^{-16}$, when both its counts lie in $[0,2^{-40}]$. For the polynomial in (19), evaluation at a midpoint plus an enclosure for the derivative times the interval displacement is used. If a strict comparison cannot be certified, bisect a longest weighted axis. The weights in coordinate order are $(2,8,1),(3,12,1),(2,2,1),(2,2,1),(3,12,1)$, respectively. A leaf must be eliminated by a proved inequality, regardless of the order of testing or number of bound updates. Unresolved boxes cause failure. In particular the code uses no precision threshold as an acceptance condition.

**Returning to states.** By (2) both positive operators associated to the singular values of any coefficient matrix have the required bound. Append fixed zero qubits to the smaller register for this comparison, preserving purity. If $N=U\Lambda V^*$, Cauchy on the two tensor products of square roots of $\Lambda$ in the cube expression gives
\[
      \Phi_d(N)\le\sqrt{\Phi_d(U\Lambda U^*)\Phi_d(V\Lambda V^*)}
\]
in physical units. This reduction to a single unitary is Sierant's [1, Eq. (26), Lemma 1 and Corollary 1], with unequal registers treated in [1, Sec. III A]. Take $\Lambda=F_R$ and then normalize. The sorted pairing attains the upper bound. At equality the positive matrix on the original larger register must optimize. Thus its reduced density is the normalized prefix after a Clifford change. The opposite-register proof in [C, section "The two local registers"] now applies in the original other register. It uses only positivity of the occupied amplitudes, a prefix of occupied labels and equality with the sorted value. Specifically all occupied Schmidt vectors there are stabilizers in a common Pauli basis, their labels preserve parallelograms, and all alternating cube phase products are one. The prefix fills more than half its minimal binary space, so the affine injection and the Clifford phases extend to that register as proved there. Conversely local Cliffords and a common phase preserve purity. This proves the claim.

# Scope and attribution

The result concerns pure states of two qubit registers, the second stabilizer Rényi entropy and flat Schmidt spectra. Spectra with unequal nonzero coefficients remain open in general. The finite parts are proved by exact computation. Both interval programs are part of the proof and are archived with their logs. On 29 December 2026 we searched arXiv, citation indexes, Zenodo, GitHub, the open-problem tracker for this question and the web. Table 1 lists the strongest exact results found. Further results contained in these, such as other proofs for three qubits per side, are listed in the catalogue entry for this problem [8]. This search cannot establish priority.

This is a preprint by Aditya Reddy Pullagurla, decomposition.ai. The paper, companions, certificates and verifiers are archived at [doi:10.5281/zenodo.25747806](https://doi.org/10.5281/zenodo.25747806). The mathematical argument, text and code were developed with substantial help from AI systems under his direction. The proof is computer-assisted and has not undergone journal peer review.

# References {-}

[1] P. Sierant. *Spectral geometry of nonlocal stabilizer entropy*. [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2), 2026. Conjecture 1, Theorems 1 and 2.

[2] D. Qian and J. Wang. *Quantum non-local nonstabilizerness*. Phys. Rev. A **111**, 052443 (2025). [arXiv:2502.06393](https://arxiv.org/abs/2502.06393).

[3] H. Xiao. *Exact nonlocal stabilizer Rényi entropy at Schmidt rank seven*. Zenodo, 22 November 2026. [doi:10.5281/zenodo.24432657](https://doi.org/10.5281/zenodo.24432657).

[4] Y. Yu. *Computational-basis optimality for nonlocal stabilizer Rényi entropy on three qubits per party*. Zenodo, 29 November 2026. [doi:10.5281/zenodo.24658459](https://doi.org/10.5281/zenodo.24658459). Supplementary Rounds 5 and 6.

[5] Saturnboots. *Computational-basis optimality of nonlocal stabilizer entropy at Schmidt rank at most eight*. Research preprint, 2026, GitHub repository Saturnboots/quantum-research-notes, revision c604ee71. <https://github.com/Saturnboots/quantum-research-notes/blob/c604ee71155751bda9935ba11f2447eb79ee8b4a/E27-rank-eight/paper.pdf>.

[6] Y.-G. Yang. *Rank-eight and rank-nine Schmidt spectra*. Entry CC-01-R059 of *Computation and Complexity*, Volume I, version 1.0.0, 2026, GitHub repository yangyangguang1991-tech/computation-and-complexity-01, revision 4b512042. <https://github.com/yangyangguang1991-tech/computation-and-complexity-01/blob/4b512042c27779d96bfc4182e9fd68b222319bd3/entries/R059/README.md>.

[7] X. Wang. *Candidate strict reduction of the universal nonlocal stabilizer entropy constant*. Open Quantum Problems tracker, issue 88 on problem E27, 5 December 2026, Theorem 1 (eighth-root subadditivity). <https://github.com/jpbruneton/open_quantum_problems/issues/88>.

[8] Open Quantum Problems. *E27: Computational-basis optimality of nonlocal stabilizer entropy*. Catalogue entry, accessed 29 December 2026. <https://openquantumproblems.com/p/E27>.

[9] G. Torre, F. Franchini and S. M. Giampaolo. *Non-local magic from the entanglement spectrum*. [arXiv:2607.07808](https://arxiv.org/abs/2607.07808), 2026.

[10] L.-Y.-N. Liu and J. Cui. *Nonlocal nonstabilizerness for slightly entangled quantum many-body states*. [arXiv:2607.10714](https://arxiv.org/abs/2607.10714), 2026.

[11] F. Franchini and S. M. Giampaolo. *Schmidt-gauge non-local magic: representation, optimality, and mathematical properties*. [arXiv:2608.02745](https://arxiv.org/abs/2608.02745), 2026.

[12] D. Kang. *Computational-basis optimality for two three-qubit registers, including Schmidt rank eight*. Open Quantum Problems tracker, issue 91 on problem E27, 6 December 2026, Theorem 1. <https://github.com/jpbruneton/open_quantum_problems/issues/91>.

[13] Research note directed by A. Singh. *Computational-basis optimality of nonlocal stabilizer entropy for rank-seven spectra and two exceptional amplitudes*. 26 November 2026, GitHub repository shunyaekam/oo-research, revision cd5bb435, section "Two exceptional Schmidt amplitudes at arbitrary rank". <https://github.com/shunyaekam/oo-research/blob/cd5bb4358a701eebdc31cc91c9b916bfb16f232b/papers/schmidt-rank-seven.tex>.

[A] *The sharp fourth Pauli moment of contractions*. Companion A in the archive.

[B] *Optimal Schmidt pairing with a flat leading block*. Companion B in the archive.

[C] *Minimum stabilizer entropy at flat Schmidt ranks that are differences of powers of two*. Companion C in the archive.
