---
title: "Optimal Schmidt pairing with a flat leading block"
subtitle: "Two Pauli moment inequalities on arbitrary qubit registers"
date: "29 December 2026"
---

Suppose that among positive matrices with given eigenvalues the decreasing diagonal maximizes both the fourth moment of Pauli traces and the Pauli purity of the vectorized matrix. We show that both properties persist on prepending a constant block of larger or equal entries of length $a$, a power of two, if the old list fits in $a$ positions and its sum is at most one sixteenth of the block's sum. The resulting Schmidt pairing minimizes second stabilizer Rényi entropy under local unitaries. The rule iterates. It gives examples of unbounded Schmidt rank on every admissible cut, including flat ranks with sufficiently separated nonzero binary digits. A second application treats every fixed displacement above or below a sufficiently large power of two. The general conjecture of Sierant remains open.

# The two moments

Let $\mathcal P_d$ be the unsigned Hermitian tensor products of $I,X,Y,Z$ in dimension $d$, a power of two. A Clifford unitary permutes these matrices up to signs. For a vector on registers of dimensions $d,e$ put
\[
 P(\psi)=\frac1{de}\sum_{R\in\mathcal P_d,\,S\in\mathcal P_e}
                      \langle\psi|R\otimes S|\psi\rangle^4 .
\]
For a unit vector its second stabilizer Rényi entropy is $-\log_2 P(\psi)$. We use the homogeneous expression on arbitrary vectors. For a $d$ by $d$ matrix $N$ define
\[
 \Gamma_d(N)=\frac1d\sum_{R\in\mathcal P_d}|\operatorname{tr}(NR)|^4,
 \qquad \Phi_d(N)=P(\operatorname{vec} N).
\]
Here $\operatorname{vec}N$ has coefficients $N_{ij}$ on $|i\rangle|j\rangle$.

Lists are decreasing in the weak sense and are padded with zeros when needed. If $w$ is a nonnegative list of length at most $d$, let $G_d(w),H_d(w)$ be the respective maxima of $\Gamma_d,\Phi_d$ over positive semidefinite matrices with eigenvalues $w$. Write $g(w),f(w)$ for the two values on the diagonal in the specified order. In binary labels,
\[
 \begin{aligned}
 g(w)&=\sum_{i,j,k}w_i w_j w_k w_{i+j+k},\\
 f(w)&=\sum_{x,y,z,h}\prod_{v\in\mathbb F_2^3}w_{x+v_1 y+v_2 z+v_3 h}.
 \end{aligned}                                                     \tag{1}
\]
Both are independent of zero padding. Addition here and throughout the proof on binary labels is exclusive or. By Walsh orthogonality the diagonal values count affine squares and cubes with weights, including all degeneracies. We recall the underlying vector identity in Section 5.

\newpage

**Theorem 1.** Let $a$ be a power of two, $\tau$ a nonempty list of at most $a$ positive numbers at most one, and
\[
                  t=\sum_i \tau_i\le a/16,\qquad w=(1^a,\tau).
                                                                  \tag{2}
\]
Here the exponent denotes repetition. For every power of two $d\ge2a$ one has
\[
 \begin{aligned}
 G_d(w)&=a^3+6at^2+G_a(\tau),\\
 H_d(w)&\le a^4+\max_F\{14a\Gamma_d(F)+\Phi_d(F)\},
 \end{aligned}                                                     \tag{3}
\]
where $F$ ranges over positive matrices of spectrum $\tau$ in dimension $d$. Every maximizer for $G_d(w)$ is Clifford conjugate to $I_a\oplus B\oplus0$ for some $B$ attaining $G_a(\tau)$.

If $G_m(\tau)=g(\tau)$ and $H_m(\tau)=f(\tau)$ in all admissible dimensions $m$, the longer list has the same two optimality properties. In particular
\[
               g(w)=a^3+6at^2+g(\tau),\qquad
               f(w)=a^4+14a g(\tau)+f(\tau).                         \tag{4}
\]
If in addition every maximizer of $\Gamma$ on the shorter positive orbit is Clifford conjugate to its ordered diagonal, this conclusion holds for **both** moments on the longer positive orbit.

Conjecture 1 of Sierant [1] asks whether for every bipartite qubit state of given Schmidt amplitudes the sorted pairing minimizes the entropy over arbitrary local unitaries. Under the two optimality hypotheses above, for any $d,e$ accommodating $w$ the minimum is
\[
        -\log_2\left(f(w)\big/\left(\sum_i w_i^2\right)^4\right).     \tag{5}
\]
Under the additional equality hypothesis all minimizing states are the local Clifford images of the normalized vector $\sum_i w_i |i\rangle|i\rangle$, allowing a common phase. The statements permit a common rescaling of the amplitudes.

For instance start with $(3,2,1,1)$ and prepend 32 copies of 4. The result applies even though the drops at 33 and 34 are not powers of two. For flat lists one may build rank 529 by prepending 16 entries to one and then 512 entries to the resulting 17. In general a separation of at least five bit positions between consecutive one bits suffices. The precise condition at each stage is (2). Sections 8 and 9 give the starting lists, the proof of these examples and the two-sided displacement result.

We use the positive reduction of [1, Lemma 1], the high-purity and transfer arguments of Yu [2, Rounds 4–6], and the cube marginals used in [2,3]. Nie [6, §4] also uses a plane and one outside vertex, with a projection estimate in terms of a six-fold binary count. The companion proof [4] is included. Its trace-norm bound alone would replace $G_a(\tau)$ by the value with $t$ packed into ones and one fractional entry. We will retain all of $\tau$.

# A large Pauli coefficient

We first prove the assertion on $\Gamma$. By (1), separating the highest occupied bit of a square gives the formula for $g$ in (4). When two positions lie in the upper half the other two have $a$ choices after fixing their sum. In the same manner a nonconstant highest bit on a cube gives one of 14 planes of upper labels. The lower plane is a translate of the upper one, with $a$ choices. This proves the formula for $f$. In fact $I_a\oplus B$ has moments $a^3+6at^2+\Gamma_a(B)$ and $a^4+14a\Gamma_a(B)+\Phi_a(B)$ for positive $B$ of trace $t$. We give the matrix calculations below.

Write $r=a+t$, $x=r/a=1+z$. Let $N$ be a positive contraction of trace $r$ in dimension $d\ge4a$. We assume
\[
            \Gamma_d(N)/a^3\ge1+6z^2-\eta z^3,\qquad
                              0\le\eta\le1/4 .                      \tag{6}
\]
Select the largest absolute trace on a nonscalar Pauli, divided by $r$, and call it $b$. With its sign chosen positive, put that Pauli at $Z$ on one bit by Clifford conjugation. We use the elementary normal form of [4, §2]. Each Pauli can be diagonalized by single-qubit Cliffords and reduced to one bit by binary elimination. Commuting checks can be treated successively after clearing that bit in the remaining checks. We have
\[
 N=\begin{pmatrix}A&C\\C^*&B\end{pmatrix},\qquad
 s=\operatorname{tr}B=aw,\quad w=x(1-b)/2,\quad
 ac=\operatorname{tr}(CC^*).
\]
In Sections 2–4 the scalar $w$ denotes this normalized loss, distinct from the list in (2).

**Lemma 1.** Under (6), the selected check has $w\le(1+\eta)z^2/11$. The same bound holds for any signed Pauli with $w\le z/4$, using the trace on its negative eigenspace.

By Pauli Parseval, $d^{-1}\sum_R|\operatorname{tr}(NR)|^2=\operatorname{tr}N^2\le r$. Isolating the identity and using $a/d\le1/4$ gives
\[
     \Gamma_d(N)/a^3\le x^4/4+b^2x^2(x-x^2/4).
\]
This implies $b^2>1/2$, since $x^3/2+x^4/8<1-z^3/4$ throughout our range. For any anticommuting Pauli, the squared normalized trace is at most $1-b^2$. Indeed a real linear combination of the two Paulis squares to the sum of squared coefficients times the identity. Take expectations in $N/r$ and optimize. The total squared trace of these Paulis divided by $d$ is $2ac$ by Parseval on the off-diagonal part. Subtracting the excess used above gives
\[
 \begin{aligned}
 cD&\le L+\eta z^3,\quad D=4(x-2w)^2-2x^2>0,\\
 L&=x^3-x(4-x)w(x-w)-1-6z^2 .
 \end{aligned}                                                     \tag{7}
\]
The right side decreases on $[0,x/2]$ and at $w=z$ is $-5z^2+(2+\eta)z^3<0$. Thus $w<z$.

For any such split, with $m=d/2$, put $A_S=\operatorname{tr}(AS)$ and likewise for $B,C$. The four control Paulis give
\[
 \Gamma_d(N)=\Gamma_m(A)+\Gamma_m(B)
       +\frac6m\sum_S A_S^2 B_S^2
       +\frac8m\sum_S\big((\Re C_S)^4+(\Im C_S)^4\big).
                                                                  \tag{8}
\]
The two extra terms are at most $6a^3 w^2(x-w-c)$ and $8a^3(x-w)wc$. Indeed $\operatorname{tr}A^2\le a(x-w-c)$ and $c\le w$ by $N^2\le N$. Also $|B_S|\le aw$ and $|C_S|^2\le a^2(x-w)w$ by a Gram factorization and Cauchy–Schwarz on its two block rows. Use Parseval on $A$ and $C$.

By [4, Theorem 1 and (3)], the moment of a positive contraction of trace $a+u$ with $0\le u\le a$ is at most $a^3+6au^2+u^3$. This follows by applying that sharp bound at trace $a+u$, then bounding the residual square count by $u^3$. Also $\Gamma_m(B)\le s^3$. Consequently (6) gives
\[
 w\big[(12-6w)(z-w)-(8x-14w)c\big]
                  \le (z-w)^3+w^3+\eta z^3 .                     \tag{9}
\]

We bound the brackets from below by $7z^2/2$ for the selected check. By (7) it is enough to show
\[
 (12-6w)(z-w)D-(8x-14w)(L+z^3/4)-(7/2)Dz^2\ge0.
\]
Putting $w=zy$ and dividing by $z^2$, the four coefficients in ascending powers of $z$ are
\[
\begin{array}{l}
 138y^2-146y+41,\\
 -246y^3+394y^2-178y+24,\\
 96y^4-164y^3+30y^2+123y/2-17,\\
 -14y^3+22y^2-8y .
\end{array}
\]
On $0\le y\le1$ they are bounded below by $1/2,-6,-17,-4/3$ respectively. For a short check, substitute $y=(i+v)/2$ for $i=0,1$. In the Bernstein basis of each row's own degree the minimum coefficients on the two halves are respectively $(5/2,1/2)$, $(-17/3,-6)$, $(-17,13/2)$ and $(-4/3,-1/4)$. These follow by replacing $v^j$ in degree $n$ by coefficients $\binom{k}{j}/\binom nj$ for $0\le k\le n$. The resulting lower bound is positive even at $z=1/16$.

For $y\ge1/4$ one has $7y/2>(1-y)^3+y^3+1/4$, by checking both endpoints of the interval for the concave difference. This contradicts (9). Hence $w<z/4$. For any check with $w\le z/4$, (9) applies independently of maximality. Use $c\le w$ to bound the brackets below by $6z$, giving $w\le(1+\eta)z^2/6$. Substituting that bound once more gives at least $11z$ in the brackets. This proves Lemma 1.

# Reducing the ambient dimension

Suppose $N$ maximizes $\Gamma_d$ at the spectrum (2), with $d\ge4a$. The diagonal gives (6) with $\eta=0$. Call a signed Pauli $R$ a check if its loss
\[
                   s_R=\big(r-\operatorname{tr}(NR)\big)/2
\]
is at most $az/4$. Such Paulis commute since their expectations in $N/r$ exceed $1/\sqrt2$. Lemma 1 gives $s_R\le az^2/11$. The loss of the product of two checks is at most the sum of the individual losses by simultaneous diagonalization. Thus the checks are a subgroup not containing $-I$. It contains a nonscalar element.

Let $\Pi$ project onto their common positive eigenspace. By the Clifford normal form it is the group average, of rank $m$ equal to $d$ divided by the group order. Thus
\[
 l=\operatorname{tr}((I-\Pi)N)\le 2az^2/11,\qquad
 m\ge r-l>a .                                                       \tag{10}
\]
We use coordinates in which this space is a block with several specified bits zero. Write $A$ for the compression of $N$ to this block. We claim
\[
                       \Gamma_d(N)\le\Gamma_m(A)+38rl^2.             \tag{11}
\]
Here is the estimate, adapted from [4, (14)]. For Paulis preserving the specified bits, write the traces as $A_S+b_{S,j}$ with $j$ the Walsh frequency on the specified bits and $S$ an $m$-dimensional Pauli. The second term comes from the other diagonal blocks. It has mean zero over $j$ and absolute value at most $l$. In the average over $j$ and sum over $S$ divided by $m$, the square sums are at most $r$ and $l$ respectively by Parseval. In fact for the other diagonal blocks $B_i$ one has $\sum_i\operatorname{tr}B_i^2\le\sum_i\operatorname{tr}B_i=l$ because each block is a positive contraction. The terms beyond $\Gamma_m(A)$ cost at most $6rl^2+4\sqrt{rl}\,l^2+l^3\le11rl^2$.

For the other Paulis the distinguished block does not contribute. Each rectangular block between it and its complement has trace norm at most $\sqrt{rl}$ by Gram factorization, and squared Hilbert–Schmidt norm at most $l$ by $N^2\le N$. The remaining positive block has trace $l$ and squared Hilbert–Schmidt norm at most $l$. These Pauli traces therefore have modulus at most $3\sqrt{rl}$, with sum of squares divided by $d$ at most $3l$. This proves (11).

Suppose $m\ge4a$. We will apply (6) after restoring the trace of $A$. The ordered eigenvalues of $A$ are bounded above termwise by those of $N$ by the min–max principle. Enlarge them in the same frame to obtain $A'\ge A$ of the specified spectrum in dimension $m$. This increases $\Gamma$ weakly because
\[
      \Gamma_m(A)=\operatorname{tr}\big(W A^{\otimes4}\big),\qquad
      W=m^{-1}\sum_{S\in\mathcal P_m} S^{\otimes4}\ge0 .
\]
Indeed $W/m$ averages a unitary representation since taking four tensor powers removes multiplication phases. Since $38rl^2\le a^3z^3/4$, Lemma 1 with $\eta=1/4$ supplies a nonscalar check of loss at most $5az^2/44$ against $A'$. Extend it by identity on the specified bits. Its loss against $N$ is at most $5az^2/44+l\le az/4$ because $A\le A'$. It would be a member of the subgroup while acting nonscalarly on the common fixed space. Thus $m=2a$.

In this dimension restore $A$ to $A'$ as above. On the segment from $A$ to $A'$ let $X$ have trace $u$. For every nonscalar Pauli $S$, $|\operatorname{tr}(XS)|\le m-u$ by taking the complement. It follows that
\[
 \frac1m\sum_S\operatorname{tr}(XS)^3 S
       \ \ge\ \big[u^3/m-(m-u)(u-u^2/m)\big]I=u(2u-m)I .
\]
We used $\operatorname{tr}X^2\le u$. Integrating the derivative gives
\[
 \Gamma_m(A')-\Gamma_m(A)\ge 8a(t-l)l.
\]
For $l>0$ this is greater than $38rl^2$ by (10). Embedding $A'$ into the block and setting the remainder to zero preserves its fourth moment, contradicting maximality by (11). Thus $l=0$ and positivity makes the whole matrix supported in that block.

# The block of twice the leading size

We now have dimension $2a$, either originally or by Section 3. As before choose the largest absolute nonscalar Pauli trace, say $a h$, and make it positive at $Z$ on one bit. Parseval gives
\[
                 1+6z^2\le (x^4+h^2(1-z^2))/2 .
\]
At $h=1-3z$ the right side is smaller than the left by $z(1-z-5z^2+4z^3)>0$. Thus the two diagonal blocks $A,B$ have traces $a-l,t+l$ with $0\le l<t$. Interlacing gives a positive $F\le B$ with spectrum $\tau$, since compressing away $a$ positions leaves the $i$th eigenvalue at least the original $(a+i)$th in one-based indexing.

For positive contractions $0\le F\le B$, integration of the derivative and Pauli Parseval give
\[
        \Gamma(B)-\Gamma(F)\le4\operatorname{tr}(B-F)(\operatorname{tr}B)^2 .
                                                                  \tag{12}
\]
Indeed for an intermediate matrix $X$ the sum of absolute cubed traces divided by the dimension is at most $\operatorname{tr}X\operatorname{tr}X^2$. In (8), $\operatorname{tr}(CC^*)\le l$ by $CC^*\le A-A^2$. The estimates there and (12) give
\[
 \Gamma_{2a}(N)\le(a-l)^3+\Gamma_a(F)+4l(t+l)^2
                    +6a(t+l)^2+8a(t+l)l.
\]
For $l>0$ this is strictly below $a^3+6at^2+\Gamma_a(F)$, since $3-3z>20(2z)+4(2z)^2$ for $0<z\le1/16$. At $l=0$, $A=I_a$, $C=0$ and (8) gives exact equality with $F=B$. This proves the first line and the first assertion on equality in (3), since any $F$ can be placed in the second block.

# A large stabilizer subspace

We turn to the eighth-degree comparison. Put $V=\mathbb F_2^3$ and
\[
 |\Theta\rangle=d^{-2}\!\!\sum_{u:V\to\mathbb F_2^n\ {\rm affine}}
                              \bigotimes_{v\in V}|u(v)\rangle,\qquad d=2^n .
\]
A superscript $[v]$ on a matrix means complex conjugation at vertices of odd parity and no change at the others. Write
\[
 T((X_v))=d^4\langle\Theta|\bigotimes_v X_v^{[v]}|\Theta\rangle .
\]
Then $\Phi_d(N)=T((N)_v)$. To see this, fix the two Pauli translations in the purity sum and average over their Walsh signs. The four untranslated labels sum to zero. Put them on the even plane with their translates at the four opposite vertices. Every affine cube occurs once. Separating the two components gives the formula. In particular $\Phi_d(N)\le(\operatorname{tr} N^*N)^4$, either by Pauli Parseval or by Cauchy–Schwarz across an affine basis and its complement.

We use three properties of $\Theta$ as in [4, §7]. On an affine basis the marginal is the identity divided by $d^4$. The complementary four sites also form an affine basis and each side specifies the entire cube. On a plane the marginal is $d^{-4}\sum_R R^{\otimes4}$. Indeed two affine maps agreeing on the complementary plane differ by a single translation on the specified plane. Each entry between such tuples of sum zero has weight $d^{-3}$, which is the stated matrix by Walsh orthogonality. A plane and one outside site have product marginal, since equality on the other three sites forces equality on their plane, and fixing the outside label uses the remaining free choice. Thus with $B$ positive on a plane, $\Pi$ a rank $a$ projection at one other site and identities elsewhere, $T$ is $a\Gamma_d(B)$. Each plane has an even number of odd vertices, so Pauli transpose signs cancel.

**Lemma 2.** If $N$ has spectrum (2) and $\Phi_d(N)\ge a^4$, there is a rank $a$ stabilizer code projection $\Pi$ such that
\[
                            l=a-\operatorname{tr}(\Pi N)\le a/64.   \tag{13}
\]

We use the sharp inverse argument of Yu [2, Round 5, §1]. Here are details for our range. Let $\psi=\operatorname{vec} N/\sqrt{au}$ with $u=1+\sum_i\tau_i^2/a\le17/16$, so $P(\psi)\ge u^{-4}=:p_0>7/9$. For each Hermitian Pauli $R$ on the whole system let $t_R=\langle R\rangle^2$. Then
\[
                             P(\psi)\le1-t_R(1-t_R).
\]
For a nonscalar $R$, decode it to a single $Z$ and use slices $v,w$ of squared norms $1-p,p$. With brackets denoting a sum over spectator Paulis divided by spectator dimension, write $x_S=\langle v|S|v\rangle$, $y_S=\langle w|S|w\rangle$, $z_S=\langle v|S|w\rangle$. Then $[|z|^4]=[x^2y^2]$, since $|z_S|^2$ is the symplectic Walsh transform of $x_Q y_Q$ divided by spectator dimension. This follows by expanding the rank-one matrices in $\operatorname{tr}(vv^*Sww^*S)$ and using the commutation signs. The transform is unitary by character orthogonality. Summing over the four control Paulis gives
\[
 P(\psi)=[x^4]+[y^4]+12[x^2y^2]+2\Re[z^4]
   \le (1-p)^4+p^4+14p^2(1-p)^2=1-t_R(1-t_R),
\]
by Cauchy–Schwarz and the individual purity bounds. The identity case is automatic.

Define $b\in[0,1/3)$ by $b(1-b)=1-p_0$. Each $t_R$ lies in $[0,b]$ or $[1-b,1]$. Give the high Paulis the signs of their expectations. They commute, and each expectation is above $13/16$. A product therefore has expectation above $5/8$ by simultaneous diagonalization. Its square exceeds $b$, so the high signed Paulis form a subgroup. In total dimension $D=d^2$ their number exceeds $D/2$, since $\sum_R t_R=D$ and $P(\psi)\le b+(1-b)|H|/D$ for the high set $H$. Their number divides $D$, so it is $D$. The group fixes a stabilizer vector $s$.

Write $J=|\langle s|\psi\rangle|^2$ and $c_0=D^{-1}\sum_{R\in H} t_R$. The signed average gives $J\ge\sqrt{1-b}>1/2$. By Walsh Parseval in the joint eigenbasis, $c_0$ is the sum of squared outcome probabilities and is at most $J^2+(1-J)^2$. The deficits of $t_R$ inside $H$ and the mass outside each sum to $D(1-c_0)$. Thus
\[
 b(1-b)\ge D^{-1}\sum_R t_R(1-t_R)\ge 2(1-b)(1-c_0),
 \qquad 4J(1-J)\le b .
\]
In particular $J>c/u$ for $c=(63/64)^2$. Indeed $c/u>9/10$ and
\[
           c^4+14c^2(u-c)^2+(u-c)^4<1
\]
by substitution at $u=17/16$. Equivalently $4(c/u)(1-c/u)$ lies strictly above $b$ and below $1/2$, giving the assertion.

A stabilizer has flat Schmidt spectrum of dyadic rank $h$. Tracing its signed group average over either side leaves a multiple of a stabilizer code projection, which proves both facts. By the singular-value trace inequality $J\le h/(au)$ for $h\le a/2$, and $J\le(a+t)^2/(hau)$ for $h\ge2a$. Both are impossible, so $h=a$. The coefficient matrix of $s$ is $W/\sqrt a$ with a partial isometry $W$ between two rank $a$ stabilizer supports (allowing conjugation). By Cauchy–Schwarz
\[
             a^2uJ=|\operatorname{tr} NW|^2
                   \le\operatorname{tr}(NWW^*)\operatorname{tr}(NW^*W).
\]
Thus at least one support has trace against $N$ above $63a/64$. This proves Lemma 2.

# Covering the mixed terms by planes

**Lemma 3.** Suppose $N$ has spectrum (2) and $\Pi$ is as in (13). There is a positive $F$ supported on $\Pi^\perp$ with spectrum $\tau$ such that
\[
       \Phi_d(N)\le a^4+14a\Gamma_d(F)+\Phi_d(F)-\tfrac34 a^3 l.       \tag{14}
\]
At $l=0$ take $F=N-\Pi$. The inequality with $l=0$ holds for every $N=\Pi+F$ with $0\le F\le I-\Pi$, irrespective of the trace of $F$. In that case equality for nonzero $F$ holds precisely when $F$ is supported on one joint eigenspace of the checks of $\Pi$.

Conjugate by a Clifford so that the code specifies some bits to be zero. This preserves both moments, since the vectorization transforms by local Cliffords. Write
\[
                N=\begin{pmatrix}A&C\\ C^*&B\end{pmatrix}
\]
in the code and its orthogonal complement. Use these blocks also for their zero extensions. We have $0\le A\le\Pi$, $\operatorname{tr}A=a-l$,
$\operatorname{tr}(CC^*)\le l$ and $\operatorname{tr}B=t+l\le 5a/64=:s$. By interlacing choose $F\le B$ with spectrum $\tau$, so $\operatorname{tr}(B-F)=l$.

For each of the two affine maps in $T$, the positions with specified bits zero form an affine flat, allowing the empty set. Expand according to these two sets $H,K$. Equivalently, insert $A$ at $H\cap K$, $B$ outside $H\cup K$, $C$ on $H\setminus K$ and $C^*$ on $K\setminus H$, with the usual vertex conjugations. Write $T_{HK}$ for this term. The diagonal terms $W_H=T_{HH}$ are nonnegative. At the full set the value is at most $(a-l)^4$ by the purity bound, and $W_\varnothing=\Phi_d(B)$.

For each of the 14 planes place $B$ on the plane and $\Pi$ at a uniformly chosen outside vertex. Put identities at the other three positions. The sum of these averages is $14a\Gamma_d(B)$. Replacing each remaining identity by $\Pi+B\le I$ gives a lower bound, since all factors are positive. Expand and then reduce $\Pi$ to $A$ at the code positions. Each mixed $W_H$ is thereby covered with weight
\[
          \tfrac14|H|\,\#\{\text{planes disjoint from } H\}
          =
          \begin{cases}
          1&(|H|=4),\\
          3/2&(|H|=2),\\
          7/4&(|H|=1).
          \end{cases}                                              \tag{15}
\]
Indeed the disjoint-plane counts are $1,3,7$, from the nonzero linear forms constant on $H$.

Consider a pair of flats differing at one position. Take $H$ the larger. It has size two or one. The two ordered terms together cost at most
\[
                     2|T_{HK}|\le e W_H+e^{-1}ls^3 .              \tag{16}
\]
To see this, write the exceptional $C$ as $A^{1/2}(A^{\dagger})^{1/2}C$, with $\dagger$ the Moore–Penrose inverse. The range inclusion follows from $CC^*\le A-A^2$. Cauchy–Schwarz on the two vectors obtained by applying these factors and the common square roots gives the weighted inequality, with second term using $C^* A^\dagger C$ at the exceptional site. This operator has trace at most $l$, since
$\operatorname{tr}A^\dagger CC^*\le\operatorname{tr}(\Pi-A)$. Retain an affine basis through the exceptional site and three of the at least six $B$ sites. Such a basis exists since those sites span the cube. Replace all other factors by identity. The basis marginal gives the bound $ls^3$.

For each two-point $H$ there are two ways to remove a vertex. Use $e=1/4$. For a singleton there is one, and use $e=3/4$. The extra weights in (15) pay the $W_H$ terms exactly. The remaining cost is $(56\cdot4+8\cdot4/3)ls^3<235ls^3$ for $l>0$.

It remains to bound the ordered pairs with $p=|H\mathbin{\triangle} K|\ge2$. Set $q=8-|H\cup K|$. Then
\[
                   |T_{HK}|\le a^{(8-p-q)/2}l^{p/2}s^{q/2}.
\]
Indeed take absolute values of entries and apply Cauchy–Schwarz across an affine basis and its complement. The two maps on each basis give freely chosen row and column indices, so the bound is the product of the eight Hilbert–Schmidt norms. By $A^2\le A$ and $B^2\le B$ the estimates follow.

Here are the counts $n_{pq}$. For a direct enumeration take the empty set, the eight points, all pairs, the two level sets of each nonzero linear form, and the full set. For each ordered pair of these 52 sets increment the entry for its two cardinalities $p,q$, omitting $p<2$.
\[
\begin{array}{c|rrrrrrr}
 p\backslash q&0&1&2&3&4&5&6\\ \hline
 2&0&0&0&0&168&336&112\\
 3&0&0&0&0&112&336&0\\
 4&28&0&168&448&448&0&0\\
 5&0&0&0&112&0&0&0\\
 6&56&0&168&0&0&0&0\\
 7&16&0&0&0&0&0&0\\
 8&16&0&0&0&0&0&0
\end{array}
\]
Since $\sqrt{l/a}\le1/8$ and $\sqrt{s/a}<7/25$, the total is at most $a^3l$ times
\[
 \sum n_{pq}(1/8)^{p-2}(7/25)^q
                  =10741705123417/4000000000000<2.69 .
\]

In replacing $B$ by $F$ the plane cost increases the error by at most $56als^2$ by (12). Also $\Phi_d(B)-\Phi_d(F)\le8ls^3$, by replacing one site at a time and retaining an affine basis through the changed factor. The loss $a^4-(a-l)^4$ is at least $(4-6/64)a^3l$. Since
\[
          2.69+56(5/64)^2+243(5/64)^3 <3.15<4-6/64-3/4 ,
\]
we obtain (14).

For $N=\Pi+F$ the off-diagonal blocks vanish and (15) by itself proves the bound, with no size restriction. Equality forces every singleton and pair term to vanish. Label the eigenspaces of the specified bits by their strings $i$ and write $F_{ij}$ for the $a$ by $a$ blocks. For a given plane of code positions,
\[
                 W_H\le a\sum_{i,j}\Gamma_a(F_{ij})
                        \le a\Gamma_d(F).                         \tag{17}
\]
In fact the complementary plane has constant string $i$ in one map and constant string $j$ in the other. On the free bits use the plane marginal from Section 5 in dimension $a$, since the code positions have identity there. This gives a sum of products of four traces, each of modulus $|\operatorname{tr}(F_{ij}R)|$, with the factor $a$ relative to $\Gamma_a$. This proves the first inequality, including for planes where all four vertex parities coincide.

For the second inequality, fix a string translation $h$ and a small Pauli $S$. Average the fourth powers in modulus of the Walsh sums of $b_i=\operatorname{tr}(F_{i,i+h}S)$ over string frequencies. Jensen and Parseval bound this average below by $(\sum_i|b_i|^2)^2\ge\sum_i|b_i|^4$. Summing over $h,S$ and dividing by $a$ proves (17). For $h=0,S=I$ the second step is strict if two diagonal blocks have positive trace. Thus equality in the total bound requires $F$ to be supported in one string block, by positivity. Conversely for a single nonzero string, every mixed affine word uses the two strings on complementary planes. Each such term is $a\Gamma_a(F_{ii})$ by the plane marginal, since the single block is Hermitian. Terms with one or two code positions vanish. This proves the equality statement and the matrix formula used in Section 2.

# The upper bound and the local frames

A maximizing positive matrix for $\Phi_d$ has value at least $a^4$ by (4). Lemmas 2 and 3 give (3). If both shorter moments are maximized at the ordered diagonal, their two maxima in (3) are attained simultaneously and give (4). For an optimal $N$ we must have $l=0$. Hence $N=\Pi+F$, and $F$ is supported in a single nonzero string block by Lemma 3. It attains the shorter fourth moment in that block. If this forces its ordered diagonal up to Clifford conjugation, apply that Clifford on the free bits and an invertible binary transformation taking the nonzero string to the next block. The same smaller Clifford fixes the identity on the first block. This proves the assertions on the positive orbits.

For arbitrary cuts take $d\ge e$ by interchanging the parties if necessary. Append zero bits on the second register to obtain equal sizes, preserving purity by multiplicativity on tensor products. In a singular value decomposition $UDW^*$ of the padded coefficient matrix, split $D$ into square roots at the eight sites in $T$ and use Cauchy–Schwarz. The purity is at most the geometric mean of $\Phi_d(UDU^*)$ and $\Phi_d(WDW^*)$. The sorted state fits on the original registers. This proves (5).

Under the equality hypothesis a Clifford on the larger party puts the corresponding positive matrix $UDU^*$ at the ordered diagonal, and hence the reduced density is diagonal there in the correct order. On the original cut the state now has the form $\sum_i w_i|i\rangle v_i$ before normalization, with orthonormal $v_i$ in dimension $e$. The opposite-frame argument of [2, Round 6, §2] as given in [4, §7] applies with the Pauli sum on the second party divided by $e$. We recall why different sizes cause no change. Expanding the first party in translations and averaging its Walsh characters, each occupied affine cube contributes its weight times
\[
              e^{-1}\sum_S\prod_{j=1}^4
                       \langle v_{i_j+h}|S|v_{i_j}\rangle ,
\]
where the four labels sum to zero and $h$ is their common translation. Each factor multiplying a weight has modulus at most one by bounding two entries by one and using Cauchy–Schwarz and Parseval on the other two. Equality requires all factors to equal one. At $h=0$ four identical labels therefore force each vector to be a stabilizer state by [4, Theorem 1] at rank one. Two copies each of two labels force their unsigned stabilizer groups to coincide.

A Clifford gives $v_i=e^{i\theta_i}|b_i\rangle$ with distinct labels. In the affine cube formula every occupied cube must remain affine on the second party and its alternating phase must vanish modulo $2\pi$. Indeed each cube now has at most one matching term on that party. Taking one zero direction preserves parallelograms. By clearing bits in the prefix, the map $i\mapsto b_i$ is affine there. It is injective on the full smallest initial binary subspace containing the prefix because the prefix occupies more than half of it, so its pairwise differences fill that space. The subspace fits in $e$ and the affine map on it extends to an affine permutation of the second register. Three equal directions based at zero show that the relative phases are fourth roots of unity. With two identical directions and a different one, the mixed second differences on bit squares at zero are even multiples of $\pi/2$. Vanishing third differences and inclusion-exclusion on each occupied coordinate subcube express the phases relative to zero as linear terms modulo four and even quadratic terms in units of $\pi/2$. Missing terms may be set to zero since the prefix is closed under clearing bits. Phase gates and controlled signs remove the phases. This proves necessity on the original registers. Local Clifford invariance proves sufficiency.

# Starting lists and iteration

**Proposition 1.** Both moments are maximal on the ordered diagonal in every admissible dimension for a list with drops only after powers of two, counting the drop to zero. Every positive maximizer of $\Gamma$ on this orbit is Clifford conjugate to the ordered diagonal. The same conclusions and the assertion on all entropy minimizers hold after any positive number of applications of Theorem 1.

Here are details, including the dyadic construction of [1, Theorem 1], also treated at higher orders in [6, §1]. Expand the positive matrix into a nonnegative sum of nested spectral projections of dyadic ranks, with weights the successive drops. Use one projection per site in the resulting multilinear expansions. For a square with ranks $r_1\le r_2\le r_3\le r_4$, replace the last projection by identity. The square operator $W$ in Section 3 is positive, so this gives an upper bound of $r_1r_2r_3$ by the Pauli expansion. The diagonal prefix attains it since the last label is the sum of three labels in the last subspace.

For the cube, take an affine basis by greedily accepting independent positions in order of increasing rank. Replace all other projections by identity, giving an upper bound equal to the product of the four basis ranks by the basis marginal. With the ordered diagonal each omitted label is an affine combination of earlier labels, hence lies in its required binary subspace. This gives the bound with equality.

At equality for $\Gamma$, taking each individual projection at all four sites shows by [4, Theorem 1] that it projects onto a stabilizer code. Nested nonzero codes have nested groups of signed checks in reverse order, since any check fixing a larger code fixes the smaller one. One can choose generators successively for this chain and put them at successive $Z$ bits with the specified signs. Thus all the prefix subspaces are realized in one Clifford frame. The remaining claims follow by iteration of Theorem 1.

In particular any flat list can be built this way if at each occupied power $a$ the sum of all lower occupied powers is at most $a/16$. A gap of five or more bit positions suffices since $\sum_{j\ge1}32^{-j}=1/31$. At rank 17 the unnormalized fourth and eighth moments are 4193 and 65761, respectively. At rank 529 the latter is $512^4+14\cdot512\cdot4193+65761$. These yield (5) on any admissible cut.

# A fixed number of extra or attenuated entries

Write $g_k$ and $f_k$ for (1) at the list of $k$ ones. For a rank $k$ projection $E$, [4, Theorems 1 and 2, (19)] gives
\[
 \delta=g_k-\Gamma_d(E)\ge0,\qquad
                 \Phi_d(E)-f_k\le 1280000\,k^4\delta .             \tag{18}
\]
Indeed [4, (19)] at eight sites gives $128 k^3$ times the minimum loss of overlap with a Clifford image of the prefix projection, bounded by $10000k\delta$ in [4].

**Corollary 1.** Let $k\ge1$ be integral, $a$ a power of two and $0<b\le1$. For the list $(1^a,b^k)$ suppose $k\le a$, $kb\le a/16$ and either of the following holds.

* The flat rank $k$ list attains $H_d=f_k$ in all admissible dimensions.
* $14a>1280000\,b^4 k^4$.

Then on any admissible qubit registers the maximum normalized purity is
\[
                  \frac{a^4+14ab^4 g_k+b^8 f_k}{(a+kb^2)^4}.        \tag{19}
\]
All minimizing states for the entropy are as in Theorem 1. Moreover, if $a\ge 40000000\,k^4$, both this conclusion for the upper list and the sorted minimum (5) with the same description of states for $(1^{a-k},b^k)$ hold. The latter assertion permits $b=0$.

For the first alternative apply Theorem 1 and the projection case of [4, Theorem 1]. For the second use (18) with $F=bE$ in (3). Relative to the ordered value, the excess is at most
\[
                    -b^4(14a-1280000\,b^4 k^4)\delta .
\]
Thus $\delta=0$ at equality. The proof from (14) through Section 7 gives the asserted classification, since the projection case in [4] again supplies the necessary fourth-moment equality case. This proves (19). For example the first alternative uses no size estimate on $a$ beyond (2) for every dyadic $k$. The existing all-cut rank results, including [1, Theorem 2] and the rank-eight preprint [5, §1], supply further examples of that hypothesis. No such result is needed for the second alternative.

For the lower list, put $v=b-1$. On two registers of dimension $a$ the assertion follows from [4, Theorem 3], since $10^7 k^4 v^2(1+|v|)^2\le a$. We explain the passage to arbitrary registers to keep track of equality. The following is the near-full-rank argument of Yu [2, Round 4, §2 and Round 5, §2]. The latter already gives the value for one or two attenuations at much smaller thresholds. In fact the large constant here allows the simpler estimate of Round 4 alone.

Normalize the lower list to $\mu$ and write $M=\mu_0$, $\alpha=1/(aM^2)\ge1-k/a\ge 1-10^{-6}$. Both registers have dimension at least $a$, since the rank exceeds $a/2$. The squared overlap of the sorted state with the flat rank $a$ stabilizer is $(\sum_i\mu_i)^2/a\ge\alpha$. Jensen on its signed group gives purity at least $\alpha^4$.

On a maximizing state the squared Pauli expectations above $1/2$ correspond to commuting operators. The sum of the others divided by total dimension is at most $2(1-\alpha^4)=:h<10^{-5}$, by the deficit computation of Section 5. Complete the commuting family to a maximal one by the diagonal normal form. Its measurement probabilities have sum of squares at least $1-h$ by Walsh Parseval. Thus a stabilizer state has squared overlap at least $1-h$. Its Schmidt rank is at most $a$, since a rank of at least $2a$ would give squared overlap at most $1/2$. Enlarge its two stabilizer supports to rank $a$ by dropping checks, and put the codes at zero specified bits. The squared norm $p$ outside this product is at most $h$.

The block inside has singular values $\nu_i\le\mu_i$ by min–max, with $\sum_i\nu_i^2=1-p$. Denote the optimal homogeneous purity at a list $\nu$ on the $a$ by $a$ cut by $L(\nu)$. Terms of the affine cube sum with exactly a given set of positions in the product code have modulus at most $(1-p)^{j/2}p^{(8-j)/2}$ if the set has size $j$. Indeed insert the vector restricted to the code at those sites and its complementary part elsewhere, then use Cauchy–Schwarz across complementary affine bases. The possible mixed sets are the 14 planes, 28 pairs and eight singletons of Section 6. Consequently the full purity is at most
\[
 L(\nu)+14(1-p)^2p^2+28(1-p)p^3+8\sqrt{1-p}\,p^{7/2}+p^4
                         \le L(\nu)+15p^2 .
\]

Take an optimal positive frame for $\nu$ by the reduction of Section 7 and interpolate its eigenvalues linearly to $\mu$. Each of the eight derivative terms is an average of a product against the nonnegative weights from measuring $\Theta$ in the corresponding frame, multiplied by $a^4$. Each site is uniform and any two sites independent by the affine basis marginal. Condition on the differentiated label. The remaining seven factors, divided by $M$, lie in $[0,1]$ with conditional means at least $\sum_i\nu_i^2/(aM^2)=\alpha(1-p)$. Their product has mean at least $1-7(1-\alpha(1-p))$, by the union bound. Since $\sum_i(\mu_i-\nu_i)\ge p/(2M)$, integration gives
\[
 L(\mu)-L(\nu)\ge4a^3M^6p\,[1-7(1-\alpha(1-p))]>15p^2
                                \quad (p>0).
\]
A smaller optimizer embeds by appending stabilizer qubits. The strict inequality forces $p=0$. Hence every optimum decodes to an optimum in dimension $a$ on each side, so the local Clifford description from [4] extends to the original registers. This proves Corollary 1.

# References

[1] P. Sierant. *Spectral geometry of nonlocal stabilizer entropy*. [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2), 2026. Conjecture 1, Lemma 1 and Theorems 1 and 2.

[2] Y. Yu. *Computational-basis optimality for nonlocal stabilizer Rényi entropy on three qubits per party*. [Zenodo](https://doi.org/10.5281/zenodo.24658459), 29 November 2026. Supplementary notes, Rounds 4–7.

[3] LionSR. *CB optimality for the nonlocal stabilizer Rényi entropy*. [QICLean research note](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic.md), revision 4f290e5. Cube and marginal tests.

[4] *The sharp fourth Pauli moment of contractions*. Companion research draft, 29 December 2026. Theorems 1–3 and equations (3), (14) and (19). The accompanying files include the complete proof as `sources/Pauli-moments.md`.

[5] Saturnboots. *Computational-basis optimality of nonlocal stabilizer entropy at Schmidt rank at most eight*. [Preprint](https://github.com/Saturnboots/quantum-research-notes/blob/c604ee71155751bda9935ba11f2447eb79ee8b4a/E27-rank-eight/paper.pdf), revision c604ee7, §1.

[6] Z. Nie. *Schmidt ordering is within one bit of optimal for nonlocal stabilizer entropy*. [Version 1.0](https://github.com/GhoulRabbit/schmidt-ordering-one-bit/blob/284f78d364387c9c07a0856637855abe99e6cb96/paper.tex), 17 December 2026. Sections 1 and 4.
