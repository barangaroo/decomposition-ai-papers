---
title: "The sharp fourth Pauli moment of contractions"
subtitle: "Fixed trace norm and an application to stabilizer entropy"
date: "29 December 2026"
---

We determine the maximum of the fourth moment of the Pauli coefficients of a complex contraction of given trace norm. Fill a diagonal with ones, one possible fractional entry and then zeros. This gives the maximum, and all maximizers follow by Clifford conjugation, Pauli multiplication and a common phase. For projections, we bound the squared distance to this orbit by the deficit, independently of the ambient dimension at fixed rank. This gives a regime of computational-basis optimality for the second stabilizer Rényi entropy on equal qubit registers at every position of a single Schmidt step.

# Sharp moment and stability

Let $d=2^n$, $n\ge 0$, and let $\mathcal P_d$ consist of the tensor products of $I,X,Y,Z$ with no extra signs. Put
\[
 \Gamma_d(A)=\frac1d\sum_{R\in\mathcal P_d}|\operatorname{tr}(AR)|^4 .
\]
For $0\le r\le d$ let $F_{d,r}$ be diagonal with entries
$f_i=\min(1,\max(0,r-i))$ in binary integer order $0\le i<d$.
Addition of labels is bitwise exclusive or. Define
\[
   g(r)=\sum_{i,j,k} f_i f_j f_k f_{i+j+k} .
   \tag{1}
\]
Appending leading zero bits to the occupied labels leaves this number unchanged. For integral $r$ it counts the ordered quadruples of the first $r$ labels with zero sum.

**Theorem 1.** Let $A$ be a complex $d\times d$ matrix of operator norm at most one and trace norm $r$. Then
\[
 \Gamma_d(A)\le g(r) .
 \tag{2}
\]
Equality holds precisely for
\[
              A=e^{i\theta} R U F_{d,r} U^*
\]
with $R\in\mathcal P_d$ and $U$ a Clifford unitary, meaning a unitary permuting the Pauli matrices up to signs. For positive $A$, the equality set is exactly the Clifford orbit of $F_{d,r}$.

For a rank $r$ orthogonal projection $E$, define
\[
 \delta=g(r)-\Gamma_d(E),\qquad
 \Delta=\min_U\big(r-\operatorname{tr}(E U F_{d,r} U^*)\big)
\]
with the same Clifford convention. Thus $2\Delta$ is the squared Hilbert–Schmidt distance to the orbit.

**Theorem 2.** If $\delta\le 1/10000$ then $\Delta\le32\delta$. For all $\delta$ one has $\Delta\le10000r\delta$.

The second estimate sacrifices a factor of the rank for a global statement. Neither estimate contains the ambient dimension. Section 7 applies them to Conjecture 1 in Sierant [1]. There the optimization concerns an eighth-degree polynomial. A fourth moment of a single operator already occurs in the proof of [1, Proposition 2 and Appendix B]. For complex matrices of rank at most two and singular values $a,b$, Yu [2, Round 7, §1, (3)] gives the sharp bound $a^4+6a^2b^2+b^4$ and the four-copy reduction to positive matrices used in Section 5. Here we optimize at fixed trace norm under a norm cap in arbitrary rank and give an exact example of the loss from applying (2) separately inside the eighth-degree polynomial.

# The binary function

Walsh orthogonality gives $\Gamma_d(F_{d,r})=g(r)$. Only diagonal Paulis contribute, and averaging over their signs imposes the zero sum in (1). The same expression before sorting is a convex function of the diagonal, since it is a sum of absolute fourth powers of linear forms.

For $a\ge1$ a power of two, $0\le u\le a$, and any power of two $D\ge r$, one has
\[
 \begin{aligned}
 g(u)&=u^4 &&(0\le u\le1),\\
 g(a+u)&=a^3+6au^2+g(u),\\
 g(r)-g(D-r)&=\big(r^4-(D-r)^4\big)/D .
 \end{aligned}                                                    \tag{3}
\]
In the second line, two high bits give six choices and the two low labels have $a$ completions for each high pair. In the last line replace a diagonal by its complement and reverse the order with the all-ones translation. Only the trivial Walsh character changes in absolute value. For every $u\le a$, the trivial character alone gives $g(u)\ge u^4/a$. Also $g(u)\le u^3$ by dropping the last factor in (1).

We will use superadditivity,
\[
                       g(b+c)\ge g(b)+g(c)\qquad (b,c\ge0).
 \tag{4}
\]
Here is a proof including nonintegral arguments. Put the two lists from (1) on disjoint halves of a sufficiently large binary space. The zero-sum count with weights includes both original counts. At fixed sum, convexity lets us increase the value weakly until at most one entry is fractional. Indeed, vary any two interior entries with fixed sum and take a better endpoint. Sorting then increases the value weakly by the binary compression argument used in [2, Round 6, §1] and [3]. For a nonzero direction $h$ group labels by pairs differing by $h$. Use the subspace with zero in the highest bit of $h$ as representatives. For any quadruple of representatives summing to zero, the sum over the eight even bit patterns in the pairs equals eight times the sum of the product of pair means and the product of signed half-differences. Sorting each pair toward its smaller label makes every half-difference nonnegative. An inverted pair gives a direction that strictly decreases the sum of integer labels times their weights. There are finitely many permutations, so sorting finishes. This proves (4).

We recall two elementary Clifford operations. Single-qubit Clifford gates, bit swaps and controlled additions put any signed nonscalar Pauli at $Z$ on one bit. First change its factors to diagonal ones, then do binary elimination and choose the sign by a flip. For commuting checks, all remaining generators then have only $I$ or $Z$ on that bit. Removing this factor by the chosen generator and iterating gives the joint normal form. In particular a signed commuting Pauli subgroup without $-I$ fixes a subspace of dimension $d$ divided by the group order. Its orthogonal projection is the group average. In the normal form this subspace is obtained by fixing some bits to zero. Translations and invertible linear changes of the binary labels are Clifford operations by the same elimination.

# One large Pauli

We first prove (2) for positive contractions $E$, by induction on dimension. Write $r=\operatorname{tr}E$. Orthogonality gives
\[
 d^{-1}\sum_R|\operatorname{tr}(B R)|^2=\operatorname{tr}(B^*B)
\]
for any $B$. If $0<r\le1$, then $\Gamma_d(E)\le r^2\operatorname{tr}(E^2)\le r^4$. Equality requires rank one and every nonzero trace to have modulus $r$. If $r$ is an integral power of two, the analogous estimate $\Gamma_d(E)\le r^2\operatorname{tr}(E^2)\le r^3$ requires a projection and the same trace condition.

In these equality cases the Paulis with trace of modulus $r$ act as scalars on the support by positivity. With signs chosen to give $+1$ there, they form a commuting subgroup. By Parseval its order is $d$ for the scaled rank-one case or $d/r$ for a projection. Thus the support is its full fixed space and the equality description follows. The zero matrix is immediate. This includes dimension one.

For $r>d/2$ it suffices to treat $I-E$ of trace $d-r$ in the same dimension. The change in $\Gamma$ agrees with (3), since only the identity trace changes in magnitude. The all-ones translation converts the complement of the sorted candidate into the sorted candidate for the other trace. Thus we prove the small-trace cases of this dimension first.

In the remaining case write
\[
 a<r<2a,\quad d\ge4a,\quad r=ax,\quad x=1+z,\quad 0<z<1,
\]
where $a$ is a power of two. By (3),
\[
             g(r)\ge a^3 h,\qquad h=1+6z^2+z^4.                    \tag{5}
\]
Assume $\Gamma_d(E)\ge g(r)-\delta$, initially with $\delta=0$. For later use we give the estimates also for $0\le\delta\le1/5000$ when $r$ is integral. Write $\varepsilon=\delta/a^3$.

Let $t$ be the largest $|\operatorname{tr}(ER)|/r$ over nonscalar Paulis. By Parseval and $\operatorname{tr}E^2\le r$,
\[
 h-\varepsilon\le\Gamma_d(E)/a^3
      \le x^4/4+t^2 x^2(x-x^2/4).
 \tag{6}
\]
Indeed the dimensional term before using $a/d\le1/4$ is $(a/d)x^4(1-t^2)$. This forces $t^2>1/2$. At $t^2=1/2$ the gap from $h$ is
\[
 3/8-2z+15z^2/4-z^3+7z^4/8
 \ \ge\ 3/8-2z+97z^2/28\ >\ 1/20.
\]

Put the chosen Pauli with its sign at $Z$ on one bit. Write
\[
 E=\begin{pmatrix} A&C\\ C^*&B\end{pmatrix},\qquad
 s=\operatorname{tr}B=aw,\quad w=x(1-t)/2,\quad
 ac=\operatorname{tr}(CC^*).
\]
For every Pauli anticommuting with the chosen one the trace divided by $r$ has squared modulus at most $1-t^2$. Indeed the square of any real linear combination of the two Paulis is the sum of squared coefficients times the identity. Apply the state $E/r$ and optimize the combination. The anticommuting terms have total squared trace divided by $d$ equal to $2ac$ by Parseval on the off-diagonal part. The improvement in (6) is therefore
\[
 Dc\le L+\varepsilon,\qquad
 D=2x^2(2t^2-1),\qquad
 L=x^3-x(4-x)w(x-w)-h .                                          \tag{7}
\]
Since $w\le x/2$, the expression for $L$ is decreasing in $w$. At $w=z$ it equals $-z^2(5-2z+z^2)$. Hence $w<z$, also for the nonzero tolerance since then $az\ge1$.

# The block comparison

Let $m=d/2$. Expanding the four choices of Pauli on the distinguished bit gives, with $A_S=\operatorname{tr}(AS)$ and likewise for the other blocks,
\[
 \Gamma_d(E)=\Gamma_m(A)+\Gamma_m(B)
   +\frac6m\sum_S A_S^2 B_S^2
   +\frac8m\sum_S\big((\Re C_S)^4+(\Im C_S)^4\big).
 \tag{8}
\]
Since $E^2\le E$, we have $\operatorname{tr}A^2\le r-s-ac$ and $ac\le s$. The first mixed term is bounded by $6s^2(r-s-ac)$. Also $|C_S|^2\le(r-s)s$, by factoring the positive block matrix as a Gram matrix and applying Hilbert–Schmidt Cauchy–Schwarz to the two block rows, one multiplied by $S$. The last term is bounded by $8(r-s)sac$.

The two smaller matrices are positive contractions. By induction their moments sum to at most $g(r-s)+g(s)$. In (3) the arguments $r$ and $r-s$ both start with $a$. Equation (4) on the remaining parts gives
\[
 \begin{aligned}
 g(r)-g(r-s)-g(s)&\ge 6a^3\big(z^2-(z-w)^2\big),\\
 g(r)-\Gamma_d(E)&\ge a^3w\big((12-6w)(z-w)-(8x-14w)c\big).
 \end{aligned}                                                    \tag{9}
\]
Here $0<D\le8$ and $0<8x-14w\le16$.

**Lemma 1.** With the parameters in (7) and $0\le w<z<1$,
\[
     (12-6w)(z-w)D-(8x-14w)L\ \ge\ z^2/6 .
 \tag{10}
\]
To verify this, set $z=u/(1+u)$ and $w=zv/(1+v)$. Multiply the left side by $3(1+u)^5(1+v)^4$. The result is $u^2\sum_{i,j} T_{ij}u^i v^j$ where indices start at zero and
\[
 T=\begin{pmatrix}
 144&138&-36&90&120\\
 552&192&-312&270&222\\
 672&-24&-240&312&144\\
 288&-48&48&120&24
 \end{pmatrix}.
 \tag{11}
\]
This identity follows by multiplication, using $D=4(x-2w)^2-2x^2$. In each row the polynomial is at least $24\max(1,v)^4$. For $v\le1$ subtract all negative coefficient magnitudes from the constant. For $v\ge1$ reserve $24v^4$ and use the remaining fourth and third terms against the negative terms. Since $\sum_{i=0}^3u^i\ge(1+u)^3/3$ and $\max(1,v)^4\ge(1+v)^4/16$, the claim follows.

For $\delta=0$, (7), (9) and (10) force $w=0$. Thus $B=C=0$ and equality reduces to equality in the smaller dimension. A Clifford on that register suffices to achieve the sorted form. This completes the induction for positive matrices.

We record a consequence of the same calculation. At integral rank in the non-power case and for $\delta\le1/5000$, the parentheses in (9) are at least
\[
 \frac{z^2/6-16\varepsilon}{D}\ \ge\ z^2/80 .
\]
Indeed $a z\ge1$. If $w>z/4$ the gap is larger than $1/320$, a contradiction. For $w\le z/4$, the bound $c\le w$ in (9) gives at least $3z$ in the parentheses. Thus $s\le\delta/(3a^2z)\le 2\delta/r$.

# General contractions

For any $A$, set $B=|A|$, $C=|A^*|$. The operator $W=d^{-1}\sum_R R^{\otimes4}$ is positive. Indeed $W/d$ is the average of a unitary representation of the unsigned Pauli group, since fourth powers eliminate all multiplication phases. Apply Cauchy–Schwarz to
\[
     \operatorname{tr}\big(W(A\otimes A\otimes A^*\otimes A^*)\big).
\]
For a positive weight $W$ and $M=U|M|$ with unitary polar extension, splitting $|M|$ into two square roots bounds $|\operatorname{tr}(WM)|^2$ by $\operatorname{tr}(W|M|)\operatorname{tr}(W|M^*|)$. Here the latter two factors agree. Consequently
\[
 \Gamma_d(A)\le d^{-1}\sum_R\operatorname{tr}(BR)^2\operatorname{tr}(CR)^2
          \le\sqrt{\Gamma_d(B)\Gamma_d(C)}\le g(r).
 \tag{12}
\]

Suppose equality holds and $r>0$. Conjugating by a Clifford, we may take $B=F_{d,r}$. Hence $A=\sum_{i\in S} f_i|v_i\rangle\langle i|$, where $S$ is the initial segment of occupied labels and the $v_i$ are orthonormal. Let $b_i(h)=\langle i+h|v_i\rangle$. Walsh expansion of $\Gamma_d(A)$ gives the sum in (1) over occupied quadruples $i,j,k,l$ of zero sum, with the additional factor
\[
             \sum_h b_i(h)b_j(h)\overline{b_k(h)b_l(h)} .
\]
Its modulus is at most one by Hölder and $\|b_i\|_2=1$. Every factor must be one. Four equal labels force each $b_i$ to have singleton support. Taking $i=k,j=l$ forces the shifts to coincide. Taking $i=j,k=l$ forces all phases relative to label zero to be signs. Their exponents in $\mathbb F_2$ sum to zero on each occupied zero-sum quadruple. They extend linearly, since clearing a set bit of $i$ uses only the labels $0,e_j,i,i+e_j$ in $S$. Set unused bit coefficients to zero. The common shift and linear signs are a Pauli up to phase. This proves necessity. Conversely Pauli multiplication permutes coefficients in modulus, which proves sufficiency and completes Theorem 1.

# Stability for projections

Assume $E$ is a projection of integral rank $r\ge1$. Let $M$ be the smallest power of two at least $r$. First suppose $d>M$ and $\delta\le1/5000$. For a signed Pauli $R$ define its loss $s_R=(r-\operatorname{tr}(ER))/2$. There is a nonscalar $R$ with $s_R\le2\delta/r$. For $r$ not a power of two this was proved after (11). For $r=M$ the bound before (6) gives
\[
              \delta\ge r^3(1-r/d)(1-t^2)\ge r^2 s_R
\]
for the maximizing sign and label.

In fact **every** $R$ with $s_R\le1/16$ satisfies $s_R\le2\delta/r$. We may ignore $I$. For $r$ not a power of two, (8) and (9) for this particular split still apply, since $s_R\le(r-a)/4$. The estimate $c\le w$ suffices. For $r=M$, write $s=s_R$. From (8), (2) and (3),
\[
 \delta\ge g(r)-g(r-s)-g(s)-14rs^2
         \ge4r^2s-20rs^2\ge2r^2s .
\]
Here the second inequality uses $g(s)\le s^3$.

Let $H$ be the set of all signed Paulis with loss at most $1/16$. They commute because their expectations in $E/r$ are at least $7/8$ and two anticommuting ones have sum of squared expectations at most one. The loss of a product of two commuting checks is at most the sum of the losses by simultaneous diagonalization. Thus $H$ is a subgroup, since $4\delta/r\le1/16$. It excludes $-I$. With $\Pi$ the projection onto its fixed space, group averaging gives
\[
 l=\operatorname{tr}(E(I-\Pi))\le4\delta/r.
 \tag{13}
\]
Its fixed space has dimension $m=d/|H|\ge r$, since the trace on it is at least $r-l>r-1$.

Use the Clifford normal form with fixed bits zero. The diagonal block $A$ of $E$ for these bits has trace $r-l$, rank at most $r$ and norm at most one. Choose a rank $r$ projection $F\ge A$ in dimension $m$, extending its support. We claim
\[
        g(r)-\Gamma_m(F)\le\delta+38rl^2.
 \tag{14}
\]
First, $\Gamma_m(F)\ge\Gamma_m(A)$ by positivity of $W$ and $F^{\otimes4}\ge A^{\otimes4}$. To compare with $\Gamma_d(E)$, separate Paulis according to whether they translate the fixed bits.

For the nontranslating part the traces are $a_S+b_{S,j}$ with $a_S=\operatorname{tr}(AS)$, where $S$ ranges over the smaller Paulis and $j$ ranges over Walsh frequencies on the fixed bits. Each $b_{S,j}$ is the signed sum of traces from the other diagonal blocks. Its mean over $j$ is zero and $|b_{S,j}|\le l$. In sums over $S$ divided by $m$ and averages over $j$, the square sums of $a$ and $b$ are at most $r$ and $l^2$ by Parseval. The fourth-power expansion beyond $\Gamma_m(A)$ is at most
\[
                6rl^2+4\sqrt r\,l^{5/2}+l^4\le11rl^2 .
\]
For translating Paulis, the distinguished diagonal block makes no contribution. The two rectangular blocks between this space and its complement each have trace norm at most $\sqrt{rl}$ by Gram factorization, and the remaining positive block has trace $l$. Thus the traces have modulus at most $3\sqrt{rl}$. Their squared sum divided by $d$ is at most $3l$ by Parseval, since each rectangular block has squared Hilbert–Schmidt norm at most $l$ by $E^2=E$ and the remaining block contributes at most $l$. This proves (14).

In fact $m=M$ whenever $\delta\le1/7000$. Otherwise (13)–(14) give $\delta'=g(r)-\Gamma_m(F)\le\delta+608\delta^2/r<1/5000$. In the smaller dimension one more nonscalar signed Pauli has loss at most $2\delta'/r$ against $F$. Extend it by the identity on the fixed bits. Its loss against $E$ is at most $2\delta'/r+l$, since $A\le F$. It must belong to $H$, yet it is nonscalar on the fixed space. This contradiction proves the assertion.

Passing to $F$ increases the distance bound by at most $l$. Indeed, for any Clifford conjugate $Q$ of $F_{m,r}$, extend $Q$ into the zero block and put zeros elsewhere. This is a Clifford conjugate of $F_{d,r}$ in the original frame. Its overlap with $E$ is $\operatorname{tr}(AQ)\ge\operatorname{tr}(FQ)-l$.

If $d=M$ initially, use $F=E$ with $l=0$. If $r=M$, the resulting $F$ is the identity and we stop. Otherwise pass to $I-F$ in dimension $M$. The deficit is unchanged by (3), and so is the distance to the corresponding orbit by reversal of binary order. At the next step the rank is $M-r$ and its least containing power of two is at most $M/2$.

Start with $\delta_0\le1/10000$. Along this procedure the successive ranks $r_i$ satisfy $\sum_i1/r_i\le4$, since $r_i>M_i/2$ and the distinct powers $M_i$ at least halve. The new deficit is at most $\delta_i+608\delta_i^2/r_i$. Its reciprocal therefore drops by at most $608/r_i$, with zero deficits remaining zero. Every positive deficit stays below $1/7000$ since $10000-4\cdot608>7000$, and is at most $2\delta_0$. This justifies every step. By (13) the total distance is at most $8\delta_0\sum_i1/r_i\le32\delta_0$. For $\delta>1/10000$ use $\Delta\le r$. The case $r=0$ is immediate. This proves Theorem 2.

# A single Schmidt step at any position

On two $n$-qubit registers put
\[
 P(\psi)=d^{-2}\sum_{R,S\in\mathcal P_d}\langle\psi|R\otimes S|\psi\rangle^4,
 \qquad M_2(\psi)=-\log_2 P(\psi)
\]
for a unit vector, and use the same homogeneous expression for $P$ without normalization. The Schmidt amplitudes are the singular values of the $d\times d$ amplitude matrix. Conjecture 1 in [1] asks whether the decreasing paired state minimizes $M_2$ over local changes of basis on every qubit cut. Theorem 1 in [1] includes steps at powers of two. The following bound is intended to allow *every* position on equal registers. Its size condition is sufficient and the constants are conservative.

**Theorem 3.** Let $1\le r<d$ be integral and $t\ge-1$. Suppose the Schmidt amplitudes are proportional to $1+t$ repeated $r$ times and $1$ repeated $d-r$ times. If
\[
                     10^7 r^4 t^2(1+|t|)^2\le d,                    \tag{15}
\]
the decreasing computational-basis pairing minimizes $M_2$ over arbitrary complex local unitaries. In particular every fixed $r,t$ in this range of parameters is covered in every sufficiently large equal register dimension. For the normalized decreasing amplitudes $\mu$ the minimum is
\[
       -\log_2\left(\sum_{a,b,c,x}
           \prod_{v\in\mathbb F_2^3}\mu_{x+v_1a+v_2b+v_3c}\right).   \tag{16}
\]
The minimizing states are exactly the local Clifford images of the sorted paired state, up to a common phase.

We give the details of the cube comparison. They use the paired reduction of [1, Lemma 1], the cube methods of [2, Rounds 4–6], and the marginal observations in [3]. Let $V=\mathbb F_2^3$ and
\[
 |\Theta\rangle=d^{-2}\sum_{f:V\to\mathbb F_2^n\ {\rm affine}}
                             \bigotimes_{v\in V}|f(v)\rangle .
\]
Write $A^{[v]}=A$ at even vertices and $\overline A$ at odd vertices. For the vector whose entries are $A$ one has
\[
 P(\operatorname{vec}A)=d^4\langle\Theta|\bigotimes_v A^{[v]}|\Theta\rangle .
 \tag{17}
\]
Indeed expand the Pauli expectation for a fixed translation of the two registers as a Walsh sum of products of an amplitude and a conjugate translated amplitude, up to a fourth root of unity. The fourth power averaged over frequencies imposes zero sum on the four untranslated labels. Put them on the four even vertices and their translates at the opposite vertices. This gives every affine cube once, including degenerate ones. Separating the two label components gives (17). For a nonnegative diagonal this is the single label sum inside (16).

If $A=U D W^*$ is a singular value decomposition, splitting each $D$ into two square roots and applying Cauchy–Schwarz in (17) bounds the purity by the geometric mean of the purities for $UDU^*$ and $WDW^*$. It is enough to treat $I+tE$, before normalization, for an arbitrary rank $r$ projection $E$. The target is $I+tF$ with $F=F_{d,r}$. For $t<0$ a binary translation reverses the order.

For $J\subseteq V$ write $T_J(E)$ for the right side of (17) with $E^{[v]}$ inserted at $J$ and identities elsewhere. We need three facts about the state $\Theta$.

* Every affine basis has reduced density $I/d^4$. The four labels are arbitrary, and the complementary four positions also form an affine basis since the total vertex sum is zero. The coefficient matrix across the partition is a permutation divided by $d^2$.
* On a plane the density is $d^{-4}\sum_R R^{\otimes4}$. Two contributing affine maps agree on the complementary plane, so they differ by a common translation on the given plane. Its four labels sum to zero. Each such matrix entry is $d^{-3}$, counting the free label on the complementary plane, which agrees with the Pauli sum by Walsh orthogonality.
* A plane and one outside position have product marginal between them. Agreement on the other three positions forces agreement on the whole complementary plane, and prescribing the outside label simply fixes the free choice above.

Thus $T_J=d^{4-|J|}r^{|J|}$ for independent $J$. For a plane it equals $d\Gamma_d(E)$, since each plane has an even number of odd vertices and conjugating $E$ changes a Pauli trace by at most its transpose sign. For five positions it equals $r\Gamma_d(E)$, since a five-set contains one plane. Indeed the sum of the five vertices equals the sum of their complementary triple, lies outside that triple, and is the vertex to remove. There are 14 planes and 56 five-sets. Hence
\[
 \begin{aligned}
 &P(\operatorname{vec}(I+tF))-P(\operatorname{vec}(I+tE))\\
 &=14t^4(d+4rt)\delta+
     \sum_{|J|\ge6} t^{|J|}\big(T_J(F)-T_J(E)\big).
 \end{aligned}                                                   \tag{18}
\]

Conjugate $E$ by a Clifford attaining $\Delta$ relative to $F$. This preserves the purity of the vectorization by local Clifford invariance and preserves $\Gamma$. Put $B=E-F$. Then $\|B\|_1^2\le 2r\|B\|_{\rm HS}^2=4r\Delta$, and the sum of the absolute values of its diagonal entries is $2\Delta$ by the signs on and off the prefix.

For $j=|J|\ge6$, expand the difference at $F$ through the first change in each position. One gets $j$ terms with a single $B$ and $\binom j2$ terms with two $B$'s, allowing conjugations. Indeed expand $E=F+B$ in a fixed order and stop as soon as two changes have been selected, leaving later factors $E$. For a single change all other factors are diagonal. Agreement at the other seven positions forces the two affine maps to be identical. The cost is at most $2\Delta r^3$ by retaining an affine basis from $J$ through this position and dropping the other factors. For two changes replace them by absolute values of the Hermitian matrices. The resulting positive tensor bounds the original one in both signs. Retain an affine basis from $J$ through these two positions and bound the other projections by identity. The cost is at most $\|B\|_1^2 r^2$. These basis choices exist since any set of at least five positions spans the cube. Thus
\[
        |T_J(F)-T_J(E)|\le2j^2 r^3\Delta .
 \tag{19}
\]
By Theorem 2, the magnitude of the sum in (18) is at most
\[
        128\cdot 10000\,r^4 \delta\,|t|^6(28+8|t|+|t|^2).
\]
Under (15) this is at most $3.584\,d t^4\delta$, while $d+4rt\ge d/2$. Hence the purity gap is at least $3dt^4\delta$. This proves (16). For $t\ne0$ both positive matrices in the paired reduction must have $\delta=0$ at equality. Their squares, allowing conjugation and normalization, are the two reduced density matrices. Complex conjugation preserves the Clifford group. By Theorem 1 a Clifford on the first register therefore puts the first reduced density in decreasing diagonal form. For $t=0$ it is already scalar.

We finish by the opposite-frame argument of [2, Round 6, §2], recalled here for completeness. The state now has the form $\sum_{i\in S}\mu_i|i\rangle v_i$ with $S$ the initial segment of positive labels and the $v_i$ orthonormal. Expand the fourth power in the first register over translations $h$ and average its Walsh signs. Each ordered quadruple of zero sum $i_1,\ldots,i_4$ in $S$ with translates in $S$ has positive weight $\prod_j\mu_{i_j}\mu_{i_j+h}$ multiplied by
\[
       d^{-1}\sum_R \prod_{j=1}^4\langle v_{i_j+h}|R|v_{i_j}\rangle .
\]
The factor has modulus at most one by bounding two matrix elements by one and using Cauchy–Schwarz and Pauli Parseval on the other two. The weights sum to the sorted purity. Thus each factor equals one. At zero translation four equal labels require unit purity of every $v_i$. The rank-one equality case of Theorem 1 puts each in a stabilizer basis. Two pairs of equal labels at zero translation force their unsigned stabilizer groups to be identical, since their intersection has size $d$. One Clifford on the second register now gives $v_i=e^{i\theta_i}|f(i)\rangle$ with distinct labels.

By the cube formula, equality forces every occupied affine cube to remain affine under $f$, with alternating phase one. Indeed the matching on the second register is unique when it exists, so each term can only lose in real part. In particular parallelograms are preserved by taking a zero direction. Clearing bits shows $f$ is affine on $S$. Its linear part is injective on the smallest initial binary subspace containing $S$, since $S$ occupies more than half that space and its differences cover it. Thus $f$ extends to an affine permutation. With three equal cube directions at zero one gets $e^{i(\theta_x-\theta_0)}=i^{q(x)}$ with $q$ modulo four. Directions $e_j,e_k,e_j$ give even quadratic coefficients on the available bit squares. Every third difference on each occupied coordinate subcube vanishes. Inclusion and exclusion on the subcube below each occupied point now expresses $q$ as linear terms and even quadratic terms, with missing coefficients set to zero. Phase and controlled-sign gates realize these phases. This proves necessity, and local Clifford invariance gives sufficiency.

# Why a sum of separate bounds loses information

For a rank $r$ projection $E$, the flat problem asks whether the largest purity of $\operatorname{vec}E$ equals the prefix cube count from (16), using unnormalized unit entries. Since
\[
 P(\operatorname{vec}E)=d^{-1}\sum_{R}\Gamma_d(ERE)
      \le d^{-1}\sum_R g(\|ERE\|_1),
 \tag{20}
\]
one might try to compare the last sum directly to the prefix count. We give the obstruction in dimension eight.

**Proposition 1.** There exists a rank-five projection on three qubits for which the rightmost expression in (20) is $199559/625$, strictly above the rank-five prefix count $313$.

Write the space as four qubit blocks indexed by two bits. In block zero take the identity, in each other block the line spanned by $(1,2)$. On the unit vector of that line the four absolute Pauli expectations are $p\in\{1,4/5,3/5,0\}$. If the first two bits have zero translation, the trace norm of the compression is $2+3p$. Otherwise the block paired with the full block gives two singular values one, and the other pair gives two singular values $p$. The four Walsh signs on the two bits do not change these values. The sum in (20) is therefore
\[
             \tfrac12\sum_p \big(g(2+3p)+3g(2+2p)\big)=199559/625
\]
by (3). The prefix consists of a full four-point half and a singleton. A cube with constant highest bit gives $4^4+1$ choices in total, and the 14 nonconstant bit patterns each leave four choices by constancy on one plane. This gives $313$. The example limits the separate estimates. The full optimization in Conjecture 1 of [1] remains open.

# References

[1] P. Sierant. *Spectral geometry of nonlocal stabilizer entropy*. [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2), 2026. Conjecture 1, Lemma 1 and Proposition 2.

[2] Y. Yu. *Computational-basis optimality for nonlocal stabilizer Rényi entropy on three qubits per party*. [Zenodo](https://doi.org/10.5281/zenodo.24658459), 29 November 2026. Supplementary notes, Rounds 4–7.

[3] LionSR. *CB optimality for the nonlocal stabilizer Rényi entropy*. [QICLean research note](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic.md), revision 4f290e5. Sections on the cube representation and marginal tests.
