---
title: "Minimum stabilizer entropy at flat Schmidt ranks that are differences of powers of two"
subtitle: "Arbitrary qubit registers and a criterion for removing extra qubits"
date: "29 December 2026"
---

For a flat Schmidt spectrum of rank $2^m-2^j$, we give the exact minimum of the second stabilizer Rényi entropy on every qubit cut. We characterize the minimizing states up to local Clifford operations. For general Schmidt spectra we give a sufficient condition for the optimal value to be unchanged by increasing the local dimensions. It holds, for example, if the mean amplitude in the smallest possible qubit register is at least $(5/9)^{1/4}$ times the largest amplitude. The proof uses a six-site measurement to find a Pauli eigenspace with small loss. A comparison of two different bounds on the compressed state then rules out any positive loss.

# Results

Write $\mathcal P_d$ for tensor products of $I,X,Y,Z$ without extra signs on the $n$ qubits of dimension $d=2^n$. On two registers of dimensions $d,e$ define
\[
 P(\psi)=(de)^{-1}\sum_{R\in\mathcal P_d,S\in\mathcal P_e}
       \langle\psi|R\otimes S|\psi\rangle^4 .
\]
We use this expression on unnormalized vectors. For unit vectors the entropy in question is $M_2=-\log_2 P$. A Clifford unitary permutes the Paulis up to signs. The optimization allows arbitrary complex local unitaries.

Write $F_r$ for the diagonal projection onto the first $r$ binary labels, starting at zero. For a decreasing list $w\ge0$ define
\[
 f(w)=\sum_{u}\prod_{v\in\mathbb F_2^3}w_{u(v)} ,
 \qquad u:\mathbb F_2^3\longrightarrow\mathbb F_2^n\ \text{affine}.
\]
Use any dimension accommodating the list and pad by zeros. This leaves the value unchanged, since a contributing map must stay in the original binary subspace. Repetitions of labels are included. This is $P$ for the vector $\sum_i w_i|i,i\rangle$.

**Theorem 1.** For integers $m>j\ge0$ put $a=2^m$, $r=a-2^j$ and $x=r/a$. On every pair of qubit registers of dimensions at least $r$, the minimum of $M_2$ at flat Schmidt rank $r$ is
\[
   -\log_2\left(\frac{21x^3-42x^2+28x-6}{x^3}\right)
                     \quad (x\ge3/4).                         \tag{1}
\]
For $x=1/2$ the minimum is zero. All minimizing states are local Clifford images of $r^{-1/2}\sum_{i<r}|i,i\rangle$, allowing a common phase.

Thus, for example, ranks $12,14$ and $15$ have this description however large either register becomes. The case $x=3/4$ has maximum purity $5/9$.

For a square coefficient matrix $N$ set $\Phi_d(N)=P(\operatorname{vec} N)$, with entries of $N$ as vector coefficients. Put
\[
 Q_a(w)=\max_{U\in U(a)}\Phi_a(U\operatorname{diag}(w)U^*).
\]
The maximum exists by compactness. All lists in the next result have length $a$, including any terminal zeros.

**Theorem 2.** Let $a$ be a power of two.

(i) For a positive contraction $N$ of trace $r\le 3a/4$ in any qubit dimension $d\ge a$,
\[
                   \Phi_d(N)\le (5/16)a^2 r^2.                  \tag{2}
\]
The coefficient is attained at $F_{3a/4}$ when the rank is integral.

(ii) Suppose $1\ge w_0\ge\cdots\ge w_{a-1}\ge0$, $R=\sum w_i>0$, and
\[
           Q=Q_a(w)\ \ge\ \max\{(5/9)R^4,\ (2/5)a^2R^2\}.       \tag{3}
\]
Then over all states with Schmidt amplitudes proportional to $w$, the largest purity on any admissible qubit cut is $Q/(\sum w_i^2)^4$. Every positive maximizing matrix with spectrum $w$ padded to the larger dimension is a Clifford conjugate of a maximizing matrix in dimension $a$ padded by zero rows and columns.

Condition (3) holds if $R/a\ge(5/9)^{1/4}$, after rescaling to $w_0=1$. Indeed $Q\ge f(w)\ge R^8/a^4$. For the latter bound use the signed Pauli stabilizers of the flat rank $a$ vector. Their average is its rank-one projection, so Jensen's inequality applies to their fourth powers. Also $(5/9)^{3/2}>2/5$. Conversely (3) requires more than $a/2$ positive amplitudes, since $Q\le(\sum w_i^2)^4\le R^4$ by Pauli Parseval. Thus the registers allowed in (ii) both have dimension at least $a$.

**Corollary 1.** Under (3), if every strict drop $w_{i-1}>w_i$ with $0<i<a$ occurs at $i=2^k$ or $i=a-2^k$, the maximum normalized purity is $f(w)/(\sum w_i^2)^4$ on every admissible cut. All minimizers of $M_2$ are the normalized sorted pairing up to local Cliffords and common phase.

The corollary uses the equal-register mixed-step result [4, Theorems 1 and 6], supplied separately with its verification files. The proofs of Theorems 1 and 2 below are independent of that calculation. In particular they use no large enumeration of spectra.

Sierant [1, Conjecture 1] asks about the value for every Schmidt list. His Theorem 1 includes dyadic steps. The QICLean note [2] proves the complementary steps on equal registers and asks about unequal registers. Theorem 1 handles every flat rank in that question. Corollary 1 includes arbitrary simultaneous complementary drops starting at $7a/8$ and some earlier ones. The full unequal-register question with several steps, and the general conjecture, are left open. Yu [3, Round 5] proves a transfer result including $\sum_i w_i^2\ge 15a/16$ when $w_0=1$, and treats flat ranks 15 and 30. Taken together, [2] and [3] already give the flat complementary values at densities at least $15/16$. Xiao [6] and Saturnboots [7] report the value at rank seven and through rank eight respectively. The additional densities needed for Theorem 1 are $3/4$ and $7/8$ at arbitrarily large scale. We also characterize all minimizing states. We use Yu's sharp inverse theorem and his argument for the opposite Schmidt vectors.

Huang, Chen and Yao [5, §III, (8) and §IV, Proposition 1] state dimension invariance for arbitrary spectra. Appending fixed zero qubits preserves the purity of each individual representative, giving one inequality for the optimum. Their appeal to free operations leaves a further step, also noted in [3]. The enlarged local unitaries may mix the added qubits with the original ones. The reverse inequality for such unitaries is what we prove under (3) and for the flat ranks in Theorem 1.

# The cube and its marginals

Let $V=\mathbb F_2^3$. Set
\[
 \Theta=d^{-2}\sum_{u:V\to\mathbb F_2^n\ {\rm affine}}
                \bigotimes_{v\in V}|u(v)\rangle .
\]
A superscript $[v]$ means complex conjugation when the coordinate sum of $v$ is odd and no change otherwise. Then
\[
 \Phi_d(N)=d^4\langle\Theta|\bigotimes_{v\in V} N^{[v]}|\Theta\rangle .
                                                               \tag{4}
\]
Indeed for fixed translation on the computational labels of both registers, expand the fourth absolute power of the Walsh sum representing the Pauli expectation. The Pauli phase drops out. Summing over frequencies forces the four initial labels to have sum zero. They form an affine plane with the four translated labels opposite them. The two conjugated factors among the four and the reverse choice among their translates give exactly the parity convention after indexing the first plane by two bits. This counts all affine maps once, including degenerate ones. Sierant [1, §III.D] uses a four-copy projector formulation. The two cube marginal tests below are from [2]. See also [3, Round 4] for the affine-basis marginal.

A plane of $V$ has four distinct vertices summing to zero. Every other four-set is an affine basis, and its complement is a basis too. On a basis the reduced state is $I/d^4$, since either side specifies the map uniquely. On a plane it is $d^{-4}\sum_{S\in\mathcal P_d} S^{\otimes4}$. In fact the four labels have sum zero and maps agreeing on the opposite plane can differ here by a common translation. This gives matrix entries $d^{-3}$ exactly as in the Pauli sum. The plane and any one outside vertex have a product marginal with $I/d$ at the latter, since agreement on the other three vertices forces agreement on their whole plane.

Thus a positive contraction $N$ in (4) defines a binary test at each site with effects $N^{[v]}, I-N^{[v]}$. Put $z=\operatorname{tr}(N)/d$. The tests have success probability $z$, are independent on bases, and the four outcomes on a plane as a group are independent of the result at any one outside vertex. The all-success probability is $\Phi_d(N)/d^4$. Keeping just a basis gives the bound $z^4$. On a plane the probability of all successes is $\Gamma_d(N)/d^3$, where
\[
       \Gamma_d(N)=d^{-1}\sum_S\operatorname{tr}(NS)^4
                 \le(\operatorname{tr} N)^2\operatorname{tr}N^2 .
\]
The transpose signs cancel since each plane has an even number of odd sites. The inequality uses Parseval and $|\operatorname{tr}(NS)|\le\operatorname{tr}N$.

We will change Clifford coordinates simultaneously on the row and column registers. This preserves $\Phi$ by the Pauli definition. A nonscalar signed Pauli can be sent to $Z$ on the first bit by one-qubit Clifford gates, controlled additions and a possible bit flip. Successively doing this to independent commuting checks gives their simultaneous standard form. A consistent commuting group of $h$ signed Paulis has group average the projection onto its common positive space of dimension $d/h$. In standard coordinates this fixes some initial bits to zero. In particular every stabilizer state (one-dimensional fixed space) has reduced states proportional to such projections, by taking a partial trace of its group average. Its nonzero Schmidt amplitudes are equal and its rank is dyadic.

# Two starting dimensions

Suppose the success set in (4) has size $k$ and contains $b$ planes. The ten possible pairs are
\[
 (0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(5,1),(6,3),(7,7),(8,14).
\]
They follow by extending triples to planes or counting by complements. The vector
\[
 m=\left(k,\binom k2,\binom k3,\binom k4-b,b(k-4-4z)\right)
\]
has expectation $(8z,28z^2,56z^3,56z^4,0)$. The last identity counts a plane of successes with one further success. The next table gives weights $v$ and denominators $l>0$ for which $v\cdot m\ge l\,1_{\{k=8\}}$.
\[
\begin{array}{c|rrrrr|r}
 z&\multicolumn{5}{c|}{v}&l\\ \hline
 {[1/4,1/3]}&4z&-8z&12z&-11z-1&4&24(7-15z)\\
 {[1/3,3/8]}&2z&-4z&6z&-4z-1&2&8(7-12z)\\
 {[1/2,3/4]}&0&4&-6&5&0&56\\
 {[3/4,1]}&0&4(5z-3)&-6(4z-3)&3(7z-6)&6&56z
\end{array}                                                       \tag{5}
\]
Each comparison is affine in $z$, so substituting both endpoints in each row suffices. These are upper witnesses from the common-density comparison of [4], reproduced here to avoid any dependency on its general certificate.

Write $U=v\cdot\mathbb E m/l$ on each indicated interval. On the final interval $U=z(21z^3-42z^2+28z-6)$. The basis bound $z^4$ together with (5) gives
\[
 \Phi_d(N)/d^4\le
 \begin{cases}
  (5/64)z^2& 0\le z\le3/8,\\
  (2/5)z^2& 0\le z\le21/25 .
 \end{cases}                                                       \tag{6}
\]
For the first assertion use the basis up to $1/4$ and the first two rows thereafter. For the second, the basis works up to $1/2$, and row three gives $U/z^2=2-6z+5z^2\le5/16$. Use row four from $3/4$ to $21/25$. For an explicit check write $z=(z_0+t z_1)/(1+t)$ on each interval used. The coefficient lists in increasing powers of $t$ for
$(1+t)^3 l(c-U/z^2)$, with $c$ the relevant constant in (6), are
\[
 \begin{array}{c|rrrr}
 1&39/32&63/16&907/288&85/108\\
 2&85/216&125/144&11/24&0\\
 4&147/40&2709/250&5166/625&3864/15625
 \end{array}
\]
where row four uses the shortened interval.

For $z\ge21/25$, the ratio $\Phi_d(N)/(\operatorname{tr}N)^2$ increases strictly as any eigenvalue increases up to one. Indeed insert the corresponding rank-one projection at one site and condition on its success. The other seven tests have failure probability $q=1-z$, and pairwise failure probabilities $q^2$. Of the 35 triples, 28 have failure probability $q^3$ since they complete a basis with the fixed site. The seven others have probability at most $q^2$. The third partial inclusion-exclusion sum bounds the union from above. Consequently a derivative per unit increase has lower bound $8d^3(1-7q+14q^2-28q^3)$. To prove the ratio assertion it suffices that
\[
  8(1-7q+14q^2-28q^3)-2U/z
       =2(91z^3-238z^2+224z-74)>0 .
\]
The last polynomial increases on the real line and is positive at $21/25$.

We prove two bounds by induction on dimension. In the first, take $d\ge2a$ and $0<r=\operatorname{tr}N\le 3a/4$ as in (2). In the second take $d\ge a$ and impose the input condition that the ordered eigenvalues of $N$ are at most $w$ term by term, with zero padding. Here and below, $N$ is positive and zero trace is trivial. Set
\[
 K=\begin{cases}5a^2/16&\text{first bound},\\ Q/R^2&\text{second bound}.\end{cases}
 \qquad\text{We will show}\qquad \Phi_d(N)\le K r^2 .               \tag{7}
\]
For the first bound the start $d=2a$ follows from (6). The case $d=a$ of (2) follows by padding, which preserves purity by tensoring with stabilizer qubits. For the second bound start at $d=a$. Up to density $21/25$ use (6) and $K\ge2a^2/5$. Above it increase the eigenvalues to $w$ in the same frame and apply the ratio assertion and definition of $Q$.

# Finding a Pauli check

For the induction steps suppose $\Phi_d(N)\ge K r^2$. Put
\[
 \beta=d/r,\qquad z=r/a,\qquad p=K/r^2 .
\]
From here on $z$ refers to $r/a$, even when the physical dimension is larger. We have $p\ge5/9$ in both cases. For the second bound $p\ge z^4$ as well, by the Jensen estimate.

The six-site test obtained by dropping an adjacent pair in (4) gives
\[
 \Phi_d(N)\le d^{-1}\sum_R A_R^3,\qquad
 A_R=\operatorname{tr}(NRNR).
                                                               \tag{8}
\]
To see this, pair vertices along the last coordinate. The four initial labels sum to zero and the four offsets coincide. For $h,k\in\mathbb F_2^n$ put
\[
 b_{h,k}=d^{-1/2}\sum_i(-1)^{k\cdot i}|i,i+h\rangle .
\]
These form a real orthonormal Bell basis and $\Theta=d^{-1}\sum_{h,k} b_{h,k}^{\otimes4}$ by summing over $k$. On each remaining pair the expectation of $N\otimes\overline N$ or its reverse is $A_R/d$ for the Hermitian Pauli of shift $h$ and frequency $k$, by the vectorization identity. The phase of the representative cancels. Dropping the pair kills all off-diagonal terms of the Bell sum. This proves (8), including the normalization.

Index unsigned Paulis by their binary labels. Conjugation by $R$ gives the commutation sign $\chi(R,S)$ on $S$. Put $u_S=(\operatorname{tr}(NS)/r)^2$. Then
\[
 A_R=\frac{r^2}{d}\sum_S \chi(R,S) u_S,\qquad
 \frac{\Phi_d(N)}{r^4}\le \beta^{-2}\sum_{S,T} u_Su_Tu_{S+T}.
\]
Here $u_0=1$ and $\sum u_S=d\operatorname{tr}N^2/r^2\le\beta$. Suppose $u_S\le m\le1$ for all $S\ne0$ and write $h=\sum_{S\ne0}u_S$. Terms with a zero index contribute $1+3\sum_{S\ne0}u_S^2$. The other terms are bounded by $m(h^2-\sum_{S\ne0}u_S^2)$. Since $\sum_{S\ne0}u_S^2\le mh$, this yields
\[
 p\le \frac{1+m(\beta-1)(\beta+2-m)}{\beta^2}
    = m+\frac{m-m^2}{\beta}+\frac{(1-m)^2}{\beta^2}.               \tag{9}
\]
The right side decreases weakly in $\beta$.

In the first induction step $d\ge4a$, $\beta\ge16/3$. The right side at $m=(7/10)^2$ and $\beta=16/3$ is less than $5/9$. In the second step $d\ge2a$ and $p\ge(2/\beta)^4$. At $m=(77/125)^2$ the values in (9) at $\beta=2,9/4,23/10$ are strictly below $(8/9)^4,(20/23)^4,5/9$ respectively. These test the successive intervals starting at the three indicated points. Thus in both cases there is a nonscalar signed Pauli, with sign chosen to give positive trace against $N$, whose negative eigenspace has trace fraction
\[
       0\le s<3/20\quad\text{or}\quad 0\le s<24/125              \tag{10}
\]
respectively. This means $\operatorname{tr}(NR)/r=1-2s$ for the chosen signed representative.

# Controlling the omitted blocks

Put this check in standard form and write
\[
 N=\begin{pmatrix}A&C\\ C^*&B\end{pmatrix},\qquad
 \begin{array}{ll}
 \operatorname{tr}A/r=1-s,&\operatorname{tr}B/r=s,\\
 u=\operatorname{tr}A^2/r,&v=\operatorname{tr}B^2/r,\quad
 c=\operatorname{tr}(CC^*)/r .
 \end{array}
\]
Since $N^2\le N$, we have $u\le x=1-s-c$ and $v\le y=s-c$. A Gram factorization $A=DD^*, B=EE^*, C=DE^*$ gives $c^2\le uv$ by Cauchy–Schwarz on $D^*D,E^*E$. Consequently $0\le c\le s(1-s)$.

In (4), take the first bit of each affine map. Independently on the two sides of the matrix element this gives one of 16 affine bit words, each constant or the indicator of a plane. There is no residual normalization factor when the remaining sites are contracted in half the dimension. A term is bounded in modulus by the product of the eight Hilbert–Schmidt norms of its blocks. Indeed the state $\Theta$ in that dimension is maximally entangled between two complementary bases of the cube. In dimension $D$ this is a maximally entangled state of rank $D^4$, and matrix Cauchy–Schwarz cancels the factor $D^4$ of (4).

Matching nonconstant words give 14 terms with four $B$ sites on a plane and four $A$ sites off it. Each is at most $r^4 x^2 y^2$. By positivity, retaining just the $B$ plane and one $A$ also gives the bound $\Gamma(B)\operatorname{tr}A\le r^4(1-s)s^2y$. Among different words, 16 ordered pairs are complementary. The other unequal pairs differ on four sites. On the four sites of agreement they have respectively four $A$, four $B$, or two of each, with counts $28,28,168$. The constant all-$B$ term is at most $r^4y^4$. We obtain
\[
 \begin{aligned}
 \Phi_d(N)/r^4&\le \Phi_{d/2}(A)/r^4+L,\\
 L&=y^4+28c^2(x^2+6xy+y^2)+16c^4
          +14\min\{ x^2 y^2,(1-s)s^2y\}.                        \end{aligned} \tag{11}
\]
By interlacing, $A$ satisfies the eigenvalue ceilings in the second bound. In the first it satisfies the trace ceiling. Hence the induction hypothesis gives
\[
                   \Phi_{d/2}(A)/r^4\le p(1-s)^2 .              \tag{12}
\]
This alone proves (7) for $s=0$, when $B=C=0$. A second estimate will give strictness at every $s>0$.

# A fidelity bound for the compression

We use Yu's inverse theorem [3, Round 5, §1] in the following form. If the squared overlap of a normalized pure qubit state with every stabilizer is at most $J$ and $7/8\le J\le1$, then its purity is at most
\[
                    B(J)=1-(2J-1)^2+(2J-1)^4 .
\]
Here $B$ is increasing on this interval. For completeness, the argument is as follows.

For a unit vector on a qubit and a further register, take branch probabilities $1-h,h$ and normalized branch vectors $v,w$. Its purity has the form
\[
 (1-h)^4 P(v)+h^4 P(w)+h^2(1-h)^2 L_0,\qquad L_0\le14 .
\]
For the calculation denote by brackets a sum over the spectator Paulis divided by spectator dimension. Put $x_R=\langle v|R|v\rangle$, $y_R=\langle w|R|w\rangle$, $z_R=\langle v|R|w\rangle$. Expanding the two rank-one projections shows that $|z_R|^2$ is the symplectic Walsh transform of $x_S y_S$, normalized by the inverse spectator dimension. This transform is orthogonal. Thus $[|z|^4]=[x^2y^2]$. Summing over the four control Paulis gives $L_0=12[x^2y^2]+2\Re[z^4]$, at most 14 by Cauchy–Schwarz and $P(v),P(w)\le1$. The zero branch case follows directly.

Suppose the initial purity is $f>3/4$ and put $\rho=(1-\sqrt{4f-3})/2$. For any nonscalar Pauli decode that Pauli as the control $Z$. With $t$ its squared expectation, the preceding upper bound is $1-t(1-t)$. Thus $t\le\rho$ or $t\ge1-\rho$. In dimension $D\ge2$ there is a nonscalar Pauli with $t>1/2$ since the squared expectations sum to $D$. Otherwise the purity would be at most $(1+(D-1)/2)/D\le3/4$. For this split choose $h$ the minority probability and put $b=h/(1-h)<3-2\sqrt2$. Decreasing $b$ continuously to zero with both branch vectors fixed preserves purity at least $f$. Indeed purity minus $f$, times $(1+b)^4$, equals
\[
 \begin{split}
 &(b^2-6b+1)^2/4-(1-P(v))-(14-L_0)b^2\\
 &\hspace{15mm} -(1-P(w))b^4-(f-3/4)(1+b)^4 ,
 \end{split}
\]
which is nonincreasing in $b$ on that interval. Repeat on the smaller register. Undoing coordinate choices gives a continuous path to a stabilizer with no crossing of the gap and no sign change for a high expectation.

Let $H$ be the signed group at the endpoint, $F$ the initial squared overlap with its state, and $c_0$ the sum of initial $t$ in this group divided by $D$. The group average gives $F\ge\sqrt{1-\rho}>1/2$, and by Walsh Parseval in the joint eigenbasis $c_0\le F^2+(1-F)^2$. The sum of deficits $1-t$ in the group and the sum of $t$ outside it both equal $D(1-c_0)$. Therefore
\[
 \rho(1-\rho)=1-f=D^{-1}\sum t(1-t)\ge 2(1-\rho)(1-c_0).
\]
It follows that $4F(1-F)\le\rho$, hence $F\ge (1+\sqrt{1-\rho})/2$. This implies $f\le B(J)$ if $F\le J$, by monotonicity starting at $(1+1/\sqrt2)/2$. For purity at most $3/4$ the bound is automatic.

Apply this to $\operatorname{vec}A/\sqrt{ru}$. Its squared overlap with a stabilizer of dyadic Schmidt rank $k$ is at most
\[
     \frac{\min\{k,\operatorname{tr}A\}^2}{k r u}.
\]
This follows by the operator norm and trace norm bounds on the pairing of $A$ with a rank $k$ partial isometry. For $k\le a/2$ this is at most $1/(2zu)$, and for $k\ge a$ at most $z(1-s)^2/u$. Since $x\ge(1-s)^2$, put
\[
                 J_x=\min\{1,\max\{z,1/(2zx)\}\}.
\]
For any $j\ge\max(7/8,J_x)$ with $j\le1$ the overlap is at most $\min(1,jx/u)$. Consequently
\[
                  \Phi_{d/2}(A)/r^4\le x^4 B(j).                 \tag{13}
\]
Indeed $t^4 B(\min(1,jx/t))$ increases weakly for $0<t\le x$. On the nonconstant branch of the argument of $B$, putting $w'=2J-1$ gives $4B(J)-JB'(J)=(1-w')(4+6w'+4w'^2)\ge0$. Take $t=u$ and then $t=x$.

# A two-variable comparison

Here we give the finite rational certificate needed for (7). Choose consecutive endpoints $l,j$ from
\[
                    0,\quad 7/8,\quad 15/16,\quad 1
\]
with $J_x\in[l,j]$. Always use $p\ge5/9$. If $l>0$, add one more lower bound according to this table.
\[
\begin{array}{c|c|c}
 \text{case}&\text{reason}&\text{lower bound for }p\\ \hline
 \text{first}&z\le3/4<l,\quad (2zx)^{-1}\ge l&5l^2x^2/4\\
 \text{second},\ z<l&(2zx)^{-1}\ge l&8l^2x^2/5\\
 \text{second},\ z\ge l&p\ge z^4&l^4
\end{array}                                                       \tag{14}
\]
These follow from the definitions of $K,p$ and (3). The checks prove that whenever $s>0$ in (10),
\[
              \min\{p(1-s)^2,B(j)x^4\}+L<p .                     \tag{15}
\]
For clarity we specify all polynomials and the certificate algorithm. Substitute $c=s(1-s)b$ with $0\le b\le1$. Take each available lower bound $p'$ for $p$. Form every polynomial
\[
 \begin{split}
 p'-v-14q-y^4-28c^2(x^2+6xy+y^2)-16c^4,\quad
 &v\in\{p'(1-s)^2,B(j)x^4\},\\
 &q\in\{x^2y^2,(1-s)s^2y\}.
 \end{split}                                                      \tag{16}
\]
It suffices that at least one be positive at each point. Replacing its $p'$ by $p$ can only increase the difference. Use the full rectangle bounded by (10) and $0\le b\le1$, without further restricting $J_x$. For $l=0$ the two variants of the second bound coincide.

The program \texttt{split.py} divides each polynomial by $s$ if its constant coefficient in $s$ vanishes, scales to the unit square and converts to Bernstein coefficients of bidegree $(8,4)$. For power coefficients $a_{ik}$ the coefficient at $(m,n)$ is
\[
          \sum_{i\le m,k\le n}a_{ik}
           \frac{\binom mi\binom nk}{\binom8i\binom4k}.
\]
Clear a positive common denominator. If one array is strictly positive, its Bernstein polynomial is positive since the basis is nonnegative and sums to one. Otherwise halve the rectangle, alternating axes starting with $s$, and repeat on both halves by adjacent averaging. The numbers of terminal rectangles are
\[
\begin{array}{c|rrr}
 &l=0&l=7/8&l=15/16\\ \hline
 \text{first}&11&3&1\\
 \text{second, reciprocal bound}&15&3&1\\
 \text{second, fourth power}&\text{same}&15&4
\end{array}
\]
with maximum depth 13. A separate program \texttt{recover.py} evaluates (16) on a $9$ by $5$ grid, interpolates exactly and uses the substitution $(a+bt)/(1+t)$ on each interval $[a,b]$. It clears denominators and checks nonnegative coefficients with strict edge conditions, splitting both axes at once. This gives 86 terminal rectangles. Both programs and the scalar and tensor checks are included.

Equations (11)–(15) contradict $\Phi_d(N)\ge Kr^2$ if $s>0$. Thus a matrix attaining the threshold must have $s=0$ and be supported in the positive Pauli half. Its smaller block still attains the threshold. Repeating proves (7), with Clifford reduction to the starting dimension at equality. This establishes (2) and the positive-matrix assertion of Theorem 2.

# Flat ranks in the starting dimensions

We now establish the sharp values and identify the positive optimizers without using the mixed-step theorem. In dimension $a$ let $E=F_r$ with $r=a-2^j\ge3a/4$. Its missing labels form an affine subspace. Hence the failure set of an affine map is empty or an affine subspace of the cube. The possible success patterns have types $(8,14),(7,7),(6,3),(4,1),(0,0)$. All are tight in the last row of (5). Thus
\[
 \Phi_a(E)=a^4 x(21x^3-42x^2+28x-6),\quad x=r/a .                \tag{17}
\]
For any projection attaining this upper bound the type masses are supported on the same five types and possibly $(1,0)$. The equations for the mass and the five moments in (5) determine them uniquely. Indeed in the ordering of Section 3, indexing from zero, the matrix with columns $(1,m)^t$ at indices $0,1,5,7,8,9$ has determinant $1568x$. In particular $\Gamma$ is forced to its coordinate value, since the expected number of successful planes is $14\Gamma_a(E)/a^3$.

The complement projection therefore has the same $\Gamma$ as the coordinate complement. This follows because all nonidentity traces change just by sign and the identity term is fixed by the rank. A projection $H$ of positive rank $h$ has $\Gamma(H)\le h^3$, with equality precisely for a stabilizer code projection. Indeed equality in the trace estimate of Section 2 forces every Pauli trace to be zero or of modulus $h$. There must be $d/h$ Paulis of the second kind by Parseval, and signed appropriately they all fix the range. They commute and form a group with common positive space of dimension $h$. The converse follows by its group average. The coordinate complement here is such a code, so a Clifford sends the complement to the last $2^j$ labels. This proves the required rigidity in dimension $a$.

For $x\ge7/8$, the Jensen estimate already implies (3), so the equality reduction in Section 7 gives the whole positive assertion in every larger dimension. For $x=3/4$, the coordinate value in (17) is $45a^4/256$, exactly (2). It remains to examine equality in dimension $d=2a$, where $r/d=3/8$. At this point the second row of (5) is tight only on the types with indices $0,2,3,5,7,9$. The corresponding determinant is $192(7-12z)$ at $z=3/8$. Thus again $\Gamma$ is fixed by equality, now to
\[
      \Gamma_{2a}(E)=21a^3/64=(7/9)r^3.                         \tag{18}
\]
For this computation one may use the padded prefix. Adding a zero qubit preserves $\Gamma$ directly by the Pauli sum, and in dimension $a$ the identity contribution is $r^4/a$ and the remaining contribution is $(a-r)^3-(a-r)^4/a$.

Choose a signed nonscalar Pauli maximizing $\operatorname{tr}(ER)/r$. By (18) and Parseval, its square is at least
\[
       \frac{7/9-3/8}{1-3/8}=\frac{29}{45}>(4/5)^2 .
\]
In the notation of Section 5, $\operatorname{tr}B=l<r/10$ and $\operatorname{tr}A=r-l$. For clarity, splitting the Pauli sum of $\Gamma$ gives
\[
           \Gamma_{2a}(E)\le \Gamma_a(A)+l^3+14(r-l)l^2.         \tag{19}
\]
Indeed $I,Z$ give the two diagonal fourth moments and the term $6a^{-1}\sum_S\operatorname{tr}(AS)^2\operatorname{tr}(BS)^2$, at most $6(r-l)l^2$ by Parseval. The $X,Y$ terms are at most $8a^{-1}\sum_S|\operatorname{tr}(CS)|^4$. Each squared trace is at most $(r-l)l$ by the Gram factorization, and the averaged sum of squares is $\operatorname{tr}(CC^*)\le l$. Finally $\Gamma_a(B)\le l^3$.

Writing $G(t)=t^4-(1-t)^4+(1-t)^3$, we have $\Gamma_a(A)\le a^3G((r-l)/a)$ by applying the elementary trace bound to $I-A$. For $b=l/a$ the difference between (18) and this upper bound in (19), divided by $a^3$, is
\[
 G(3/4)-G(3/4-b)-b^3-14(3/4-b)b^2
                    =b(256b^2-228b+25)/16 .
\]
It is strictly positive for $0<b\le3/40$. Thus $l=0$. This puts the projection in dimension $a$, where we already proved the classification. When $x=1/2$, the sorted pairing is a stabilizer and purity is at most one after normalization. Equality forces a stabilizer by Parseval, since every squared Pauli expectation is then zero or one. Its reduced state is a normalized code projection, also in Clifford standard form. This includes the product case.

# The two local registers

Pad the shorter register with zero qubits, preserving $P$. For any coefficient matrix with singular value decomposition $M=U\Lambda V^*$, split $\Lambda$ into two square roots in (4). Cauchy–Schwarz gives
\[
 \Phi(M)\le\sqrt{\Phi(U\Lambda U^*)\Phi(V\Lambda V^*)}.
\]
This is the positive reduction of [1, Lemma 1]. Equality at a common upper bound requires both positive matrices to attain it. In Theorem 2(ii) a maximizing positive matrix in dimension $a$ fits in both original registers. This proves its assertion for arbitrary states. For Theorem 1 the ordered construction fits and (17) gives (1). For Corollary 1, in dimension $a$ apply [4, Theorems 1 and 6] to the list $w$. This also puts each positive optimizer into sorted diagonal form by a Clifford, by taking its reduced density and positive square root. The scalar case $a=1$ is immediate.

In every case where we assert a state classification the reduced density on the larger register is therefore Clifford conjugate to the sorted diagonal of squared amplitudes. We include the opposite-register argument of Yu [3, Round 6, §2] to handle possible unequal register sizes. After applying a Clifford the state has the form
\[
                     \sum_{i\in S}\mu_i|i\rangle v_i ,
             \qquad S=[0,r_0),
\]
where $r_0$ counts positive amplitudes, $\mu_i>0$ and the $v_i$ are orthonormal in dimension $e$ on the other side. In the Pauli sum on the first register, Walsh orthogonality leaves one term for each shift $h$ and tuple $\sum_{j=1}^4 i_j=0$ with $i_j,i_j+h\in S$. Its weight $\prod_j\mu_{i_j}\mu_{i_j+h}$ is multiplied by
\[
                    e^{-1}\sum_T\prod_{j=1}^4
                            \langle v_{i_j+h}|T|v_{i_j}\rangle .
\]
This factor has modulus at most one by the operator norm bound on two entries and Cauchy–Schwarz and Pauli Parseval on the other two. The weights sum to the coordinate optimum. Each factor must therefore equal one. Using $h=0$ and four copies of one label proves that each $v_i$ is a stabilizer. Taking two copies each of two labels shows that their unsigned stabilizer groups coincide. A single Clifford puts them in the form $e^{i\theta_i}|g(i)\rangle$ with $g$ injective.

By (4) all cubes of occupied labels must map to affine cubes and every alternating phase product must be one. Indeed every first-register map specifies the second one at all eight sites, so each positive weight contributes at most its own value. Repeat a face to see that $g$ preserves parallelograms. For each set bit of a label, clearing that bit stays in $S$, so parallelograms with vertex zero show that $g(i)=g(0)+Li$ for a linear map $L$ on the smallest binary coordinate subspace containing $S$. Every unit label of this subspace occurs in $S$. Also $S$ fills more than half of it, so every vector is a difference of two members and $L$ is injective. It extends by basis completion in the original second register.

Finally three repeated directions based at zero give $e^{i(\theta_i-\theta_0)}=i_{\rm c}^{t(i)}$ with $i_{\rm c}=\sqrt{-1}$ and $t(i)$ defined modulo four. Directions $e_j,e_k,e_j$ force the second differences at zero to be even wherever defined. Third mixed differences on occupied coordinate subcubes vanish modulo four. Boolean inclusion-exclusion below each occupied label gives a linear function plus twice a quadratic function of the bits modulo four. Coefficients on missing pairs may be set to zero. Phase and controlled-$Z$ gates realize this extension. Undoing the local Clifford changes proves necessity. Sufficiency is Pauli invariance.

# References

[1] P. Sierant. *Spectral geometry of nonlocal stabilizer entropy*. [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2), 2026. Conjecture 1, Theorem 1 and Lemma 1.

[2] LionSR. *CB optimality for the nonlocal stabilizer Rényi entropy*. [QICLean research note](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic.md), revision 4f290e52. See the sections on equal sizes and the open question on unbalanced cuts.

[3] Y. Yu. *Computational-basis optimality for nonlocal stabilizer Rényi entropy on three qubits per party*. [Zenodo, 29 November 2026](https://doi.org/10.5281/zenodo.24658459). Supplementary notes, Round 5 §§1–2 and Round 6 §2.

[4] *When sorted Schmidt amplitudes minimize stabilizer entropy*. Companion research draft, 29 December 2026. Theorems 1 and 6 and the calculation in Theorem 3. The verification archive is included in the accompanying files.

[5] X. Huang, G. Chen and Y. Yao. *Intrinsic spectral structure of bipartite nonlocal magic resource*. [arXiv:2606.24368v1](https://arxiv.org/abs/2606.24368v1), 2026.

[6] H. Xiao. *Exact nonlocal stabilizer Rényi entropy at Schmidt rank seven*. [Zenodo](https://doi.org/10.5281/zenodo.24432657), 2026.

[7] Saturnboots. *Computational-basis optimality of nonlocal stabilizer entropy at Schmidt rank at most eight*. [Manuscript](https://github.com/Saturnboots/quantum-research-notes/blob/b19b56569e06178d8134f435e3808077ba152adb/E27-rank-eight/paper.tex#L85-L101), revision b19b5656.
