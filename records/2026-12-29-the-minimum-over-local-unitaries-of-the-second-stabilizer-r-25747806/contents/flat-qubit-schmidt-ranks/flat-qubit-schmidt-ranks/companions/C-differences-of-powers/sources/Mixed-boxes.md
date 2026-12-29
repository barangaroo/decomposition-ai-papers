---
title: "When sorted Schmidt amplitudes minimize stabilizer entropy"
subtitle: "Order two on equal qubit registers"
date: "29 December 2026"
---

The stabilizer entropy of a bipartite pure state can change under separate changes of basis. For two registers of the same size, we prove that pairing the decreasing Schmidt amplitudes in the computational basis minimizes the entropy of order two whenever the amplitudes drop only at powers of two and their complements. The proof gives an eight-matrix inequality with independent singular vectors. It uses a finite table of integer inequalities. We characterize the ranks certified by two marginal tests, both for equal ranks and for families including the full rank. A separate argument with Pauli moments proves optimality for a single drop one power of two from half the register dimension. In both spectral families we determine all minimizing states.

# Spectra and projections

Write $d=2^n$ with $n\ge1$. Label the computational basis of an $n$-qubit register by $G=\mathbb F_2^n$, in binary integer order starting at zero. Set
\[
 \mathcal R_d=\{0,d\}\cup \{2^i,d-2^i:0\le i<n\}.
 \tag{1}
\]
The characteristic feature is that the two kinds of steps can occur together. For example, at $d=16$ the spectrum may have strict drops at all of $1,2,4,8,12,14,15$.

For a unit vector $\psi$ on two such registers, put
\[
 P(\psi)=d^{-2}\sum_{R,S}\langle\psi|R\otimes S|\psi\rangle^4,\qquad
 M_2(\psi)=-\log_2 P(\psi).
\]
Each Pauli ranges once over tensor products of $I,X,Y,Z$. List the nonnegative Schmidt amplitudes as $\mu_0\ge\cdots\ge\mu_{d-1}$, including zeros. A drop at rank $r$ means $\mu_{r-1}>\mu_r$ with $0<r<d$.

**Theorem 1.** If all drops belong to $\mathcal R_d$, then the minimum of $M_2$ over all complex local unitaries is attained at $\sum_j\mu_j|j,j\rangle$. It equals
\[
 -\log_2\left(\sum_{a,b,c,t\in G}
 \prod_{v\in\mathbb F_2^3}\mu_{a+v_1 b+v_2 c+v_3 t}\right).
 \tag{2}
\]

This answers a restricted case of Conjecture 1 in Sierant [1]. Sierant's Theorem 1 handles powers of two on arbitrary cuts. The QICLean note [2] treats the complementary steps separately, proposes exactly the mixed class (1), and supplies the cube marginal approach and numerical linear programs. It reports rational certificates in 15,294 of 15,330 cases and lists an exact version as open. We use another formulation with fewer variables, certify every case, and characterize the scope of the marginal method. No assertion of priority for the class or the reduction is intended.

# The cube inequality

Let $V=\mathbb F_2^3$, let $\mathcal C$ be the $d^4$ affine maps $V\to G$, including degenerate ones, and write
\[
 |\Theta\rangle=d^{-2}\sum_{C\in\mathcal C}\bigotimes_{v\in V}|C(v)\rangle .
\]
A plane in $V$ is a set of four distinct points summing to zero. Any other four distinct points form an affine basis. A uniformly random $C$ has uniform independent labels on every affine basis.

**Theorem 2.** At each $v$ choose a complex $d\times d$ matrix $M_v$ whose decreasing singular values $s_v$ have drops only in (1). Then
\[
 \left|\langle\Theta|\bigotimes_v M_v|\Theta\rangle\right|
 \ \le\ d^{-4}\sum_{C\in\mathcal C}\prod_v s_v(C(v)).
 \tag{3}
\]
All eight sorted diagonals give equality. For orthogonal projections the assertion is stronger. Under any law of eight labels with the following two properties, the probability of simultaneous membership in eight prescribed sets of sizes in (1) is at most that for $C$, with initial segments of those sizes.

1. The labels on any affine basis are independent and uniform in $G$.
2. The labels on any plane are jointly independent of any single label outside it.

We call these the two marginal tests. Joint independence in the second test is between the entire plane tuple and the outside label.

To see why a measurement of $\Theta$ in arbitrary separate bases passes, first take an affine basis $B$. Its complement is also an affine basis since the sum of all eight vertices is zero. Across this partition the coefficient matrix is a permutation divided by $d^2$. The four-site density is $I/d^4$.

For a plane $H$ and outside vertex $j$, trace out the other three vertices. Two contributing maps must agree there, hence on the entire parallel plane $V\setminus H$. Their difference is a constant on $H$ and zero off $H$. Conversely every such difference is affine. Given the first map on $H$, its value at $j$ ranges freely and fixes its extension. Thus the reduced density is the plane density tensored with $I/d$ at $j$. Separate basis measurements preserve both facts.

For projections, choose independent eigenbases at the vertices. For general matrices use $M_v=U_v D_v W_v^*$ with $D_v$ the sorted diagonal. Apply Cauchy–Schwarz after factoring $D_v=D_v^{1/2}D_v^{1/2}$. The two quadratic forms use $U_v D_v U_v^*$ and $W_v D_v W_v^*$ respectively. With $s_v(d)=0$,
\[
 D_v=\sum_{r=1}^d (s_v(r-1)-s_v(r))\,\mathrm{diag}\,1_{[0,r)}.
\]
Expanding with nonnegative coefficients proves (3) from the probability assertion, which we prove in Sections 3 and 4.

For Theorem 1, view the amplitudes as the entries of a matrix $A$. Its singular values are $\mu$. The Pauli sum is
\[
 P(\psi)=d^4\langle\Theta|\bigotimes_{v\in V} A_v|\Theta\rangle,\qquad
 A_v=\begin{cases} A&|v|\ \text{even},\\ \overline A&|v|\ \text{odd}.\end{cases}
 \tag{4}
\]
Indeed, combine both register labels into $z\in G^2$ and write $f(z)=\psi_z$. For each shift $h$, the Pauli expectations up to fourth roots of unity are the Walsh sums of $f(z)\overline{f(z+h)}$. The average of their fourth powers over frequencies retains ordered quadruples $z_1+\cdots+z_4=0$. Place these at the even vertices, which form a plane, and place the shifted labels at the opposite vertices. This enumerates every affine map to $G^2$ once, since opposite vertices differ by $(1,1,1)$. The two components are independent choices of maps to $G$. This proves (4) with the stated normalization. Applying (3) gives (2) since a decreasing diagonal is attainable.

# The finite comparison

A rank zero makes the assertion immediate. Discard ranks $d$, leaving the active vertices $L$. Divide these into $A$ and its complement in $L$. At $v\in A$ we ask for a hit on a small set of size $2^i\le d/2$. Elsewhere we ask to avoid a small set of size $2^i\le d/4$. Let $x_v$ be its small-set density in either case. For the coordinate law, the small sets are
\[
 B_i=[0,2^i)\quad(v\in A),\qquad
 \mathbf u+B_i\quad(v\in L\setminus A),
\]
where $\mathbf u$ is the all-ones word. The second set is the last $2^i$ labels. The desired event is the exact hit set $A$.

Write $F(S),F_0(S)$ for the probabilities of the exact hit set $S\subseteq L$ in the tested and coordinate laws. Put
\[
 z_T=\sum_{S\supseteq T}\big(F(S)-F_0(S)\big).
\]
These differences vanish on independent sets, including the empty set. Every subset of at most three points extends to an affine basis. For any plane $H\subseteq L$ we have
\[
 (-1)^{|A\cap H|} z_H\le 0,\qquad
 z_{H\cup\{j\}}=x_j z_H\quad(j\in L\setminus H).
 \tag{5}
\]
The second identity follows from the second marginal test. For the first, an odd number in $A$ makes four coordinate hits impossible by the highest bit. When the number is even, choose any $i\in H$ of maximal small-set density on $H$. In the coordinate law, hits on $H\setminus\{i\}$ force a hit on $i$. The three translates add to the required translate, and all three underlying subspaces lie in the largest. The probability of the three hits is fixed, proving the other sign.

We call a cell $S$ forbidden when some such odd plane is contained in $S$, or some such even plane meets $S$ in exactly the other three vertices with a maximal-density vertex missing. These cells have $F_0(S)=0$. It is enough to use any subset of the forbidden cells.

Every five points contain just one plane. The sum of the five equals the sum of the complementary triple, which lies outside that triple. Removing this sum from the five leaves the unique plane. Thus every moment of size five is accounted for by (5).

**Lemma 1.** Suppose $w$ is a nonnegative function supported on $A$ and forbidden cells, with $w(A)>0$. Write
\[
 h(T)=\sum_{S\subseteq T}(-1)^{|T|-|S|}w(S).
\]
The desired inequality follows if $h(T)=0$ for $|T|\ge6$ and for each plane
\[
 (-1)^{|A\cap H|}\left(h(H)+\sum_{j\in L\setminus H} x_j h(H\cup\{j\})\right)\ge0.
 \tag{6}
\]

Indeed invert the subset sum. Then
\[
 w(A)(F(A)-F_0(A))
 \le \sum_S w(S)(F(S)-F_0(S))=\sum_T h(T)z_T\le0
\]
by (5) and (6).

# Checking all orders

Order the active vertices by increasing $x_v$, breaking ties arbitrarily, and append the inactive vertices. Affine changes on $V$ preserve both tests and the coordinate law. Map the first three vertices to $0,1,2$ and the first outside their plane to $4$, using binary labels. The resulting orders consist of $0,1,2$ followed by $4$ and a permutation of $5,6,7$, with $3$ inserted anywhere after $2$. This gives $30$ orders and $30\sum_{\ell=0}^8 2^\ell=15330$ cases after choosing the active length $\ell$ and $A$.

If there is no active plane, $L$ is independent. If $A$ contains an affine basis, greedily take an affine basis from it in order, retaining points outside the current affine span. In the coordinate law hits on this basis force hits on $A$ by nesting of the subspaces. Each skipped point is an affine combination of earlier selected points. The top bit is zero throughout the cube, so all requested avoidances also hold. The basis probability is fixed. These arguments cover 7734 cases.

For the others the file \texttt{boxes.json} gives integer weights for Lemma 1. Each record is an order index, active length, mask of $A$, and either one weight list or several alternatives. The order index starts at zero, using lexicographic permutations first as the outer loop and the insertion position of $3$ from left to right as the inner loop. A weight list contains pairs of cell mask and positive weight. Bit $i$ in a mask stands for vertex $i$. All other weights are zero.

* In 7296 cases use only the last vertex of a plane as its possible missing maximum, even when tied. A single list works on the entire ordered region with caps $1/2$ on $A$ and $1/4$ elsewhere. To test (6), use all ordered vectors with entries $0,1/4,1/2$ satisfying the caps. These suffice because each equal block at a vertex of this polytope must touch zero or one of the caps. Otherwise it can be perturbed both ways.
* For the other 300 cases split the order at any subset of its adjacent gaps. Each block of the resulting partition has a common density. All tied maxima can be used for the forced hits. With block values $b_0,\ldots,b_s$, impose $b_0\ge0$, $2b_i\le b_{i+1}$ and $b_s\le c$, where $c=1/2$ if the last block lies in $A$ and $1/4$ otherwise. Earlier caps follow. This covers all actual choices because distinct powers of two differ by at least a factor of two. The variables $2^{-i}b_i$ are ordered with one cap $2^{-s}c$. The vertices have an initial string of zeros and the rest at this cap, including the all-zero case. For each partition, one list must work at all its vertices.

The two programs \texttt{verify.py} and \texttt{independent.py} check positive target weight, forbidden support, cancellation in degrees six through eight and (6). The first takes successive differences in each bit. The second computes the response of every cell to a perturbation of a moment by direct subset inclusion and generates normal forms from all $8!$ orders. The total is 9605 weight lists, including 2309 alternatives for the 300 cases with 36,480 partitions. Thus Lemma 1 proves the probability assertion and completes both theorems. The numerical optimization used to find the lists has no role in their verification.

# The sharp marginal bound at equal densities

We now determine where this method must stop. Use Bernoulli variables with common success probability $x$. On an affine basis they must be independent. On a plane their tuple must be independent of each outside variable separately. Let $U(x)$ be the largest probability of eight successes under these two tests.

**Theorem 3.** In order on the five intervals with endpoints $0,1/4,1/3,1/2,3/4,1$, the maximum $U(x)$ is given by the following expressions, agreeing at common endpoints.
\[
 \begin{aligned}
 U_1(x)&=x^4,\\
 U_2(x)&=\frac{x^2(4-28x+77x^2-77x^3)}{3(7-15x)},\\
 U_3(x)&=\frac{x^2(2-14x+35x^2-28x^3)}{7-12x},\\
 U_4(x)&=x^2(2-6x+5x^2),\\
 U_5(x)&=x(21x^3-42x^2+28x-6).
 \end{aligned}                                                    \tag{7}
\]
For $x=r/d$, the coordinate probability for eight initial segments of size $r$ equals $U(x)$ exactly when $r\in\mathcal R_d$ or $x=3/8$. In particular (2) also holds for a flat nonzero spectrum of rank $3d/8$ when this rank is integral.

To prove (7), average over the affine group. The orbits of success sets are described by the size $k$ and number $p$ of planes contained. In order, indexed from 0, the pairs are
\[
 (0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(5,1),(6,3),(7,7),(8,14).
\]
Transitivity follows by mapping ordered affine bases, extending smaller independent sets, and taking complements. Plane counts follow by counting triples on a plane or using the complementary plane. In particular there are 14 planes and 56 affine bases as unordered sets.

Let $M$ have the following ten columns and set $b$ as indicated.
\[
 m_{k,p}=
 \left(1,k,\binom{k}{2},\binom{k}{3},\binom{k}{4}-p,p(k-4-4x)\right)^t,
 \qquad
 b=(1,8x,28x^2,56x^3,56x^4,0)^t .
\]
The orbit masses $q$ must satisfy $Mq=b$, $q\ge0$. The first five rows count hits on independent subsets. For the last row, count fully hit planes with one additional hit. The expected count must equal $4x$ times the expected number of hit planes. The group is transitive on plane and outside-point pairs. These equations suffice, since all other required submoments are fixed by independence, and intersection probabilities determine the binary law by inclusion and exclusion.

Here are square bases $B$ of $M$ specified by their column indices in the indicated order. They isolate the objective $q_9$ as the last basic variable.
\[
\begin{array}{ccl}
 \text{piece}&\text{indices}&\det B\\ \hline
 1&0,1,2,3,5,9&224x\\
 2&0,2,3,5,6,9&96(7-15x)\\
 3&0,2,3,5,7,9&192(7-12x)\\
 4&0,1,5,6,7,9&224(10x-3)\\
 5&0,1,5,7,8,9&1568x
\end{array}                                                        \tag{8}
\]
For each row the exact checks are
\[
 B^{-1}b\ge0,\quad
 e_6^t B^{-1}m_j\ge 1_{\{j=9\}}\ (0\le j\le9),\quad
 e_6^tB^{-1}b=U_i(x),
 \tag{9}
\]
where $e_6$ is the last unit vector. The first check constructs a law and the second bounds every law by the constructed value. At $x=0$ the claim follows directly.

For clarity, a reproducible polynomial check of (9) is as follows. For each interval $[a,b']$ substitute $x=(a+b'z)/(1+z)$. Multiply the last row of $M$ by $1+z$ and the right-hand side by $(1+z)^4$ (its last entry is zero). To check the first inequality replace in turn each basis column by that scaled right-hand side. All six determinants have nonnegative coefficients. For the second inequality replace the last basis column by each column of the scaled $M$ and subtract the scaled determinant for $j=9$. Again all coefficients are nonnegative. The identity in (9) follows by cross multiplication, undoing the factor $(1+z)^4$. This certifies the endpoints by continuity. The program \texttt{envelope.py} performs these determinant expansions directly. The separate program \texttt{interpolate.py} generates the orbits from translations and shears and uses elimination with unscaled event probabilities. It interpolates the numerators, of degree at most five, checking all signs and the identity at eleven rational points per interval.

# Comparing with the coordinate law

For dyadic rational $x$ let $f(x)$ and $g(x)$ be the probabilities that respectively an affine cube and an affine plane map entirely into the initial segment of density $x$. The probabilities are independent of the number of extra low bits. Certainly $g(x)\le x^3$ and $f(x)\le x^4$, by considering affine bases. At $0<x<1$, equality in the latter requires closure of the segment under sums of three elements. Indeed, all four-basis assignments in the segment must complete inside it. Since it contains zero, it must be a subgroup, so its size is a power of two. Conversely such a segment is a subgroup.

Conditioning on the highest output bit gives
\[
 f(x)=\begin{cases}
 f(2x)/16 & x\le 1/2,\\
 (1+14g(2x-1)+f(2x-1))/16 & x\ge 1/2 .
 \end{cases}                                                       \tag{10}
\]
There are two constant patterns and fourteen nonconstant ones, each with a plane of ones. Also $g(1-u)=1-4u+6u^2-4u^3+g(u)$ by inclusion and exclusion, since the complementary terminal segment is a translate of an initial segment.

Put $K(x)=(1+14(2x-1)^3+(2x-1)^4)/16$. For $1/2\le x\le1$ we have $f(x)\le K(x)$. On the fourth interval,
\[
 U_4(x)-K(x)=(1-x)(2x-1)^2(3-4x)/4 .
\]
This proves strictness in its interior. The endpoints are covered by Theorem 2, since the binary laws for integral ranks can always be lifted to uniform labels by choosing labels independently conditional on membership, uniformly within the indicated sets or complements. This lifting also preserves the plane test.

For the last interval put $H(y)=U_5(1-y)=1-8y+28y^2-42y^3+21y^4$, extending the polynomial. In fact $D(y)=H(y)-f(1-y)\ge0$ throughout $0\le y\le1/2$. On $[1/4,1/2]$ use
\[
 H(y)-K(1-y)=y(1-2y)(4y-1)(9-10y)/4 .
\]
This is positive in the interior. For $0<y<1/4$ equation (10) and the formula for $g(1-u)$ give
\[
 16D(y)=D(2y)+14\big((2y)^3-g(2y)\big).
\]
Doubling until reaching $[1/4,1/2]$ proves strictness except when $y$ is a power of two. In those cases the small segments are subgroups, giving equality throughout. The endpoint $y=0$ is immediate.

Only $1/4<x<1/2$ remains. For $x\le3/8$ compare $f(x)$ with $K(2x)/16$. The two relevant differences $U_i(x)-K(2x)/16$, for $i=2,3$ respectively, factor as
\[
 \begin{aligned}
 &\frac{(1-2x)(4x-1)(256x^3-1156x^2+555x-63)}{192(7-15x)},\\
 &\frac{(1-2x)(4x-1)(3-8x)(40x-16x^2-7)}{64(7-12x)} .
 \end{aligned}
\]
The cubic is concave and positive at both ends of $[1/4,1/3]$. The last quadratic is positive on $[1/3,3/8]$. At $3/8$, $f(3/4)=K(3/4)$ gives equality. On $3/8<x<1/2$, use $f(x)\le H(1-2x)/16$. Here
\[
 U_3(x)-H(1-2x)/16=
 \frac{7x(2x-1)^2(4x-1)(8x-3)}{4(7-12x)}>0 .
\]
This proves Theorem 3, since for a flat nonzero list the projection bound gives (3) by Cauchy–Schwarz. The note [2] records the gap $325$ versus $313$ at rank five in dimension eight, after scaling by $8^4$. At a larger cut the two tests allow $1645/16^4$ at rank seven in dimension sixteen, whereas the coordinate probability is $1477/16^4$. This is a difference between two probability models. The larger value need not be attainable by local unitaries.

# Why the extra rank cannot be added

**Theorem 4.** Among sets of allowed ranks containing $d$, the largest for which the probability assertion of Theorem 2 follows from the two marginal tests for every choice of eight ranks is exactly $\mathcal R_d$.

By Theorem 3 only $3d/8$ remains to exclude. Give the origin rank $d$ and each other point rank $3d/8$. On the seven active points let a line be a triple summing to zero. Give each exact success set of size $k$ containing $l$ lines the following mass in units of $1/(19\cdot4096)$, with unlisted masses zero.
\[
 \begin{array}{c|rrrrrrr}
 (k,l)&(0,0)&(2,0)&(3,1)&(3,0)&(4,0)&(5,2)&(7,7)\\ \hline
 \text{weight}&7255&1470&2295&210&2085&90&1269
 \end{array}
\]
Take an independent uniform label at the origin. For the remaining points use the conditional lifting in Section 6. To check the table, the seven classes in the display have sizes $1,21,7,28,7,21,1$. For a fixed singleton, pair, line, other triple and affine basis the sums over supersets are $19\cdot3^k8^{4-k}$ with $k$ the size of the prescribed set. For a plane and one outside active point the sum is $3/8$ times the sum for the plane. These counts suffice by inclusion and exclusion. The program \texttt{missing.py} checks the counts directly. A plane containing the origin requires only independence of the corresponding triple from the added point, which holds because the four active points form an affine basis.

Thus the probability of all seven active successes can reach $1269/(19\cdot4096)$. The coordinate law gives only $45/4096$. Indeed keep the three leading bits. An affine cube meeting the three-label set at least seven times has image of size one or two in that set. Images of size four repeat each point twice, and images of size eight use each once. There are three constant maps and $14\binom32$ nonconstant maps with two-point image. The strict gap proves Theorem 4.

The seven-position example is also optimal under the tests. For an exact success set write $a_1,a_2,a_L,a_T,a_B,a_P,a_5$ for the fractions covered among singletons, pairs, lines, other triples, affine bases, planes, and plane-plus-point sets on the seven points. By the ten possibilities for size and line count, or by direct enumeration in \texttt{missing.py},
\[
 9a_1-54a_2+27a_L+108a_T-131a_B+
 96(a_5-3a_P/8)\ \ge\ 19\,1_{\{k=7\}} .
\]
The expectation of the left side is $1269/4096$, as required. Further progress beyond (1) by this route requires information about the quantum measurement or an argument combining different boxes. We use both of these ideas below.

# A single drop outside the mixed family

**Theorem 5.** Formula (2) gives the minimum also when the only drop is at
\[
                 r=d/2\ \pm\ 2^j,\qquad 0\le j\le n-3 .
 \tag{11}
\]
Either of the two amplitudes can have arbitrary size consistent with order and normalization. In particular the lower amplitude may vanish. The case $j=n-2$ already follows from Theorem 1.

**Theorem 6.** For every list in Theorem 1 or 5, the minimizing states are precisely the images of the sorted paired state under local Cliffords, allowing a common phase.

For example (11) includes rank nine in dimension sixteen. With equal positive amplitudes on that rank and all others zero, the maximum purity is $4209/9^4$. In this case the two marginal tests alone give the larger bound $4293/9^4$. Theorem 5 uses an extra constraint on one plane, then combines the contributions of different numbers of hits.

We first reduce to a positive amplitude matrix $N=U\operatorname{diag}(\mu)U^*$ as in [1, Lemma 1]. Indeed, if $A=U\operatorname{diag}(\mu)W^*$, the Cauchy–Schwarz argument of Section 2 applied to (4) gives
\[
 P(\operatorname{vec} A)^2\le
 P(\operatorname{vec} N)P(\operatorname{vec}(W\operatorname{diag}(\mu)W^*)).
 \tag{12}
\]
Here vectorization means the state with the given entries as amplitudes. Purity is extended homogeneously to unnormalized states. Thus each positive matrix on the right must be optimal at equality in a sharp positive-matrix bound.

For a rank $r$ projection $E$ put $x=r/d$. Measure membership in $E$ at even vertices of $\Theta$ and in $\overline E$ at odd vertices. This means a two-outcome orthogonal measurement at each vertex. If $k$ is the number of hits, (4) gives
\[
 d^{-4}P(\operatorname{vec}(aI+bE))
   =\sum_{j=0}^8 a^{8-j} b^j\,\mathbb E\binom{k}{j}
       \quad(a,b\ge0).
 \tag{13}
\]
For every plane, its all-hit probability is
\[
                \gamma(E)=d^{-4}\sum_R \operatorname{tr}(ER)^4 .
 \tag{14}
\]
In fact the plane density is $d^{-4}\sum_R R^{\otimes4}$. Its nonzero entries are $d^{-3}$ between tuples of sum zero differing by a common translation. This follows by tracing the other plane, or by summing the Pauli characters. There are an even number of odd vertices on a plane, so conjugating the indicated projections does not alter the product of the four traces.

We use standard elementary facts about the Pauli operators. A stabilizer code is a nonzero common eigenspace of commuting Paulis. Its unsigned checks are the Pauli labels acting by scalars on it. A Clifford unitary permutes Paulis up to phases. Commuting checks can be turned into coordinate $Z$ checks by a Clifford. To see this, single-qubit Hadamard and phase gates turn one nonidentity check into a product of $Z$'s, and controlled additions and swaps turn this into $Z$ on one bit. Remove that factor from all other commuting generators by multiplication and iterate. Sign choices are adjusted by flips. Conversely any affine change of binary coordinate labels is Clifford, by elementary elimination. A code of dimension $s$ has $d/s$ unsigned checks, and its projection is the average of its checks with the signs chosen to act by $+1$.

We may use these coordinate changes on $E$ without changing any of the hit probabilities. Indeed $\Theta$ is invariant under applying these gates on every even vertex and their conjugates on every odd vertex. Affine relabelings preserve the sum. For a phase gate the difference of the counts of ones on the even and odd planes is divisible by four for each affine bit word. A Hadamard on one bit takes the normalized sum over the affine bit words to itself by character orthogonality. This binary linear space has dimension four and is its own orthogonal complement, since the overlap of two affine bit words is even.

# A sharp fourth moment on one plane

For any nonzero projection $E$, write $q_R=\operatorname{tr}(ER)/r$. These numbers are real, $|q_R|\le1$, and $\sum_R q_R^2=1/x$ by Parseval. Thus $\gamma(E)\le x^3$. Equality is equivalent to $E$ being a stabilizer code projection. Indeed every nonzero $q_R$ must then have modulus one, so the associated Pauli acts as a scalar on the range. Such Paulis commute. Their labels form a subgroup of size $1/x$, and the dimension formula just proved gives equality with its common eigenspace. The converse follows from the signed average.

**Lemma 2.** For $3/8\le x<1/2$ put $\delta=1/x-2$. Then
\[
       \sum_R q_R^4\ \le\ 2+\delta^3/4 .
 \tag{15}
\]
Equality requires the range of $E$ to lie in one Pauli half-space and its complement within that half-space to be a stabilizer code there. These conditions suffice.

Suppose that the left side reaches or exceeds the right side. Put $t=\max_{R\ne I}|q_R|$. Then
\[
 t^2\ge(1+\delta^3/4)/(1+\delta)>16/25
 \qquad(0<\delta\le2/3).
\]
For the last inequality the ratio decreases to $29/45$ on this interval, as differentiation shows. Fix a maximizing Pauli, with the sign giving expectation $t$. A different nonidentity Pauli either anticommutes with it, giving squared expectation at most $1-t^2$ by squaring a real linear combination, or commutes with it. In the latter case choose both signs to be positive in expectation. Their sum has eigenvalue $2$ on $d/4$ dimensions and all remaining eigenvalues nonpositive. Hence the other absolute expectation is at most $1+\delta/2-t$. It follows that
\[
 \sum_{R\ne I}q_R^4\le
 t^4+(1+\delta-t^2)\max\{1-t^2,(1+\delta/2-t)^2\}.            \tag{16}
\]
Each branch is strictly convex on $4/5\le t\le1$. The second derivatives are $24t^2-2\delta-4$ and $6t(\delta+2)-\delta^2/2$. At $4/5$ both branches are strictly below $1+\delta^3/4$, since their differences from this bound are
\[
 -(625\delta^3-900\delta+1152)/2500,\qquad
 (145\delta^2+56\delta-288)/500 .
\]
At one the larger branch equals the bound. Thus $t=1$.

In the corresponding half-space of dimension $m=d/2$, let $F$ be the complementary projection of rank $m-r$. The Paulis preserving the half-space restrict to two copies of the smaller Paulis up to signs, and the others have zero trace against $E$. For the nonidentity labels in the smaller register the traces against $E$ and $F$ are opposite. Consequently
\[
 \sum_R q_R^4
 =2+2r^{-4}\sum_{S\ne I}\operatorname{tr}(FS)^4
 \le 2+2r^{-4}\big(m(m-r)^3-(m-r)^4\big)
 =2+\delta^3/4.
\]
Equality is precisely the code condition by the elementary bound on $F$. This proves the lemma.

For the minus sign in (11) both conditions hold at the coordinate prefix. They characterize it up to Clifford conjugation, since the small code can be placed at the end of the chosen half-space. For the plus sign apply the lemma to $I-E$. The fourth powers at nonidentity labels agree with those for $E$, and the identity term is fixed. Thus for both signs $\gamma$ is maximized exactly on the Clifford orbit of the prefix projection.

# Counting six, seven and eight hits

Write $C_j=\mathbb E\binom{k}{j}$. The terms through order three of (13) are fixed. Also
\[
 C_4=56x^4+14\gamma(E),\qquad C_5=56x\gamma(E).
\]
For an exact hit cell of type $(k,p)$ from Section 5 define
\[
 v(k,p)=\left(\frac k8,\frac{\binom k2}{28},\frac{\binom k3}{56},
      \frac{\binom k4-p}{56},\frac{p(k-4)}{56},\frac p{14}\right).
\]
Its expectation is $(x,x^2,x^3,x^4,x\gamma,\gamma)$ by the two marginal tests. The table lists vectors $w$ and denominators $l$ for which $v\cdot w\ge l\binom{k}{j}$ on all ten types.
\[
\begin{array}{cc|rrrrrr|r}
 \text{group}&j&\multicolumn{6}{c|}{w}&l\\ \hline
 A&6&0&0&42&-112&196&-42&3\\
 &7&0&0&24&-56&80&-24&3\\
 &8&0&0&3&-7&10&-3&3\\ \hline
 B&6&14&-98&294&-336&308&-98&3\\
 &7&4&-28&84&-88&64&-28&1\\
 &8&1&-7&21&-21&14&-7&1\\ \hline
 C&6&28&-196&588&-728&756&-196&9\\
 &7&16&-112&336&-392&336&-112&9\\
 &8&2&-14&42&-49&42&-14&9
\end{array}                                                     \tag{17}
\]
The excluded indices, where the inequalities are strict, are respectively $\{3,4,8\}$, $\{1,4,6\}$ and $\{1,4,8\}$ for the three groups, using the zero-based list of Section 5. This can be checked by substitution. The programs \texttt{density.py} and \texttt{secondary.py} check the table by counting and by independent elimination.

For the plus sign the coordinate event includes an entire half of the labels and a small affine subspace of the other half. If the highest bit is constant, the hit set is empty or an affine subspace. If it varies, there is one plane of hits and zero, one, two or four additional hits. Thus the three comparisons in group $A$ are equalities in the coordinate law. The coefficients of $\gamma$ in their expectations are positive. Lemma 2 gives the desired upper bounds for $C_6,C_7,C_8$, and equality in $C_8$ requires equality in the plane bound.

The minus sign gives the complementary patterns by a translation of the labels. Group $B$ is tight for those patterns. For $x=3/8$, a seven-point hit set is impossible as shown in Section 7. Therefore group $C$ is also tight, with positive coefficients of $\gamma$ in all three rows, completing this case.

For the remaining minus cases $7/16\le x<1/2$. The first two rows of group $B$ give nonnegative coefficients, proving the bounds on $C_6,C_7$. The last coefficient is negative. This leaves $C_8$, the flat spectrum calculation. Once it is bounded, (13) gives the claimed comparison for every pair of amplitudes. For $a,b>0$, equality then requires the sharp plane moment because of the term $C_4$.

# A smaller register for the flat spectrum

Set $m=d/2$, $u=1-r/m$, so $0<u\le1/8$ and $mu=2^j$. Let $E$ have rank $r$ and suppose $P(\operatorname{vec}E)$ is at least the coordinate value. The argument below strengthens a method of Yu [3, Rounds 4 and 5] that projects onto a product of stabilizer codes and compares the gain from restoring amplitudes with the cost of discarding other components. We locate the code using (17) and use conditional moments up to order three in the comparison.

By the coordinate recurrence (10), $C_8\ge H(u)/16$. Taking expectations in the last row of group $C$ in (17) gives
\[
 9 C_8\le 2x-14x^2+42x^3-49x^4+14(3x-1)\gamma(E).
\]
Since $x=(1-u)/2$, this forces
\[
 \sum_{R\ne I} q_R^4
 \ge\frac{1-8u+24u^2-24u^3-3u^4}{(1-u)^3(1-3u)}
 >\frac{25}{32}.
 \tag{18}
\]
For the strict inequality, subtract $25/32$ and multiply by $32\cdot4096(1-u)^3(1-3u)$. In $y=1-8u$ the result is $37+7484y+16494y^2+4828y^3-171y^4$, positive for $0\le y\le1$.

We have $\delta\le2/7$. Thus $t^2>(25/32)(7/9)>9/16$. In (16) we can replace $1+\delta$ and $1+\delta/2$ by $9/7$ and $8/7$ respectively. Both resulting branches are convex on $[3/4,91/100]$ and strictly below $25/32$ at the endpoints. Hence $t>91/100$.

By Clifford conjugation put this Pauli with its chosen sign at $Z$ on one bit. Put $\rho=(1-t)/2<9/200$. Write the normalized state $\operatorname{vec}E/\sqrt r$ in its four blocks on that bit of each party. Denote by $D$ the upper left $m\times m$ block of $E$ before normalization. Both marginal probabilities for bit one are $\rho$, since the two reduced matrices are $E/r$ and $\overline E/r$. Write $w$ for the probability of $11$, so the three probabilities outside $00$ are $\rho-w,\rho-w,w$.

We bound the purity contribution of all cube words of these two bits other than the constant $00$ word. For any fixed word the residual sum has modulus at most the product of the eight corresponding block norms. Indeed take absolute values and apply Cauchy–Schwarz across an affine basis and its complement, each of which parametrizes every residual cube. Then the two sums of squares factor. There are three possibilities.

* A two-point image containing $00$ has 14 patterns for each other symbol, with four occurrences of each. The bound is $14(2(\rho-w)^2+w^2)\le28\rho^2$.
* A surjective map has 168 patterns, since the two linear parts are independent and there are four translations. Its total is at most $168(\rho-w)^2 w\le168\cdot4\rho^3/27$.
* Words avoiding $00$ together give the purity of the vector with the $00$ component erased. This is at most $(2\rho)^4$ by the same Cauchy–Schwarz bound on the full cube.

The resulting estimate is
\[
 P(\operatorname{vec}E/\sqrt r)\le P(\operatorname{vec}D/\sqrt r)+30\rho^2.
 \tag{19}
\]

We next recover more than this possible loss when $\rho>0$. The block $D$ is a positive contraction of rank at most $r$ with trace $r(1-\rho)$. Keep its eigenbasis fixed and increase the leading $r$ eigenvalues linearly to one over time $0\le s\le1$, obtaining a rank $r$ projection $D_1$ at the end. The other entries stay zero. The average deficit from one over all $m$ eigenvalues is
\[
 \beta(s)=u+(1-u)(1-s)\rho.
\]
By (4), the unnormalized purity of this path is $m^4$ times an expectation of a product of eight eigenvalues against a fixed law passing the two tests. Differentiate in one position and condition on its label. In the other seven positions the expected deficit at each is $\beta$, and the expectation of every pair product is $\beta^2$. Of the 35 triples, 28 have product expectation $\beta^3$. The other seven complete a plane with the conditioned position and have product expectation at most $\beta^2$ since each deficit lies in $[0,1]$.

The first three inclusion-exclusion terms after the constant give the lower bound
\[
          B(\beta)=1-7\beta+14\beta^2-28\beta^3
\]
for the remaining product in expectation. This truncated inequality applies to numbers in $[0,1]$ by taking them as probabilities of auxiliary independent events. Here $\beta<1/6$ and its time average is at most $1/8+(7/8)(9/400)<29/200$. On this interval $B$ is decreasing and convex. Its time average therefore exceeds $B(29/200)>19/100$. The differentiated eigenvalue has mean derivative $r\rho/m$. Summing the eight derivative terms and dividing by $r^4$ gives, if $\rho>0$,
\[
 P(\operatorname{vec}D_1/\sqrt r)-P(\operatorname{vec}D/\sqrt r)
 \ >\ 8(m/r)^3(19/100)\rho\ >\ 30\rho^2.
\]
Theorem 1 in dimension $m$ applies to $D_1$ since $m-r=2^j$. Its coordinate value is unchanged by padding to $d$, as seen from (2). This contradicts (19) and the initial lower bound. Thus $\rho=0$. The projection lies entirely in the chosen half-space and Theorem 1 proves optimality there. This completes Theorem 5. Equality for this flat case reduces to equality in Theorem 1 on the smaller register.

# Compatible subspaces at equality

We prove Theorem 6. Consider an optimal positive matrix $N$ for the mixed class. For each drop $r$ let $T_r$ project onto its leading $r$ modes. In the nonnegative expansion into spectral projections in Section 2, every box with ranks chosen from the drops must attain its individual bound. This holds even when $N$ is singular because each of the chosen differences of successive amplitudes is strictly positive.

For $r\le d/2$ write $A=T_r$. The all-$A$ box attains $(r/d)^4$. Its probability is bounded by the probability of four hits on a plane and one further hit, namely $(r/d)\gamma(A)$. The elementary plane bound is thus tight, so $A$ projects onto a stabilizer code.

For $r>d/2$ let $Y=I-T_r$ have rank $s=d-r$. Write $x=r/d\ge3/4$. In the all-$T_r$ box, equality forces the failure set to be empty, a singleton, a pair, a plane or all eight points. To verify this, use the vector $v$ of Section 10. For every cell
\[
 (9x-6,19-27x,27x-15,-6,9,-9x)\cdot v(k,p)
 \ \ge\ 1_{\{k=8\}} .
 \tag{20}
\]
The left side has expectation $U_5(x)$, and the inequality is strict outside the stated patterns. These facts follow by substitution on the ten types. The slack is affine in $x$, so checking $3/4$ and $1$ suffices. Consequently any triple of failures forces the fourth failure in its plane. The elementary plane bound is tight for $Y$, making it a code projection too.

Within each of the two families of small codes the ranges are nested, hence so are the unsigned checks in reverse order. To compare the families, choose any $A$ of rank $r_0$ and $Y$ of rank $s$. These ranges are orthogonal. Decode $Y$ by a Clifford to the zero outcome on some leading bits, with $h=d/s\ge4$ possible outcomes, called syndromes. Each syndrome space has dimension $s$. Consider the box asking for $A$ at two vertices and $I-Y$ at the other six. Matrices at odd vertices are conjugated as before.

The last six matrices are diagonal, and agreement of two affine maps on those six points forces equality everywhere. Only diagonal entries of $A$ remain. Let $a_z$ be their sum in syndrome $z$, so $a_0=0$, $0\le a_z\le s$ and $\sum a_z=r_0$. With the two active syndromes fixed to nonzero $z,z'$, the number of syndrome completions avoiding zero elsewhere is
\[
 L_0=h^2-3h+3 \quad(z=z'),\qquad
 L_1=h^2-6h+12\quad(z\ne z').
\]
Indeed, in the equal case choose the two other free nonzero labels $b,c$ with $b+c\ne z$. In the unequal case pass to the quotient by the difference $z+z'$. Each of the three remaining parallel pairs must avoid the zero coset. The equal-case formula applies to $h/2$ with four lifts of the free labels. The remaining low bits give $s^2$ choices because the fixed pair extends to an affine basis. Thus the box probability is
\[
      \frac{s^2}{d^4}\left(L_1 r_0^2+(L_0-L_1)\sum_z a_z^2\right).
 \tag{21}
\]
Since $L_0>L_1$, attaining the coordinate value requires maximal $\sum_z a_z^2$. The coordinate codes do attain this maximum. If $r_0\le s$ they concentrate in one syndrome. If $r_0\ge s$ they fill $r_0/s$ whole syndromes. These descriptions remain valid after moving the final $s$ coordinate labels to syndrome zero by translation.

In the former case the range of $A$ lies in one syndrome, since diagonal zeros of a positive matrix have zero rows. Thus all checks of $Y$ are checks of $A$ up to signs. In the latter case each syndrome has trace $0$ or $s$ against $A$. Hence $A$ is a sum of full syndrome projections. Its Pauli expansion uses only checks of $Y$, so every check of $A$ belongs to the unsigned checks of $Y$. This proves nesting across the two families.

It follows that all the codes can be made coordinate subspaces by one Clifford. More precisely, in a common stabilizer basis they are affine sets with directions forming a single chain. Translate a point in the smallest leading code to zero. The leading codes are now linear, and the terminal codes are translates by a single vector $w$ from the smallest terminal code. Disjointness places $w$ outside the largest direction. Choose a linear map taking the chain to the standard low-bit subspaces and $w$ to the all-ones word, by extending adapted bases. When only one family occurs, placing its common point at zero or at the all-ones word suffices. When neither occurs, $N$ is scalar. Thus an optimal $N$ is Clifford conjugate to its decreasing diagonal.

The same conclusion holds for Theorem 5. When equality required (15), Section 9 gives the conclusion directly. In the remaining flat case Section 11 first restricts the projection to a Pauli half-space. Apply what was just proved there, extending its Clifford by the identity on the extra bit.

# The other Schmidt vectors

By (12) the first reduced density of an optimal state is therefore Clifford conjugate to the sorted diagonal of squared amplitudes. After this change of basis, write the state as
\[
             \sum_{i\in S}\mu_i|i\rangle v_i,\qquad S=[0,r),
\]
where $r$ is the number of positive amplitudes and the $v_i$ are orthonormal. The equality criterion for the opposite frame is due to Yu [3, Round 6, Section 2]. We give the argument to specify the treatment of repeated and zero entries.

Expanding the first register's Pauli sum by Walsh orthogonality, each shift $h$ and tuple $i_1+\cdots+i_4=0$ with all $i_j,i_j+h\in S$ contributes the positive weight $\prod_j\mu_{i_j}\mu_{i_j+h}$ times
\[
 d^{-1}\sum_R\prod_{j=1}^4\langle v_{i_j+h}|R|v_{i_j}\rangle .
\]
The factor has modulus at most one by Cauchy–Schwarz on two entries, the operator norm on the others and Pauli Parseval. The sum of the weights is the coordinate value by the cube expansion. Thus each factor equals one. Taking $h=0$ and four equal labels gives a stabilizer state by the equality condition preceding Lemma 2. Taking two pairs of labels shows that all unsigned check sets coincide, since the average product of their two squared expectations must be one. A common Clifford therefore gives $v_i=e^{i\theta_i}|f(i)\rangle$ with $f$ injective.

By (4) every cube of occupied labels must now map to an affine cube, and its alternating phase must be one. Indeed the second cube is forced by the first and every weight is positive. Repeating a face gives preservation of parallelograms. Since the initial segment is closed under clearing bits, applying this to $0,e_j,x+e_j,x$ for each set bit $j$ gives $f(x)=f(0)+Lx$. On the smallest coordinate space containing $S$, each unit vector occurs and $L$ is injective because $S$ occupies more than half the space, so every vector is a difference of two members. This also includes the one-point case on the zero-dimensional space. The affine map extends by basis completion.

Finally three equal directions at zero imply $e^{i(\theta_x-\theta_0)}=i^{t(x)}$ for some $t(x)$ modulo four. Directions $e_j,e_k,e_j$ force every available pair coefficient of $t$ to be even. Every third mixed difference on a coordinate subcube in $S$ vanishes modulo four. Applying Boolean inclusion and exclusion on all subcubes below each $x\in S$ therefore gives
\[
       t(x)=\sum_j l_j x_j+2\sum_{j<k}q_{jk} x_jx_k\pmod4.
\]
Missing pairs can be assigned coefficient zero. Phase and controlled-$Z$ gates implement this extension. Undoing the two Clifford changes proves the necessity in Theorem 6. The converse follows since Clifford operations preserve the Pauli sum. This concerns the states themselves. There is no constraint on a chosen action on unused Schmidt columns.

The proofs address the stated classes. Conjecture 1 of [1] for unrestricted spectra and arbitrary qubit cuts remains open here.

# References

[1] P. Sierant. *Spectral geometry of nonlocal stabilizer entropy*. [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2), 2026. Conjecture 1 and Theorem 1.

[2] LionSR. *CB optimality for the nonlocal stabilizer Rényi entropy*. [QICLean research note](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic.md) and [mixed linear programs](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic_mixed_lp.py), revision \texttt{4f290e52}, consulted 29 December 2026.

[3] Y. Yu. *Computational-basis optimality for nonlocal stabilizer Rényi entropy on three qubits per party*. [Zenodo, 29 November 2026](https://doi.org/10.5281/zenodo.24658459). Supplementary notes, Rounds 4–6. The full three-qubit result there includes the $d=8$ instance of (11).
