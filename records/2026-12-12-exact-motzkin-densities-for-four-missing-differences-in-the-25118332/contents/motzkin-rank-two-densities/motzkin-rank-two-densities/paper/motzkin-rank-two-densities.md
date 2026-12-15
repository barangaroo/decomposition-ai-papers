---
title: "Exact Motzkin densities for four missing differences in $\\mathbb{Z}^2$: the set $\\{(1,0), (0,1), (a,a), (a,-a)\\}$ gives $a/(2a+2)$, every generating set in $[-3,3]^2$ attains the character bound (computer-assisted), and odd dilations of rank-two relation lattices"
title-meta: "Exact Motzkin densities for four missing differences in ℤ²: the set {(1,0), (0,1), (a,a), (a,−a)} gives a/(2a+2), every generating set in [−3,3]² attains the character bound (computer-assisted), and odd dilations of rank-two relation lattices"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "12 December 2026 · doi:10.5281/zenodo.25118332 · Preprint, not peer reviewed"
geometry: margin=2.5cm
fontsize: 11pt
monofont: Menlo
monofontoptions: Scale=0.8
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \setlength{\emergencystretch}{3em}
---

# Abstract

For every integer $a \ge 1$, the maximal upper density of a set $A \subset \mathbb{Z}^2$ with no two elements differing by $\pm(1,0)$, $\pm(0,1)$, $\pm(a,a)$ or $\pm(a,-a)$ is $a/(2a+2)$ (Theorem 1); for $a = 1$ this is the familiar value $1/4$ for the king graph. The upper bound comes from an injection of any admissible selection on $2a(a+1)$ points into the $a^2$ unit squares of an $a \times a$ grid. More generally we consider $\mathbb{Z}^r/L$ with $L$ a lattice of rank two and the images of the unit vectors as forbidden differences, as in Candela, Chamizo and Córdoba (arXiv:2408.09301v4). We prove a comparison inequality that bounds the Motzkin density of $L$ by that of a problem with two or three generators, where the density equals the character bound $\kappa$ by known results, and we show that two integer directions determine $\kappa$. As consequences: an exact formula for a two-parameter family of relation lattices (Theorem 3); for every rank-two relation matrix $M$ with an odd relation and a slack condition, the density of $gM$ (the relation lattice multiplied by an odd integer $g$) equals $\kappa(gM) = (1 - \rho/g)/2$ for every sufficiently large odd $g$, with an explicit cutoff (Theorem 6); and equality for every odd $g$ when a determining pair of directions has determinant two (Theorem 7). A comparison map need not be additive: nested floor functions give further certificates (Theorem 9), a finite search decides when three signed words suffice (Proposition 10), and under explicit hypotheses no comparison from a source with at most three generators is sharp unless a determinant $D$ divides $g$ (Proposition 11, a limit of the method). Computationally, for each of the 1,437 classes of generating sets of four vectors in $[-3,3]^2$, the density equals $\kappa$ (Computational result 12, by weighted windows), and for 1,424 of them $\delta(gM) = (1 - \rho/g)/2$ for every odd $g$ (Computational result 13); four classes have one undecided value of $g$ each, and nine are decided at $g = 1$ and at the odd multiples of their $D$ (none for the two classes with $D = 10$). Finally, in connection with Question 4.7 of the same paper, we show that whenever the density equals $\kappa$ (any relation rank), an optimal set lies in one parity class of the representatives for a suitable complement and an adapted basis (Theorem 8). The theorems are proved on paper; the computational results are replayed in exact arithmetic. Preprint, not peer reviewed.

# 1. Introduction and prior work

## 1.1 Setting

Let $L \subset \mathbb{Z}^r$ be a lattice, $\Gamma = \mathbb{Z}^r/L$, and $B_L$ the image of the standard basis. The Motzkin density $\delta(L) = \operatorname{Md}_\Gamma(B_L)$ is the supremum of the upper densities, along a tiling Følner sequence, of sets $A \subset \Gamma$ with $(A - A) \cap B_L = \emptyset$ [CCC, (2.4), (2.5), Lemma 2.2]. By [CCC, Theorem 2.5] these numbers are exactly the Motzkin densities $\operatorname{Md}_G(D)$ of finite sets $D$ of missing differences in compact abelian groups. Every character gives a lower bound: with $\kappa(L) = \sup_\chi \min_i \|\chi(e_i)\|$ over characters $\chi$ of $\Gamma$ ($\|\cdot\|$ the distance to the nearest integer), $\delta(L) \ge \kappa(L)$ [P120, Lemma 2.1].

We write $L$ through a relation matrix $M \in \mathbb{Z}^{d \times r}$ whose rows form a basis of $L$; its columns $m_1, \dots, m_r \in \mathbb{Z}^d$ are the images of the unit vectors in coordinates of the dual. When $D = \{t_1, \dots, t_r\} \subset \mathbb{Z}^k$ generates $\mathbb{Z}^k$, the problem in $\mathbb{Z}^k$ with forbidden differences $\pm D$ is $\delta(L)$ for the relation lattice $L = \{n \in \mathbb{Z}^r : \sum n_i t_i = 0\}$, of rank $r - k$. Four difference vectors in the plane give relation rank two.

## 1.2 Prior work

When $L$ has rank one, [CCC, Theorem 4.1] gives $\delta = \lfloor k/2\rfloor/k$, which equals $\kappa$. Equality $\delta = \kappa$ also holds for two differences in every compact abelian group (Davis and GPT-6.2 Astra [DA2], unrefereed; it contains [P120, Proposition 3]), and for three differences generating an infinite subgroup [P120, Theorem 1], building on the proof of Haralambis's three-difference conjecture by Davis and GPT-6.2 Astra [DA3], unrefereed. It can fail for three differences generating a finite group [P120, Proposition 4]. For four or more differences we know of no general formula. Four differences in $\mathbb{Z}^2$ are the simplest case of relation rank two in an infinite group.

The same Cayley graphs, described by an integer matrix of relations (a *Heuberger matrix*), are studied for their chromatic numbers by Cervantes and Krebs [CK1, CK2] and Krebs and Leyva [KL], who in particular determine the chromatic number for all matrices of rank at most two [KL]. Cervantes and Krebs bound chromatic numbers through graph homomorphisms obtained by combining rows of the matrix [CK1]; our Theorem 4 uses homomorphisms in a related way for independence densities, and is an instance of the no-homomorphism lemma of Albertson and Collins [AC]. A chromatic number $\chi$ gives only the lower bound $\delta \ge 1/\chi$, and we found no density results in these papers (we read their abstracts). For $a = 1$, Theorem 1 is the independence ratio $1/4$ of the king graph, which follows from partitioning $\mathbb{Z}^2$ into $2 \times 2$ blocks. We found no earlier statement of Theorem 1 for $a \ge 2$, of Theorems 3, 6, 7 and 9, of Propositions 10 and 11, or of the computations in Section 2.6. Searched on 12 December 2026: arXiv, OpenAlex (including works citing [CCC] and later works of its authors), Zenodo, GitHub (including the repository of [DA2], [DA3]) and the web, for the label and for the objects in words (sets avoiding given differences in $\mathbb{Z}^2$, independence ratio and fractional chromatic number of Cayley and distance graphs on $\mathbb{Z}^2$, Heuberger matrices, generalizations of the king graph, Motzkin density of four differences). OpenAlex rate-limited some of the queries for works citing [CCC] and [CK1], so that part of the search is incomplete. The dated logs are in the archive. This is not a claim of priority.

# 2. Results

## 2.1 The diamond family and a window lemma

**Theorem 1.** For every integer $a \ge 1$ and $D_a = \{(1,0), (0,1), (a,a), (a,-a)\}$, the maximal upper density of $A \subset \mathbb{Z}^2$ with $(A - A) \cap \pm D_a = \emptyset$ is $a/(2a+2)$. It is attained by the periodic set $\{(x,y) : (ax + (a+1)y) \bmod (2a+2) < a\}$.

**Lemma 2 (window lemma).** Let $\Gamma$ be a finitely generated abelian group, $E \subset \Gamma$ finite, and $F$ a finite multiset in $\Gamma$ with positive integer weights of total $W$. If every $E$-avoiding set $A$ satisfies $\sum_{x \in F} w_x \mathbf{1}_A(x) \le K$, then every $E$-avoiding set has upper density at most $K/W$ along every Følner sequence.

## 2.2 Rectangles

**Theorem 3.** Let $L \subset \mathbb{Z}^4$ have the basis $(A, A, p, 0)$, $(B, -B, 0, q)$ with $A, B \ge 1$ and $p, q \ge 1$ odd. Then $\delta(L) = \kappa(L) = (1 - \rho)/2$ with
$$\rho = \max\Big\{\frac{1}{2A + p},\ \frac{1}{2B + q},\ \frac{A + B}{2AB + Bp + Aq}\Big\}.$$

Theorem 1 is the case $A = B = a$, $p = q = 1$ after eliminating the last two coordinates: the third term $2a/(2a^2 + 2a) = 1/(a+1)$ is the largest and gives $a/(2a+2)$.

## 2.3 Rank two: comparison, two directions, odd dilations

Let $M \in \mathbb{Z}^{2 \times r}$ have rank two, with columns $m_i$, and suppose some relation has odd coordinate sum (otherwise parity descends and $\delta = 1/2$). Let $\sigma = M\mathbf{1}$ be the vector of row sums, $N_M(z) = \sum_i |m_i \cdot z|$ for $z \in \mathbb{Z}^2$, and
$$\rho(M) = \min\{\|c\|_\infty : c \in \mathbb{R}^r,\ Mc \in \sigma + 2\mathbb{Z}^2\} = \min_{w \in \sigma + 2\mathbb{Z}^2}\ \max_{z \ne 0} \frac{|w \cdot z|}{N_M(z)}.$$
Then $\kappa(M) = (1 - \rho(M))/2$ (Section 4.1). If some unit vector lies in $L$ (a zero step in $\Gamma$), only the empty set is admissible and $\delta = \kappa = 0$; we exclude this.

**Theorem 4 (comparison).** Let $B \in \mathbb{Z}^{2 \times k}$ have rank two, and let $F : \mathbb{Z}^k \to \mathbb{Z}^r$ send every unit step to a signed unit step and satisfy $F(\xi + B^\top \eta) = F(\xi) + M^\top \eta$ for all $\xi \in \mathbb{Z}^k$, $\eta \in \mathbb{Z}^2$ ($F$ need not be additive). Then $\kappa(M) \le \delta(M) \le \delta(B)$. For $k \in \{2, 3\}$, $\delta(B) = \kappa(B)$, so $\kappa(B) = \kappa(M)$ implies $\delta(M) = \kappa(M)$. Such an $F$ exists (*signed words*) whenever $m_i = \sum_{j=1}^k a_{ij} b_j$ with $b_j \in \mathbb{Z}^2$, $a_{ij} \in \mathbb{Z}$, and $B$ has columns $n_j b_j$ with integers $n_j \ge \sum_i |a_{ij}|$, $n_j \equiv \sum_i |a_{ij}| \pmod 2$.

**Lemma 5 (two directions).** The minimum defining $\rho(M)$ is unchanged if $z$ is restricted to some two linearly independent primitive vectors $u, v$ chosen among the normals of the column directions. We call such $u, v$ a *determining pair*.

For a positive odd integer $g$, $gM$ is the relation matrix with all entries multiplied by $g$: the quotient is $\mathbb{Z}^r/(gL)$, which is not the same as scaling the forbidden differences. Then $\rho(gM) = \rho(M)/g$, and for even $g$ parity descends and $\delta(gM) = 1/2$.

**Theorem 6 (odd dilations).** Let $u, v$ be a determining pair, $U = N_M(u)$, $V = N_M(v)$, $\rho = \rho(M)$, and let $T$ be the least integer $\ge \rho V$ with $T \equiv \sigma \cdot v \pmod 2$. If $T > \rho V$, then for every odd $g \ge G$, where $G$ is the least odd integer $\ge \rho r D(D-1)/(T - \rho V)$ and $D = |\det(u, v)|$,
$$\delta(gM) = \kappa(gM) = \frac{1 - \rho/g}{2}.$$
For all odd $g$, without the slack hypothesis, $0 \le \delta(gM) - \kappa(gM) \le \rho C/(2g(gV + C))$ with $C = rD(D-1)$. If $D \mid g$, equality holds without the slack hypothesis.

**Theorem 7 (determinant two).** If some determining pair $u, v$ has $|\det(u, v)| = 2$, then $\delta(gM) = \kappa(gM)$ for every positive odd $g$.

## 2.4 Parity classes

**Theorem 8 (parity).** Let $L \subset \mathbb{Z}^r$ be a lattice of rank $d \ge 1$ some element of which has odd coordinate sum.

(a) If $d < r$ (so $\Gamma$ is infinite), there are a complement $S$ and a basis of $L \oplus S$ for which every representative in $W_S$ [CCC, (4.4)] has even coordinate sum. Then the parity restriction of [CCC, Question 4.7] excludes nothing, and the question becomes whether an optimal set exists at all; along any tiling Følner sequence it does.

(b) If $\delta(L) = \kappa(L)$ ($\Gamma$ finite or infinite), then for some complement $S$ and a basis formed by a basis of $L$ followed by a basis of $S$, an optimal set is contained in one parity class of $W_S$ and is periodic.

Part (a) is a remark about the conventions of Question 4.7 rather than about densities: with a freely chosen basis of $L \oplus S$ the parity restriction can be made vacuous. Part (b) keeps the bases of $L$ and $S$ separate.

## 2.5 Nested floors, a finite test, and limits of the comparison

For a positive odd $g$ write $\tau = \rho(M)/g$, so $\kappa(gM) = (1 - \tau)/2$. Call a comparison *sharp* if it is a map as in Theorem 4 from a source $B$ with $\delta(B) \le \kappa(gM)$; it then forces $\delta(gM) = \kappa(gM)$.

**Theorem 9 (nested floors).** Change the row basis of $gM$ by a unimodular matrix so that its rows are $X, Y \in \mathbb{Z}^r$, and change the signs of columns so that $X_i \ge 0$ (neither change affects $\delta$ or $\kappa$). Suppose exactly three entries of $X$ are positive; label them $1, 2, 3$ and call the other coordinates inactive. Let $a, c, e \ge 1$ and $b, d, k, l$ be integers with
$$a + c = X_1 + X_2 + X_3, \qquad b + d + k + l = Y_1 + Y_2 + Y_3, \qquad e = |k| + |l| + \sum_{i \text{ inactive}} |Y_i|,$$
$X_1 \le a$, and let $r, \alpha, \beta \in [0, 1]$ be rationals with
$$\frac{b X_1}{a} + r k = Y_1, \qquad \alpha(a - X_1) + \beta c = X_2, \qquad \alpha(b + k - Y_1) + \beta(d + l) = Y_2.$$
Let $B$ have rows $(a, c, 0)$ and $(b, d, e)$. Then there is a map $F : \mathbb{Z}^3 \to \mathbb{Z}^r$ satisfying the hypotheses of Theorem 4 for the pair $(B, gM)$, built from two nested floor functions (Section 4.7). If moreover $T_* \ge \tau(|ad - bc| + ae)$, where $T_*$ is the least value of $|aj - bi|$ over integers $i \equiv a + c$, $j \equiv b + d + e \pmod 2$ with $|i| < \tau(a + c)$, then $\delta(gM) = \kappa(gM)$.

**Proposition 10 (a finite test for three signed words).** Suppose the minimum defining $\rho(M)$ is attained at a point lying on exactly one edge of $\rho M[-1,1]^r$. Then whether some signed-word decomposition of $gM$ along at most three integer directions gives $\rho(B) = \tau$ is decided by a finite search, given in Section 4.8, with no numerical cutoff.

**Proposition 11 (limits of the comparison).** Let $g$ be a positive odd integer and assume: (1) every nonzero vector of the lattice $gL$ has $\ell^1$ norm greater than $4$; (2) the coset $\sigma + 2\mathbb{Z}^2$ meets the relative interiors of two nonparallel edges of the polygon $\rho M[-1,1]^r$, with primitive normals $u, v$, and $D = |\det(u, v)|$; (3) among the pairs $(u \cdot m_i, v \cdot m_i)$ exactly two have both entries nonzero, one with equal and one with opposite signs, and their first entries are coprime to $D$. Then a sharp comparison from a source $B \in \mathbb{Z}^{2 \times k}$ of rank two with $k \le 3$, by any map as in Theorem 4 (not necessarily additive), exists if and only if $D \mid g$; in that case $k = 2$ suffices.

Proposition 11 limits the method; it does not say that $\delta(gM) > \kappa(gM)$ when $D \nmid g$.

## 2.6 Computations

Take the 1,437 classes, up to $GL_2(\mathbb{Z})$, order and signs, of sets of four nonzero vectors with coordinates in $[-3,3]$, distinct up to sign, that generate $\mathbb{Z}^2$; they arise from 9,158 such sets (one sign chosen per vector). Let $M$ be a relation matrix of each (archive file `census2_B3_N44.tsv`).

**Computational result 12 (four differences in $[-3,3]^2$).** For every set $E$ of four vectors as above, the maximal upper density of $A \subset \mathbb{Z}^2$ avoiding $\pm E$ equals $\kappa(E)$, and is attained by a periodic set. The certificates are: 362 classes with all relations even ($\delta = 1/2$, by an edge); 678 classes with an odd closed walk of length $1/\rho$ (Lemma 2); and 397 classes with an integer-weighted window whose maximum admissible weight, divided by its total weight, equals $\kappa$ (Lemma 2), together with a matching character in each case.

**Computational result 13 (odd dilations).** For 1,424 of the 1,437 classes, $\delta(gM) = (1 - \rho(M)/g)/2$ for every positive odd $g$. For 1,428 classes it holds for every odd $g$ at or above a recorded cutoff $\le 105$; for 1,286 of them the cutoff is $1$. In detail:

| Certificate for odd $g$ at or above the cutoff | Classes | of which cutoff 1 |
|---|---:|---:|
| all relations even ($\delta = 1/2$) | 362 | 362 |
| odd closed walk of length $1/\rho$ | 678 | 678 |
| at most three column directions (Theorem 4) | 23 | 23 |
| determinant-two pair (Theorem 7) | 21 | 21 |
| rectangle (Theorem 3) | 9 | 9 |
| three signed words (Theorem 6) | 335 | 193 |
| **total** | **1,428** | **1,286** |

The 142 classes with cutoff above one leave 287 pairs (class, odd $g$) with $3 \le g$ below the cutoff. Of these, 191 have a three-signed-word certificate at that $g$ using the directions of the cutoff certificate (Theorem 4), 44 more are found by the varied-direction search of Proposition 10, and 48 of the remaining 52, for which Proposition 10 shows that no three signed words suffice, are certified by Theorem 9. With $g = 1$ from Computational result 12, this gives the 1,424 classes. The remaining four pairs are panel rows 9, 11 and 12 at $g = 3$ and row 255 at $g = 5$; for them a finite computation (Section 4.9) excludes every sharp comparison from a rank-two source with at most three generators, so these four values of $\delta$ are undecided here. For the nine classes without a cutoff (rows 238, 253, 258, 300, 333, 357, 678, 686, 730), the hypotheses of Proposition 11 hold with $D = 10, 5, 13, 11, 5, 13, 13, 10, 13$ respectively, so the formula holds at $g = 1$ (Computational result 12) and at the odd multiples of $D$ (there are none for rows 238 and 686, where $D = 10$), and these comparisons cannot decide any other odd $g \ge 3$.

The cutoffs are sufficient, not claimed optimal.

# 3. Proofs of Theorems 1–3

*Proof of Lemma 2.* Let $A$ be $E$-avoiding and $(F_N)$ a Følner sequence. For each $y \in \Gamma$, $A - y$ is $E$-avoiding, so $\sum_{x \in F} w_x \mathbf{1}_A(x + y) \le K$. Summing over $y \in F_N$ gives $\sum_{x \in F} w_x |A \cap (F_N + x)| \le K|F_N|$. Since $|(F_N + x) \triangle F_N| = o(|F_N|)$ for each of the finitely many $x \in F$, $W |A \cap F_N| \le K|F_N| + o(|F_N|)$. $\square$

*Proof of Theorem 1.* Lower bound: $\chi(x,y) = (ax + (a+1)y)/(2a+2) \bmod 1$ has image of order $2a+2$ because $\gcd(a, a+1) = 1$. The residues of $(1,0)$, $(0,1)$, $(a,a)$, $(a,-a)$ modulo $2a+2$ are $a$, $a+1$, $a(2a+1) \equiv -a$ and $-a$. All lie in $[a, a+2]$ modulo $2a+2$, so two points of the stripe $\{\chi < a/(2a+2)\}$, whose residues differ by at most $a-1$ in absolute value, never differ by an element of $\pm D_a$. The stripe has density $a/(2a+2)$.

Upper bound. Consider the $2a(a+1)$ edges of the ordinary grid on $\{0, \dots, a\}^2$ and send the midpoint $(s, t)$ of each edge to $\phi(s,t) = (s + t + \tfrac12, s - t + \tfrac12)$. The images are distinct integer points (the map is injective and midpoints have exactly one half-integer coordinate). Let $F$ be the set of images. Two images differ by an element of $\pm D_a$ in the following cases. (i) If two edges are perpendicular sides of a common unit square, their midpoints differ by $(\pm\frac12, \pm\frac12)$, and $\phi$ of such a difference is $\pm(1,0)$ or $\pm(0,1)$. (ii) The bottom and top horizontal edges of a column $\{s + \frac12\} \times [0, a]$, midpoints $(s+\frac12, 0)$ and $(s + \frac12, a)$, differ by $(0, a)$, mapped to $(a, -a)$. (iii) The left and right vertical edges of a row, midpoints $(0, t + \frac12)$ and $(a, t + \frac12)$, differ by $(a, 0)$, mapped to $(a, a)$.

Let $X \subset F$ contain no two points differing by an element of $\pm D_a$; identify $X$ with a set of grid edges. In each of the $a$ columns of $a+1$ horizontal edges, by (ii) not all are in $X$; pick a missing edge, and assign each selected horizontal edge below it to the unit square directly above it, and each one above it to the square directly below it. Within a column the assigned squares are distinct, and different columns use different squares. Do the same for vertical edges along each of the $a$ rows, by (iii). A square cannot receive both a horizontal and a vertical edge, because by (i) the two edges would be perpendicular sides of that square. So $|X| \le a^2$. By Lemma 2 (with unit weights), every admissible set has upper density at most $a^2/(2a(a+1)) = a/(2a+2)$. $\square$

*Proof of Theorem 3.* The lower bound $\delta \ge \kappa$ is [P120, Lemma 2.1]. By Section 4.1, $\rho(L)$ is the minimum over $w \in \sigma + 2\mathbb{Z}^2$, where here $\sigma = (2A + p, q) \equiv (1, 1) \pmod 2$, of the maximum over the column normals of $|w \cdot z|/N(z)$. The column directions are $(A, B)$, $(A, -B)$, $(1, 0)$, $(0, 1)$, with normals $(B, -A)$, $(B, A)$, $(0, 1)$, $(1, 0)$ and $N(1,0) = 2A + p$, $N(0,1) = 2B + q$, $N(B, \pm A) = 2AB + Bp + Aq$. For $w$ with both entries odd, $\max(|w_1|/(2A+p), |w_2|/(2B+q), (B|w_1| + A|w_2|)/(2AB + Bp + Aq))$ is minimized at $w = (\pm1, \pm1)$, which gives the stated $\rho$, so $\kappa = (1 - \rho)/2$.

Upper bounds. Write $s_1, \dots, s_4$ for the images of the unit vectors in $\Gamma$; the relations say $A s_1 + A s_2 + p s_3 = 0$ and $B s_1 - B s_2 + q s_4 = 0$. The closed walk $s_1^A s_2^A s_3^p$ (in any order) has odd length $2A + p$, so an admissible set occupies at most $(2A + p - 1)/2$ of its positions (counted with multiplicity): consecutive positions differ by a step. By Lemma 2, $\delta \le (1 - 1/(2A+p))/2$, and likewise $\delta \le (1 - 1/(2B+q))/2$.

For the third term, take the ordinary grid on $\{0, \dots, A\} \times \{0, \dots, B\}$. It has $A$ columns of $B + 1$ horizontal edges, $B$ rows of $A + 1$ vertical edges, $2AB + A + B$ edges in all, and $AB$ unit squares. Map the midpoint of each edge by $\phi$ as in Theorem 1 and then into $\Gamma$ by $(x, y) \mapsto x s_1 + y s_2$; we work with the resulting multiset of positions (images may coincide). Perpendicular sides of a unit square again give positions differing by $\pm s_1$ or $\pm s_2$. The two vertical edges at the ends of a row differ by $(A, 0)$, mapped to $A s_1 + A s_2 = -p s_3$, so they are joined by a path of $p$ signed steps $\pm s_3$; add its $p - 1$ internal positions. The two horizontal edges at the ends of a column differ by $(0, B)$, mapped to $B s_1 - B s_2 = -q s_4$; join them by $q$ steps $\pm s_4$ and add the $q - 1$ internal positions. The window has
$$W = 2AB + A + B + B(p-1) + A(q-1) = 2AB + Bp + Aq$$
positions. Let $X$ be an admissible selection of positions. On a path with $p - 1$ internal positions, pairing consecutive internal positions shows that at most $(p-1)/2$ are selected; if both endpoints are selected, the first and last internal positions are excluded and at most $(p-3)/2$ are selected (for $p = 1$ both endpoints cannot be selected, since they differ by one step). Whenever all $A + 1$ vertical edges of a row are selected, remove one of them from $X$ and charge it to the loss of one on that row's path; do the same for columns. After this, every row and every column has an unselected edge, and the injection of Theorem 1 sends the remaining selected grid edges injectively into the $AB$ unit squares. Hence
$$|X| \le AB + B\frac{p-1}{2} + A\frac{q-1}{2} = \frac{W - (A + B)}{2},$$
and Lemma 2 gives $\delta \le \frac12\big(1 - \frac{A+B}{2AB + Bp + Aq}\big)$. Together with the two walk bounds, $\delta \le (1 - \rho)/2 = \kappa$. $\square$

# 4. Proofs of Section 2.3 and Theorem 8

## 4.1 The character bound

Characters of $\Gamma = \mathbb{Z}^r/L$ are $x \mapsto \theta \cdot x \bmod 1$ with $\theta \in \mathbb{R}^r$ and $M\theta \in \mathbb{Z}^d$. Write $\theta = (c - \mathbf{1})/2$; then $\|\theta_i\| = (1 - |c_i|)/2$ for $c_i \in [-1, 1]$ after reducing modulo 1, and $M\theta \in \mathbb{Z}^d$ means $Mc \in \sigma + 2\mathbb{Z}^d$. Hence $\kappa = (1 - \rho)/2$ with $\rho$ the minimum of $\|c\|_\infty$ over $Mc \in \sigma + 2\mathbb{Z}^d$; the choice $c = \mathbf 1$ shows $\rho \le 1$, so finitely many $w = Mc$ need to be considered and a rational minimizer exists. For $d = 2$, by duality for the zonotope $M[-1,1]^r$, whose support function is $N_M$, $w \in \rho M[-1,1]^r$ if and only if $|w \cdot z| \le \rho N_M(z)$ for all $z$, and it suffices to test one normal to each nonzero column direction, which gives the second expression for $\rho$. Since the minimizer $c$ is rational, the character with $\theta = (c - \mathbf 1)/2$ has finite image, and the set $\{0 \le \chi < \kappa\}$ is independent of density $\kappa$ [P120, Lemma 2.1].

## 4.2 Proof of Theorem 4

We first construct $F$ for signed words. For each $j$ fix a word of length $n_j$ in the signed unit steps of $\mathbb{Z}^r$ whose displacement is the column $(a_{1j}, \dots, a_{rj})$ ($|a_{ij}|$ copies of $\operatorname{sgn}(a_{ij}) e_i$, plus $(n_j - \sum_i |a_{ij}|)/2$ cancelling pairs $e_1, -e_1$), and let $f_j : \mathbb{Z} \to \mathbb{Z}^r$ be its two-sided partial sums, so $f_j(t + n_j) = f_j(t) + a_{\cdot j}$ and $f_j(t+1) - f_j(t)$ is a signed unit vector. Define $F : \mathbb{Z}^k \to \mathbb{Z}^r$, $F(y) = \sum_j f_j(y_j)$. If $y$ changes by $B^\top z$, i.e. $y_j$ by $n_j (b_j \cdot z)$, then $F(y)$ changes by $\sum_j (b_j \cdot z) a_{\cdot j}$, whose $i$-th entry is $m_i \cdot z$; that is, by $M^\top z \in L$. So $F$ has the two properties in the statement. From now on $F$ is any map with these properties; it descends to a map $\bar F : \mathbb{Z}^k/B^\top\mathbb{Z}^2 \to \mathbb{Z}^r/L$ sending each unit step to a signed unit step.

Let $X$ be a set in the target avoiding $B_L$, and $F_0$ a finite window in the source. For $\gamma \in \Gamma$, the set $\bar F^{-1}(X - \gamma) \cap F_0$ avoids the source steps (a source edge maps to a target edge, and the target has no zero step), so it has at most $\alpha(F_0)$ elements, where $\alpha(F_0)$ is the largest size of an avoiding subset of $F_0$. Averaging $\sum_{y \in F_0} \mathbf{1}_X(\bar F(y) + \gamma)$ over $\gamma$ in a Følner subsequence realizing the upper density of $X$ gives $|F_0| \cdot \bar d(X) \le \alpha(F_0)$. Taking $F_0$ along a Følner sequence of the source (or the whole source if finite) gives $\bar d(X) \le \delta(B)$ [CCC, Lemma 2.3].

For $k = 2$, $\mathbb{Z}^2/B^\top\mathbb{Z}^2$ is finite and $\delta(B) = \kappa(B)$ by [P120, Proposition 3] (or [DA2]). For $k = 3$ the quotient has free rank one and the three steps generate it, so $\delta(B) = \kappa(B)$ by [P120, Theorem 1]. (A source step cannot be zero, since its image would be a zero step of the target.) Hence $\kappa(M) \le \delta(M) \le \delta(B) = \kappa(B)$, and $\kappa(B) = \kappa(M)$ forces equality throughout. $\square$

When the $b_j$ are the primitive directions of the columns (at most three lines through the origin) with signed multiplicities, $N_B = N_M$ and the column sums agree modulo 2, so $\rho(B) = \rho(M)$ by Section 4.1: any $M$ whose columns lie on at most three lines satisfies $\delta = \kappa$.

## 4.3 Proof of Lemma 5

The open strips $\{w : |w \cdot z| < \rho N_M(z)\}$, $z$ ranging over the column normals, have no common point in the coset $\sigma + 2\mathbb{Z}^2$, by the definition of $\rho$. Take an inclusion-minimal subfamily with this property. We show it has at most two members. For each strip of the subfamily choose a coset point lying in all the other strips; then enlarge that strip's threshold to the least value of $|w \cdot z|$ over coset points lying in all the other strips (these minima exist by integrality and are finite because of the chosen points). Proceed strip by strip; no coset point enters the common open region. At the end each strip has a coset point $w$ with $|w \cdot z|$ equal to its threshold that lies strictly inside all the other strips, and so does $-w$, which is in the coset because $2w \in 2\mathbb{Z}^2$. Two distinct such points cannot be congruent modulo $4\mathbb{Z}^2$: their midpoint would be a coset point strictly inside every strip. (Points attached to different strips are distinct, since each lies strictly inside the other strips.) The coset $\sigma + 2\mathbb{Z}^2$ meets only four classes modulo $4\mathbb{Z}^2$, and each strip contributes two points $\pm w$ in distinct classes, because $w$ has an odd entry and so $2w \not\equiv 0 \pmod 4$. Hence there are at most two strips. If only one is needed, adjoin any other normal. The minimum over the two original thresholds is then still $\rho$. $\square$

The argument is a parity analogue of the theorem of Doignon, Bell and Scarf [Do, Be, Sc] on lattice-free convex sets; we give the direct proof above.

## 4.4 Proof of Theorem 6

Fix the determining pair $u, v$ and $D = |\det(u, v)|$. Choose unimodular coordinates on the column plane, $m \mapsto (a, t)$ with $a = u \cdot m$, oriented so that $v \cdot m = q a + D t$ with $|q| \le D/2$ (after a shear). Use the three directions $(D, -q)$, $(0, 1)$, $(1, 0)$ in these coordinates. For each column write $g a_i = D h_i + r_i$ with truncation toward zero, $|r_i| < D$; then $g m_i$ has coefficients $h_i$, $g t_i + q h_i$, $r_i$ along the three directions. Let $B$ be the matrix of Theorem 4 for this decomposition of $gM$. The column sums of $B$ and $gM$ agree modulo 2, since absolute values preserve parity. Moreover
$$N_B(u) = gU, \qquad gV \le N_B(v) = \sum_i \big(|g(v \cdot m_i) - q r_i| + |q r_i|\big) \le gV + 2r|q|(D - 1) \le gV + C,$$
with $C = rD(D - 1)$, using $|q| \le D/2$.
Every coset point $w$ violates at least one of the two original strict inequalities. If $|u \cdot w| \ge \rho U$, its $B$-ratio in direction $u$ is at least $\rho/g$. Otherwise $|v \cdot w| \ge T$, so its $B$-ratio in direction $v$ is at least $T/(gV + C)$. Hence $\rho(B) \ge \min\{\rho/g, T/(gV + C)\}$, and $\rho(B) \le \rho(gM) = \rho/g$ always. If $T > \rho V$, then $T/(gV + C) \ge \rho/g$ as soon as $g(T - \rho V) \ge \rho C$, so $\kappa(B) = \kappa(gM)$ and Theorem 4 (with $k = 3$) gives $\delta(gM) = \kappa(gM)$. In general the same inequality bounds $\delta(gM) - \kappa(gM) \le \frac12(\rho/g - \rho(B)) \le \rho C/(2g(gV + C))$. If $D \mid g$ all $r_i$ vanish and equality holds without slack.

*Sharper certificates used in the census.* Replace $T$ by the true minimum $T_*$ of $|v \cdot w|$ over coset points with $|u \cdot w| < \rho U$; for fixed $i = u \cdot w$ the attainable values of $v \cdot w$ form the progression $v \cdot \sigma + q(i - u \cdot \sigma) + 2D\mathbb{Z}$, so $T_*$ is computable, and the pair is determining exactly when $T_* \ge \rho V$. The third direction may also be $(\ell, (Q - q\ell)/D)$ with $\ell \ge 1$ coprime to $D$ and $Q \equiv q\ell \pmod D$; with $r_i = \operatorname{sgn}(a_i)(g|a_i|\ell^{-1} \bmod D)$, $h_i = (g a_i - \ell r_i)/D$, $j_i = (g(v \cdot m_i) - Q r_i)/D$ (integers), and the condition $\ell |r_i| \le g|a_i|$, the $u$-length is preserved and the $v$-excess is exactly
$$E(g) = \sum_i \big(|g(v \cdot m_i) - Q r_i| + |Q r_i| - g|v \cdot m_i|\big).$$
The certificate is $g(T_* - \rho V) \ge \rho E(g)$. For fixed $g \bmod 2D$ the remainders are fixed, the length condition persists as $g$ grows, and each summand of $E$ is nonincreasing in $g$ by the triangle inequality, while the left side is nondecreasing. So checking the odd $g$ in $[G, G + 2D)$ proves the certificate for every odd $g \ge G$. This is what the archive's `replay.py` checks for each recorded cutoff $G$. $\square$

## 4.5 Proof of Theorem 7

Order the pair so that $U \le V$. The frame map $m \mapsto (u \cdot m, v \cdot m)$ sends $\mathbb{Z}^2$ onto the pairs of equal parity (index two, and $u \equiv v \pmod 2$). The frame image of the coset $\sigma + 2\mathbb{Z}^2$ is a translate of twice the equal-parity lattice. If $U$ and $V$ are odd, this coset contains $(1, 1)$ or $(1, -1)$; then $\rho = 1/U$ and the odd closed walk of length $U$ (from the relation realized in direction $u$) gives $\delta = \kappa$ by Lemma 2. Otherwise both are even; the coset excludes $0$, so its image consists of all even pairs with sum $\equiv 2 \pmod 4$, and $\rho = 2/V$.

In frame coordinates split each column into a signed copy of $(1,1)$ or $(1,-1)$ if its coordinates are odd (respecting their signs) and signed multiples of $(2,0)$ and $(0,2)$ for the remainder. Collecting the words, the comparison matrix of Theorem 4 has frame columns $(2a, 0)$, $(0, 2b)$, $(p, p)$, $(q, -q)$ with $2a + p + q = U$ and $2b + p + q = V$, where $p$ and $q$ count the odd columns of each sign pattern, so $p \equiv q \pmod 2$ and $b \ge a$. In terms of the unimodular row multipliers $(u + v)/2$, $(u - v)/2$, the parity condition says $a + b + p$ and $a + b + q$ are odd. If $p, q$ are even then $b > a$; in one column replace one signed copy of $(0,2)$ by signed copies of $(1,1)$ and $(-1,1)$ with the same vertical sign (no cancellation occurs), which lowers $b$ by one and raises $p, q$ by one, keeping $V$ (it raises the $u$-length of the comparison matrix by $2$, which does no harm: only the third term of Theorem 3, which depends on $V$, is used). Now $p, q$ are odd and $b - a$ is even and nonnegative. Pad the word for the first pure direction with $(b - a)/2$ cancelling pairs of steps so that it has length $b$ (allowed in Theorem 4). For $b > 0$, with the row multipliers $(u+v)/2$, $(u-v)/2$, the comparison lattice has the basis $(b, b, p, 0)$, $(b, -b, 0, q)$, the form of Theorem 3 with both of its parameters $A$ and $B$ equal to $b$, and $2b + p + q = V$; its third term is $2b/(2b^2 + bp + bq) = 2/V$. By Theorem 3, $\delta(B) = (1 - \rho(B))/2$ with $\rho(B) \ge 2/V$, so $\delta(M) \le \delta(B) \le (1 - 2/V)/2 = \kappa(M)$. If $b = 0$, only the two diagonal words remain and the comparison graph is a product of odd cycles of lengths $p$ and $q$; the shorter odd walk gives $1/\min(p,q) \ge 2/(p+q) = 2/V$. For an odd dilation $gM$, the pair $(u, v)$ is still a determining pair (all thresholds scale by $g$) with determinant two, so the same argument applies to $gM$ and equality holds for every odd $g$. $\square$

## 4.6 Proof of Theorem 8

(a) Let $p(x) = \sum_i x_i$ and $\lambda \in L$ with $p(\lambda)$ odd. Complete a basis of $L$ to a rational basis of $\mathbb{R}^r$ by unit vectors $e_j$, $j \in J$ ($J \ne \emptyset$ by positive codimension), and let $S$ be generated by $e_j - \lambda$, $j \in J$; these have even coordinate sum. Then $L \oplus S = L + \sum_{j \in J}\mathbb{Z} e_j$, with integer basis the basis of $L$ together with the $e_j$. Fix $b = e_{j_0}$ and replace every other basis vector $v$ by $v - p(v) b$; now $p$ vanishes on every basis vector except $b$, where it is $1$. Every integer point of the half-open parallelepiped therefore has coordinate sum in $[0, 1)$, hence $0$, and every element of $S$ has even sum, so every representative in $W_S$ is even. For the existence of an optimal set along a tiling Følner sequence $(F_N)$: choose a rapidly increasing subsequence so that, at stage $j$, the sites already selected and their neighbours occupy less than a $1/j$ fraction of $F_{N_j}$, and add a maximum avoiding subset of $F_{N_j}$ with the blocked sites removed. The union is avoiding and its upper density is $\lim_N \phi(F_N)/|F_N| = \delta$ [CCC, (2.4), Lemma 2.2]. This gives no periodicity.

(b) Let the rows of $M \in \mathbb{Z}^{d \times r}$ be a basis of $L$, and let $c$ be a minimizer in Section 4.1, with $w = Mc \in \sigma + 2\mathbb{Z}^d$. Since some relation has odd sum, $\sigma \not\equiv 0$ and $w$ has an odd entry. The gcd of the entries of $w$ is $1$: a larger common divisor would be odd, and dividing $c$ and $w$ by it would keep the parity condition and lower $\|c\|_\infty$ (note $\rho > 0$, since $c = 0$ gives $w = 0 \notin \sigma + 2\mathbb{Z}^d$); an odd divisor of $w$ preserves the congruence $w \equiv \sigma \pmod 2$ after division. Hence the functional $x \mapsto c \cdot x$ maps $L$ onto $\mathbb{Z}$ (on the basis it takes the values $w$). Choose a basis of $L$ starting with $\ell_1$, $c \cdot \ell_1 = 1$, followed by a basis of $L \cap c^\perp$; complete the latter rationally inside $c^\perp$ and clear denominators to get $S \subset c^\perp$. With this adapted basis, every representative $x \in W_S$ satisfies $0 \le c \cdot x < 1$. Since $\theta = (c - \mathbf 1)/2$, $\chi(x) = \theta \cdot x = \frac12(c \cdot x - p(x)) \bmod 1$, so for $x \in W_S$, $p(x)$ is even if and only if $\chi(x) \in [0, \frac12)$. The optimal stripe $\{0 \le \chi < \kappa\}$ with $\kappa \le \frac12$ therefore lies in the even class, and it is periodic. $\square$

## 4.7 Proof of Theorem 9

Make a two-sided periodic word of $e$ signed unit steps with displacement $(k, l, (Y_i)_{i \text{ inactive}})$ and let $K(z), L(z), W_i(z)$ be its partial sums at $z \in \mathbb{Z}$; each change of $z$ by one changes exactly one of these by $\pm 1$, and $z \mapsto z + e$ adds $(k, l, (Y_i))$. For $(x, y, z) \in \mathbb{Z}^3$ put
$$F_1 = \Big\lfloor \frac{X_1 x}{a} + rK \Big\rfloor, \quad S = x + K - F_1, \quad T = y + L, \quad F_2 = \lfloor \alpha S + \beta T \rfloor, \quad F_3 = S + T - F_2,$$
$F_i = W_i$ for inactive $i$, and undo the column sign changes. *Unit steps.* Changing $x$ or $K$ by $\pm 1$ changes the argument of $F_1$ by at most $1$ in absolute value (as $X_1/a, r \in [0,1]$), so exactly one of $F_1$, $S$ changes by the same $\pm 1$; changing $y$ or $L$ changes $T$ by $\pm1$; and a change of $S$ or $T$ by $\pm 1$ changes exactly one of $F_2$, $F_3$ by $\pm 1$ (as $\alpha, \beta \in [0,1]$). Changing $z$ changes exactly one of $K$, $L$, $W_i$. So every unit step of $\mathbb{Z}^3$ maps to a signed unit step. *Periods.* Note $F_1 + F_2 + F_3 = x + K + y + L$. Under $(x, y, z) \mapsto (x + a, y + c, z)$ the argument of $F_1$ increases by the integer $X_1$, $S$ by $a - X_1$, $T$ by $c$, the argument of $F_2$ by the integer $\alpha(a - X_1) + \beta c = X_2$, the active sum by $a + c$, so $F_3$ increases by $X_3$, and inactive entries are unchanged: $F$ shifts by the row $X$. Under $(x, y, z) \mapsto (x + b, y + d, z + e)$, $K$, $L$, $W_i$ increase by $k$, $l$, $Y_i$; the argument of $F_1$ by $bX_1/a + rk = Y_1$, $S$ by $b + k - Y_1$, $T$ by $d + l$, the argument of $F_2$ by $Y_2$, the active sum by $b + d + k + l$, so $F_3$ increases by $Y_3$: $F$ shifts by the row $Y$. Hence $F(y + B^\top z) = F(y) + (gM)^\top z$ in the chosen bases, and Theorem 4 gives $\delta(gM) \le \delta(B)$.

The source $\mathbb{Z}^3/B^\top\mathbb{Z}^2$ has free rank one ($B$ has rank two since $a, e \ge 1$), so $\delta(B) = \kappa(B)$ by [P120, Theorem 1]. The column directions of $B$ include $(0, 1)$ (support $a + c$ for the normal $(1, 0)$) and $(a, b)$ (support $|ad - bc| + ae$ for the normal $(-b, a)$). A coset point $w \in \sigma_B + 2\mathbb{Z}^2$, $\sigma_B = (a + c, b + d + e)$, with $|w_1| < \tau(a + c)$ has $|a w_2 - b w_1| \ge T_* \ge \tau(|ad - bc| + ae)$, so by Section 4.1 $\rho(B) \ge \tau$, i.e. $\kappa(B) \le \kappa(gM)$. Together with $\kappa(gM) \le \delta(gM) \le \delta(B) = \kappa(B)$ this gives equality. $\square$

## 4.8 Proof of Proposition 10

Let $w$ be the minimizing point and $u$ the primitive normal of the unique edge through it. For signed words, $gM[-1,1]^r \subseteq B[-1,1]^k$ (the zonotope of $B$ contains every column of $gM$ with multiplicity), and the parity cosets agree. If $\rho(B) = \tau$, the point $w$ must stay on the boundary of $\tau B[-1,1]^k$, so $B$ keeps the support value in direction $u$, and by Lemma 5 applied to $B$ a determining pair of $B$ contains $u$ and one further normal (if $u$ alone sufficed, there would be an odd closed walk, which is tested first). In unimodular coordinates with $u$ as first row, orient each column so that its first entry $x_i \ge 0$, and write $(x_i, y_i)$, $U = \sum x_i$, $Y = \sum y_i$. Equality of $u$-supports forces every summand of every column to have nonnegative first entry (equality in the triangle inequality). We may take all directions primitive, absorbing common factors into coefficients, and merge collinear words, since removing cancellation only shrinks the zonotope while keeping containment and parity. A vertical direction $(0,1)$ is present, because $M$ has a column parallel to the edge with normal $u$. Let $(a, b)$ with $a > 0$ be the direction perpendicular to the second normal and $(c, d)$, $c > 0$, the remaining direction, so
$$g(x_i, y_i) = h_i(a, b) + j_i(c, d) + k_i(0, 1), \qquad h_i, j_i \ge 0.$$
With $\Delta = ad - bc$ and $z_i = g(a y_i - b x_i)$, the $(-b, a)$-support of $B$ is $\sum_i (|z_i - j_i \Delta| + j_i |\Delta|)$, and with $T = \min\{|aj - bi| : i \equiv U,\ j \equiv Y \pmod 2,\ |i| < \rho U\}$, a matching comparison with these determining normals exists if and only if $\rho \sum_i (|z_i - j_i\Delta| + j_i|\Delta|) \le gT$. The index set is nonempty (otherwise an odd walk certifies) and $T \le a$. Finiteness: $(a, b)$ comes from a used direction, so $1 \le a \le g \max_i x_i$, and $|aY - bU| \le \sum_i |a y_i - b x_i| \le a/\rho$ bounds $b$. For the third direction it suffices to take $1 \le c \le a$ (reducing $c$ modulo $a$ keeps $\Delta$ and the $h_i$ nonnegative) and, for each sign, the determinant in $-bc + a\mathbb{Z}$ closest to $0$; for fixed $c$ the least nonnegative $j_i$ with $c j_i \equiv g x_i \pmod a$ and $c j_i \le g x_i$ is optimal, because for fixed sign of $\Delta$ each cost term is nondecreasing in $j_i|\Delta|$. The coefficients $h_i, k_i$ are then determined and integral. $c = a$ covers the case of no third direction. $\square$

## 4.9 Proof of Proposition 11, and the four remaining pairs

*Sufficiency.* If $D \mid g$, in the frame $m \mapsto (u \cdot m, v \cdot m)$ every column of $gM$ splits into integer multiples of $(D, 0)$ and $(0, D)$, which are images of integer vectors (Cramer's rule). The resulting two signed words keep both support values, and $u, v$ determine $\rho$, so $\rho(B) = \tau$; with $k = 2$, $\delta(B) = \kappa(B)$ [P120, Proposition 3] and Theorem 4 applies.

*Lifting.* Suppose $\bar F$ is a graph homomorphism from the source quotient to the target quotient. By (1), each target edge has a unique signed unit displacement and each elementary square of the source maps to a closed walk that lifts to a closed walk; so lifting along paths gives a well-defined $F : \mathbb{Z}^k \to \mathbb{Z}^r$ with unit increments, and translation by a source period leaves increments unchanged. Hence there is an integer matrix $C$ with $F(y + B^\top z) = F(y) + (gM)^\top C^\top z$. Comparing path lengths, $N_B(z) \ge g N_M(C^\top z)$, so $gC\,M[-1,1]^r \subseteq B[-1,1]^k$, and modulo 2, $\sigma_B \equiv C\sigma_M$.

*$C$ is unimodular.* Let $w_1, w_2$ be the two coset points of (2). The parallelogram with vertices $\pm w_1, \pm w_2$ has all non-vertex points strictly inside $\rho M[-1,1]^r$ (no two vertices lie on a common supporting line), so it contains no other coset point, and $e = (w_1 + w_2)/2$, $f = (w_1 - w_2)/2$ form an integer basis (otherwise a nonzero integer point of their half-open parallelogram, doubled and translated by $-w_1$, would be another coset point). In particular $u, v$ is a determining pair. Sharpness gives $\rho(B) \ge \tau$, while $C w_1$, $C w_2$ are coset points of $B$ in $\tau B[-1,1]^k$, hence on its boundary. If $C$ were singular, $Cw_1$ and $Cw_2$ would lie on one line through $0$ and, both being boundary points, $C w_1 = \pm C w_2$; this point is the image of the midpoint of $w_1$ and $\pm w_2$, which lies strictly inside $\rho M[-1,1]^r$, so it lies in a strictly smaller dilate of $\tau B[-1,1]^k$, a contradiction. If $C$ is nonsingular, the same parallelogram argument for $\pm C w_1, \pm C w_2$ shows that $Ce, Cf$ form an integer basis, so $|\det C| = 1$. Changing the source basis by $C^{-1}$ we may take $C = I$. Since $w_i$ lies in the relative interior of an edge, $\rho M[-1,1]^r$ has a unique supporting line at $w_i$; any supporting line of the larger polygon $\tau B[-1,1]^k \supseteq \tau g M[-1,1]^r / g$ at $w_i$ also supports the smaller one there, which forces $N_B(u) = g N_M(u)$ and $N_B(v) = g N_M(v)$.

*Rigidity.* For the periods $B^\top u$ and $B^\top v$, every shortest grid path from a point to its period translate maps to a shortest path, by the two length equalities. So a source coordinate with nonzero entry in a period maps each step to a target coordinate with nonzero entry in the corresponding period, with sign equal to the product of the entry signs (start a shortest path with that step, reversing the period if necessary). The target $M$ has columns on both axes of the frame $m \mapsto (u \cdot m, v \cdot m)$, since $u$ and $v$ are edge normals; reaching a target coordinate used only by $u$ along a shortest $u$-period path requires a source step that does not occur in $v$-period paths, and symmetrically, so the source has a column on each axis. After permutations and sign changes write the source periods as $(A, 0, R)$ and $(0, B_0, S)$ with $A, B_0 > 0$ (the last entries absent if $k = 2$; a further axis column is grouped with its axis below), and orient target coordinates so that nonzero $u$-entries are positive and coordinates with only $v$-entries are $v$-positive. Let $P$ and $Q$ be the components of $F$ belonging to the target columns of (3) with equal and opposite signs, and $H$, $K$ the sums of the components used only by $u$, respectively only by $v$; components with zero entries in both periods are constant here. By the shortest-path rule $H$ depends only on the first source coordinate $x$ and $K$ only on the second, $y$, and for unit forward differences $\Delta_x(P + Q) = 1 - \Delta_x H$, $\Delta_y(P - Q) = 1 - \Delta_y K$, whence $\Delta_x\Delta_y P = \Delta_x\Delta_y Q = 0$. A mixed third source coordinate ($RS \ne 0$) can affect only the mixed target column with the same sign product, so the other one, $J$, has the form $f(x) + h(y)$ (restrict to the two axes and subtract the value at the origin). If there is no mixed source coordinate, group all coordinates of each axis into $x$ and $y$ and freeze those with zero period entries; the same identities hold on each slice. Every source column on the first axis is an integer multiple of the primitive vector perpendicular to $v$, so the period with parameter $t \in \mathbb{Z}^2$ moves $x$ by $\ell_v(t) X$ for a fixed integer vector $X$ and a primitive linear form $\ell_v$ vanishing on $v$, and similarly $y$ by $\ell_u(t) Y$. The period identity for $J$ shows that the increments of $f$ and $h$ are independent of the starting point; choosing $t$ with $\ell_v(t) = 1$ shows the increment of $f$ under $X$ is an integer, so under the $u$-period it is a multiple of $|\ell_v(u)| = D$, while the $y$-contribution vanishes. Hence $D \mid g(u \cdot m_J)$, and $D \mid g$ by the coprimality in (3). $\square$

*The four remaining pairs.* For rows 9, 11, 12 at $g = 3$ and row 255 at $g = 5$, hypothesis (1) holds and the minimum is attained at a single contact point $w$. The lifting argument again gives $C$ with $gC\,M[-1,1]^r \subseteq B[-1,1]^k$ and parity agreement, and $Cw$ lies on the boundary of $\tau B[-1,1]^k$. Both $w$ and $Cw$ are primitive: otherwise $0$ is in the coset, or dividing by an odd common factor gives a coset point strictly inside the polygon. In unimodular coordinates with $w = (1, 0)$ in the target and $Cw = (1, 0)$ in the source, $C$ has rows $(1, k)$ and $(0, p)$ with $p \ge 0$. The unique primitive supporting normal $(h', l')$ at $w$ has $|h'| > 1$. If $p = 0$, boundary contact at $w$ would force $(1, k)$ to be proportional to $(h', l')$, which is impossible; so $p > 0$, and a source shear normalizes $0 \le k < p$. Let $N$ be the target support function in these coordinates and $\epsilon = \min (\rho N(i,j) - |i|)/|j - i l'/h'|$ over the facet normals $(i, j)$ not parallel to $(h', l')$. For $0 < y < \epsilon$ the two points $(\pm 1 - y l'/h', y)$ lie on the two facets through $\pm w$ and strictly inside all others. If $2/p < \epsilon$, the open horizontal segment between them at height $y = 2/p$ (of length two, with non-integral endpoints since $l'/h' \notin \mathbb{Z}$) contains a point $(1 + 2n - 2k/p, 2/p)$, which lies strictly inside $\rho M[-1,1]^r$ and is mapped by $C$ to the odd-even point $(1 + 2n, 2)$, a coset point strictly inside $\tau B[-1,1]^k$, which is impossible. The finitely many $p$ with $2 \le p \le 2/\epsilon$ and $0 \le k < p$ are excluded by computing, after the triangular transformation, a strictly smaller parity minimum. This leaves $p = 1$, i.e. $C = I$. Now use the frame of Theorem 9: the first row is the forced normal, and $H = \sum_i X_i$, $J = \sum_i Y_i$ (with $g$ included). By contact the source has horizontal support $H$; it has a vertical column, because its face through $w$ contains a nontrivial segment of the target face; merging vertical columns and orienting the others, the source columns are $(a, b)$, $(c, d)$, $(0, e)$ with $a + c = H$, $a, e > 0$, $c \ge 0$. Since $\tau H > 1$ the first test alone does not determine $\rho(B)$, so a determining pair consists of the first coordinate and, after exchanging the nonvertical columns, the normal $(-b, a)$. With $T_*$ as in Theorem 9, containment and sharpness give $|aJ - bH| \le \sum_i |a Y_i - b X_i| \le |ad - bc| + ae \le T_*/\tau \le a/\tau$, together with $\sum_i |c Y_i - d X_i| \le |ad - bc| + ce$ and $b + d + e \equiv J \pmod 2$. This bounds $b$, then $d$ and $e$, for each $1 \le a \le H$, and since both containment inequalities improve as $e$ grows it suffices to test the largest admissible $e$ of each parity; exhaustive integer enumeration (`replay_extensions.py`) finds no solution. A separate, shorter exclusion through the congruence $N \equiv \pm(aJ - bH) \pmod{2a}$ for the perpendicular support $N$ is used when the records are generated (`directions.py`, via `extend.py`); `replay_extensions.py` checks the direct enumeration and that the numbers of rays agree. This excludes sharp comparisons from rank-two sources with at most three generators; it does not show $\delta > \kappa$.

# 5. Verification

All commands are run from the root of the archive. Requirements: Python 3.9 or later with assertions enabled (the scripts refuse to run under `python3 -O`); standard library only. Timings: Apple M5 Max (18 cores; the scripts use one), macOS 27.2.1, from a fresh unzip of this archive.

```
sh verify/replay.sh
sh verify/mutation.sh
```

Expected output of `sh verify/replay.sh` (`logs/replay.log`; 45 s), with long lines wrapped here:

```
certify: king graph, both relations scaled by 3: density 5/12
certify: row 5 at scale 3 (nested floors): density 13/30
1437 classes covering 9158 generating sets, 397 distinct weighted classes
panel.py reproduces panel.csv byte for byte
extend.py reproduces extensions.jsonl byte for byte
{'lines': 23, 'diamond': 21, 'rectangle': 9, 'split': 335,
 'odd walk': 678, 'unresolved': 9, 'even': 362} 2036 split residues
1286 from g=1, 1428 eventually
finite MIS matches 133
basis pairs and signed word plans (1075, 2036)
238 divisor 10
253 divisor 5
258 divisor 13
300 divisor 11
333 divisor 5
357 divisor 13
678 divisor 13
686 divisor 10
730 divisor 13
{'excluded': 52, 'nonlinear': 48, 'signed words': 191,
 'variable directions': 44, 'rigidity': 9}
remaining odd scales beyond one for rows with a cutoff
 {9: [3], 11: [3], 12: [3], 255: [5]}
48 nonlinear maps, 16586 grid samples, 292 mutations rejected
a=1: window of 4 points, independence number 1, stripe density 1/4
a=2: window of 12 points, independence number 4, stripe density 2/6
a=3: window of 24 points, independence number 9, stripe density 3/8
a=4: window of 40 points, independence number 16, stripe density 4/10
a=5: window of 60 points, independence number 25, stripe density 5/12
DIAMOND WINDOWS OK for a = 1..5
ALL CHECKS COMPLETED
```

What each step checks:

- `certify.py` computes $\rho$, the character, an adapted basis and a certificate for one input; the two checks assert density $5/12$ for the king graph with both relations multiplied by $3$ (Theorem 7) and $13/30$ for panel row 5 at $g = 3$ (Theorem 9).
- `replay_box.py` (Computational result 12) enumerates all 9,158 generating sets of four vectors in $[-3,3]^2$ (one sign per vector), reduces them to 1,437 classes by a canonical form under $GL_2(\mathbb{Z})$, order and signs (equal forms give a rational linear map between the sets, which is unimodular because both generate), and for each class checks its certificate exactly: bipartiteness directly; odd closed walks rebuilt by reachability; and for the 397 weighted classes, integer weights on a window, the maximum admissible weight by an exhaustive clique-cover recursion, and a matching character. It reads no saved verdicts.
- `panel.py` recomputes, from the 1,437 classes, every relation matrix (`gale.py`), $\rho$ (asserting $\kappa = (1-\rho)/2$ agrees with the census), the certificate and cutoff; `cmp` checks that it reproduces `panel.csv` byte for byte. `extend.py` likewise reproduces `extensions.jsonl`, the 296 records for the 287 small pairs and the nine classes of Proposition 11.
- `replay.py` is a separate implementation (standard library, no shared code with `rank_two.py`): it checks each relation basis by minors, recomputes $\rho$ by the polygon formula, finds each odd closed walk, and for each signed-word certificate checks the inequality of Section 4.4 on one full period of odd $g$ modulo $2D$ (2,036 residues), which with monotonicity proves it for all larger odd $g$. It asserts the totals 1,428 and 1,286.
- `check_constructions.py` compares $\kappa$ with exhaustive maximum independent sets on 133 finite quotients, checks the adapted and mixed bases returned for 1,075 inputs at $g = 3$, and reconstructs all 2,036 signed-word decompositions.
- `replay_extensions.py` checks every record in `extensions.jsonl` independently: the signed-word and varied-direction certificates (Proposition 10), every equation and inequality of the nested-floor certificates (Theorem 9), the hypotheses and divisors of Proposition 11 for the nine classes, and the exclusions for the four remaining pairs (Section 4.9). It asserts the counts 191, 44, 48, 52 and 9 and the four remaining pairs.
- `test_maps.py` builds the 48 nested-floor maps and checks the unit-step property and both period identities on 16,586 grid points (an illustration of Section 4.7, not part of the proof), checks the nine classes of Proposition 11 with `certify.py` at odd $g \le 2D + 1$, and checks that 292 altered records are rejected.
- `diamond_window.py 5` checks, for $a = 1, \dots, 5$, that the window of Theorem 1 has $2a(a+1)$ distinct points and independence number exactly $a^2$ (exhaustive search), and that the stripe avoids $\pm D_a$. With $a = 6$ it takes about two minutes and also passes.

Every printed result line follows assertions; `replay.sh` stops at the first failure (`set -e`). All arithmetic is integer or exact rational (`fractions.Fraction`). `panel.py` also prints a summary line of certificate counts to standard error.

Mutation test (`logs/mutation.log`): changing one recorded $\rho$ in `panel.csv`, lowering one recorded cutoff from $13$ to $1$, replacing the diagonal $(a,a)$ by $(a, a+1)$ in the diamond check, increasing one window weight in `certificates.jsonl`, and moving one unit between the increments $k$ and $l$ of a nested-floor record are each rejected by an assertion or explicit check.

All files in `verify/` were written for this work with our own software. The windows of Theorem 1 were also checked for $a = 1, \dots, 6$ by a separate exact verifier of ours that is not included.

# 6. Scope and limits

- Theorems 1–9 and Propositions 10–11 are proved on paper and are not formalized. Computational results 12 and 13 rest on the attached exact replays. No outside expert has checked the proofs.
- Theorems 4 (its second sentence), 6 and 9, Proposition 11 (sufficiency) and Computational result 13 use $\delta = \kappa$ for two differences in a finite abelian group [P120, Proposition 3], [DA2] and for three differences generating an infinite group [P120, Theorem 1]. The latter is our own earlier preprint, not peer reviewed; its method follows the unrefereed work [DA3].
- Theorem 6 gives sufficient cutoffs, not optimal ones. Four pairs (class, $g$) and the odd $g \ge 3$ not divisible by $D$ for nine classes remain undecided. Proposition 11 and the exclusions of Section 4.9 concern comparisons from rank-two sources with at most three generators only; they do not show that $\delta > \kappa$ anywhere.
- Computational result 12 is a finite census; the statement $\delta = \kappa$ for all sets of four differences generating $\mathbb{Z}^2$ is open.
- The dilation $gM$ multiplies the relation lattice by $g$; it is not the dilation of the difference vectors.
- Theorem 8(a) shows that with a freely chosen basis of $L \oplus S$ the parity restriction of [CCC, Question 4.7] can be made vacuous; it says nothing about densities. Theorem 8(b) covers only lattices with $\delta = \kappa$. For finite quotients with relation gcd at least 3 a negative answer to Question 4.7 is known [P121].
- Sources not read in full: [AC], [Do], [Be], [Sc] (bibliographic data checked; cited for the general statements named, without theorem numbers); [CK1], [CK2], [KL] (abstracts read); [DA2], [DA3] are cited as described in [P120].

# 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[CCC] P. Candela, F. Chamizo, A. Córdoba, *On sets with missing differences in compact abelian groups*, arXiv:2408.09301v4; Acta Mathematica Hungarica 177 (2025), 297–325, <https://doi.org/10.1007/s10474-025-01574-8>

[P120] A. R. Pullagurla, *The Motzkin density of at most three missing differences generating an infinite subgroup of a compact abelian group equals the character bound $\kappa$ (discrete core formalized in Lean 4)*, preprint, Zenodo, 2026, <https://doi.org/10.5281/zenodo.25078174>

[P121] A. R. Pullagurla, *A full-rank lattice in $\mathbb{Z}^3$ for which no parity class of a fundamental parallelepiped contains a set of optimal Motzkin density (84 versus 86 of 216 vertices; computer-assisted), and the rank-one case*, preprint, Zenodo, 2026, <https://doi.org/10.5281/zenodo.25116991>

[DA2] C. Davis, GPT-6.2 Astra, *Motzkin density for two forbidden differences in compact abelian groups*, unrefereed proof, November 2026, repository `1337isnot1337/solved-conjectures`, commit `cc24f52`: <https://github.com/1337isnot1337/solved-conjectures/tree/cc24f52d1a135b3ba71f66695c6a75d447e56b82/results/two-difference-motzkin>

[DA3] C. Davis, GPT-6.2 Astra, *Haralambis's conjecture on three missing differences*, unrefereed proof, November 2026, same repository, commit `cc24f52`: <https://github.com/1337isnot1337/solved-conjectures/tree/cc24f52d1a135b3ba71f66695c6a75d447e56b82/results/haralambis-three-differences>

[AC] M. O. Albertson, K. L. Collins, *Homomorphisms of 3-chromatic graphs*, Discrete Mathematics 54 (1985), 127–132, <https://doi.org/10.1016/0012-365X(85)90073-1>

[Be] D. E. Bell, *A theorem concerning the integer lattice*, Studies in Applied Mathematics 56 (1977), 187–188, <https://doi.org/10.1002/sapm1977562187>

[CK1] J. Cervantes, M. Krebs, *Chromatic numbers of Cayley graphs of abelian groups: A matrix method*, arXiv:2303.06262v2; Linear Algebra and its Applications (2023), <https://doi.org/10.1016/j.laa.2023.07.016>

[CK2] J. Cervantes, M. Krebs, *Chromatic numbers of Cayley graphs of abelian groups: Cases of small dimension and rank*, arXiv:2303.06272v2; Quaestiones Mathematicae (2026), <https://doi.org/10.2989/16073606.2026.2699341>

[Do] J.-P. Doignon, *Convexity in cristallographical lattices*, Journal of Geometry 3 (1973), 71–85, <https://doi.org/10.1007/BF01949705>

[KL] M. Krebs, A. Leyva, *Chromatic numbers of rank-two Abelian Cayley graphs*, Graphs and Combinatorics (2026), <https://doi.org/10.1007/s00373-026-03080-2>; preprint arXiv:2511.03028v1.

[Sc] H. E. Scarf, *An observation on the structure of production sets with indivisibilities*, Proceedings of the National Academy of Sciences of the USA 74 (1977), 3637–3641, <https://doi.org/10.1073/pnas.74.9.3637>
