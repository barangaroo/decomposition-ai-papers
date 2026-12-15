---
title: "Examples at the limits of three reduction methods for Fuglede's conjecture over $\\mathbb{F}_2^8$ and $\\mathbb{F}_2^9$ (computer-assisted)"
author: "Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia)"
date: "2026-12-06 · doi:10.5281/zenodo.24829814 · Preprint, not peer reviewed"
header-includes:
  - '\AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}'
  - '\emergencystretch=3em'
---

# Abstract

Ferguson and Iosevich [FI] proved Fuglede's conjecture in $\mathbb{F}_2^8$ and reduced the conjecture in $\mathbb{F}_2^9$ to spectral sets of size $64$. Lin [Lin] has since posted an unrefereed, AI-produced preprint claiming a proof of the remaining case. This note records three explicit examples showing where three reduction methods stop working. They do not concern the truth of the conjecture.

1. *(Computational.)* An aperiodic $64$-point spectral set $\Lambda^{**} \subset \mathbb{F}_2^9$ whose Fourier support ($101$ points, full affine span) contains no $8$-point set $T$ with $T+T$ in the support; the largest such $T$ has $6$ points. So the support test of [FI, Lemma 2.1] cannot give a tiling complement for any spectral partner of $\Lambda^{**}$. The set $\Lambda^{**}$ itself tiles by $3$-dimensional subgroups ($112$ of them), so it is not a counterexample.
2. A triply-even $64$-point set $Q^* \subset \mathbb{F}_2^8$ that has the properties of the projected set recorded in [FI, Section 6.12] (the conditions on $c = W_{Q^*}/16$ listed there, three of which, $c(0)=4$, $\sum_{u\ne0}c(u)^2=48$ and $c*c=16c$, hold for every $64$-point set, so that the content is: triply even and no $3$-dimensional subspace in $\operatorname{supp} c$) but has no $4$-point tiling complement. Its largest orthogonal character family has exactly $32$ members (a coset bound and an explicit family); a nonnegative dual function of linear-programming type gives the weaker bound $42$ by a different argument. So these Fourier properties alone do not give a plane complement, and in Lin's Theorem 3.1 the threshold of $37$ orthogonal characters cannot be lowered to $32$.
3. Two examples on divisibility: [FI, Theorem 6.10] fails if its quarter-integral Fourier coefficients are replaced by eighth-integral ones; and the triply-even hypothesis of Lin's Theorem 3.1 (and of the plane-complement question left open in [FI, Section 6.12]) cannot be replaced by "doubly even", even with $48$ orthogonal characters.

All finite claims are checked in exact integer arithmetic by two separately written programs (one standard-library Python, one using a SAT solver), each in under one second on one core of an Apple M5 Max.

# 1. Introduction and prior work

Fuglede's conjecture [Fuglede 1974] asks whether a set tiles by translation exactly when it is spectral (its $L^2$ space has an orthogonal basis of characters). Tao disproved it in $\mathbb{R}^d$, $d \ge 5$, through a finite-field construction [Tao 2004]. Over $\mathbb{F}_2$, Kadowaki proved the conjecture in $\mathbb{F}_2^7$ [Kadowaki 2026]. Ferguson and Iosevich proved it in $\mathbb{F}_2^8$ ([FI, Theorem 1.1]; also [FI-b]) and proved that every tile of $\mathbb{F}_2^9$ is spectral, every spectral subset of $\mathbb{F}_2^9$ has power-of-two size, and every spectral set of size other than $64$ tiles by a linear subspace [FI, Theorem 1.2]. They also gave a $64$-point tile in $\mathbb{F}_2^9$ with no subspace complement [FI-c]. For $64$-point spectral sets in $\mathbb{F}_2^9$, [FI, Section 6] proves tiling under further hypotheses; in the cubic-rank-three branch it leaves open the case of four fibers of size $16$ [FI, Section 6.12], and [FI, Section 6.12] notes that the cases with other cubic tensor types also remain.

**Lin's claim.** Lin's preprint [Lin], posted on aiXiv on 28 November 2026 and stated there to have been produced with OpenAI and Anthropic models, claims that every $64$-point spectral set in $\mathbb{F}_2^9$ tiles ([Lin, Theorem 1.1]; with [FI, Theorem 1.2] this gives Fuglede's conjecture in $\mathbb{F}_2^9$, [Lin, Corollary 1.2]). Its Proposition 3.4 treats the uniform four-fiber case of [FI, Section 6.12], and its Proposition 3.2 the triply-even case, both through its Theorem 3.1: *a triply-even $64$-point set $Q \subset \mathbb{F}_2^8$ with a missing direction (a nonzero vector outside $Q+Q$) on which at least $37$ characters are mutually orthogonal has a plane complement.* The claim has not been refereed, and we have not checked its proof. We also obtained partial results on the uniform four-fiber case and on quarter-density sets with highly divisible spectra; Lin's claim, if correct, would supersede them, and they are not included. The examples kept here are not affected by the claim, and none of them contradicts it (Section 3, remarks).

**Search of the literature.** On 2026-12-06 we read [Lin] (v1, 32 pages) in full and searched its text for "clique", "aperiodic", "Delsarte", "linear program", "sharp", "6.10" and the explicit sets of this note. It uses the support test (its Lemma 2.1, a special case of [FI, Lemma 2.1(1)]) and coset bounds on orthogonal families (its Lemma 4.2, Section 6 and Table 5, which give bounds of $32$ or $36$ for the sets arising in its proof, without an explicit example attaining them), but it does not contain the sets $\Lambda^{**}$, $Q^*$, $Q_{\mathrm{OA}}$, $f_7$ or $h_{\min}$, nor Theorems 1–3 below, and it does not cite [FI, Theorem 6.10] by number. On 2026-12-06 we also searched arXiv (abstracts containing "Fuglede", newest first), Zenodo ("Fuglede" and related phrases) and the web; on 2026-12-04 we had searched OpenAlex and Semantic Scholar for works citing [FI] and [Kadowaki 2026] (OpenAlex refused queries on 2026-12-06 for rate limits). We found no other source containing these examples. This is a record of our search, not a claim of priority.

# 2. Notation

Elements of $\mathbb{F}_2^d$ are written as integers $0,\dots,2^d-1$ through their binary expansion, least significant bit first; addition is bitwise exclusive-or, and $x \cdot y \in \mathbb{F}_2$ is the dot product. For $f : \mathbb{F}_2^d \to \mathbb{Z}$, $W_f(u) := \sum_x f(x)(-1)^{u\cdot x}$ and $\widehat f := 2^{-d} W_f$; for a set $A$, $W_A := W_{\mathbf 1_A}$ and $\operatorname{supp} W_A := \{u : W_A(u) \ne 0\}$. $\operatorname{Per}(A) := \{t : A+t = A\}$, and $\dim_{\mathrm{aff}} A$ is the dimension of the span of $A + a_0$ for $a_0 \in A$. A pair $(E, \Lambda)$ with $|E| = |\Lambda|$ is *spectral* if $W_E(\lambda+\lambda') = 0$ for all distinct $\lambda, \lambda' \in \Lambda$. A set $\Sigma$ is an *orthogonal character family* on $Q$ if $W_Q(s+s') = 0$ for all distinct $s, s' \in \Sigma$. $T$ is a *tiling complement* of $E$ ($E \oplus T = \mathbb{F}_2^d$) if $|E||T| = 2^d$ and $(E+E)\cap(T+T) = \{0\}$. For $S \subseteq \mathbb{F}_2^d \setminus\{0\}$, $\omega(S)$ is the largest size of a set $T \ni 0$ with $(T+T)\setminus\{0\} \subseteq S$ (the clique number of the Cayley graph $\operatorname{Cay}(\mathbb{F}_2^d, S)$). A $64$-point set $A$ is *doubly even* if $8 \mid W_A$ and *triply even* if $16 \mid W_A$ (equivalently, every linear evaluation word on $A$ has weight divisible by $4$, respectively $8$).

# 3. Results

## Theorem 1 (support test, density 1/8)

*Status: computational result; every assertion is a finite exact computation checked by two programs (Section 5).*

Let $\Lambda^{**} = \bigcup_{i=0}^{3} \{a_i\} \times A_i \subset \mathbb{F}_2^3 \times \mathbb{F}_2^6 = \mathbb{F}_2^9$, element $(a, x)$ encoded as $64a + x$, with $(a_0,a_1,a_2,a_3) = (0,4,2,1)$ and
$$\begin{aligned}
A_0 &= \{16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 44, 45, 52, 53, 60, 61\}, \\
A_1 &= \{1, 2, 4, 7, 16, 19, 21, 22, 32, 36, 40, 44, 48, 52, 56, 60\}, \\
A_2 &= \{4, 7, 13, 14, 21, 22, 28, 31, 32, 34, 36, 38, 40, 42, 44, 46\}, \\
A_3 &= \{0, 6, 8, 14, 17, 23, 25, 31, 32, 35, 36, 39, 56, 59, 60, 63\}.
\end{aligned}$$
Then:

1. $|\Lambda^{**}| = 64$, $\operatorname{Per}(\Lambda^{**}) = \{0\}$, $\dim_{\mathrm{aff}} \Lambda^{**} = 9$, and $\Lambda^{**}$ is triply even, with value multiplicities of $W_{\Lambda^{**}}$ equal to $\{-32{:}\,1,\ -16{:}\,52,\ 0{:}\,411,\ 16{:}\,44,\ 32{:}\,3,\ 64{:}\,1\}$. Every affine hyperplane section has $16, 24, 32, 40$ or $48$ points.
2. $|\operatorname{supp} W_{\Lambda^{**}}| = 101$, its affine span is $\mathbb{F}_2^9$, and $\omega(\operatorname{supp} W_{\Lambda^{**}} \setminus\{0\}) = 6$, attained by $\{0, 1, 2, 64, 130, 449\}$. Hence no $8$-point $T$ satisfies $T + T \subseteq \operatorname{supp} W_{\Lambda^{**}}$, and [FI, Lemma 2.1(1)] cannot produce a tiling complement for any $E$ such that $(E, \Lambda^{**})$ is a spectral pair.
3. $\Lambda^{**}$ tiles: it has exactly $112$ three-dimensional subgroup tiling complements, among them $K_0 = \langle 11, 21, 448\rangle$; $E_0 := K_0^\perp$ is a spectrum of $\Lambda^{**}$; and the $64$-point set $E_8$ listed in Section 4.1 is a spectrum of $\Lambda^{**}$ with $\dim_{\mathrm{aff}} E_8 = 8$, $\operatorname{Per}(E_8) = \{0, 384\}$, which tiles by $\langle 1, 2, 64\rangle$.

For comparison, the $64$-point spectral set $B = L \times \mathbb{F}_2$ of [FI, Proposition 7.1] has $7$ nonzero periods, Fourier support of size $29$ spanning a $6$-dimensional subspace, no $3$-dimensional subspace in its support, and an $8$-point $T$ with $T + T = \operatorname{supp} W_B$ given in [FI]; our programs recompute $\omega(\operatorname{supp} W_B \setminus\{0\}) = 8$. In $\Lambda^{**}$ the set is aperiodic, the support spans $\mathbb{F}_2^9$, and the largest such $T$ has $6$ points.

*Remark (relation to [Lin]).* Theorem 1 limits one certificate, not the conjecture: by item 3, $\Lambda^{**}$ tiles, as [Lin, Theorem 1.1] requires. [Lin, Theorem 1.1] also asserts that a triply-even $64$-point spectral set has a $3$-dimensional subspace complement; $\Lambda^{**}$ is triply even and has $112$ of them. We did not check that every spectral partner of $\Lambda^{**}$ tiles; $E_0$ (a subspace) and $E_8$ do.

## Theorem 2 (the Fourier properties recorded in [FI, Section 6.12])

*Status: (a) and (b) computational results, (c) a short inequality applied to a computed function; all finite parts checked by two programs.*

Let
$$\begin{aligned}
Q^* = \{&0, 6, 7, 19, 22, 23, 29, 30, 34, 41, 42, 43, 44, 49, 56, 63, 72, 76, 79, 80, 83, 89, \\
&90, 91, 97, 98, 100, 101, 110, 116, 117, 125, 131, 134, 135, 141, 142, 144, 150, 151, \\
&161, 168, 175, 178, 185, 186, 187, 188, 192, 195, 201, 202, 203, 216, 220, 223, 228, \\
&229, 237, 241, 242, 244, 245, 254\} \subset \mathbb{F}_2^8.
\end{aligned}$$

**(a)** $|Q^*| = 64$, $\dim_{\mathrm{aff}} Q^* = 8$, $\operatorname{Per}(Q^*) = \{0, 144\}$, $Q^*$ is triply even, so $c := W_{Q^*}/16$ is integer-valued, and $c$ satisfies the conditions listed in [FI, Section 6.12]:
$$c(0) = 4,\qquad c(u) \in \mathbb{Z},\qquad \textstyle\sum_{u\ne 0} c(u)^2 = 48,\qquad c * c = 16\,c,$$
and $\operatorname{supp} c$ contains no $3$-dimensional subspace (indeed $|\operatorname{supp} c| = 43$ and $\omega(\operatorname{supp} c\setminus\{0\}) = 4$, attained by $\{0, 34, 70, 100\}$). Exactly $10$ nonzero vectors lie outside $Q^* + Q^*$, so $Q^*$ has missing directions, and $Q^*$ has no $4$-point tiling complement (in particular no plane complement).

**(b)** The largest orthogonal character family on $Q^*$ has exactly $32$ members. The coordinate subspace $\{0, 1, \dots, 31\} = \mathbb{F}_2^5 \times \{0\}$ is one; and every orthogonal family meets each coset of the $5$-dimensional subspace $H = \langle 1, 2, 36, 104, 144\rangle$ in at most $4$ points.

**(c)** Let $P = \{0, 100, 189, 217\}$, $B = \{38, 46, 74, 78, 99, 111\}$ and $h_{\min} := 2\cdot\mathbf 1_P + \mathbf 1_{\{0,248\}} * (2\delta_0 + \mathbf 1_B)$. Then $h_{\min} \ge 0$ has $17$ support points, all in $\operatorname{supp} W_{Q^*}$, $h_{\min}(0) = 4$, $\sum_u h_{\min}(u) = 24$, and $W_{h_{\min}}$ takes the values $0, 8, 16, 24$ with multiplicities $148, 92, 12, 4$. Hence every orthogonal family $\Sigma$ on $Q^*$ has $|\Sigma| \le 256\cdot 4/24 = 128/3$, that is $|\Sigma| \le 42$.

The identities $c(0) = 4$, $\sum_{u \ne 0} c(u)^2 = 48$ and $c * c = 16c$ hold for every $64$-point subset of $\mathbb{F}_2^8$ (by $W_Q(0) = |Q|$, Parseval, and $W_Q * W_Q = 256\, W_Q$ for an indicator), and $c \in \mathbb{Z}$ is the triply-even property. So the content of (a) is: triply even, no $3$-dimensional subspace in $\operatorname{supp} c$, and no plane complement. These properties do not imply a plane complement; and $Q^*$ carries no $48$-character family, so it does not arise from the uniform four-fiber case. Part (b) is sharper than (c); we keep (c) because it is a short dual certificate of a different kind that already excludes $48$.

*Remark (relation to [Lin, Theorem 3.1]).* $Q^*$ is triply even, has a missing direction and no plane complement, and carries $32$ mutually orthogonal characters. So the statement of [Lin, Theorem 3.1] becomes false if its threshold $37$ is replaced by any number $\le 32$. Since $32 < 37$, $Q^*$ is consistent with that theorem. We do not know whether the threshold can be lowered to any of $33, \dots, 36$.

## Theorem 3 (divisibility hypotheses of [FI, Theorem 6.10] and [Lin, Theorem 3.1] cannot be weakened by a factor of 2)

*Status: (a) proved by hand; in (b) the orthogonality of $\Sigma_{48}$ is proved by hand and the other properties are computational. All finite parts are checked by two programs.*

**(a) Half density, [FI, Theorem 6.10].** [FI, Theorem 6.10] states that a balanced $f : \mathbb{F}_2^r \to \{-1, 1\}$ with $\widehat f(s) \in \frac14\mathbb{Z}$ for all $s$ and triangle-free Fourier support has an antiperiod. Let $a = (a_z)_{z \in \mathbb{F}_2^3} = (1, 1, 1, 2, 2, 4, 8, 15)$ (index $z = 0,\dots,7$) and $f_7(x, z) := (-1)^{a_z \cdot x}$ on $\mathbb{F}_2^4 \times \mathbb{F}_2^3$. Then $f_7$ is balanced and has no nonzero period, the set $\{f_7 = -1\}$ has affine span $\mathbb{F}_2^7$, $\widehat f_7 \in \frac18\mathbb{Z}$ (and not $\subset \frac14\mathbb{Z}$), $\operatorname{supp}\widehat f_7$ has $36$ points, lies in $\{1,2,4,8,15\}\times\mathbb{F}_2^3$ and is triangle-free, yet $f_7$ has no antiperiod.

**(b) Quarter density, triply even versus doubly even.** Let $Q_{\mathrm{OA}} \subset \mathbb{F}_2^5 \times \mathbb{F}_2^3 = \mathbb{F}_2^8$, element $(u, v)$ encoded as $8u + v$, be the union of eight affine $3$-flats $A_y \times \{y\}$, each $A_y \subset \mathbb{F}_2^5$ an orthogonal array $\mathrm{OA}(8,5,2,2)$:
$$\begin{aligned}
Q_{\mathrm{OA}} = \{&6, 8, 9, 11, 13, 16, 18, 28, 34, 35, 36, 39, 49, 53, 54, 63, 68, 79, 83, 85, 87, 89, \\
&90, 94, 96, 97, 106, 109, 110, 120, 123, 124, 129, 133, 135, 138, 140, 155, 158, 159, \\
&160, 174, 179, 180, 184, 185, 186, 189, 194, 195, 198, 200, 208, 209, 212, 221, 229, \\
&233, 235, 236, 239, 242, 246, 247\}.
\end{aligned}$$
Then $\dim_{\mathrm{aff}} Q_{\mathrm{OA}} = 8$, $Q_{\mathrm{OA}}$ is doubly even but not triply even, $\Sigma_{48} := \{0, 1, 2, 4, 8, 16\} \times \mathbb{F}_2^3$ is a $48$-character orthogonal family on $Q_{\mathrm{OA}}$, exactly $6$ nonzero vectors lie outside $Q_{\mathrm{OA}} + Q_{\mathrm{OA}}$, and $Q_{\mathrm{OA}}$ has no $4$-point tiling complement.

In [FI, Section 6.12] the projected set $Q$ is triply even and carries a $48$-character family, and a plane complement is the open question there; (b) shows that with "doubly even" in place of "triply even" a plane complement can fail. In the same way, [Lin, Theorem 3.1] becomes false if "triply even" is replaced by "doubly even", even with $48$ orthogonal characters. Neither example contradicts [FI] or [Lin].

# 4. Proofs

## 4.1 Theorem 1

Every statement is a finite exact computation (Section 5): enumeration of periods; GF(2) elimination for affine spans; exact Walsh transforms; section sizes $(64 \pm W_{\Lambda^{**}}(u))/2$; the clique number by exhaustive branch-and-bound over the $100$ nonzero support points (a maximum clique may be translated to contain $0$), confirmed by Bron–Kerbosch search and by SAT; enumeration of all $3$-dimensional subgroups among the $121$ nonzero vectors outside $\Lambda^{**} + \Lambda^{**}$; direct checks that $|\Lambda^{**} + K_0| = 512$, that $(E_0, \Lambda^{**})$ and $(E_8, \Lambda^{**})$ are spectral pairs, and that $|E_8 + \langle 1, 2, 64\rangle| = 512$, where
$$\begin{aligned}
E_8 = \{&0, 39, 43, 45, 51, 53, 62, 71, 75, 77, 83, 85, 89, 94, 96, 121, 135, 153, 158, 160, 170, 172, \\
&178, 180, 185, 192, 202, 204, 210, 212, 231, 254, 263, 281, 286, 288, 298, 300, 306, 308, \\
&313, 320, 330, 332, 338, 340, 359, 382, 384, 423, 427, 429, 435, 437, 446, 455, 459, \\
&461, 467, 469, 473, 478, 480, 505\}.
\end{aligned}$$
The consequence in item 2 is [FI, Lemma 2.1(1)], which requires $|T| = 512/64 = 8$. $\square$

## 4.2 Theorem 2

(a) is a finite computation, including $c * c = 16c$ at all $256$ points; a $4$-point tiling complement translated to contain $0$ would be a set $\{0, a, b, d\}$ whose six pairwise sums are all among the $10$ missing directions, and an exhaustive search finds none.

(b) The lower bound: $W_{Q^*}(u) = 0$ for every $u \in \{1, \dots, 31\}$ (computed), and $\{0,\dots,31\}$ is a subspace, so it is an orthogonal family. The upper bound: let $\Sigma$ be an orthogonal family and $x + H$ a coset of $H$ meeting $\Sigma$, say in $s_0$. Then $C := (\Sigma \cap (x+H)) + s_0$ contains $0$, lies in $H$, and $(C + C)\setminus\{0\} \subseteq Z := \{u \ne 0 : W_{Q^*}(u) = 0\}$. An exhaustive search over the vectors of $H \cap Z$ (confirmed by Bron–Kerbosch and SAT) shows that such a $C$ has at most $4$ elements. Summing over the $8$ cosets of $H$ gives $|\Sigma| \le 32$. The same coset method appears in [Lin, Section 6] for other sets.

(c) Let $h : \mathbb{F}_2^8 \to \mathbb{Z}$ satisfy $\operatorname{supp} h \subseteq \operatorname{supp} W_{Q^*}$, $h(0) > 0$, $\sum_u h(u) > 0$ and $W_h \ge 0$. For an orthogonal family $\Sigma$, $(\mathbf 1_\Sigma * \mathbf 1_\Sigma)(u) = 0$ for every $u \ne 0$ with $W_{Q^*}(u) \ne 0$. By Parseval,
$$|\Sigma|^2 \sum_u h(u) = W_h(0)\,W_\Sigma(0)^2 \le \sum_x W_h(x)\, W_\Sigma(x)^2 = 256 \sum_u h(u)\,(\mathbf 1_\Sigma * \mathbf 1_\Sigma)(u) = 256\, h(0)\,|\Sigma|,$$
so $|\Sigma| \le 256\, h(0)/\sum_u h(u)$. The stated properties of $h_{\min}$ are computed exactly, giving $|\Sigma| \le 128/3$. $\square$

## 4.3 Theorem 3

**(a)** For fixed $z$, $x \mapsto (-1)^{a_z \cdot x}$ is a character of $\mathbb{F}_2^4$, so
$$\widehat f_7(u, v) = \frac{1}{128} \sum_{z} (-1)^{v\cdot z} \sum_{x} (-1)^{(u + a_z)\cdot x} = \frac18 \sum_{z :\, a_z = u} (-1)^{v \cdot z} \in \tfrac18\mathbb{Z}.$$
Since $0 \notin S_5 := \{1, 2, 4, 8, 15\}$, $\widehat f_7(0,0) = 0$. The support lies in $S_5 \times \mathbb{F}_2^3$. Each element of $S_5$ has weight $1$ or $4$ and each sum of two distinct elements has weight $2$ or $3$, so $S_5$ is sum-free and $S_5 \times \mathbb{F}_2^3$ is triangle-free. For $u \in S_5$, $\widehat f_7(u, 0) = |\{z : a_z = u\}|/8 > 0$. An antiperiod $(t_x, t_z)$ would need $t_x \cdot u = 1$ for all five $u \in S_5$; summing, $t_x \cdot (1+2+4+8+15) = t_x \cdot 0 = 0$, a contradiction. A nonzero period with $t_z \ne 0$ would need $a_{z+t_z} = a_z$ for all $z$, impossible as the value $4$ occurs once; with $t_z = 0$ it would need $t_x \perp S_5$, impossible as $S_5$ spans $\mathbb{F}_2^4$. The support size $36$ and the span of $\{f_7 = -1\}$ are computed. $\square$

**(b)** For an $\mathrm{OA}(8,5,2,2)$ flat $A \subset \mathbb{F}_2^5$, $W_A(u) = 0$ whenever $u$ has weight $1$ or $2$, and $W_A(u) \in \{0, \pm 8\}$ always. Hence $W_{Q_{\mathrm{OA}}}(u, v) = \sum_y (-1)^{v\cdot y} W_{A_y}(u) \in 8\mathbb{Z}$, it vanishes when $u$ has weight $1$ or $2$, and $W_{Q_{\mathrm{OA}}}(0, v) = 8\sum_y (-1)^{v\cdot y} = 0$ for $v \ne 0$. A difference of two distinct elements of $\Sigma_{48}$ is $(0, v)$ with $v \ne 0$ or $(u, v)$ with $u$ of weight $1$ or $2$, so $\Sigma_{48}$ is orthogonal. The remaining properties (each fiber $A_y$ is an $\mathrm{OA}(8,5,2,2)$ affine $3$-flat, the affine span, a value of $W_{Q_{\mathrm{OA}}}$ not divisible by $16$, the $6$ missing directions, no $4$-point complement) are computed. $\square$

# 5. Verification

The archive contains `verify/verify_all.py` (standard library only, exact integer arithmetic, no floating point; Theorems 1–3, the [FI, Proposition 7.1] comparison, and $12$ built-in mutations), `verify/independent_check.py` (written separately: Walsh transforms as direct character sums, spectral pairs via $HH^{\mathsf T} = 64I$, clique numbers by Bron–Kerbosch search and by SAT through PySAT with CaDiCaL 1.5.3; $6$ built-in mutations), `verify/witnesses_consistency.py` (every set in `data/witnesses.json` occurs literally in both verifiers), `verify/mutation_test.py` (changes one witness value in a fresh copy of the package, six times, and requires a nonzero exit each time), and `verify/run_all.sh`, which runs all of these, an audit of `verify_all.py` for float literals and the `/` operator, and a check that every program refuses to run under `python -O`.

**Command and expected output.** From the unpacked archive: `bash verify/run_all.sh`. The last line of `logs/run_all_summary.log` is `ALL SIX STEPS EXITED 0`; `logs/verify_all.log` ends with `[OK] ALL 4 CHECKS COMPLETED (exact integer arithmetic, standard library only); summary written to verify/summary.json.` and `logs/independent_check.log` with `[OK] ALL INDEPENDENT CHECKS COMPLETED.` Every `[OK]` or `[PASS]` line is printed only after the assertions before it succeed; a failed assertion exits nonzero.

**Runtime.** Apple M5 Max, one thread, Python 3.9.6, PySAT 1.9.dev24: under $0.1$ s for `verify_all.py`, under $0.3$ s for `independent_check.py`, under $1$ s for the mutation test (times of the archived run are in `logs/run_all_summary.log`).

**What is checked and what is not.** The programs check every finite statement in Theorems 1–3 and the stated properties of the [FI, Proposition 7.1] example; the clique numbers $6$, $8$ and $4$ and the per-coset bound $4$ in Theorem 2(b) are each found by branch-and-bound and by Bron–Kerbosch search, and also by SAT. The SAT calls emit no DRAT/LRAT proofs, so those results are not independently certified; the two search-based computations do not depend on them. The programs do not check the short hand-written arguments of Section 4 (the coset argument, the Parseval inequality, and the proofs of Theorem 3), nor any result of [FI] or [Lin].

# 6. Scope and limits

- These are examples about methods. They do not prove or disprove Fuglede's conjecture in $\mathbb{F}_2^9$, and they do not test the correctness of [Lin].
- Theorem 1 does not show that the support test fails for every $64$-point spectral set without an $8$-point clique in some other configuration; it shows one such set. We did not check whether all spectral partners of $\Lambda^{**}$ tile.
- In Theorem 2 we do not know whether a set with the properties of (a) can carry $33$ to $36$ orthogonal characters.
- Statements of [FI] are cited from the LaTeX source of arXiv:2610.30712v1, and statements of [Lin] from its v1 PDF; theorem and section numbers refer to those versions. We have not checked the proofs in either.
- No proof-assistant formalization. The hand-written steps have not been checked by an outside expert.
- Code: MIT licence, written for this work; PySAT and CaDiCaL (MIT licence) are not included.

# 7. AI disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

# References

- [FI] S. J. Ferguson and J. Iosevich, *Fuglede's conjecture holds in $\mathbb{F}_p^d$ for $p=2, d=8$ and $p=11, d=3$*, preprint, arXiv:2610.30712v1 (October 2026).
- [FI-b] S. J. Ferguson and J. Iosevich, *Fuglede's conjecture holds in eight dimensions over the field with two elements*, preprint, arXiv:2610.36417v1 (October 2026).
- [FI-c] S. J. Ferguson and J. Iosevich, *Tiling without a subspace complement: a sharp counterexample in dimension nine over the field with two elements*, preprint, arXiv:2610.42005v1 (October 2026).
- [Fuglede 1974] B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic problem*, J. Funct. Anal. **16** (1974), 101–121. doi:10.1016/0022-1236(74)90072-X.
- [Kadowaki 2026] A. Kadowaki, *Fuglede's conjecture holds in $\mathbb{F}_2^7$*, preprint, arXiv:2610.24022v1 (October 2026).
- [Lin] Z. Lin, *Spectral sets tile the nine-dimensional binary vector space*, preprint (unrefereed), aiXiv:2611.03171v1, 28 November 2026, https://aixiv.online/abs/2611.03171; code archived as *math-conjecture-blitz: proofs and counterexamples for open conjectures*, Zenodo, version 1.2, doi:10.5281/zenodo.24626405 (all versions: doi:10.5281/zenodo.24593180).
- [Tao 2004] T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Math. Res. Lett. **11** (2004), 251–258. doi:10.4310/MRL.2004.v11.n2.a8; arXiv:math/0306134.
