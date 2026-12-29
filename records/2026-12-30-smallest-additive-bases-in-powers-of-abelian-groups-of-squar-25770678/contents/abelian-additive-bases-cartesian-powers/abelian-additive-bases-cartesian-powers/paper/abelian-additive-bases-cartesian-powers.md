# Abstract

For a finite abelian group $H$ and an integer $h \ge 2$, an additive basis of order $h$ is a set $A \subseteq H$ such that every element of $H$ is a sum of $h$ elements of $A$; counting sums gives $|A| \ge (h!\,|H|)^{1/h} - (h-1)$. Let $G$ be a finite abelian group of squarefree exponent, so $G \cong \prod_{j=1}^{s} \mathbb{F}_{p_j}^{r_j}$ with distinct primes $p_j$, and order its primary components so that $q_1 < \dots < q_s$, where $q_j = p_j^{r_j}$. We prove that if $q_k > q_1 q_2 \cdots q_{k-1}$ for every $k \ge 2$, then the smallest additive basis of order $h$ of the Cartesian power $G^n$ has size $(1+o(1))(h!\,|G|^n)^{1/h}$ as $n \to \infty$, for every fixed $h \ge 2$. The same holds for restricted bases (sums of $h$ distinct elements) unless $G$ is an elementary abelian $2$-group and $h = 2$, where no restricted basis exists. The hypothesis holds for every elementary abelian $p$-group, every squarefree-exponent group with two primes, and for example for $\mathbb{Z}_{42}$; it fails for $\mathbb{Z}_{30}$. As consequences, for these groups $\nu_1(G^n)/|G|^{n/2} \to \sqrt{2}$ and $\nu_{2^t}(G^n)/(2^{t/2}|G|^{n/2}) \to 1$ for every $t \ge 1$, where $\nu_g$ is the least size of a set whose ordered pair sums represent every element at least $g$ times; and on $\mathbb{F}_2^r$ also $\nu_{2^t-1}(G^n)/(\sqrt{2^t-1}\,|G|^{n/2}) \to \sqrt{2^t/(2^t-1)}$. This answers, for $g = 1$, for $g = 2^t$ and (on $\mathbb{F}_2^r$) for $g = 2^t - 1$, the question of Li and Yip whether $\lim_{n\to\infty} \nu_g(G^n)/(\sqrt{g}\,|G|^{n/2})$ exists; other $g$ and other groups remain open. For elementary abelian $2$-groups, Theorem 1(a) and the limits for $g = 1$ and $g = 2^t$ already follow from Jian's result on binary linear covering codes; there the new statements are the restricted bases for $h \ge 3$ and the identity $\nu_{2^t-1} = \nu_{2^t}$. The construction adapts the random prefix, hyperplane lift and Vandermonde extension that Jian and the GitHub user Norm90732 used for binary linear covering codes, and adds a step that turns lists with repeated entries into sets, and a cascade over the primes. The proofs are written out in full and were checked by AI referees, not by peer review. Two exact integer programs verify four finite instances of the construction, with up to $248{,}832$ group elements.

# 1. Introduction and prior work

## 1.1 The question

Let $(H,+)$ be a finite abelian group and $A \subseteq H$ a set. For an integer $h \ge 2$ write
$$hA = \{a_1 + \dots + a_h : a_i \in A\}, \qquad h\hat{\;}A = \{a_1 + \dots + a_h : a_i \in A \text{ pairwise distinct}\}.$$
The set $A$ is an *additive basis of order $h$* if $hA = H$ and a *restricted additive basis of order $h$* if $h\hat{\;}A = H$. Let $\nu^{(h)}(H)$ and $\hat{\nu}^{(h)}(H)$ be the least sizes of such sets, with $\hat{\nu}^{(h)}(H) = +\infty$ if no restricted basis exists. Following Li and Yip [4], for $y \in H$ let $r_{A+A}(y) = |\{(a_1,a_2) \in A \times A : a_1 + a_2 = y\}|$; for an integer $1 \le g \le |H|$ the set $A$ is a *$g$-additive basis* if $r_{A+A}(y) \ge g$ for all $y$, and $\nu_g(H)$ is the least size of one. Thus $\nu_1 = \nu^{(2)}$.

Counting gives $\nu^{(h)}(H) \ge (h!\,|H|)^{1/h} - (h-1)$, $\hat{\nu}^{(h)}(H) \ge (h!\,|H|)^{1/h}$, $\nu_1(H) \ge \sqrt{2|H| + 1/4} - 1/2$ and $\nu_g(H) \ge \sqrt{g|H|}$ for $g \ge 2$ (Lemma 6; the last two are [4, Lemma 1.3]). Li and Yip [4] study $\nu_g(G^n)$ and the difference analogue $\eta_g(G^n)$ for a fixed finite abelian group $G$ as $n \to \infty$. For difference bases they prove that $\lim_{n\to\infty} \eta_g(G^n)/(\sqrt{g}\,|G|^{n/2})$ exists for every fixed $g$ when $G = G_2 \times H \times H$ with $G_2$ an admissible $2$-group of square order and $|H|$ odd [4, Theorem 1.8]. They note that the same approach does not apply to additive bases, because the lower bound for $\nu_1$ already rules out $\nu_1(G^n) = (1+o(1))|G|^{n/2}$ [4, Section 1.3], and in Section 5 they ask, as their Open Question (2), whether results similar to Theorem 1.8 hold for $g$-additive bases, that is, whether $\lim_{n\to\infty} \nu_g(G^n)/(\sqrt{g}\,|G|^{n/2})$ exists for each fixed $g$.

## 1.2 Known results

Table 1 lists the results we know that bound the same quantities. For arbitrary finite groups, Kozma and Lev proved $\nu_1(H) \le \frac{4}{\sqrt{3}}\sqrt{|H|}$ [3], as cited in [4, Result 1.1]. For abelian $H$ whose order is a square, or cyclic $H$, Bertram and Herzog proved $\nu_1(H) < 2\sqrt{|H|}$ [1], as cited in [4, Section 1]. Li and Yip proved $\limsup_{n\to\infty} \nu_g(G^n)/(\sqrt{g}\,|G|^{n/2}) = 1 + O_G(g^{-1/2})$ for every finite abelian $G$ with $|G| > 1$ [4, Theorem 1.6], and their Lemma A.1 [4, Appendix A] with $k = 2$ gives $\nu_2(\mathbb{Z}_{p^s}^{2n}) \le 2(p^{sn} - 1)$ when $p^{sn} \ge 4$. For $G = \mathbb{Z}_2$, Jian [2] proved that the shortest binary linear code of redundancy $r$ and covering radius $R$ has length asymptotic to $(R!\,2^r)^{1/R}$; adding the zero vector to the columns of a parity-check matrix gives an additive basis of order $R$ of $\mathbb{F}_2^r$. Since this holds for every redundancy $r$, it gives Theorem 1(a) below for every elementary abelian $2$-group $G = \mathbb{F}_2^r$; with Lemma 6, $\nu_2 = \nu_1$ on $\mathbb{F}_2^m$ (second case in the proof of Theorem 2(b)) and the product construction [4, Corollary 2.2(1)], it also gives Theorem 2 for these groups. For $G = \mathbb{F}_2^r$ the new statements of this paper are therefore Theorem 1(b) for $h \ge 3$ and the identity $\nu_{2^t-1} = \nu_{2^t}$ of Corollary 3. For covering radius two, Jian [2, Section 1] reports that Kohlmeyer and Kruer [10] obtained the binary linear covering density $1$ with quadratic maps and that JenW1N [9] gave a Lean proof via a sum basis; we have not read [9] or [10]. The GitHub user Norm90732 formalised a version of Jian's argument in Lean 4 [6]. For cyclic groups $\mathbb{Z}/N\mathbb{Z}$ with $N \to \infty$, the repository of the GitHub user tomato414941 [7] states, with Lean 4 proofs, that restricted bases of order $h$ of size $(1+o(1))(h!\,N)^{1/h}$ exist for every large $N$; this concerns a single cyclic group, not powers of a fixed group. Of these, [2], [6] and [7] are unreviewed.

Table: Results on the same quantities. "Ratio" is the size divided by $(h!\,|G|^n)^{1/h}$ (for $\nu^{(h)}$, $\hat\nu^{(h)}$) or by $\sqrt{g}\,|G|^{n/2}$ (for $\nu_g$, $g \ge 2$); the counting bounds give ratio at least $1 - o(1)$.

| Source | Groups | Quantity | Bound |
|:---------------|:--------------------------|:--------------|:-----------------------------------|
| Kozma–Lev [3] | every finite group $H$ | $\nu_1(H)$ | $\le \frac{4}{\sqrt 3}\sqrt{|H|} \approx 2.309\sqrt{|H|}$ |
| Bertram–Herzog [1] | abelian, $|H|$ a square, or cyclic | $\nu_1(H)$ | $< 2\sqrt{|H|}$ |
| Li–Yip [4, Thm 1.6] | $G^n$, every finite abelian $G$ | $\nu_g(G^n)$ | $\limsup$ ratio $= 1 + O_G(g^{-1/2})$ |
| Li–Yip [4, Lemma A.1] | $\mathbb{Z}_{p^s}^{2n}$, $p^{sn} \ge 4$ | $\nu_1 \le \nu_2$ | $\nu_2 \le 2(p^{sn}-1)$: ratio $\to \sqrt 2$ for $\nu_2$ |
| Kohlmeyer–Kruer [10]; JenW1N [9] (as cited in [2]) | $\mathbb{F}_2^n$ | $\nu^{(2)} = \nu_1$ | binary linear covering density $1$ at radius two, along a sequence of $n$ (as reported in [2]) |
| Jian [2]; Norm90732 [6] | $(\mathbb{F}_2^r)^n$ | $\nu^{(h)}$; hence $\nu_1$, $\nu_{2^t}$ | ratio $\to 1$ (from linear covering codes) |
| tomato414941 [7] | $\mathbb{Z}/N\mathbb{Z}$, $N \to \infty$ | $\hat\nu^{(h)}$ | ratio $\to 1$ (one cyclic group, not $G^n$) |
| This paper, Theorems 1–2 | $G^n$, $G$ as in (1) below, new unless $G = \mathbb{F}_2^r$ (then only $\hat\nu^{(h)}$, $h \ge 3$) | $\nu^{(h)}$, $\hat\nu^{(h)}$, $\nu_1$, $\nu_{2^t}$ | ratio $\to 1$; $\nu_1(G^n)/|G|^{n/2} \to \sqrt 2$ |
| This paper, Corollary 3 | $(\mathbb{F}_2^r)^n$ | $\nu_{2^t - 1}$ | ratio $\to \sqrt{2^t/(2^t-1)}$ |

## 1.3 Method and credit

Our construction follows the three steps of Jian [2] for binary linear coverings, also formalised by Norm90732 [6]: a random list in which every element of a small group has many pairwise disjoint representations [2, Lemma 3.1], a simultaneous lift by hyperplanes over $\mathbb{F}_Q \subset \mathbb{F}_{Q^{\ell}}$ that divides the normalised size by $Q$ [2, Lemma 4.1], and a Vandermonde extension that grows the group without changing the normalised size [2, Lemma 2.1], [6, theorem `Green40Research.lifted_cover`]; this extension is the basic $q^m$-concatenating Construction QM of covering-code theory, as described by Davydov, Marcugini, Pambianco and Wu [8, Section 3] and cited by Jian. Norm90732's Lean statement of it holds over any commutative monoid and any field. Figure 1 shows the steps. What is new here is (i) carrying the first two steps to an arbitrary prime $p_1$ with an extra finite abelian factor $H_0$ (Lemmas 7 and 8); (ii) a way to turn a list with repeated entries into a set (Lemma 9(ii)–(iv)): repeated entries are replaced, inside one Vandermonde block, by distinct nonzero field elements with sum zero, which needs an extension of degree at least $2$; and (iii) a cascade of Vandermonde stages over the primes in the order $q_1 < \dots < q_s$, which needs $q_k > q_1 \cdots q_{k-1}$ so that each new field has enough distinct evaluation points (Section 3.6). Proposition 4 shows why the primes cannot simply be treated one at a time: a Cartesian product of bases of the primary parts is too large by the factor $(h!)^{(s-1)/h}$.

![Schematic. The three steps of the construction in the proof of Theorem 1 for one residue class of $n$, and the output. The inset shows, over the reals and for $Q = 3$, the $Q+1$ lines through $0$ in the plane $E^2$ reserved for one element $y$ in Lemma 8; over $E$ these lines are the kernels of $s - \lambda t$. Parameters $u$, $\ell = hu+1$ and the exponents $e_k(n)$ are omitted. Drawn from the TikZ source `paper/figure1.tex` in the archive.](figure1.pdf){width=100%}

## 1.4 Search for earlier work

Apart from the case $G = \mathbb{F}_2^r$ described in Section 1.2, we found no earlier proof of Theorems 1 and 2 or Corollary 3. We searched arXiv, OpenAlex and Crossref (including works citing [4] and later works of its first author), zbMATH Open, TheoremSearch, Zenodo (also sorted by date), DataCite, and GitHub (code, issues, pull requests and repositories, including trackers of AI-produced mathematics), with the problem's source [4] and the objects in words, on 30 December 2026; the archive contains the search log. This is not a claim of priority.

# 2. Results

Throughout, $G$ is a finite abelian group of squarefree exponent, written as
$$G \cong \prod_{j=1}^{s} \mathbb{F}_{p_j}^{r_j}, \qquad p_1, \dots, p_s \text{ distinct primes}, \quad r_j \ge 1, \quad q_j := p_j^{r_j}, \quad q_1 < q_2 < \dots < q_s, \tag{1}$$
and satisfying the growth condition
$$q_k > q_1 q_2 \cdots q_{k-1} \qquad \text{for every } k \in \{2, \dots, s\}. \tag{2}$$
The $q_j$ are pairwise coprime, hence distinct, so the ordering is possible; it is by $q_j$ and may differ from the order of the primes (for $\mathbb{Z}_2 \times \mathbb{Z}_6 \cong \mathbb{F}_3 \times \mathbb{F}_2^2$ one has $q_1 = 3 < 4 = q_2$). Condition (2) is empty for $s = 1$ and automatic for $s = 2$. It holds for $\mathbb{Z}_{42}, \mathbb{Z}_{66}, \mathbb{Z}_{78}$ ($q_3 = 7, 11, 13 > 6$) and $\mathbb{Z}_{110}$ ($11 > 10$), and fails for $\mathbb{Z}_{30}$ ($5 < 6$) and $\mathbb{Z}_{70}$ ($7 < 10$).

**Theorem 1 (bases of order $h$).** *Let $G$ satisfy (1) and (2), and let $h \ge 2$ be fixed. As $n \to \infty$ through all positive integers:*

*(a) $\nu^{(h)}(G^n) = (1+o(1))(h!\,|G|^n)^{1/h}$.*

*(b) If $(G,h)$ is not of the form $(\mathbb{F}_2^r, 2)$, then $\hat{\nu}^{(h)}(G^n) < \infty$ for all large $n$ and $\hat{\nu}^{(h)}(G^n) = (1+o(1))(h!\,|G|^n)^{1/h}$. If $G \cong \mathbb{F}_2^r$ and $h = 2$, then $0 \notin 2\hat{\;}A$ for every $A \subseteq G^n$, so $\hat{\nu}^{(2)}(G^n) = +\infty$.*

**Theorem 2 ($g$-additive bases, $g = 1$ and $g = 2^t$).** *Let $G$ satisfy (1) and (2). Then*
$$\lim_{n\to\infty} \frac{\nu_1(G^n)}{|G|^{n/2}} = \sqrt{2} \qquad \text{and} \qquad \lim_{n\to\infty} \frac{\nu_{2^t}(G^n)}{2^{t/2}\,|G|^{n/2}} = 1$$
*for every fixed $t \ge 1$ (for $n \ge t$, so that $|G|^n \ge 2^t$ and $\nu_{2^t}(G^n)$ is defined). In particular the limit $\lim_{n\to\infty} \nu_g(G^n)/(\sqrt{g}\,|G|^{n/2})$ of Li and Yip's Open Question (2) [4, Section 5] exists for these groups and equals $\sqrt 2$ for $g = 1$ and $1$ for $g = 2^t$.*

**Corollary 3 ($g = 2^t - 1$ on elementary abelian $2$-groups).** *Let $G \cong \mathbb{F}_2^r$ with $r \ge 1$, and let $t \ge 1$. For every $n$ with $rn \ge t + 2$, $\nu_{2^t-1}(G^n) = \nu_{2^t}(G^n)$. Consequently*
$$\lim_{n\to\infty} \frac{\nu_{2^t-1}(G^n)}{\sqrt{2^t-1}\,|G|^{n/2}} = \sqrt{\frac{2^t}{2^t-1}}.$$
*For $g = 3$ this limit is $2/\sqrt3$.*

**Proposition 4 (products of bases of the factors).** *Let $H_1, \dots, H_s$ ($s \ge 2$) be finite abelian groups, $h \ge 2$, and $A_j \subseteq H_j$ with $hA_j = H_j$. Then $A = A_1 \times \dots \times A_s$ satisfies $hA = H := \prod_j H_j$ and, with $\mathcal{D}_h(B;K) := |B|^h/(h!\,|K|)$,*
$$\mathcal{D}_h(A;H) = (h!)^{s-1} \prod_{j=1}^{s} \mathcal{D}_h(A_j;H_j).$$
*Hence if $G = \prod_{j=1}^s G_j$ with $|G_j| \ge 2$ and $A^{(n)} = \prod_j A_j^{(n)}$ with $hA_j^{(n)} = G_j^n$, then $\liminf_{n\to\infty} |A^{(n)}|/(h!\,|G|^n)^{1/h} \ge (h!)^{(s-1)/h} > 1$.*

**Computational result 5 (finite instances).** *The four sets $A$ in Table 2, stored in the archive, are sets (no repeated elements) with $\min_y r_{A+A}(y) = 2$ and $\min_y |\{\{a,b\} \subseteq A : a \ne b,\ a + b = y\}| = 1$ over all $y$ in the stated group; so each is a restricted additive basis of order $2$ and a $2$-additive basis. Their normalised sizes $|A|^2/(2|G^n|)$ are as listed.*

Table: The four stored sets of Computational result 5 and the step of the construction each one exercises. They illustrate the steps on small groups; their normalised sizes are far from $1$, as expected for such small parameters.

| Group | $|G^n|$ | $|A|$ | $|A|^2/(2|G^n|)$ | Step exercised |
|:-------------|------:|-----:|:----------------|:----------------------------------------|
| $\mathbb{F}_3^{10}$ | $59{,}049$ | $1{,}041$ | $120409/13122 \approx 9.1761$ | hyperplane lift with $Q = 3$, $\mathbb{F}_3 \subset \mathbb{F}_{27}$, $L = 13$, in a compressed form with $D = 3$ coordinates; the $1{,}053$-entry list has $12$ repeated entries |
| $\mathbb{F}_3^{5}$ | $243$ | $34$ | $578/243 \approx 2.3786$ | Lemma 9 with $e = 2$ ($\mathbb{F}_9$) on the list $(0,0,1,1)$ in $\mathbb{F}_3$; the $36$-entry list gives a $34$-element set |
| $(\mathbb{Z}/6\mathbb{Z})^4$ | $1{,}296$ | $80$ | $200/81 \approx 2.4691$ | two stages, $q_1 = 2 < q_2 = 3$; an $81$-entry list gives an $80$-element set |
| $(\mathbb{Z}_2 \times \mathbb{Z}_6)^5$ | $248{,}832$ | $864$ | $3/2$ | two stages with $q_1 = 3 < 4 = q_2$ (order of primes reversed), over $\mathbb{F}_9$ then $\mathbb{F}_{32}$; no repeated entries |

The statements proved in Section 3 are Theorems 1 and 2, Corollary 3, Proposition 4 and Lemmas 6–9. Computational result 5 is checked by the programs of Section 4; it is not used in any proof.

# 3. Proofs

## 3.1 Plan

Table 3 shows which statement feeds which.

Table: Proof map.

| Statement | Content | Used in | Section |
|:-------------|:------------------------------------------------|:-------------|:------|
| Lemma 6 | counting lower bounds; $0 \notin 2\hat{\;}A$ on $\mathbb{F}_2^m$ | Theorems 1, 2; Prop. 4 | 3.2 |
| Lemma 7 | random list with $Q+1$ disjoint representations of every element (after [2, Lemmas 2.4, 3.1]) | Lemma 8 | 3.3 |
| Lemma 8 | hyperplane lift dividing the normalised size by $Q$ (after [2, Lemma 4.1]) | Theorem 1 | 3.4 |
| Lemma 9 | Vandermonde extension (after [8, Section 3], [2, Lemma 2.1], [6]); from lists to sets | Theorem 1 | 3.5 |
| Theorem 1 | cascade over the primes under (2) | Theorem 2, Cor. 3 | 3.6 |
| Theorem 2, Corollary 3 | products of $2$-additive bases; parity in characteristic $2$ | | 3.7 |
| Proposition 4 | factor $(h!)^{s-1}$ for products of bases | | 3.8 |

Section 3.5 uses one more notion. A list $U = (u_1, \dots, u_N) \in H^N$ with $N \ge h$ is an *exact $h$-list* for $H$ if every $y \in H$ equals $u_{j_1} + \dots + u_{j_h}$ for some indices $j_1 < \dots < j_h$. Entries may repeat; the proofs convert lists to sets before $|A|$, $hA$, $h\hat{\;}A$ or $r_{A+A}$ are evaluated.

## 3.2 Counting lower bounds

**Lemma 6 (Lower bounds and restricted-sum obstruction).** *Let $H$ be a finite abelian group with $|H| \ge 2$, and let $h \ge 2$ and $1 \le g \le |H|$ be integers.*

*(a) For every subset $A \subseteq H$ satisfying $hA = H$,*
$$\binom{|A| + h - 1}{h} \ge |H| \qquad \text{and} \qquad |A| \ge (h!\, |H|)^{1/h} - (h - 1).$$

*(b) If $H \cong \mathbb{F}_2^m$ ($m \ge 1$) and $h = 2$, then $0 \notin 2\hat{\;}A$ for every subset $A \subseteq H$. For every finite abelian group $H$, every $h \ge 2$, and every subset $A \subseteq H$ satisfying $h\hat{\;}A = H$,*
$$\binom{|A|}{h} \ge |H| \qquad \text{and} \qquad |A| \ge (h!\, |H|)^{1/h}.$$

*(c) (Li and Yip [4, Lemma 1.3].) One has*
$$\nu_1(H) \ge \sqrt{2|H| + \frac{1}{4}} - \frac{1}{2}, \qquad \text{and} \qquad \nu_g(H) \ge \sqrt{g|H|} \quad \text{for every } 2 \le g \le |H|.$$

*Proof.*
(a) Because $H$ is abelian, the sum $a_1 + \dots + a_h$ of an $h$-tuple $(a_1, \dots, a_h) \in A^h$ depends only on the multiset of size $h$ drawn from $A$. The number of multisets of size $h$ drawn from a set of size $|A|$ is $\binom{|A| + h - 1}{h}$. Thus $hA = H$ implies
$$|H| = |hA| \le \binom{|A| + h - 1}{h} = \frac{|A|(|A| + 1)\cdots(|A| + h - 1)}{h!} \le \frac{(|A| + h - 1)^h}{h!},$$
giving $|A| \ge (h!\, |H|)^{1/h} - (h - 1)$.

(b) In $H \cong \mathbb{F}_2^m$, every element satisfies $2x = 0$, so $a_1 + a_2 = 0$ holds if and only if $a_1 = -a_2 = a_1$. Hence no two distinct elements of $A$ sum to $0$, meaning $0 \notin 2\hat{\;}A$. For general $H$ and $h \ge 2$, $h\hat{\;}A$ is the image under summation of the $\binom{|A|}{h}$ unordered $h$-element subsets of $A$, so $h\hat{\;}A = H$ implies
$$|H| = |h\hat{\;}A| \le \binom{|A|}{h} = \frac{|A|(|A| - 1)\cdots(|A| - h + 1)}{h!} \le \frac{|A|^h}{h!},$$
giving $|A| \ge (h!\, |H|)^{1/h}$.

(c) Setting $h = 2$ in part (a) gives $|A|(|A| + 1)/2 = \binom{|A| + 1}{2} \ge |H|$ for any $1$-additive basis $A \subseteq H$, i.e., $(|A| + 1/2)^2 \ge 2|H| + 1/4$, which yields $\nu_1(H) \ge \sqrt{2|H| + 1/4} - 1/2$. For $2 \le g \le |H|$ and any $g$-additive basis $A \subseteq H$, summing $r_{A+A}(y) \ge g$ over all $y \in H$ gives
$$|A|^2 = \sum_{y \in H} r_{A+A}(y) \ge g |H|,$$
so $|A| \ge \sqrt{g|H|}$. $\square$


## 3.3 A random list with many disjoint representations

For a tuple $(y_1, \dots, y_L) \in Y^L$ in a finite abelian group $Y$ and an element $y \in Y$, define
$$\mathcal{E}_y := \left\{I \in \binom{[L]}{h} : \sum_{i \in I} y_i = y\right\},$$
and let $\nu_y = \nu_y(y_1, \dots, y_L)$ denote the maximum cardinality of a subcollection $\mathcal{C} \subseteq \mathcal{E}_y$ of pairwise disjoint $h$-subsets of $[L] := \{1, \dots, L\}$.

**Lemma 7 (Random prefix disjoint-$h$-tuple concentration; adapting [2, Lemmas 2.4 and 3.1]).** *Let $p_1$ be a prime, let $h \ge 2$ be an integer, let $c_1 \in \{0, 1, \dots, h - 1\}$ be a prescribed residue modulo $h$, and let $H_0$ be a finite abelian group of order $B_0 := |H_0| \ge 1$. For every integer $a \ge 6$, set $Q := p_1^a$, let*
$$d_1 \in \left\{\left\lceil\left(\frac{4}{3}h - 1\right)a\right\rceil,\; \dots,\; \left\lceil\left(\frac{4}{3}h - 1\right)a\right\rceil + h - 1\right\}$$
*be the unique integer satisfying $d_1 + a \equiv c_1 \pmod h$, set $Y := \mathbb{F}_{p_1}^{d_1} \times H_0$ of order $M := |Y| = B_0 p_1^{d_1}$, and set*
$$L := \left\lceil \bigl(h!\, M Q (1 + Q^{-1/6})\bigr)^{1/h} \right\rceil + h.$$
*Then there exists an integer $a_0 = a_0(p_1, B_0, h) \ge 6$ such that for every $a \ge a_0$, there exists a deterministic tuple $(y_1, \dots, y_L) \in Y^L$ satisfying $\nu_y(y_1, \dots, y_L) \ge Q + 1$ simultaneously for every $y \in Y$, while*
$$\frac{L^h}{h!\, M Q} \le (1 + Q^{-1/6})\bigl(1 + (h + 1) Q^{-4/3}\bigr)^h \longrightarrow 1 \qquad \text{as } a \to \infty.$$

*Proof.*
Let $a \ge 6$, so $Q = p_1^a \ge 2^6 = 64$ and $Q^{-1/6} \le 1/2$. Because $h \ge 2$, $(\frac{4}{3}h - 1)a \ge \frac{5}{3}a \ge 10$, so $d_1 \ge 10$ and
$$B_0 Q^{\frac{4}{3}h - 1} \le M = B_0 p_1^{d_1} < B_0 p_1^h Q^{\frac{4}{3}h - 1}.$$
By definition of $L$, one has $L - h + 1 > (h!\, M Q (1 + Q^{-1/6}))^{1/h} > Q^{4/3} \ge 256$ and
$$Q^{4/3} < L \le \bigl(h!\, M Q (1 + Q^{-1/6})\bigr)^{1/h} + h + 1 \le \bigl(h!\, M Q (1 + Q^{-1/6})\bigr)^{1/h}\bigl(1 + (h + 1) Q^{-4/3}\bigr),$$
which immediately yields the stated upper bound on $L^h / (h!\, M Q)$ as well as $L \le C_1 Q^{4/3}$ where $C_1 := 2(h!\, B_0)^{1/h} p_1$ depends only on $(p_1, B_0, h)$ (using $1 + Q^{-1/6} \le 3/2$ and $1 + (h + 1)Q^{-4/3} \le 4/3$ for $Q^{4/3} \ge 3(h + 1)$).

Draw $y_1, \dots, y_L \in Y$ independently and uniformly at random, and fix an element $y \in Y$.

1. **Exact marginal probability and pairwise independence.** For any $I \in \binom{[L]}{h}$, choose $i_0 \in I$. Conditioned on $\{y_i : i \in I \setminus \{i_0\}\}$, the variable $y_{i_0}$ is uniformly distributed on $Y$, so $\Pr(\sum_{i \in I} y_i = y) = 1/M$. Hence
   $$\mu := \mathbb{E}[|\mathcal{E}_y|] = \frac{\binom{L}{h}}{M}.$$
   Now let $I \ne J \in \binom{[L]}{h}$ be two distinct $h$-subsets. Since $|I| = |J| = h$, neither subset contains the other, so there exist $i_0 \in I \setminus J$ and $j_0 \in J \setminus I$ (necessarily $i_0 \ne j_0$). Conditioned on $\{y_k : k \in [L] \setminus \{i_0, j_0\}\}$, the sums $S_I := \sum_{i \in I \setminus \{i_0\}} y_i$ and $S_J := \sum_{j \in J \setminus \{j_0\}} y_j$ are fixed, while $y_{i_0}$ and $y_{j_0}$ remain independent uniform elements of $Y$. Therefore
   $$\begin{aligned}\Pr\left(\sum_{i \in I} y_i = y \text{ and } \sum_{j \in J} y_j = y\right) &= \mathbb{E}\bigl[\Pr(y_{i_0} = y - S_I \text{ and } y_{j_0} = y - S_J \mid \{y_k\}_{k \notin \{i_0, j_0\}})\bigr] \\ &= \frac{1}{M^2}.\end{aligned}$$

2. **Intersection-graph thinning.** Let $W_y$ denote the number of unordered pairs $\{I, J\} \subseteq \mathcal{E}_y$ such that $I \ne J$ and $I \cap J \ne \emptyset$. Form the graph on vertex set $\mathcal{E}_y$ whose edges are these $W_y$ intersecting pairs. Deleting both endpoints of every edge removes at most $2 W_y$ vertices from $\mathcal{E}_y$ and leaves an independent set of pairwise disjoint $h$-subsets in $\mathcal{E}_y$. Consequently,
   $$\nu_y \ge |\mathcal{E}_y| - 2 W_y.$$
   Every ordered pair $(I, J) \in \binom{[L]}{h}^2$ with $I \ne J$ and $I \cap J \ne \emptyset$ can be specified (with multiplicity $|I \cap J| \ge 1$) by choosing $I \in \binom{[L]}{h}$, choosing an element $r \in I$ ($h$ choices), and choosing $J \setminus \{r\} \in \binom{[L] \setminus \{r\}}{h - 1}$ ($\binom{L - 1}{h - 1}$ choices). Hence the number of unordered intersecting pairs $\{I, J\} \subseteq \binom{[L]}{h}$ with $I \ne J$ is at most
   $$\frac{1}{2} \binom{L}{h} h \binom{L - 1}{h - 1} = \frac{h^2}{2 L} \binom{L}{h}^2.$$
   By pairwise independence,
   $$\mathbb{E}[W_y] \le \frac{h^2}{2 L} \binom{L}{h}^2 \cdot \frac{1}{M^2} = \frac{h^2 \mu^2}{2 L}, \qquad \text{so} \qquad \mathbb{E}[\nu_y] \ge \mu - 2 \mathbb{E}[W_y] \ge \mu - \frac{h^2 \mu^2}{L}.$$
   Since $L - h + 1 > (h!\, M Q (1 + Q^{-1/6}))^{1/h}$, we have $\binom{L}{h} > (L - h + 1)^h / h! > M Q (1 + Q^{-1/6})$, giving $\mu > Q + Q^{5/6}$. On the other hand, for $Q^{4/3} \ge 3(h + 1)$, $\mu \le L^h / (h!\, M) \le Q(1 + Q^{-1/6})(1 + (h + 1)Q^{-4/3})^h \le 2(4/3)^h Q$. Because $L > Q^{4/3}$,
   $$\frac{h^2 \mu^2}{L} \le \frac{4 h^2 (4/3)^{2h} Q^2}{Q^{4/3}} = 4 h^2 (4/3)^{2h} Q^{2/3}.$$
   Whenever $Q^{1/6} \ge 8 h^2 (4/3)^{2h} + 2$, we have $4 h^2 (4/3)^{2h} Q^{2/3} \le \frac{1}{2} Q^{5/6} - 1$, and therefore
   $$\mathbb{E}[\nu_y] \ge (Q + Q^{5/6}) - \left(\frac{1}{2} Q^{5/6} - 1\right) = Q + 1 + \frac{1}{2} Q^{5/6}.$$

3. **$1$-Lipschitz bounded-differences concentration.** We claim that $\nu_y : Y^L \to \mathbb{Z}_{\ge 0}$ changes by at most $1$ when any single coordinate $y_k$ is replaced by $y'_k$. Indeed, let $\mathcal{C} \subseteq \mathcal{E}_y(y_1, \dots, y_k, \dots, y_L)$ be a maximum-size collection of pairwise disjoint $h$-subsets ($|\mathcal{C}| = \nu_y(y_1, \dots, y_k, \dots, y_L)$). Because the subsets in $\mathcal{C}$ are pairwise disjoint, at most one subset in $\mathcal{C}$ contains the index $k$. Removing that subset (if present) leaves at least $|\mathcal{C}| - 1$ pairwise disjoint $h$-subsets that do not contain $k$ and hence still sum to $y$ under $(y_1, \dots, y'_k, \dots, y_L)$. Thus $\nu_y(y_1, \dots, y'_k, \dots, y_L) \ge \nu_y(y_1, \dots, y_k, \dots, y_L) - 1$; by symmetry, $|\nu_y(y_1, \dots, y_k, \dots, y_L) - \nu_y(y_1, \dots, y'_k, \dots, y_L)| \le 1$.

   We use McDiarmid's bounded-differences method [5] and, as in [2, Lemma 2.4], include the short proof of the inequality we need: let $\mathcal{F}_k := \sigma(y_1, \dots, y_k)$ ($0 \le k \le L$) and $D_k := \mathbb{E}[\nu_y \mid \mathcal{F}_k] - \mathbb{E}[\nu_y \mid \mathcal{F}_{k-1}]$. Conditioned on $(y_1, \dots, y_{k-1})$, the function $g_k(u) := \mathbb{E}[\nu_y \mid y_1, \dots, y_{k-1}, y_k = u]$ satisfies $\max_{u \in Y} g_k(u) - \min_{u \in Y} g_k(u) \le 1$ by the $1$-Lipschitz bound averaged over $(y_{k+1}, \dots, y_L)$. Thus $D_k$ has conditional mean $0$ and conditional range $[a_k, b_k]$ of length $b_k - a_k \le 1$ ($a_k \le 0 \le b_k$). Fix $\theta > 0$. If $b_k = a_k$, then $D_k = 0$ almost surely and $\mathbb{E}[e^{-\theta D_k} \mid \mathcal{F}_{k-1}] = 1 \le e^{\theta^2 / 8}$. If $b_k > a_k$, put $p_k := -a_k/(b_k - a_k) \in [0, 1]$; convexity of $x \mapsto e^{-\theta x}$ on $[a_k, b_k]$ gives
   $$\mathbb{E}[e^{-\theta D_k} \mid \mathcal{F}_{k-1}] \le \frac{b_k e^{-\theta a_k} - a_k e^{-\theta b_k}}{b_k - a_k} = e^{-\theta a_k}\bigl(1 - p_k + p_k e^{-\theta(b_k - a_k)}\bigr).$$
   Setting $w := -\theta(b_k - a_k)$ ($|w| \le \theta$) and $\varphi(w) := -p_k w + \ln(1 - p_k + p_k e^w)$, one has $\varphi(0) = \varphi'(0) = 0$ and $\varphi''(w) = \frac{p_k(1 - p_k)e^w}{(1 - p_k + p_k e^w)^2} \le \frac{1}{4}$ (by $u(1 - u) \le 1/4$), so $\varphi(w) \le w^2 / 8 \le \theta^2 / 8$. Inducting over $k = L, \dots, 1$ yields $\mathbb{E}[e^{-\theta(\nu_y - \mathbb{E}[\nu_y])}] \le e^{L \theta^2 / 8}$. Setting $\theta = 4t / L$ for $t > 0$ gives
   $$\Pr(\nu_y \le \mathbb{E}[\nu_y] - t) \le e^{-\theta t + L \theta^2 / 8} = \exp\left(-\frac{2 t^2}{L}\right).$$

4. **Union bound over $Y$.** Taking $t := \frac{1}{2} Q^{5/6}$ and using $\mathbb{E}[\nu_y] \ge Q + 1 + \frac{1}{2} Q^{5/6}$ and $L \le C_1 Q^{4/3}$, we obtain for each $y \in Y$:
   $$\Pr(\nu_y < Q + 1) \le \Pr(\nu_y \le \mathbb{E}[\nu_y] - t) \le \exp\left(-\frac{Q^{5/3}}{2 L}\right) \le \exp\left(-\frac{Q^{1/3}}{2 C_1}\right).$$
   Summing over all $M < B_0 p_1^h Q^{\frac{4}{3}h - 1}$ elements $y \in Y$,
   $$\Pr(\exists y \in Y : \nu_y < Q + 1) \le B_0 p_1^h Q^{\frac{4}{3}h - 1} \exp\left(-\frac{Q^{1/3}}{2 C_1}\right) \longrightarrow 0 \qquad \text{as } a \to \infty.$$
   Choosing $a_0(p_1, B_0, h) \ge 6$ so that $Q^{1/6} \ge 8 h^2 (4/3)^{2h} + 2$, $Q^{4/3} \ge 3(h + 1)$, and the union bound is strictly less than $1$ for all $a \ge a_0$ guarantees the existence of $(y_1, \dots, y_L) \in Y^L$ with $\nu_y \ge Q + 1$ for every $y \in Y$. $\square$


## 3.4 The hyperplane lift

**Lemma 8 (Two-field simultaneous hyperplane density-division lift; generalizing [2, Lemma 4.1]).** *Let $p_1$ be a prime, let $h \ge 2$ and $a \ge 1$ be integers, set $Q := p_1^a$ and $K := \mathbb{F}_Q$, let $Y$ be a finite abelian group of order $M := |Y| \ge 2$, and suppose $(y_1, \dots, y_L) \in Y^L$ satisfies $\nu_y(y_1, \dots, y_L) \ge Q + 1$ for every $y \in Y$. Define*
$$D := h M + 1, \qquad u := \left\lceil \log_Q\bigl(2 M(Q + 1) + 2^h + 2\bigr) \right\rceil \ge 1, \qquad \ell := h u + 1,$$
*and let $E := \mathbb{F}_{Q^\ell}$ and $V := E^D \cong \mathbb{F}_{p_1}^{a \ell D}$. Then:*

*(a) $a \ell D \equiv a \pmod h$.*

*(b) There exists an exact $h$-list $U^{(1)}$ in $Y \times V$ of length $N^{(1)} := L \cdot Q^{\ell M + u}$ whose normalized density equals the prefix normalized density divided by $Q$:*
$$\frac{(N^{(1)})^h}{h!\, |Y \times V|} = \frac{L^h}{h!\, M Q}.$$

*Proof.*
(a) Because $\ell = h u + 1 \equiv 1 \pmod h$ and $D = h M + 1 \equiv 1 \pmod h$, their product satisfies $\ell D \equiv 1 \pmod h$, so $a \ell D \equiv a \pmod h$.

(b) Write the projective line over $K$ as $\mathbb{P}^1(K) := K \cup \{\infty\}$, of size $|\mathbb{P}^1(K)| = Q + 1$. For each $y \in Y$, fix $Q + 1$ pairwise disjoint $h$-subsets $\{I_{y, \lambda} : \lambda \in \mathbb{P}^1(K)\} \subseteq \binom{[L]}{h}$ satisfying $\sum_{i \in I_{y, \lambda}} y_i = y$. Notice two immediate disjointness properties:

- **Global support uniqueness:** If $I_{y, \lambda} = I_{y', \lambda'}$, then $y = \sum_{i \in I_{y, \lambda}} y_i = \sum_{i \in I_{y', \lambda'}} y_i = y'$, and pairwise disjointness of $\{I_{y, \mu}\}_{\mu \in \mathbb{P}^1(K)}$ then forces $\lambda = \lambda'$.
- **At-most-one slope per $(i, y)$:** For each index $i \in [L]$ and each $y \in Y$, because $\{I_{y, \lambda} : \lambda \in \mathbb{P}^1(K)\}$ are pairwise disjoint, there exists *at most one* $\lambda \in \mathbb{P}^1(K)$ such that $i \in I_{y, \lambda}$.

Since $h \ge 2$ and $M \ge 2$, the auxiliary dimension $r := D - 2M = (h - 2)M + 1 \ge 1$ is positive. Identify
$$V := (Y \to E^2) \times E^r \cong E^{2M + r} = E^D,$$
writing an element $z \in V$ as $z = ((s_y, t_y)_{y \in Y},\; z_{\mathrm{aux}})$ with $(s_y, t_y) \in E^2$ and $z_{\mathrm{aux}} \in E^r$. For each $(y, \lambda) \in Y \times \mathbb{P}^1(K)$, define the surjective $E$-linear functional $\ell_{y, \lambda} : V \to E$ by
$$\ell_{y, \lambda}(z) := \begin{cases} s_y - \lambda t_y & \text{if } \lambda \in K,\\ t_y & \text{if } \lambda = \infty,\end{cases}$$
and let $H_{y, \lambda} := \ker \ell_{y, \lambda} \subset V$, which is an $E$-hyperplane of dimension $\dim_E H_{y, \lambda} = D - 1 = h M$.

For each $i \in [L]$, let $\mathcal{S}_i := \{(y, \lambda) \in Y \times \mathbb{P}^1(K) : i \in I_{y, \lambda}\}$ and define the $E$-subspace
$$V_i := \bigcap_{(y, \lambda) \in \mathcal{S}_i} H_{y, \lambda} \subseteq V.$$
Because each $y \in Y$ occurs in at most one pair $(y, \lambda) \in \mathcal{S}_i$, we have $|\mathcal{S}_i| \le M$, and $V_i$ decomposes directly across the coordinate blocks of $V$ as
$$V_i = \left(\prod_{y \in Y} V_{i, y}\right) \times E^r, \qquad V_{i, y} := \begin{cases} \ker \tilde{\ell}_\lambda \subset E^2 & \text{if } i \in I_{y, \lambda} \text{ (unique } \lambda\text{)},\\ E^2 & \text{if } i \notin \bigcup_{\mu \in \mathbb{P}^1(K)} I_{y, \mu},\end{cases}$$
where $\tilde{\ell}_\lambda(s, t) := s - \lambda t$ ($\lambda \in K$) and $\tilde{\ell}_\infty(s, t) := t$. In particular,
$$\dim_E V_i = D - |\mathcal{S}_i| \ge (h M + 1) - M = (h - 1)M + 1.$$

1. **Exact span identity $\sum_{t=1}^h V_{i_t} = H_{y_0, \lambda_0}$.** Fix any $(y_0, \lambda_0) \in Y \times \mathbb{P}^1(K)$ and write $I_{y_0, \lambda_0} = \{i_1 < i_2 < \dots < i_h\}$. Because each $V_{i_t}$ is a Cartesian product over $Y$ times $E^r$,
   $$\sum_{t=1}^h V_{i_t} = \left(\prod_{y \in Y} \sum_{t=1}^h V_{i_t, y}\right) \times E^r.$$

   - At $y = y_0$: every $i_t$ ($1 \le t \le h$) lies in $I_{y_0, \lambda_0}$, so $V_{i_t, y_0} = \ker \tilde{\ell}_{\lambda_0}$ for all $t$, giving $\sum_{t=1}^h V_{i_t, y_0} = \ker \tilde{\ell}_{\lambda_0}$.
   - At $y \ne y_0$: if $V_{i_t, y} = E^2$ for some $t \in \{1, \dots, h\}$, then $\sum_{t=1}^h V_{i_t, y} = E^2$. Otherwise, each $i_t$ lies in some $I_{y, \mu_t}$ ($\mu_t \in \mathbb{P}^1(K)$). Not all $\mu_1, \dots, \mu_h$ can be equal: if $\mu_1 = \dots = \mu_h =: \mu$, then $\{i_1, \dots, i_h\} \subseteq I_{y, \mu}$, and since both sets have size $h$, $I_{y_0, \lambda_0} = I_{y, \mu}$, contradicting global support uniqueness ($y \ne y_0$). Choosing $t_1, t_2$ with $\mu_{t_1} \ne \mu_{t_2}$, the two distinct lines $\ker \tilde{\ell}_{\mu_{t_1}}$ and $\ker \tilde{\ell}_{\mu_{t_2}}$ in $E^2$ satisfy $\ker \tilde{\ell}_{\mu_{t_1}} + \ker \tilde{\ell}_{\mu_{t_2}} = E^2$, so $\sum_{t=1}^h V_{i_t, y} = E^2$.

   Therefore $\sum_{t=1}^h V_{i_t} = H_{y_0, \lambda_0}$ for every $(y_0, \lambda_0) \in Y \times \mathbb{P}^1(K)$.

2. **Simultaneous $E$-linear bijections $A_{I_{y, \lambda}} : (E^M)^h \xrightarrow{\sim} H_{y, \lambda}$.** Draw $A_1, \dots, A_L$ independently, with each $A_i$ uniform on $\mathrm{Hom}_E(E^M, V_i)$. For each $(y_0, \lambda_0) \in Y \times \mathbb{P}^1(K)$ with $I = I_{y_0, \lambda_0} = \{i_1 < \dots < i_h\}$, define the $E$-linear map
   $$A_I : (E^M)^h \to H_{y_0, \lambda_0}, \qquad A_I(x_1, \dots, x_h) := \sum_{t=1}^h A_{i_t} x_t.$$
   Since $\dim_E (E^M)^h = h M = \dim_E H_{y_0, \lambda_0}$, the map $A_I$ fails to be bijective if and only if $\ker A_I \ne \{0\}$. Because $\ker A_I$ is an $E$-subspace, $\ker A_I \ne \{0\}$ implies $Z_I := |\ker A_I \setminus \{0\}| \ge |E| - 1$. For any nonzero $x = (x_1, \dots, x_h) \in (E^M)^h \setminus \{0\}$, let $S := \{t \in \{1, \dots, h\} : x_t \ne 0\} \ne \emptyset$. Because $i_1 < \dots < i_h$ are distinct and $x_t \ne 0$ for $t \in S$, the random vectors $\{A_{i_t} x_t : t \in S\}$ are mutually independent and uniformly distributed on $V_{i_t}$ respectively. Since the summation map $\prod_{t \in S} V_{i_t} \to \sum_{t \in S} V_{i_t}$ is a surjective $E$-linear homomorphism, every fiber has identical cardinality, so
   $$\Pr(A_I(x) = 0) = \frac{1}{\left|\sum_{t \in S} V_{i_t}\right|} = |E|^{-\dim_E\left(\sum_{t \in S} V_{i_t}\right)}.$$

   - If $S = \{1, \dots, h\}$ ($|S| = h$): by Step 1, $\sum_{t=1}^h V_{i_t} = H_{y_0, \lambda_0}$ has dimension $h M$, and there are $(|E|^M - 1)^h < |E|^{h M}$ such tuples $x$, contributing strictly less than $|E|^{h M} \cdot |E|^{-h M} = 1$ to $\mathbb{E}[Z_I]$.
   - If $\emptyset \subsetneq S \subsetneq \{1, \dots, h\}$ ($1 \le |S| \le h - 1$): choosing any $t_0 \in S$, $\dim_E(\sum_{t \in S} V_{i_t}) \ge \dim_E V_{i_{t_0}} \ge (h - 1)M + 1$, while the number of tuples $x$ with support $S$ is $(|E|^M - 1)^{|S|} < |E|^{|S| M} \le |E|^{(h - 1)M}$. Hence each of the $2^h - 2$ proper nonempty subsets $S$ contributes strictly less than $|E|^{(h-1)M} \cdot |E|^{-((h-1)M + 1)} = |E|^{-1}$ to $\mathbb{E}[Z_I]$.

   Summing over all $2^h - 1$ nonempty supports $S$ and applying Markov's inequality gives
   $$\Pr(\ker A_I \ne \{0\}) \le \frac{\mathbb{E}[Z_I]}{|E| - 1} < \frac{1 + (2^h - 2)/|E|}{|E| - 1}.$$
   By our choice of $u$, $|E| = Q^{h u + 1} \ge Q\bigl(2 M(Q + 1) + 2^h + 2\bigr) > 2^h$, so $(2^h - 2)/|E| < 1$ and $\Pr(\ker A_I \ne \{0\}) < 2 / (|E| - 1)$. Since $|E| - 1 > 2 M(Q + 1)$, the union bound over all $|Y \times \mathbb{P}^1(K)| = M(Q + 1)$ pairs $(y, \lambda)$ satisfies
   $$\sum_{(y, \lambda) \in Y \times \mathbb{P}^1(K)} \Pr(\ker A_{I_{y, \lambda}} \ne \{0\}) < \frac{2 M(Q + 1)}{|E| - 1} < 1.$$
   Fix a deterministic realization $(A_1, \dots, A_L)$ for which $A_{I_{y, \lambda}} : (E^M)^h \xrightarrow{\sim} H_{y, \lambda}$ is an $E$-linear bijection simultaneously for every $(y, \lambda) \in Y \times \mathbb{P}^1(K)$.

3. **Explicit coset-offset maps $C_i : K^u \to V$ and universal exact coverage.** Because $[E : K] = \ell = h u + 1$, choose a surjective $K$-linear functional $\tau : E \to K$. Its kernel $\ker \tau \subset E$ has $K$-dimension $h u$; fix a $K$-linear direct-sum decomposition
   $$\ker \tau = W_1 \oplus W_2 \oplus \dots \oplus W_h$$
   into $h$ subspaces of $K$-dimension $u$, together with $K$-linear isomorphisms $\psi_\nu : K^u \xrightarrow{\sim} W_\nu$ ($1 \le \nu \le h$). For each $i \in [L]$ and $w \in K^u$, define $C_i(w) = ((s_{i, y}(w), t_{i, y}(w))_{y \in Y},\; 0) \in V$ coordinatewise across $y \in Y$ as follows:

   - If $i \notin \bigcup_{\lambda \in \mathbb{P}^1(K)} I_{y, \lambda}$, set $(s_{i, y}(w), t_{i, y}(w)) := (0, 0)$.
   - If $i \in I_{y, \lambda}$ (unique $\lambda \in \mathbb{P}^1(K)$), write $I_{y, \lambda} = \{i_1 < \dots < i_h\}$, let $\nu \in \{1, \dots, h\}$ be the unique index with $i = i_\nu$, and set
     $$(s_{i, y}(w), t_{i, y}(w)) := \begin{cases} (\psi_\nu(w),\; 0) & \text{if } \lambda \in K,\\ (0,\; \psi_\nu(w)) & \text{if } \lambda = \infty.\end{cases}$$

   Then for every $(y_0, \lambda_0) \in Y \times \mathbb{P}^1(K)$ with $I_{y_0, \lambda_0} = \{i_1 < \dots < i_h\}$ and every $\nu \in \{1, \dots, h\}$, evaluating $\ell_{y_0, \lambda_0}$ on $C_{i_\nu}(w)$ yields $\psi_\nu(w) - \lambda_0 \cdot 0 = \psi_\nu(w)$ when $\lambda_0 \in K$ and $\psi_\nu(w)$ when $\lambda_0 = \infty$; hence $\ell_{y_0, \lambda_0}(C_{i_\nu}(w)) = \psi_\nu(w) \in W_\nu$ in both cases.

   Now define the list $U^{(1)}$ of length $N^{(1)} = L \cdot |E^M| \cdot |K^u| = L \cdot Q^{\ell M + u}$ in $Y \times V$ indexed by $(i, x, w) \in [L] \times E^M \times K^u$:
   $$u_{i, x, w} := \bigl(y_i,\; A_i x + C_i(w)\bigr) \in Y \times V.$$
   Let $(y_0, z) \in Y \times V$ be an arbitrary target element, with $y_0$-block $(s_{y_0}, t_{y_0}) \in E^2$, and consider $(\bar{s}, \bar{t}) := (\tau(s_{y_0}), \tau(t_{y_0})) \in K^2$.

   - If $\bar{t} = 0$, set $\lambda_0 := \infty \in \mathbb{P}^1(K)$, so $\tau(\ell_{y_0, \infty}(z)) = \tau(t_{y_0}) = \bar{t} = 0$.
   - If $\bar{t} \ne 0$ in the field $K$, set $\lambda_0 := \bar{s} \bar{t}^{-1} \in K$, so by $K$-linearity of $\tau$ (as $\lambda_0 \in K$), $\tau(\ell_{y_0, \lambda_0}(z)) = \tau(s_{y_0}) - \lambda_0 \tau(t_{y_0}) = \bar{s} - \lambda_0 \bar{t} = 0$.

   In either case, $\ell_{y_0, \lambda_0}(z) \in \ker \tau = W_1 \oplus \dots \oplus W_h$. Thus there exist unique vectors $w_1, \dots, w_h \in K^u$ such that $\ell_{y_0, \lambda_0}(z) = \sum_{\nu=1}^h \psi_\nu(w_\nu)$. Writing $I_{y_0, \lambda_0} = \{i_1 < \dots < i_h\}$, the shifted vector
   $$z' := z - \sum_{\nu=1}^h C_{i_\nu}(w_\nu) \in V$$
   satisfies $\ell_{y_0, \lambda_0}(z') = \ell_{y_0, \lambda_0}(z) - \sum_{\nu=1}^h \psi_\nu(w_\nu) = 0$, so $z' \in H_{y_0, \lambda_0}$. Because $A_{I_{y_0, \lambda_0}} : (E^M)^h \xrightarrow{\sim} H_{y_0, \lambda_0}$ is a bijection, there exist unique $x_1, \dots, x_h \in E^M$ such that $\sum_{\nu=1}^h A_{i_\nu} x_\nu = z'$. Since $i_1 < \dots < i_h$ are pairwise distinct indices in $[L]$, the $h$ list indices $(i_1, x_1, w_1), \dots, (i_h, x_h, w_h)$ are pairwise distinct, and
   $$\sum_{\nu=1}^h u_{i_\nu, x_\nu, w_\nu} = \left(\sum_{\nu=1}^h y_{i_\nu},\; \sum_{\nu=1}^h A_{i_\nu} x_\nu + \sum_{\nu=1}^h C_{i_\nu}(w_\nu)\right) = (y_0,\; z' + (z - z')) = (y_0, z).$$
   Thus $U^{(1)}$ is an exact $h$-list for $Y \times V$. Finally, $|Y \times V| = M |E|^D = M Q^{\ell(h M + 1)} = M Q^{h \ell M + h u + 1}$, while $(N^{(1)})^h = L^h Q^{h \ell M + h u}$, so
   $$\frac{(N^{(1)})^h}{h!\, |Y \times V|} = \frac{L^h Q^{h \ell M + h u}}{h!\, M Q^{h \ell M + h u + 1}} = \frac{L^h}{h!\, M Q}. \qquad \square$$


## 3.5 Vandermonde extension, and from lists to sets

An exact $h$-list $U = (u_1, \dots, u_N) \in H^N$ may contain repeated group elements ($u_j = u_{j'}$ for $j \ne j'$); deduplicating $U$ directly in $H$ can fail both restricted coverage $h\hat{\;}A = H$ and multiplicity $r_{A+A} \ge 2$ (for example, $U = (0, 0, 1, 1)$ in $\mathbb{F}_3^1$ deduplicates to $\{0, 1\}$, which has $r_{A+A}(2) = 1 < 2$ and $2\hat{\;}\{0, 1\} = \{1\} \ne \mathbb{F}_3^1$). Deleting the $x = 0$ fiber in a Vandermonde lift also fails because targets of the form $(y, 0, \dots, 0)$ lose coverage. While the list-level Vandermonde block lift in part (i) below follows Construction QM [8, Section 3], [2, Lemma 2.1] and the theorem `Green40Research.lifted_cover` of [6], parts (ii)–(iv) establish that keeping *all* $x \in F = \mathbb{F}_{p^e}$ at any extension degree $e \ge 2$ with $p^e \ge \max(N, 2h)$ splits zero-fiber collisions on the deduplicated set $A$ into pairwise distinct nonzero scalars summing to zero inside a single block.

**Lemma 9 (Vandermonde extension and intra-block zero-sum splitting).** *Let $H$ be a finite abelian group, let $h \ge 2$ be an integer, and let $U = (u_1, \dots, u_N) \in H^N$ ($N \ge h$) be an exact $h$-list for $H$. Let $p$ be a prime, let $e \ge 2$ be an integer such that $p^e \ge \max(N, 2h)$, set $F := \mathbb{F}_{p^e}$, choose $N$ pairwise distinct elements $\beta_1, \dots, \beta_N \in F$, define*
$$v_j(x) := \bigl(u_j,\; x,\; x \beta_j,\; \dots,\; x \beta_j^{h-1}\bigr) \in H \times F^h \qquad (1 \le j \le N,\; x \in F),$$
*and let $A := \{v_j(x) : 1 \le j \le N,\; x \in F\} \subseteq H \times F^h$ be the deduplicated set, so $|A| \le N p^e$. Then:*

*(i) (Following [6, theorem `Green40Research.lifted_cover`] and [2, Lemma 2.1].) The indexed list $(v_j(x))_{(j, x) \in [N] \times F}$ of length $N p^e$ is an exact $h$-list for $H \times F^h$, and $hA = H \times F^h$.*

*(ii) If $v_j(x) = v_{j'}(x')$ for $(j, x) \ne (j', x')$, then $j \ne j'$, $x = x' = 0$, and $u_j = u_{j'}$. In particular, if $u_1, \dots, u_N$ are already pairwise distinct in $H$, then $|A| = N p^e$ (zero collisions) and $h\hat{\;}A = H \times F^h$.*

*(iii) When $h = 2$, the deduplicated set $A$ satisfies $r_{A+A}(z) \ge 2$ for every $z \in H \times F^2$ and every prime $p \ge 2$.*

*(iv) For restricted $h$-fold sums on the deduplicated set $A$:*

- *(a) If $p \ge 3$ and $h \ge 2$, then $h\hat{\;}A = H \times F^h$ (with no hypothesis on $H$).*
- *(b) If $p = 2$, $h \ge 3$, and $2H = \{0\}$, then $h\hat{\;}A = H \times F^h$.*

*Proof.*
(i) Given any target $z = (y, w_0, w_1, \dots, w_{h-1}) \in H \times F^h$, choose $1 \le j_1 < \dots < j_h \le N$ such that $\sum_{t=1}^h u_{j_t} = y$. Because $\beta_{j_1}, \dots, \beta_{j_h} \in F$ are pairwise distinct, the $h \times h$ Vandermonde matrix $(\beta_{j_t}^r)_{0 \le r \le h-1,\; 1 \le t \le h}$ has nonzero determinant $\prod_{1 \le r < t \le h} (\beta_{j_t} - \beta_{j_r}) \in F^\times$, hence is invertible over $F$. Let $(x_1, \dots, x_h)^T \in F^h$ be the unique solution to $\sum_{t=1}^h \beta_{j_t}^r x_t = w_r$ ($0 \le r \le h - 1$). Because $j_1 < \dots < j_h$ are pairwise distinct, the pairs $(j_1, x_1), \dots, (j_h, x_h)$ are pairwise distinct indices in $[N] \times F$, and $\sum_{t=1}^h v_{j_t}(x_t) = z$. Since each $v_{j_t}(x_t) \in A$, $z \in hA$.

(ii) Suppose $v_j(x) = v_{j'}(x')$ with $(j, x) \ne (j', x')$. Equating the first three coordinates (since $h \ge 2$) gives $u_j = u_{j'}$, $x = x'$, and $x \beta_j = x' \beta_{j'} = x \beta_{j'}$. Because $(j, x) \ne (j', x')$ and $x = x'$, we must have $j \ne j'$, so $\beta_j - \beta_{j'} \ne 0$ in $F$; hence $x(\beta_j - \beta_{j'}) = 0$ forces $x = x' = 0$. If $u_1, \dots, u_N$ are pairwise distinct, $u_j = u_{j'}$ forces $j = j'$, so no collision occurs, $|A| = N p^e$, and for every $z \in H \times F^h$ the $h$ elements $v_{j_1}(x_1), \dots, v_{j_h}(x_h) \in A$ from (i) are pairwise distinct, giving $z \in h\hat{\;}A$.

(iii) Let $h = 2$ and $z \in H \times F^2$. Take $1 \le j_1 < j_2 \le N$ and $x_1, x_2 \in F$ from (i) with $v_{j_1}(x_1) + v_{j_2}(x_2) = z$. If $v_{j_1}(x_1) \ne v_{j_2}(x_2)$, then $(v_{j_1}(x_1), v_{j_2}(x_2))$ and $(v_{j_2}(x_2), v_{j_1}(x_1))$ are two distinct ordered pairs in $A \times A$ summing to $z$, so $r_{A+A}(z) \ge 2$. Otherwise $v_{j_1}(x_1) = v_{j_2}(x_2)$, and since $j_1 \ne j_2$, part (ii) forces $x_1 = x_2 = 0$ and $u_{j_1} = u_{j_2} =: u$, so $z = (2u, 0, 0)$.

- If $p \ge 3$: choose any $c \in F^\times$. Because $\mathrm{char}(F) = p \ge 3$, $c \ne -c$, so $v_{j_1}(c) \ne v_{j_1}(-c)$ are two distinct elements of $A$ satisfying $v_{j_1}(c) + v_{j_1}(-c) = (2u, 0, 0) = z$, giving $r_{A+A}(z) \ge 2$.
- If $p = 2$: for every $c \in F$, $\mathrm{char}(F) = 2$ gives $c + c = 0$ and $c \beta_{j_1} + c \beta_{j_1} = 0$, so $v_{j_1}(c) + v_{j_1}(c) = (2u, 0, 0) = z$. As $c$ varies over $F$, the vectors $v_{j_1}(c) = (u, c, c \beta_{j_1}) \in A$ are $|F| = 2^e \ge 4 \ge 2$ pairwise distinct elements of $A$, yielding $|F| \ge 2$ distinct diagonal ordered pairs $(v_{j_1}(c), v_{j_1}(c)) \in A \times A$ summing to $z$.

(iv) Fix $z \in H \times F^h$ and take $1 \le j_1 < \dots < j_h \le N$ and $x_1, \dots, x_h \in F$ from (i) so that $\sum_{t=1}^h v_{j_t}(x_t) = z$. Partition $\{1, \dots, h\} = T_0 \sqcup T_+$, where $T_0 := \{t : x_t = 0\}$ and $T_+ := \{t : x_t \ne 0\}$. By part (ii), the vectors $\{v_{j_t}(x_t) : t \in T_+\}$ are pairwise distinct and have nonzero second coordinates, and moreover for *any* index $j \in \{j_t : t \in T_0\}$ and *any* $y \in F^\times$, $v_j(y)$ cannot equal $v_{j_{t'}}(x_{t'})$ for any $t' \in T_+$ (because $j \ne j_{t'}$ and $y \ne 0$). Partition $T_0$ into equivalence classes $C_1, \dots, C_r$ under $t \sim t' \iff u_{j_t} = u_{j_{t'}}$, letting $\bar{u}_q \in H$ be the common first coordinate on $C_q$, $k_q := |C_q| \ge 1$, and fixing one representative $t_q^* \in C_q$ with $j_q^* := j_{t_q^*}$. Notice the intra-block identity: for any $j \in [N]$ and any scalars $y_1, \dots, y_k \in F$ with $\sum_{m=1}^k y_m = s_* \in F$,
$$\sum_{m=1}^k v_j(y_m) = \left(k u_j,\; s_*,\; s_* \beta_j,\; \dots,\; s_* \beta_j^{h-1}\right).$$

- **Case (iv)(a): $p \ge 3$ and $h \ge 2$.** We first show that for every integer $k \in \{2, \dots, h\}$, $F^\times$ contains $k$ pairwise distinct elements $y_1, \dots, y_k$ with $\sum_{m=1}^k y_m = 0$. Because $p \ge 3$, the negation map $c \mapsto -c$ on $F^\times$ has no fixed points and partitions $F^\times$ into $(p^e - 1)/2$ disjoint opposite pairs $\{c, -c\}$ of sum $0$.
  - If $k = 2s$ is even ($1 \le s \le h/2$): since $e \ge 2$ and $p \ge 3$, $p^e \ge \max(9, 2h) \ge 2s + 1$, so $(p^e - 1)/2 \ge s$; taking the union of $s$ disjoint opposite pairs gives $k$ pairwise distinct elements of $F^\times$ summing to $0$.
  - If $k = 2s + 3$ is odd ($0 \le s \le (h - 3)/2$, so $h \ge 3$): because $e \ge 2$, $F = \mathbb{F}_{p^e}$ strictly contains its prime subfield $\mathbb{F}_p$; pick $\xi \in F \setminus \mathbb{F}_p$ and set $a_1 := 1$, $a_2 := \xi$, $a_3 := -(1 + \xi)$. None of $a_1, a_2, a_3$ is $0$ (as $\xi \notin \mathbb{F}_p$ while $0, -1 \in \mathbb{F}_p$), they are pairwise distinct ($1 = \xi \implies \xi \in \mathbb{F}_p$; $1 = -(1 + \xi) \implies \xi = -2 \in \mathbb{F}_p$; $\xi = -(1 + \xi) \implies 2\xi = -1 \implies \xi = -2^{-1} \in \mathbb{F}_p$ since $p \ge 3$ is odd), and $a_1 + a_2 + a_3 = 0$. Removing $\{a_1, -a_1, a_2, -a_2, a_3, -a_3\}$ (at most $6$ elements) from $F^\times$ leaves at least $(p^e - 1) - 6 = p^e - 7$ elements in $F^\times$, partitioned into at least $(p^e - 7)/2$ disjoint opposite pairs. For $h = 3$, $s = 0$ requires $0$ additional pairs; for $h \ge 4$, $p^e \ge 2h \ge h + 4 \ge k + 4 = 2s + 7$, so $(p^e - 7)/2 \ge s$. Adjoining $s$ such opposite pairs to $\{a_1, a_2, a_3\}$ gives $2s + 3 = k$ pairwise distinct elements of $F^\times$ summing to $0$.

  Now keep $v_{j_{t_q^*}}(0) = (\bar{u}_q, 0, \dots, 0)$ for each singleton class ($k_q = 1$, pairwise distinct across $q$ since $\bar{u}_q$ are distinct), keep $v_{j_t}(x_t)$ for all $t \in T_+$, and replace each class $C_q$ of size $k_q \ge 2$ by $\{v_{j_q^*}(y_{q, 1}), \dots, v_{j_q^*}(y_{q, k_q})\}$ where $y_{q, 1}, \dots, y_{q, k_q} \in F^\times$ are pairwise distinct with sum $0$. By the intra-block identity, $\sum_{m=1}^{k_q} v_{j_q^*}(y_{q, m}) = (k_q \bar{u}_q, 0, \dots, 0) = \sum_{t \in C_q} v_{j_t}(0)$. All $h$ resulting vectors belong to $A$, have sum $z$, and are pairwise distinct (singleton vectors have second coordinate $0$ and distinct $\bar{u}_q$; nonzero vectors from distinct blocks $j_q^* \ne j_{q'}^*$ or $j_q^* \ne j_t$ [$t \in T_+$] have distinct indices $j$ and nonzero second coordinates, so cannot collide by part (ii); vectors within block $j_q^*$ have distinct scalars $y_{q, m}$). Thus $z \in h\hat{\;}A$.

- **Case (iv)(b): $p = 2$, $h \ge 3$, and $2H = \{0\}$.** First verify an auxiliary claim over $F = \mathbb{F}_{2^e}$: *for every integer $k \in \{3, \dots, h\}$ and every target scalar $s_* \in F$ (whether $s_* = 0$ or $s_* \ne 0$), since $2^e \ge 2h \ge 2k \ge 6$, there exist $k$ pairwise distinct nonzero elements $y_1, \dots, y_k \in F^\times$ such that $\sum_{m=1}^k y_m = s_*$.*
  Indeed, pick any $(k - 3)$-subset $Y_0 \subseteq F^\times$ ($Y_0 = \emptyset$ if $k = 3$) and put $S_0 := \sum_{y \in Y_0} y \in F$. Because $|F^\times| - |Y_0 \cup \{s_* + S_0\}| \ge (2^e - 1) - (k - 2) = 2^e - k + 1 \ge k + 1 \ge 4 \ge 1$, we may choose $y_{k-2} \in F^\times \setminus (Y_0 \cup \{s_* + S_0\})$. Put $Y_1 := Y_0 \cup \{y_{k-2}\} \subseteq F^\times$ ($|Y_1| = k - 2$) and $S := s_* + S_0 + y_{k-2} \in F^\times$ ($S \ne 0$ since $y_{k-2} \ne s_* + S_0$). Because $\mathrm{char}(F) = 2$ and $S \ne 0$, translation $c \mapsto c + S$ on $F$ has no fixed points and partitions $F$ into $2^{e-1}$ disjoint pairs $\{c, c + S\}$ of sum $S$. The set $\{0, S\}$ is a single pair, and $Y_1$ intersects at most $k - 2$ pairs, so $\{0, S\} \cup Y_1$ meets at most $1 + (k - 2) = k - 1$ pairs. Since $2^{e-1} \ge k > k - 1$, at least one pair $\{y_{k-1}, y_k\}$ is disjoint from $\{0, S\} \cup Y_1$. Then $Y_1 \cup \{y_{k-1}, y_k\} \subseteq F^\times$ consists of $k$ pairwise distinct nonzero elements of $F^\times$ whose sum is $(S_0 + y_{k-2}) + S = (S_0 + y_{k-2}) + (s_* + S_0 + y_{k-2}) = s_*$.

  Now inspect the size-$2$ classes among $C_1, \dots, C_r$. Suppose there are $m_2 \ge 0$ classes of size $2$. Because $2H = \{0\}$, each size-$2$ class $C_q = \{t_1, t_2\}$ satisfies $v_{j_{t_1}}(0) + v_{j_{t_2}}(0) = (2\bar{u}_q, 0, \dots, 0) = (0, 0, \dots, 0) \in H \times F^h$, so the combined sum of all $2 m_2$ summands in size-$2$ classes is $0 \in H \times F^h$.

  - If $m_2 = 0$: every class in $T_0$ has size $k_q = 1$ or $k_q \ge 3$; keeping singletons and splitting each $k_q \ge 3$ class on block $j_q^*$ with $s_* = 0$ via the auxiliary claim gives $h$ pairwise distinct elements of $A$ summing to $z$.
  - If $2 m_2 = h$ (so $h \ge 4$ is even and $z = 0 \in H \times F^h$): applying the auxiliary claim with $k = h \ge 4$ and $s_* = 0$ on block $j_1$ gives $h$ pairwise distinct elements $v_{j_1}(y_1), \dots, v_{j_1}(y_h) \in A$ summing to $(h u_{j_1}, 0, \dots, 0) = (0, 0, \dots, 0) = z$ (as $h$ is even and $2H = \{0\}$).
  - If $1 \le 2 m_2 \le h - 1$: at least one summand lies outside the size-$2$ classes.
    - If some class $C_{q_0}$ in $T_0$ has $k_{q_0} \ne 2$ (so $k_{q_0} = 1$ or $k_{q_0} \ge 3$): merge all $2 m_2$ zero-sum terms into block $j_{q_0}^*$, forming multiplicity $k' := k_{q_0} + 2 m_2 \in [3, h]$ with $k' \bar{u}_{q_0} = k_{q_0} \bar{u}_{q_0}$ in $H$ (since $2 m_2$ is even and $2H = \{0\}$). Apply the auxiliary claim with $k = k'$ and $s_* = 0$ on block $j_{q_0}^*$, and handle all remaining classes of size $1$ or $\ge 3$ as in the $m_2 = 0$ case.
    - Otherwise every class in $T_0$ has size $2$, so $T_+ \ne \emptyset$. Pick one index $t_* \in T_+$ (with $x_{t_*} \in F^\times$) and merge all $2 m_2$ zero-sum terms into block $j_{t_*}$, forming odd multiplicity $k' := 1 + 2 m_2 \in [3, h]$ with $k' u_{j_{t_*}} = u_{j_{t_*}}$ in $H$. Apply the auxiliary claim with $k = k'$ and $s_* = x_{t_*}$ on block $j_{t_*}$ to obtain $k'$ pairwise distinct elements $v_{j_{t_*}}(y_1), \dots, v_{j_{t_*}}(y_{k'}) \in A$ (all with $y_m \in F^\times$) whose sum is $(u_{j_{t_*}}, x_{t_*}, x_{t_*}\beta_{j_{t_*}}, \dots, x_{t_*}\beta_{j_{t_*}}^{h-1}) = v_{j_{t_*}}(x_{t_*})$. Together with $\{v_{j_t}(x_t) : t \in T_+ \setminus \{t_*\}\}$, these form $h$ pairwise distinct elements of $A$ summing to $z$ by part (ii).

  Hence $h\hat{\;}A = H \times F^h$ in every case. $\square$



## 3.6 Proof of Theorem 1

Let $G \cong \prod_{j=1}^s \mathbb{F}_{p_j}^{r_j}$ with $q_1 < q_2 < \dots < q_s$ ($q_j = p_j^{r_j}$) and $q_k > \prod_{j=1}^{k-1} q_j$ for all $2 \le k \le s$. Fix $h \ge 2$ and an arbitrary $\varepsilon \in (0, 1)$. By Lemma 6(a)–(b), the lower bounds $\nu^{(h)}(G^n) \ge (h!\, |G|^n)^{1/h} - (h - 1)$ and $\hat{\nu}^{(h)}(G^n) \ge (h!\, |G|^n)^{1/h}$ hold for all $n \ge 1$ (and $\hat{\nu}^{(2)}(\mathbb{F}_2^{rn}) = +\infty$). It therefore suffices to construct, for all sufficiently large $n \ge N_0(\varepsilon, G, h)$ (as outlined schematically in Figure 1), a deduplicated subset $A \subseteq G^n$ of cardinality $|A| \le (1 + \varepsilon)(h!\, |G|^n)^{1/h}$ satisfying $hA = G^n$, satisfying $r_{A+A}(z) \ge 2$ for all $z \in G^n$ when $h = 2$, and satisfying $h\hat{\;}A = G^n$ whenever $(G, h) \ne (\mathbb{F}_2^r, 2)$.

For any positive integer $n$, write the dimension residue tuple of $G^n \cong \prod_{j=1}^s \mathbb{F}_{p_j}^{r_j n}$ modulo $h$ as
$$\mathbf{c}(n) := \bigl((r_1 n) \bmod h,\; (r_2 n) \bmod h,\; \dots,\; (r_s n) \bmod h\bigr) \in \{0, 1, \dots, h - 1\}^s.$$
Because $\{0, 1, \dots, h - 1\}^s$ is a finite set of cardinality $h^s$ independent of $n$, we construct the constant-dimension list once for each of the $h^s$ residue tuples $\mathbf{c} = (c_1, \dots, c_s) \in \{0, 1, \dots, h - 1\}^s$:

1. **Stage-0 constant-dimension list for fixed $\mathbf{c} = (c_1, \dots, c_s)$.** Set $d_j := c_j \in \{0, 1, \dots, h - 1\}$ for $2 \le j \le s$, and define $H_0(\mathbf{c}) := \prod_{j=2}^s \mathbb{F}_{p_j}^{d_j}$ (trivial of order $B_0(\mathbf{c}) = 1$ when $s = 1$, and of order $B_0(\mathbf{c}) = \prod_{j=2}^s p_j^{c_j}$ when $s \ge 2$). By Lemma 7, choose $a = a(\varepsilon, G, h, \mathbf{c}) \ge a_0(p_1, B_0(\mathbf{c}), h)$ large enough that $Q = p_1^a$ satisfies
   $$(1 + Q^{-1/6})\bigl(1 + (h + 1)Q^{-4/3}\bigr)^h \le \left(1 + \frac{\varepsilon}{2}\right)^h,$$
   and obtain $d_1(\mathbf{c})$ with $d_1(\mathbf{c}) + a \equiv c_1 \pmod h$ and a prefix $(y_1, \dots, y_L) \in Y^L$ on $Y = \mathbb{F}_{p_1}^{d_1(\mathbf{c})} \times H_0(\mathbf{c})$ ($M = |Y| \ge p_1^{10} \ge 2$) with $\nu_y \ge Q + 1$ for all $y \in Y$. Apply Lemma 8 to $(y_1, \dots, y_L)$ to obtain an exact $h$-list $U^{(1)}(\mathbf{c})$ of length $N_1(\mathbf{c}) := N^{(1)}$ in
   $$H^{(0)}(\mathbf{c}) := Y \times V \cong \mathbb{F}_{p_1}^{n_1(\mathbf{c})} \times \prod_{j=2}^s \mathbb{F}_{p_j}^{d_j}, \qquad n_1(\mathbf{c}) := d_1(\mathbf{c}) + a \ell D,$$
   where by Lemma 8(a), $n_1(\mathbf{c}) \equiv d_1(\mathbf{c}) + a \equiv c_1 \pmod h$, and by Lemma 8(b),
   $$\frac{N_1(\mathbf{c})^h}{h!\, |H^{(0)}(\mathbf{c})|} = \frac{L^h}{h!\, M Q} \le \left(1 + \frac{\varepsilon}{2}\right)^h.$$
   Put $n_1^{\mathrm{base}}(\mathbf{c}) := n_1(\mathbf{c})$ and $n_k^{\mathrm{base}}(\mathbf{c}) := d_k = c_k$ for $2 \le k \le s$. Notice that $n_1^{\mathrm{base}}(\mathbf{c}), \dots, n_s^{\mathrm{base}}(\mathbf{c})$ and $N_1(\mathbf{c})$ depend *only* on $(\varepsilon, G, h, \mathbf{c})$ and not on $n$.

2. **Growing extension degrees under $q_k > \prod_{j < k} q_j$ as $n \to \infty$.** For any $n$ with $\mathbf{c}(n) = \mathbf{c}$ and each $1 \le k \le s$, since $r_k n \equiv c_k \equiv n_k^{\mathrm{base}}(\mathbf{c}) \pmod h$, the quotient
   $$e_k(n) := \frac{r_k n - n_k^{\mathrm{base}}(\mathbf{c})}{h}$$
   is an exact integer. Moreover, for each $1 \le k \le s$, define
   $$N_k^{\max}(n) := N_1(\mathbf{c}) \prod_{j=1}^{k-1} p_j^{e_j(n)} = \left(N_1(\mathbf{c}) \prod_{j=1}^{k-1} p_j^{-n_j^{\mathrm{base}}(\mathbf{c})/h}\right) \left(\prod_{j=1}^{k-1} q_j\right)^{n/h},$$
   while the $k$-th extension field cardinality is
   $$p_k^{e_k(n)} = p_k^{-n_k^{\mathrm{base}}(\mathbf{c})/h} \cdot q_k^{n/h}.$$
   At $k = 1$, $\prod_{j < 1} q_j = 1 < q_1$; at each $2 \le k \le s$, the hypothesis $q_k > \prod_{j=1}^{k-1} q_j$ gives $q_k / \prod_{j=1}^{k-1} q_j > 1$. Consequently, for every $\mathbf{c} \in \{0, \dots, h - 1\}^s$ and every $1 \le k \le s$, both $e_k(n) \to +\infty$ and $p_k^{e_k(n)} / N_k^{\max}(n) \to +\infty$ as $n \to \infty$. Choose $N_0(\varepsilon, G, h)$ so that for all $n \ge N_0(\varepsilon, G, h)$ and all $1 \le k \le s$ (at $\mathbf{c} = \mathbf{c}(n)$),
   $$e_k(n) \ge 2 \qquad \text{and} \qquad p_k^{e_k(n)} \ge \max\bigl(N_k^{\max}(n),\; 2h\bigr).$$

3. **$s$-stage Vandermonde cascade and deduplication.** Fix $n \ge N_0(\varepsilon, G, h)$ and $\mathbf{c} = \mathbf{c}(n)$, and write $H^{(k)} := \prod_{j=1}^k \mathbb{F}_{p_j}^{r_j n} \times \prod_{j=k+1}^s \mathbb{F}_{p_j}^{n_j^{\mathrm{base}}(\mathbf{c})}$ for $0 \le k \le s$, so $H^{(k)} \cong H^{(k-1)} \times F_k^h$ where $F_k := \mathbb{F}_{p_k^{e_k(n)}}$, and $H^{(s)} \cong G^n$.
   - **Case $s = 1$ ($G \cong \mathbb{F}_{p_1}^{r_1}$):** Apply Lemma 9 once to $U^{(1)}(\mathbf{c})$ in $H^{(0)}(\mathbf{c}) = \mathbb{F}_{p_1}^{n_1(\mathbf{c})}$ over $F_1 = \mathbb{F}_{p_1^{e_1(n)}}$, obtaining the deduplicated set $A \subseteq H^{(1)} \cong G^n$ of size $|A| \le N_1(\mathbf{c}) p_1^{e_1(n)}$. By Lemma 9(i), $hA = G^n$; when $h = 2$, Lemma 9(iii) gives $r_{A+A}(z) \ge 2$ for all $z \in G^n$; when $p_1 \ge 3$, Lemma 9(iv)(a) gives $h\hat{\;}A = G^n$; and when $p_1 = 2$ and $h \ge 3$, $2 H^{(0)}(\mathbf{c}) = 2 \mathbb{F}_2^{n_1(\mathbf{c})} = \{0\}$, so Lemma 9(iv)(b) gives $h\hat{\;}A = G^n$.
   - **Case $s \ge 2$:** Because $p_1, \dots, p_s$ are $s \ge 2$ distinct primes, either $p_1 \ge 3$ is odd, or $p_1 = 2$ and $p_2 \ge 3$ is odd. Let $k_* := 1$ if $p_1 \ge 3$, and $k_* := 2$ if $p_1 = 2$; in both cases $p_{k_*} \ge 3$ is an odd prime.
     - If $k_* = 2$ (so $p_1 = 2$): at Stage $1$, apply Lemma 9(i) to $U^{(1)}(\mathbf{c})$ over $F_1$ to obtain an exact $h$-*list* $U^{(2)}$ in $H^{(1)}$ of length $N_2 := N_1(\mathbf{c}) p_1^{e_1(n)} = N_2^{\max}(n) \le p_2^{e_2(n)}$. (If $k_* = 1$, we are already at Stage $k_*$ with list $U^{(1)} = U^{(1)}(\mathbf{c})$ of length $N_1(\mathbf{c}) = N_1^{\max}(n) \le p_1^{e_1(n)}$.)
     - At Stage $k_*$ (where $p_{k_*} \ge 3$ is odd): apply Lemma 9(iv)(a) to the list $U^{(k_*)}$ in $H^{(k_* - 1)}$ over $F_{k_*}$ (recall Lemma 9(iv)(a) requires *no* torsion hypothesis on $H^{(k_* - 1)}$). This produces a *deduplicated set* $A^{(k_*)} \subseteq H^{(k_*)}$ of size $N_{k_* + 1} := |A^{(k_*)}| \le N_{k_* + 1}^{\max}(n)$ satisfying $h\hat{\;}A^{(k_*)} = H^{(k_*)}$. Enumerate the elements of $A^{(k_*)}$ without repetition as an exact $h$-list without repeated entries $U^{(k_* + 1)}$ of length $N_{k_* + 1}$ in $H^{(k_*)}$.
     - For each remaining Stage $k = k_* + 1, \dots, s$: because $U^{(k)}$ has pairwise distinct entries in $H^{(k-1)}$ and $|U^{(k)}| = N_k \le N_k^{\max}(n) \le p_k^{e_k(n)}$, Lemma 9(ii) guarantees that the Vandermonde lift over $F_k$ has *zero collisions* and produces a deduplicated set $A^{(k)} \subseteq H^{(k)}$ of size $N_{k+1} = N_k p_k^{e_k(n)} \le N_{k+1}^{\max}(n)$ satisfying $h\hat{\;}A^{(k)} = H^{(k)}$ (for *every* prime $p_k \ge 2$ and *every* $h \ge 2$), whose elements we enumerate without repetition as $U^{(k+1)}$.

   Setting $A := A^{(s)} \subseteq H^{(s)} \cong G^n$, we have $h\hat{\;}A = G^n$ (which also implies $hA = G^n$, and at $h = 2$ implies $r_{A+A}(z) \ge 2 r_{2\hat{\;}A}(z) \ge 2$ for every $z \in G^n$).

4. **Cardinality bound.** In every case, $|H^{(0)}(\mathbf{c})| \prod_{k=1}^s p_k^{h e_k(n)} = \prod_{k=1}^s p_k^{n_k^{\mathrm{base}}(\mathbf{c}) + h e_k(n)} = \prod_{k=1}^s p_k^{r_k n} = |G|^n$, and
   $$\begin{aligned}|A| &\le N_1(\mathbf{c}) \prod_{k=1}^s p_k^{e_k(n)} \le \left(1 + \frac{\varepsilon}{2}\right)\bigl(h!\, |H^{(0)}(\mathbf{c})|\bigr)^{1/h} \prod_{k=1}^s p_k^{e_k(n)} \\ &= \left(1 + \frac{\varepsilon}{2}\right)(h!\, |G|^n)^{1/h} < (1 + \varepsilon)(h!\, |G|^n)^{1/h}.\end{aligned}$$
   Since $\varepsilon \in (0, 1)$ was arbitrary, Theorem 1 follows. $\square$


## 3.7 Proofs of Theorem 2 and Corollary 3

*Proof of Theorem 2.*
(a) Since $\nu_1(G^n) = \nu^{(2)}(G^n)$, Theorem 1(a) at $h = 2$ gives $\nu_1(G^n) = (1 + o(1))(2!\, |G|^n)^{1/2} = (1 + o(1))\sqrt{2}\, |G|^{n/2}$, so $\lim_{n \to \infty} \nu_1(G^n) / |G|^{n/2} = \sqrt{2}$.

(b) We first treat $t = 1$ ($g = 2$). By Lemma 6(c), $\nu_2(G^n) \ge \sqrt{2 |G|^n}$ for all $n \ge 1$ (since $|G|^n \ge 2$). For the upper bound, fix $\varepsilon \in (0, 1)$:

- If $(G, 2) \ne (\mathbb{F}_2^r, 2)$, Theorem 1(b) at $h = 2$ supplies for all large $n$ a subset $A \subseteq G^n$ with $2\hat{\;}A = G^n$ and $|A| \le (1 + \varepsilon)\sqrt{2 |G|^n}$. For every $z \in G^n$, choosing $a_1 \ne a_2$ in $A$ with $a_1 + a_2 = z$ yields two distinct ordered pairs $(a_1, a_2) \ne (a_2, a_1)$ in $A \times A$ summing to $z$, so $r_{A+A}(z) \ge 2$.
- If $G \cong \mathbb{F}_2^r$ ($r \ge 1$), the proof of Theorem 1 (via Lemma 9(iii) at $h = 2, p = 2$) already yields $A \subseteq G^n$ with $r_{A+A}(z) \ge 2$ for all $z \in G^n$ and $|A| \le (1 + \varepsilon)\sqrt{2 |G|^n}$; alternatively, for every $n$ with $rn \ge 2$, any $1$-additive basis $A \subseteq \mathbb{F}_2^{rn}$ satisfies $\binom{|A|+1}{2} \ge 4 \implies |A| \ge 3$, hence $r_{A+A}(0) = |A| \ge 2$ and $r_{A+A}(z) \ge 2$ for all $z \ne 0$ (since $a_1 + a_2 = z \ne 0 \implies a_1 \ne a_2$), so $\nu_2(\mathbb{F}_2^{rn}) = \nu_1(\mathbb{F}_2^{rn}) = (1 + o(1))\sqrt{2}\, |G|^{n/2}$.

Hence $\lim_{n \to \infty} \nu_2(G^n) / (\sqrt{2}\, |G|^{n/2}) = 1$.

Now let $t \ge 2$ be any fixed integer ($g = 2^t$). First recall the direct-product multiplicity property (Li and Yip [4, Corollary 2.2(1)]): for any finite abelian groups $H_1, H_2$ and subsets $B_1 \subseteq H_1$, $B_2 \subseteq H_2$, the Cartesian product $B := B_1 \times B_2 \subseteq H_1 \times H_2$ satisfies
$$r_{B+B}(z_1, z_2) = |\{((u_1, u_2), (v_1, v_2)) \in B^2 : u_1 + v_1 = z_1,\; u_2 + v_2 = z_2\}| = r_{B_1+B_1}(z_1)\, r_{B_2+B_2}(z_2)$$
for every $(z_1, z_2) \in H_1 \times H_2$. By induction on $t$, if $B_j \subseteq H_j$ satisfies $r_{B_j + B_j} \ge 2$ on $H_j$ for $1 \le j \le t$, then $A := B_1 \times \dots \times B_t \subseteq \prod_{j=1}^t H_j$ satisfies $r_{A+A} \ge 2^t$ everywhere on $\prod_{j=1}^t H_j$.

Fix $\varepsilon \in (0, 1)$, choose $\eta > 0$ so that $(1 + \eta)^t \le 1 + \varepsilon$, and choose $N_1 \ge 1$ so that $\nu_2(G^m) \le (1 + \eta)\sqrt{2}\, |G|^{m/2}$ for all $m \ge N_1$. For every integer $n \ge t N_1$ (note $n \ge t$, so $|G|^n \ge 2^t$), write $n = q t + \rho$ with $q = \lfloor n / t \rfloor \ge N_1$ and $0 \le \rho < t$, and set $m_j := \lfloor (n + j - 1) / t \rfloor$ for $1 \le j \le t$. Then $m_j = q \ge N_1$ for $1 \le j \le t - \rho$ and $m_j = q + 1 \ge N_1$ for $t - \rho < j \le t$, so $\sum_{j=1}^t m_j = q t + \rho = n$ and $G^n \cong \prod_{j=1}^t G^{m_j}$. Choosing a minimal $2$-additive basis $B_j \subseteq G^{m_j}$ of size $\nu_2(G^{m_j})$ for each $1 \le j \le t$, the product $A := B_1 \times \dots \times B_t \subseteq G^n$ is a $2^t$-additive basis of $G^n$ of size
$$|A| = \prod_{j=1}^t \nu_2(G^{m_j}) \le \prod_{j=1}^t \bigl((1 + \eta)\sqrt{2}\, |G|^{m_j / 2}\bigr) = (1 + \eta)^t 2^{t/2} |G|^{\frac{1}{2}\sum_{j=1}^t m_j} \le (1 + \varepsilon) 2^{t/2} |G|^{n/2}.$$
Combining this upper bound with Lemma 6(c) ($\nu_{2^t}(G^n) \ge \sqrt{2^t |G|^n} = 2^{t/2} |G|^{n/2}$ for $n \ge t$) proves $\lim_{n \to \infty} \nu_{2^t}(G^n) / (2^{t/2} |G|^{n/2}) = 1$. $\square$


*Proof of Corollary 3.*
Let $G \cong \mathbb{F}_2^r$ ($r \ge 1$), let $t \ge 1$, and suppose $r n \ge t + 2$, so $|G|^n = 2^{rn} \ge 4 \cdot 2^t > 2^t$. Every $2^t$-additive basis of $G^n$ is a $(2^t - 1)$-additive basis, so $\nu_{2^t - 1}(G^n) \le \nu_{2^t}(G^n)$. Conversely, let $A \subseteq \mathbb{F}_2^{rn}$ be any $(2^t - 1)$-additive basis of $\mathbb{F}_2^{rn}$.

1. For every nonzero $z \in \mathbb{F}_2^{rn} \setminus \{0\}$, any representation $a_1 + a_2 = z$ with $a_1, a_2 \in A$ satisfies $a_1 \ne a_2$ (since $a_1 + a_1 = 0 \ne z$ in $\mathbb{F}_2^{rn}$). Thus the swap $(a_1, a_2) \mapsto (a_2, a_1)$ partitions $\{(a_1, a_2) \in A^2 : a_1 + a_2 = z\}$ into unordered pairs of size $2$, showing that $r_{A+A}(z)$ is an *even* integer. Because $r_{A+A}(z) \ge 2^t - 1$ and $2^t - 1$ is odd, we must have $r_{A+A}(z) \ge 2^t$ for every $z \ne 0$.
2. At $z = 0$, $a_1 + a_2 = 0 \iff a_1 = a_2$ in $\mathbb{F}_2^{rn}$, so $r_{A+A}(0) = |A|$. If $t = 1$, $|A|^2 \ge 2^{rn} \ge 8 \implies |A| \ge 3 > 2^1$. If $t \ge 2$, Lemma 6(c) gives $|A|^2 \ge (2^t - 1) 2^{rn} \ge 4(2^t - 1) 2^t > (2^t)^2$ (as $4(2^t - 1) - 2^t = 3 \cdot 2^t - 4 > 0$ for all $t \ge 2$), so $|A| > 2^t$. In both cases $r_{A+A}(0) = |A| \ge 2^t$.

Hence $A$ is already a $2^t$-additive basis, proving $\nu_{2^t - 1}(G^n) = \nu_{2^t}(G^n)$ for all $rn \ge t + 2$. Dividing by $\sqrt{2^t - 1}\, |G|^{n/2}$ and applying Theorem 2(b) gives
$$\lim_{n \to \infty} \frac{\nu_{2^t - 1}(G^n)}{\sqrt{2^t - 1}\, |G|^{n/2}} = \sqrt{\frac{2^t}{2^t - 1}} \lim_{n \to \infty} \frac{\nu_{2^t}(G^n)}{2^{t/2}\, |G|^{n/2}} = \sqrt{\frac{2^t}{2^t - 1}}. \qquad \square$$


## 3.8 Proof of Proposition 4

Let $A = A_1 \times \dots \times A_s \subseteq H = \prod_{j=1}^s H_j$ with $h A_j = H_j$ ($1 \le j \le s$). For any $(y_1, \dots, y_s) \in H$, choosing $a_{j, 1}, \dots, a_{j, h} \in A_j$ with $\sum_{t=1}^h a_{j, t} = y_j$ for each $j$ gives $\sum_{t=1}^h (a_{1, t}, \dots, a_{s, t}) = (y_1, \dots, y_s) \in hA$, so $hA = H$. Since $|A| = \prod_{j=1}^s |A_j|$ and $|H| = \prod_{j=1}^s |H_j|$,
$$\mathcal{D}_h(A; H) = \frac{|A|^h}{h!\, |H|} = \frac{1}{h!} \prod_{j=1}^s \frac{|A_j|^h}{|H_j|} = \frac{(h!)^s}{h!} \prod_{j=1}^s \frac{|A_j|^h}{h!\, |H_j|} = (h!)^{s-1} \prod_{j=1}^s \mathcal{D}_h(A_j; H_j).$$
When $G = \prod_{j=1}^s G_j$ with $s \ge 2$ and $|G_j| \ge 2$, Lemma 6(a) gives $|A_j^{(n)}| + h - 1 \ge (h!\, |G_j|^n)^{1/h}$ for any order-$h$ basis $A_j^{(n)} \subseteq G_j^n$, and since $|G_j|^n \to \infty$ as $n \to \infty$, $\liminf_{n \to \infty} \mathcal{D}_h(A_j^{(n)}; G_j^n) \ge 1$ for every $1 \le j \le s$. Thus $\liminf_{n \to \infty} \mathcal{D}_h(A^{(n)}; G^n) \ge (h!)^{s-1}$, and taking $h$-th roots yields $\liminf_{n \to \infty} |A^{(n)}| / (h!\, |G|^n)^{1/h} \ge (h!)^{(s-1)/h} > 1$. (Combinatorially, independently permuting the order of the $h$ summands inside each of coordinates $2, \dots, s$ creates $(h!)^{s-1}$ distinct ordered $h$-tuples in $A^h$ with the same coordinatewise multisets and hence the same sum in $H$.) $\square$

# 4. Verification

The archive holds three Python programs (standard library only, Python 3.10 or later), exact integer and rational arithmetic throughout:

- `constructions/construct_abelian_bases.py` builds the four sets of Table 2 by the steps they exercise, checks small cases ($\nu^{(2)}(\mathbb{F}_3) = 2$, $\hat\nu^{(2)}(\mathbb{F}_3) = 3$, $\nu_1(\mathbb{F}_3^2) = 4$, $\nu_2(\mathbb{F}_3^2) = 5$, $\hat\nu^{(2)}(\mathbb{F}_3^2) = 5$, and $0 \notin 2\hat{\;}A$ for all $16$ subsets $A$ of $\mathbb{F}_2^2$), a restricted basis of order $3$ with $39$ elements of $\mathbb{F}_2^{11}$ built by Lemma 9(iv)(b) from a list with a repeated entry, the factor $2 = (2!)^{2-1}$ of Proposition 4 on $(\mathbb{Z}/6\mathbb{Z})^3$, and $\min_y r_{A+A}(y) = 4$ for a product set of $25$ elements in $\mathbb{F}_3^4$ (Theorem 2 with $t = 2$). It writes the sets to `abelian_basis_witnesses.json`.
- `verify/verify_abelian_bases.py` reads that file and recomputes, for every element $y$ of the group, the ordered count $r_{A+A}(y)$ and the count of unordered pairs of distinct elements with sum $y$, by two separate methods: a multidimensional number-theoretic transform modulo a prime with power sums, and direct enumeration. It asserts that the stored lists have no repeated elements, that both methods agree, that the minima are $2$ and $1$, and that the normalised sizes equal the stored fractions.
- `verify/stress_abelian_bases.py` compares the two methods on random subsets of five small groups for $h = 1, \dots, 4$, checks boundary cases, and asserts that 23 corrupted inputs are rejected (among them a removed element, a list with repeated entries passed off as a set, the variant of Lemma 9 that drops $x = 0$, a false restricted basis claim on $\mathbb{F}_2^r$, $20$ elements replaced in each stored set, a wrong ordering of $q_1, q_2$, a wrong fraction, and a stored file with one expected value removed). It also checks that each program refuses to run under `python3 -O`, which would disable its assertions.

Commands, from the top folder of the unzipped archive:

```
shasum -a 256 -c SHA256SUMS
cd verify && python3 verify_abelian_bases.py --json ../constructions/abelian_basis_witnesses.json
python3 stress_abelian_bases.py
cd ../constructions && python3 construct_abelian_bases.py --out-json rebuilt.json
cmp rebuilt.json abelian_basis_witnesses.json
```

The last two lines rebuild the sets and check that the result is byte-identical to the stored file. The last lines printed by the first two programs, only after their assertions hold, are

```
BASE_OK: Z_3^2 (nu_1=4, nu_2=5), F_2^3 (h=2 restricted zero-obstruction r_{2^A}(0)=0, r_{2A}=8), and Z_6 ({0,1,2,4} exact restricted 2-basis, density=4/3) verified.
STRESS_OK: independent NTT+Newton-Girard & direct enumeration engines passed; 23 mutations rejected; -O refused.
```

On an Apple M5 Max, single-threaded, the three programs took 3.3 s, 4.6 s and 0.9 s; each runs in under 60 s. The logs of a run from a fresh unzip are in `logs/`.

*What the programs check and what they do not.* They check the finite statements of Computational result 5 and the small cases above, for groups of order at most $248{,}832$. They do not check Theorems 1 and 2, Corollary 3 or Proposition 4, which are statements about all large $n$ and rest on the proofs in Section 3. The set in $\mathbb{F}_3^{10}$ uses a compressed version of the lift ($D = 3$ coordinates instead of the $D = hM + 1 = 7$ that Lemma 8 uses, with functionals chosen at random until the check passes), so it illustrates the mechanism rather than the lemma's parameters; its coverage is checked directly. Run without arguments, `verify_abelian_bases.py` also builds its own small examples (among them a different $71$-element set in $(\mathbb{Z}/6\mathbb{Z})^4$, from another choice of seed); these are extra checks and are not the sets of Table 2.

# 5. Scope and limits

- *Groups not covered.* Groups with an element of order $p^2$ (for example $\mathbb{Z}_4$), and groups of squarefree exponent with $s \ge 3$ primes that violate (2) (for example $\mathbb{Z}_{30}$, $\mathbb{Z}_{70}$). In the second case the field of stage $k$ has about $q_k^{n/h}$ elements, fewer than the $(q_1 \cdots q_{k-1})^{n/h}$ distinct evaluation points the earlier stages need.
- *Multiplicities not covered.* For Li and Yip's Open Question (2) we treat $g = 1$ and $g = 2^t$ under (1) and (2), and $g = 2^t - 1$ on $\mathbb{F}_2^r$. For other $g$ (for example $g = 3$ on $\mathbb{F}_3^r$, or $g = 5, 6$ on $\mathbb{F}_2^r$) we do not know whether the limit exists.
- *No rate.* The $o(1)$ terms come from a probabilistic existence argument and are not made explicit.
- *Proofs and review.* The proofs of Section 3 are written out in full; they are not formalised in a proof assistant. They were checked by independent AI referees and by the finite programs of Section 4, not by human peer review.
- *Sources.* We read [2], [4], [6], [7] and Section 3 of [8] at the versions cited. The results of [9] and [10] are known to us only as reported in [2, Section 1]. The results of [1] and [3] are cited as stated in [4]; we checked their bibliographic data but did not read them. The inequality used from [5] is proved in Lemma 7.
- *Code.* All programs in the archive are the author's; they are released under the MIT licence, text and data under CC BY 4.0.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] E. A. Bertram and M. Herzog, On medium-size subgroups and bases of finite groups, Journal of Combinatorial Theory, Series A 57 (1991), no. 1, 1–14. doi:10.1016/0097-3165(91)90002-X. Cited as stated in [4, Section 1].

[2] Z. Jian, Asymptotically optimal binary linear coverings, manuscript `main.tex` in the GitHub repository Jz-zzz123/Green-open-problem-40, commit 70429e51c9 (13 December 2026), <https://github.com/Jz-zzz123/Green-open-problem-40>. Unreviewed. Statement numbers refer to this commit.

[3] G. Kozma and A. Lev, Bases and decomposition numbers of finite groups, Archiv der Mathematik 58 (1992), no. 5, 417–424. doi:10.1007/BF01190111. Cited as stated in [4, Result 1.1].

[4] S. Li and C. H. Yip, Generalized additive bases and difference bases for Cartesian product of finite abelian groups, arXiv:2509.24034v2 (22 December 2026). Statement and section numbers refer to this version.

[5] C. McDiarmid, On the method of bounded differences, in Surveys in Combinatorics, 1989, London Mathematical Society Lecture Note Series 141, Cambridge University Press (1989), 148–188. doi:10.1017/CBO9781107359949.008.

[6] Norm90732 (GitHub user), A negative answer to Green 40, Lean 4 file \nolinkurl{proofs/Green40.green_40.lean} (theorem `Green40Research.lifted_cover`), and Optimal asymptotic covering density at every radius, \nolinkurl{proofs/Green40.green_40.f_eq_one_for_all.lean}, in the GitHub repository lefttosolve2/open-math-agents, commit 84cb2dae96 (20 December 2026), <https://github.com/lefttosolve2/open-math-agents>. Unreviewed.

[7] tomato414941 (GitHub user), Restricted additive bases in every large cyclic group, `TruthMines/Results/PrescribedBases` in the GitHub repository tomato414941/truth-mines, <https://github.com/tomato414941/truth-mines> (read 30 December 2026). Unreviewed.

[8] A. A. Davydov, S. Marcugini, F. Pambianco and S. Wu, Further results on binary codes of covering radius 2 and saturating sets in projective spaces, arXiv:2609.16078v1 (13 September 2026). Section 3 (Basic Construction QM for $q = 2$).

[9] JenW1N, Green 40: binary linear covering density at radius two, Lean proof on Conjectures.io (September 2026). Not read; cited as in [2, Section 1].

[10] J. Kohlmeyer and L. Kruer, Asymptotically optimal binary linear covering codes of radius two, preprint (15 September 2026). Not read; cited as in [2, Section 1].
