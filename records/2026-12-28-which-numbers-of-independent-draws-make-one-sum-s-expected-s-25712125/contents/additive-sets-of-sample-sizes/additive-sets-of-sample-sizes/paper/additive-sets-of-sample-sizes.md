---
title: "Which Numbers of Independent Draws Make One Sum's Expected Shortfall Dominate Another's? Any Addition-Closed Set, for Every Power at Once"
subtitle: 'For any set $S$ of positive integers closed under addition there are two smooth probability densities, positive inside a common interval of arbitrarily small length, such that for every real $p\ge0$ the expected shortfall $\mathbb E(s-X_1-\dots-X_n)_+^p$ of a sum of $n$ independent draws from the first is at least that of the second at every cutoff $s$ exactly when $n\in S$ ($p=0$ is stochastic order); with results on noise that repairs failures, on complex zeros of exponential transforms and on polynomial multiples with nonnegative coefficients'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · 10.5281/zenodo.25712125 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

For probability laws $\mu,\nu$ on the line and a nondecreasing test function $h$ vanishing on the negative half-line and positive on the positive half-line, let $S_h(\mu,\nu)$ be the set of $n\ge1$ for which $\mathbb E\,h(s-X_1-\dots-X_n)\ge\mathbb E\,h(s-Y_1-\dots-Y_n)$ at every real cutoff $s$, where the $X_i$ are independent draws from $\mu$ and the $Y_i$ from $\nu$. The test ${\bf1}_{r\ge0}$ gives stochastic order of the sums and $h_p(r)=(r_+)^p$ gives lower partial moments. Every such set is closed under addition. We prove the converse simultaneously for many tests: for every set $S$ of positive integers closed under addition, including the empty set, there are two laws with smooth densities, positive inside the same compact interval of arbitrarily small length, with $S_{h_p}(\mu,\nu)=S$ for every real $p\ge0$ at once, and also for any countable list of further tests fixed before the pair is chosen. If one requires the same set for the entire class of tests, only the empty set and all positive integers remain. The construction places left mass $t^g$ at offset $1-g$ for each generator $g$ and mass $1$ at offset $1$ (the case $g=0$), so that $n$ of these offsets cancel exactly when $n$ is a sum of generators (words using the two auxiliary atoms carry a much higher power of $t$ or cannot contribute), and it keeps every excluded size failing by separating scales and choosing each block's parameter from the next scale at which the same size is tested. Further results: for distinct finite laws success of some power test at some size is equivalent to strict one-sided Laplace dominance and to success of all large powers at every size, with an exact example whose threshold power is two; for distinct compactly supported laws admitting a compactly supported independent noise that repairs stochastic order, the least number of accumulation points of its support is the number of "adverse" ends of the cumulative difference (zero, one or two), and, for distinct compactly supported laws, finitely supported noise exists exactly when no end is adverse and the bilateral transform of the cumulative difference is strictly positive on the real line; a complex zero of the exponential transform of a nonzero finite positive compactly supported measure forces a sharp increase of the exponentially tilted mean, which gives an exact criterion for bounded noise in an explicit separated family of signed products although every real transform inequality is strict; and the least degree of a common nonzero multiple with nonnegative coefficients of several nonconstant real polynomials with nonzero constant terms, each admitting such a multiple, is exactly additive after rescaling by sufficiently separated positive scales. The proofs are on paper and were checked by AI referees; five standard-library Python programs check the finite constructions and examples in exact arithmetic. Preprint, not peer reviewed.

# 1. Introduction and prior work

Let $\mu,\nu$ be probability laws on the line and let $X_1,X_2,\ldots$ and $Y_1,Y_2,\ldots$ be independent draws from $\mu$ and $\nu$. If the sum of $m$ draws from $\mu$ compares favourably with the sum of $m$ draws from $\nu$, and likewise for $n$, then adding an independent common summand preserves each comparison, and the sums of $m+n$ draws compare favourably too. So the set of successful sample sizes is closed under addition. Fritz [1, Remark 3.5 and Example 3.14, pp. 12 and 16–17] places this in ordered commutative monoids, where the corresponding set including zero is called an annihilator. Aubrun and Nechita [2, Example 1.4, p. 2] gave finite laws whose successful sizes in stochastic order have gaps, and showed with a uniform law that the first successful size can be prescribed [2, Proposition 1.5, p. 3]. The companion paper [9] realizes every set closed under addition as the set of successful sizes for one comparison at a time: Blackwell dominance of binary experiments, stochastic order or convex order of sums.

The question here is whether one pair can realize a prescribed set **for many comparisons at once**. The answer is yes for every real power of shortfall simultaneously, together with stochastic order and any countable list of further threshold tests fixed before the pair is chosen (Theorem 1). The order of quantifiers matters: if the test may be chosen after the pair, a nonempty proper additive set cannot be the common set of all tests; only the empty set and all positive integers survive (Theorem 3). Figure 1 shows the two ideas in the proof.

![(a) Exact computation for the set generated by 2 and 7. Lemma 2 puts left mass $1,t^2,t^7$ at offsets $+1,-1,-6$ from the right letter. A word of $n$ left letters can contribute at the cutoff where the right sum of $n$ letters sits exactly when its offsets sum to at most zero; the bar shows the least exponent of $t$ in such a word minus $n$. It is $0$ (solid, drawn as a thin bar) exactly at $n=2a+7b$ and at least $1$ (hatched) at the missing sizes $n=1,3,5$, which illustrates the exponent gap behind inequality (2). Words using the atom at $0$ (mass $t^{64}$) do contribute, but with exponent at least $64$, so they never attain the minimum; the far atom never contributes; both are omitted. Sizes $n=1,\dots,14$ are shown, as in the block with $N=14$ (far location $w=113$). (b) Schematic of the choice (3)–(5) in Section 3, with simplified scales $r_i=2^{-i}$ (in the construction they decrease much faster). The missing sizes are listed so that each recurs; the bound for the block at scale $r_i$ uses the reference test at $r_{j(i)}$, the next scale at which the same size is tested, so the segments for each size, starting at its first occurrence, tile a punctured neighbourhood of zero. Drawn by `paper/figures/make_figures.py`, which asserts the values in (a).](figures/fig1_mechanism.pdf){width=100%}

Several further questions follow from the same mechanism: how the choice of test changes the answer for finite laws (Theorem 4, Proposition 5); how complicated a compactly supported independent noise must be to make a single draw succeed (Theorems 6 and 8, Corollary 7); what complex zeros of exponential transforms force (Theorems 9 and 10); and when the least degree of a common nonnegative multiple of several polynomials is additive (Theorem 11, Corollary 12). Table 1 lists the earlier results we build on and what is added here.

| Source | Setting | Statement |
|:---|:---|:---|
| Fritz [1, Rem. 3.5, Ex. 3.14] | ordered commutative monoids | sets of successful repetition counts (annihilators) are closed under addition |
| Aubrun, Nechita [2, Ex. 1.4, Prop. 1.5] | finite laws (Ex. 1.4); a uniform law (Prop. 1.5); stochastic order of sums | successful sizes can have gaps; the first success can be prescribed |
| Aubrun–Nechita, as stated in Fritz [3, Thm. 1.1]; Fritz [3, Thm. 5.6, Rem. 5.7] | real line (Thm. 1.1); topological abelian groups (Thm. 5.6) | asymptotic and catalytic stochastic orders, role of compact support |
| Mu, Pomatto, Strack, Tamuz [4, proof of Lem. 4] | statistical experiments | telescoping mixture with an extra common factor |
| Mu, Pomatto, Strack, Tamuz [5, Thm. 6, App. A] | compact laws, strict extreme outcomes | continuous truncated Gaussian noise |
| Dancs and Harnos, as recorded in Kepka, Korbelář [8, Thm. 2.2]; Meissner, as in Riggs [10] | quadratic factors | least degree of a nonnegative multiple; explicit multiplier |
| Hong, Riggs [11] | positive polynomials | Curtiss's angle-only bound on the degree of a Poincaré multiplier is optimal among such bounds |
| Companion paper [9, Thm. 1] | one comparison at a time | every additive set occurs (smooth or countable laws) |
| This paper, Theorems 1, 3 | all powers $p\ge0$ and countable lists at once | every additive set by one smooth pair; entire class: only $\varnothing$ and all sizes |
| This paper, Theorem 4, Prop. 5 | distinct laws with $a_+\ne a_-$ (e.g. finite) | power test at one size $\Leftrightarrow$ strict Laplace dominance $\Leftrightarrow$ all large powers at all sizes |
| This paper, Theorems 6, 8, Cor. 7 | distinct compact laws, compact noise | least number of accumulation points; exact finite-noise criterion |
| This paper, Theorems 9, 10 | positive compactly supported measures; the separated family (12) | sharp tilted-mean bound at complex zeros; bounded-noise threshold $\sum 1/\omega_j<\infty$ |
| This paper, Theorem 11, Cor. 12 | polynomials with $p(0)\ne0$ and finite $d(p)$, separated positive scales; nonnegative minimizing quotients (Cor. 12) | least nonnegative-multiple degree is additive; minimum noise diameter |

: Earlier results used here and the results of this paper. "Additive" means closed under addition, with the empty set allowed. Theorem and page numbers refer to the versions listed in the references.

Several of the further statements have close relatives in earlier work. Thistle [12] shows that an ordering of moment generating functions is necessary and sufficient for a form of stochastic dominance (we read the abstract only); compare Theorem 4. The multiplier $C_\theta$ in (14) is Meissner's 1911 multiplier for a quadratic, as given by Riggs [10, equation (1)], whose degree $\lceil\pi/\theta\rceil-2$ is optimal [10, Theorem 1]. Hong and Riggs [11] show that Curtiss's bound on the degree of a Poincaré multiplier $g$ (a polynomial with $gf$ having nonnegative coefficients), which depends only on the angles of the roots, is optimal among such bounds (abstract); Theorem 11 instead gives exact additivity for arbitrary factors at separated scales. Borel [13] reduces a question on normal sets to the least degree of a polynomial $Q$ for which $PQ$ has positive coefficients and refers to earlier work on positive convolution products; we did not read it in full and do not exclude that it implies parts of Theorems 8 and 11 or Corollary 12. A tight lower bound for moment generating functions under a detailed fluctuation theorem is due to Salazar [14]; we have not checked whether (10) can be derived from it. We found no earlier statement of the simultaneous realization in Theorem 1, and no statement of the other main results in the form given here, in a dated search (arXiv, OpenAlex with the works citing [2]–[5], [7] and [8] and later works of their first authors, Crossref where OpenAlex was rate limited, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub including issues and pull requests, and the web, searched 28 December 2026; 1,500 results as counted by the search tool in four searches, with overlaps and some unrelated keyword-fallback matches, listed in the archive). This is not a claim of priority.

# 2. Setting and main theorem

For a law $\mu$ on the line, $\mu^{*n}$ is the law of the sum of $n$ independent draws. Set $\mu^{*0}=\delta_0$. All observation laws below have compact support. Write
$$
 (h*\mu)(s)=\int h(s-x)\,d\mu(x).
$$
A test uses a finite nondecreasing function $h:\mathbb R\to[0,\infty)$ with $h(r)=0$ for $r<0$ and $h(r)>0$ for $r>0$. Its value at zero may be chosen consistently with monotonicity. Define the successful positive integers
$$
 S_h(\mu,\nu)=\{n\ge1:\ (h*\mu^{*n})(s)\ge(h*\nu^{*n})(s)
                      \text{ for every real }s\}.
$$
For $h_0(r)={\bf1}_{r\ge0}$ this means the left sum is stochastically smaller. Write $F_\mu$ for its one-draw cumulative distribution function. For $h_p(r)=(r_+)^p$, $p>0$, the quantities compared are lower partial moments. All cutoffs on the real line are used. No equal-mean condition is imposed.

For each test, comparison is preserved by adding a common independent summand, by integration of translated inequalities. Applying this twice shows that $S_h$ is closed under addition. Call such a set *additive*, allowing the empty set. The problem is to prescribe this whole set for the same pair under many tests at once.

A nonempty additive set of positive integers consists, up to finitely many exceptions, of all multiples of its greatest common divisor. In fact, if $a$ is its least element, each occupied residue class modulo $a$ contains its least representative plus all nonnegative multiples of $a$. These representatives generate the set together with $a$. The occupied residues form a subgroup of the finite cyclic group, since positive multiples supply inverses. Its preimage in the integers is precisely the subgroup generated by the set. This proves the assertion and the finite generation we use below.

**Theorem 1 (one pair, many tests).** Fix any test $b$ as above. Let $S$ be any additive subset of the positive integers. There exist probability laws $\mu,\nu$ with smooth densities on $\mathbb R$, supported on the same compact interval and positive throughout its interior, such that
$$
 S_{h_0}(\mu,\nu)=S,\qquad
 S_h(\mu,\nu)=S\quad\text{for every test }h\text{ with }h(r)\ne o(b(r))\quad(r\downarrow0).
 \tag{1}
$$
Here $h\ne o(b)$ means $h(r)/b(r)$ does not tend to zero from the right. The support interval can be as short as desired. In particular, with $b$ chosen as below, the same pair realizes $S$ for every real power $p\ge0$ and for any countable family of additional tests specified before $b$ and the pair are chosen. (An arbitrary $b$ need not cover all powers: for $b=h_0$ we have $h_1=o(h_0)$.)

Indeed, for a list $h^{(1)},h^{(2)},\ldots$ take on $0<r\le1$
$$
 b(r)=\min\left(\{e^{-1/r}\}\cup\{h^{(j)}(r):1\le j\le\lceil1/r\rceil\}\right).
$$
Use zero at and below zero and the value at 1 above 1. This function is nondecreasing, since the entries increase and the list can only shorten as $r$ increases. It is positive for each $r>0$. Every listed function eventually dominates it and every power has nonvanishing ratio to it. With no list use just the exponential. It remains to prove (1), which is done in Section 3.

The other statements are proved where they are stated, in Sections 4–9. Table 2 shows how they depend on one another.

| Statement | Section | Uses |
|:---|:---|:---|
| Lemma 2 (finite block) | 3 | finite generation (Section 2) |
| Theorem 1 (one pair, many tests) | 3 | Lemma 2, scale separation (3)–(5) |
| Theorem 3 (tests chosen after the pair) | 4 | Theorem 1, identity (6) [4] |
| Theorem 4 (power tests and Laplace dominance) | 5 | Laplace transforms; Theorem 1 for the sharpness remark |
| Proposition 5 (exact example) | 5 | direct computation |
| Theorem 6 (accumulation points of noise) | 6 | Titchmarsh convolution theorem [6] |
| Corollary 7 (one or two accumulation points) | 6 | Theorem 1, identity (6), Theorem 6 |
| Theorem 8 (finite noise) | 7 | Theorem 6, truncated Gaussians as in [5] |
| Theorem 9 (complex zeros and tilted means) | 8 | variance bound as in [7] |
| Theorem 10 (bounded-noise threshold) | 8 | Theorem 9, identity (14) with Meissner's multiplier [10] |
| Theorem 11 (separated polynomial multiples) | 9 | finite-dimensional separation |
| Corollary 12 (minimum noise diameter) | 9 | Theorem 11 |

: Proof map.

# 3. Proof of Theorem 1

## 3.1 A finite construction with a quantitative failure

If all sizes are prescribed, take identical laws. Otherwise take a finite generating set $G$ for $S$ with all elements at least 2, allowing $G=\varnothing$ for the empty set. Write $H=\max(\{2\}\cup G)$ and $K=(H+1)^2$.

**Lemma 2 (finite block).** Fix a positive integer $N$ and $0<t\le1/8$. Put $m=t^K$, $w=1+(H+1)\max(H,N)$, and $\beta=\sum_{g\in G\cup\{0\}}t^g$. Use the following masses for two laws $P,Q$ before dividing both by $B=\beta+2m$.

| Location | Left mass | Right mass |
|:---|---:|---:|
| $0$ | $m$ | $m$ |
| $H+1-g$ for $g\in G\cup\{0\}$ | $t^g$ | $0$ |
| $H$ | $0$ | $t$ |
| $w$ | $m$ | $\beta+m-t$ |

Each $g\in G$ belongs to $S_{h_0}(P,Q)$. For each $n\le N$ outside $S$,
$$
 P^{*n}([0,nH])\le B^{-n}(H+2)^n t^{n+1},
 \qquad Q^{*n}(\{nH\})\ge B^{-n}t^n.
 \tag{2}
$$

**Proof of Lemma 2.** Fix a generator $g$. Work with unnormalized words. For thresholds below $w$ the right sums use just $0,H$. Pay for the mass at $jH$ by disjoint left words with sum at most $jH$.

* At zero the masses agree.
* For $1\le j<g$ use a word with $j+1$ entries at 1 and the rest zero. The generator $H$ supplies 1. The sum is $j+1\le jH$. Its mass divided by $m^{g-j}t^j$ is $t^{(H-1)j+H-K}\ge 2^H\ge\binom gj$ because the exponent is at most $-3H$.
* At $gH$ use one entry at $H+1-g$ and $g-1$ at $H+1$, of mass $t^g$.

All $g$-letter sums without $w$ on the left are below $w$. For $w\le s<gw$, the unnormalized left mass above $s$ is at most $B^g-(B-m)^g\le gm2^{g-1}$ since $B<2$. The right mass above $s$ is at least $(\beta+m-t)^g\ge 2^{-g}$. We have $gm2^{g-1}<2^{-g}$ by $m\le 2^{-3(H+1)^2}$ and $g\le H$. At and above $gw$ both cumulative masses are full.

For a missing size $n\le N$, no entry at $w$ can contribute to the left side of (2). For entries $H+1-g_i$ the sum is $n(H+1)-\sum_i g_i$. Equality to $nH$ would put $n$ in $S$. Thus a contributing word of these entries has weight at most $t^{n+1}$. A zero entry supplies a decrease of $H+1$ from $H+1$ but contributes exponent $K>H+1$, so a contributing word containing a zero also has weight at most $t^{n+1}$. Count at most $(H+2)^n$ words and use the all-$H$ word on the right. This gives (2). $\square$

For example, for $S$ generated by $2$ and $7$ we have $H=7$, and relative to the right letter $H$ the left letters $H+1-g$ sit at offsets $+1,-1,-6$ with masses $1,t^2,t^7$. A word of $n$ of these offsets sums to zero exactly when $n=2a+7b$ with $a,b\ge0$: $a$ copies of $-1$ and $b$ of $-6$ need $a+6b$ copies of $+1$. As the companion paper [9] notes, the same sumset encoding drives Zeng's construction of quantum experiments; [9] uses it for one comparison at a time. Figure 1(a) shows the extra factor of $t$ at the missing sizes $1,3,5$.

## 3.2 Putting a separate bound on each missing size

List the complement of $S$ as $n_1,n_2,\ldots$ so that each missing size appears infinitely often, for example by repeating growing initial segments. At step $i$ use the block of Lemma 2 with $N=n_i$, last position $w_i$ and spacing $\delta_i$. Write $j(i)>i$ for the next occurrence of $n_i$.

Fix $0<u\le1/4$. Use a common independent noise $U$ with smooth density supported on $[0,u]$ and positive inside, for instance a normalized multiple of $\exp[-1/(x(u-x))]$ there, extended by zero. Choose all the spacings first so that
$$
 n_1 w_1\delta_1<u/16,\qquad
 n_i w_i\delta_i<\frac{\delta_{i-1}}{16n_{i-1}}\quad(i\ge2).
$$
Then $\sum_i w_i\delta_i<u$ and $n_i\sum_{k>i}w_k\delta_k<\delta_i/8$ by geometric summation. Set
$$
 q_i=\Pr(U\le\delta_i/(8n_i))^{n_i}>0,\qquad
 r_i=\delta_i/4,\qquad
 0<t_i\le\min\left\{\frac18,\ \frac{2^{-i}q_i b(r_{j(i)})}{(H+2)^{n_i}}\right\}.
 \tag{3}
$$
With independent blocks $J_i$ of the stated left or right laws, let $\mu,\nu$ be the respective laws of $U+\sum_i\delta_i J_i$. The endpoints $0$ and $D=\sum_i w_i\delta_i$ belong to the support of the sum without $U$ on both sides, by fixing a finite prefix at the desired end and bounding the remaining tail. Convolution with $U$ gives smooth densities, by differentiation under the integral. They are positive throughout $(0,D+u)$ because $D<u$ and the two translates of $(0,u)$ by $0,D$ cover this open interval. Thus the support may be made arbitrarily short.

At each generator the left sum is stochastically smaller in every finite collection of blocks by independent addition. This carries to the limit, for instance by bounded convergence against bounded continuous decreasing functions and approximation of lower half-line indicators. Stochastic order implies every comparison used here, by integration of decreasing functions of the sum, or by coupling the two quantiles at a common uniform draw. Hence $S\subset S_h$ for every test.

At size $n=n_i$ use the threshold $s_i=\delta_i(nH+1/2)<1$. One positive contribution from a block preceding $i$ already exceeds $s_i$. All these earlier digits must be zero, an event of identical positive probability $\pi_i$ on the two sides. The total of the later digits is less than $\delta_i/8$. On the right, the all-$H$ word of block $i$ together with the event defining $q_i$ leaves at least $r_i$ of shortfall. On the left, the word has to give an integer sum at most $nH$. Thus with $B_i$ the normalizer in Lemma 2,
$$
 (h*\mu^{*n})(s_i)\le
 \pi_i B_i^{-n}(H+2)^nt_i^{n+1}h(1),
 \qquad
 (h*\nu^{*n})(s_i)\ge
 \pi_i B_i^{-n}t_i^n q_i h(r_i).
 \tag{4}
$$
If a missing $n$ succeeds under $h$, apply (4) at every occurrence of $n$. By (3),
$$
 h(r_i)\le 2^{-i} h(1)b(r_{j(i)}).
$$
For every $r_{j(i)}\le r\le r_i$, monotonicity now gives
$$
 0\le \frac{h(r)}{b(r)} \le 2^{-i} h(1).
 \tag{5}
$$
These intervals tile a whole punctured neighborhood of zero as $i$ runs through the occurrences of $n$. Consequently $h=o(b)$. This proves (1), since $h_0$ is never negligible compared with a finite nondecreasing $b$. It also shows that every missing size has witnesses at arbitrarily small positive thresholds for each $h\ne o(b)$. $\square$

The look ahead in (3) matters (Figure 1(b)). A bound using $b(r_i)$ could give convergence along the tested sequence while leaving the intervening ratios uncontrolled.

# 4. What changes when the test may depend on the pair?

**Theorem 3 (tests chosen after the pair).** Consider either the class of all the tests of Section 2 or its subclass of smooth tests. Let $\mathcal H$ be a nonempty family within the chosen class satisfying the following closure condition. If $h\in\mathcal H$ and $g$ belongs to that class with $h=o(g)$ at zero from the right, then $g\in\mathcal H$.

* For every proper such family, the possible common sets $S_h(\mu,\nu)$, identical for all $h\in\mathcal H$, are exactly the additive sets.
* For the entire chosen class, the only common sets are the empty set and all positive integers.

Both statements hold with smooth densities positive on the interior of a common arbitrarily short interval. The restriction for the whole class holds for any compact laws.

**Proof of Theorem 3.** For a proper family choose a test $b$ in the class but outside $\mathcal H$. No member of $\mathcal H$ is $o(b)$, so Theorem 1 applies. The zero test is never part of the class.

For the entire class suppose $k$ belongs to the common set. Fix a smooth test $h$, for instance the extension of $e^{-1/r}$ by zero on $r\le0$. Define the mixed law
$$
 \eta=\frac1k\sum_{j=0}^{k-1}\mu^{*j}*\nu^{*(k-1-j)}.
$$
The identity
$$
 (\mu-\nu)*\eta=\frac{\mu^{*k}-\nu^{*k}}{k}
 \tag{6}
$$
is the factorization of a difference of powers. For statistical experiments Mu, Pomatto, Strack and Tamuz [4, proof of Lemma 4, p. 38] use this telescoping mixture with one extra common factor of their experiment $Q$. A catalyst here is one common independent added random variable.

Let $c$ be the lower endpoint of the support of $\eta$. Then $g(r)=(h*\eta)(r+c)$ is smooth since $\eta$ is compactly supported. It vanishes below zero and is positive at every positive argument by the definition of the endpoint. Equation (6) gives $(g*\mu)(s)\ge(g*\nu)(s)$ at every $s$ by the size-$k$ inequality for $h$. Hence $1\in S_g$. Commonality and addition give every size.

Equality of the laws realizes every size. For a common empty set take smooth densities proportional to $x f(x)$ and $(a-x)f(x)$ on $[0,a]$, respectively, with $f$ a smooth symmetric bump positive throughout the interior. Their normalizers agree. For $0<s<a/2$ every tuple contributing to the left test has each coordinate below $a/2$, where its density is strictly smaller. On a set of positive volume the sum is below $s$, so the test is positive and the inequality strictly fails for every size. $\square$

In particular, for any nonempty proper additive $S$ and any countable list of bounded-below noise laws, a single pair realizes $S$ under stochastic comparison with each of these noises added once to both sums. Subtract each noise's lower support endpoint and include its cumulative function in Theorem 1. Include also $h_0$. For a successful $k$, (6) then supplies a compact noise making size one work. Thus a prespecified countable list cannot cover every pair admitting such a noise. This distinguishes a list of laws from the support of one law. The latter admits a much stronger reduction in Section 6.

# 5. A boundary between finite and smooth laws

Let $\mu\ne\nu$. Put $D=F_\mu-F_\nu$ and
$$
 a_+=\inf\{x:D(x)>0\},\qquad a_-=\inf\{x:D(x)<0\},
 \qquad \inf\varnothing=\infty .
$$

**Theorem 4 (power tests and Laplace dominance).** If $a_+\ne a_-$, the following are equivalent.

1. At some $n\ge1$ the comparison holds for some $h_p$, $p\ge0$.
2. $\int e^{-\lambda x}\,d\mu(x)>\int e^{-\lambda x}\,d\nu(x)$ for every $\lambda>0$.
3. For all sufficiently large real $p$, the comparison holds at every $n\ge1$.

The hypothesis holds for distinct finite laws. It cannot be dropped for smooth compactly supported laws, even if the comparison for $h_0$ succeeds at two.

**Proof of Theorem 4.** Translate both laws into $[0,L]$ without changing the statements. For $p\ge0$, $\lambda>0$, writing $M_\mu(\lambda)=\int e^{-\lambda x}\,d\mu(x)$, we have
$$
 \int_{\mathbb R} e^{-\lambda s}(h_p*\mu^{*n})(s)\,ds
 = M_\mu(\lambda)^n\int_0^\infty e^{-\lambda r}r^p\,dr .
$$
The last integral is positive and finite. The test functions of $s$ are right continuous at $p=0$ and continuous for $p>0$. If they coincide for the two laws, equality of positive $n$th roots gives identical Laplace transforms. On a compact interval this gives equality of all moments by differentiation at zero and hence equality of the laws by uniform polynomial approximation. Otherwise success implies a strict difference on some interval, so the Laplace inequality is strict at every positive parameter. This proves $1\Rightarrow2$ without the first-sign hypothesis.

Assume 2. We have
$$
 M_\mu(\lambda)-M_\nu(\lambda)
   =\lambda\int_0^L e^{-\lambda x}D(x)\,dx.
$$
This forces $a_+<a_-$ under the hypothesis. Otherwise a right-continuous strictly negative patch on an interval ending before $a_+$ would outweigh all positive contributions for sufficiently large $\lambda$. If $a_-=\infty$, stochastic order already suffices. Otherwise fix a closed interval $I$ of positive length ending at $v<a_-$ on which $D\ge c>0$, using right continuity.

It suffices by addition to prove success at size one. If false, take $p\to\infty$ and cutoffs $s>0$ with $\int (s-x)_+^p\,d(\mu-\nu)(x)<0$. Pass to a subsequence where $\lambda=p/s$ tends to a limit in $[0,\infty]$.

* If $0<\lambda\to\lambda_*<\infty$, after division by $s^p$ the integrand tends uniformly to $e^{-\lambda_* x}$, contradicting 2.
* If $\lambda\to0$, let $m\ge1$ be the least index with $d_m=\int x^m\,d(\mu-\nu)(x)\ne0$. The sign near zero in 2 gives $(-1)^m d_m>0$. We have $s>L$ eventually. Taylor expansion for $p\ge m+1$ gives
$$
 \int (1-x/s)^p\,d(\mu-\nu)(x)
 =(-1)^m d_m \binom{p}{m}s^{-m}+O((\lambda L)^{m+1}).
$$
The remainder follows by bounding the absolute derivative of order $m+1$ in $x$ by $(p/s)^{m+1}$. The leading coefficient divided by $\lambda^m$ tends to $(-1)^m d_m/m!>0$.
* If $\lambda\to\infty$, the unnormalized difference equals $p\int_0^s(s-x)^{p-1}D(x)\,dx$. At $s\le a_-$ it cannot be negative. At $s>a_-$ the ratio of the negative part of the integral to the contribution from $I$ is at most
$$
 \frac{L}{c|I|}\left(\frac{s-a_-}{s-v}\right)^{p-1}
 \le \frac{L}{c|I|}\exp\left[-\frac{(p-1)(a_--v)}s\right],
$$
which tends to zero.

These exhaust the possibilities and establish 3. The reverse implication $3\Rightarrow1$ is immediate. For finite supports a nonzero step function $D$ has a definite initial sign. Theorem 1 with $S$ the positive even integers and $b(r)=e^{-1/r}$ for $r>0$ shows why some restriction is needed. Strict Laplace inequalities hold by $1\Rightarrow2$, yet every power fails at size one. $\square$

**Proposition 5 (an explicit change in the successful sizes).** Give $X$ the values $0,2$ with probabilities $5/50,45/50$ and $Y$ the values $1,3$ with probabilities $18/50,32/50$. The exact successful sets are

| Test | Successful positive sizes |
|:---|:---|
| $h_0$ | $2$ and all $n\ge4$ |
| $h_1$ | all $n\ge2$ |
| $h_p$ for every $p\ge2$ | all $n\ge1$ |

At size one the comparison holds exactly for $p\ge2$.

**Proof of Proposition 5.** For $h_0$ and $h_1$, expand $(5+45z^2)^n$ and $(18z+32z^3)^n$. For $h_0$ take cumulative coefficients of the first minus the second. For $h_1$ sum these cumulative differences over the preceding integer cuts. This suffices since the first test is constant between knots, and the second is affine there and constant after the last knot. The minima over cuts $0,\ldots,3n$, in units of $50^{-n}$, are

| $n$ | 1 | 2 | 3 | 4 | 5 |
|:---|---:|---:|---:|---:|---:|
| $h_0$ | $-13$ | $0$ | $-3061$ | $0$ | $0$ |
| $h_1$ | $-8$ | $0$ | $0$ | $0$ | $0$ |

Thus $2,5$ and $2,3$ generate the respective tails. The size-one difference at $p=2$ multiplied by 50 is zero for $s\le0$ and then equals
$$
 \begin{cases}
 5s^2 & 0\le s\le1,\\
 5s^2-18(s-1)^2 & 1\le s\le2,\\
 2(4s-9)^2 & 2\le s\le3,\\
 48s-126 & 3\le s.
 \end{cases}
$$
All pieces are nonnegative. For $p>2$, integration of $h_2(r-u)u^{p-3}$ over $u>0$ gives a positive constant times $h_p(r)$ by scaling, so the sign persists. For $0<p\le1$ use $s=2$ where $5\cdot2^p<18$. For $1<p<2$ use $s=9/4$. The strictly convex function $5(9/5)^p+45(1/5)^p$ equals 18 at 1 and 2, hence is strictly below 18 in between. The case $p=0$ is in the table. $\square$

# 6. How complicated must a successful noise law be?

Let $\mu,\nu$ be distinct compactly supported laws. A *compact catalyst* is a compactly supported probability law $\tau$ with $D*\tau\ge0$ everywhere, where $D=F_\mu-F_\nu$. This is stochastic comparison after adding a common independent noise. The support of a probability law is its closed support, including any points with no mass whose every neighborhood has positive mass.

Write $a,b$ for the endpoints of the closure of $\{x:D(x)\ne0\}$. They are finite, $a<b$, and $D=0$ off $[a,b)$, by right continuity. Every neighborhood of either endpoint contains a set of positive length where $D\ne0$, again by right continuity. The signed measure $\mu-\nu$ is supported in $[a,b]$. The endpoints can differ from the original support endpoints when some mass cancels. Call an end *adverse* if $D$ takes negative values arbitrarily close to that end. At each other end $D\ge0$ in some neighborhood.

**Theorem 6 (accumulation points of a repairing noise).** Suppose a compact catalyst exists. The minimum possible number of accumulation points of its support equals the number of adverse ends of $D$. There is a purely atomic compact catalyst whose support accumulates at precisely the endpoints corresponding to the adverse ends of $D$. In particular a finite catalyst exists precisely when neither end is adverse.

**Proof of Theorem 6.** Let $c,d$ be the support endpoints of a compact catalyst $\tau$. If $c$ is isolated, it has positive mass and every other point of the support is at least some fixed distance above it. Then $(D*\tau)(s)=\tau(\{c\})D(s-c)$ just to the right of $a+c$, including $a+c$. This precludes an adverse left end. The corresponding argument just to the left of $b+d$ precludes an adverse right end if $d$ is isolated. A singleton has both endpoints isolated. This proves necessity.

We first produce strict slack in the interior. Choose $L>b-a+d-c$ and put $\sigma=\tau*\mathrm{Unif}[0,L]$, $e=d+L$. This law has a bounded density $v$ with essential support endpoints $c,e$. Its comparison function
$$
 G(s)=(D*\sigma)(s)=\frac1L\int_{s-L}^s(D*\tau)(x)\,dx
$$
is continuous and nonnegative. It has essential support endpoints $a+c,b+e$ by the Titchmarsh convolution theorem in Ransford [6, Theorem 1.1], applied to the two integrable functions $D,v$ and to their reflections. In particular there can be no interval of zeros extending inward from either of these endpoints. The function being averaged is nonnegative and vanishes off $[a+c,b+d]$, an interval shorter than $L$. Thus $G$ is nondecreasing until $b+d$, constant until $a+c+L$, and nonincreasing thereafter. It follows that
$$
 G(s)>0 \qquad (a+c<s<b+e).
 \tag{7}
$$

We now replace $\sigma$ by a discrete probability law $\zeta$. The required accuracy varies with the argument. By integrating first against $\mu-\nu$ and using total variation at most two,
$$
 |(D*\zeta)(s)-G(s)|
 \le 2\sup_{x\in[a,b]}|F_\zeta(s-x)-F_\sigma(s-x)|.
 \tag{8}
$$
Choose $r_0>0$ smaller than $(e-c)/3$ and so small that $D\ge0$ within distance $r_0$ of each nonadverse end. Let $m$ be the strictly positive minimum of $G$ on $[a+c+r_0,b+e-r_0]$. Put $r_j=2^{-j}r_0$ for $j\ge0$.

* At an adverse left end let $m_j^-$ be the minimum of $G$ on $[a+c+r_{j+1},a+c+r_j]$, strictly positive by (7). Partition each interval $[c+r_{\ell+1},c+r_\ell]$ into finitely many subintervals, each with $\sigma$-mass at most $\min(m,m_0^-,\ldots,m_\ell^-)/4$.
* At an adverse right end use $m_j^+$ on $[b+e-r_j,b+e-r_{j+1}]$ and apply the corresponding rule on $[e-r_\ell,e-r_{\ell+1}]$.
* Partition the remaining interval into finitely many cells of mass at most $m/4$.

These partitions exist because $v$ is bounded. The countably many boundaries carry zero mass. Move the entire mass of each positive-mass cell to one point of its interior to obtain $\zeta$. The cumulative error at any argument is bounded by the mass of its own cell and vanishes at the boundaries and off $[c,e]$.

On the central interval (8) thus costs at most $m/2$. In the $j$th band of cutoffs at an adverse left end, $s-x\le c+r_j$ for every $x\in[a,b]$. Only cells with $\ell\ge j$ can contribute any error. The bound in (8) is then at most $m_j^-/2$. The right end uses $s-x\ge e-r_j$ giving the bound $m_j^+/2$. At a nonadverse end the integrand $D(s-z)$ is nonnegative for all $z\in[c,e]$ when the cutoff is within $r_0$ of the corresponding endpoint. Outside the open interval in (7), $D*\zeta=0$ since no mass was placed at $c$ or $e$. Thus $\zeta$ is a compact catalyst. Each closed subinterval away from the required endpoints meets only finitely many cells. Together with necessity this proves the count. $\square$

**Corollary 7 (the same sizes can require one or two accumulation points).** Fix a nonempty proper additive set $S$ and any test $b_0$ of Section 2. For each $j=1,2$ there is a pair of smooth compactly supported laws for which all $S_h$ with $h\ne o(b_0)$ equal $S$, compact catalysts exist, and the minimum in Theorem 6 equals $j$. For any successful compact catalyst with law $\tau$ and support endpoints $c,d$,
$$
 \Pr_{\tau}(Z\le c+r)=o(b_0(r))
 \quad (r\downarrow0).
 \tag{9}
$$
In the two-end case $\Pr_{\tau}(Z\ge d-r)=o(b_0(r))$ also holds.

**Proof of Corollary 7.** Use the laws $\mu,\nu$ of Theorem 1 supported in $[0,1]$ for this $S,b_0$. Take $H$ as in Lemma 2, $A=10(H+1)$ and $\theta=1/(8H)$. Let $\rho$ have a smooth density supported on $[2,3]$ and positive throughout its interior. Write $R\omega$ for the distribution of $A-X$ when $X$ has law $\omega$.

For one adverse end use the pair
$$
 \theta\mu+(1-\theta)\rho,\qquad
 \theta\nu+(1-\theta)R\rho.
$$
For two use
$$
 \theta\mu+(1-2\theta)\rho+\theta R\nu,\qquad
 \theta\nu+(1-2\theta)R\rho+\theta R\mu.
$$
Write $\gamma$ for the middle weight in each construction.

At any generator $g$ compare the terms with all $g$ draws from the low components $\mu,\nu$ using Theorem 1. When present the all-high components $R\nu,R\mu$ also compare by swapping the two sides and reflecting their sums. The remaining subprobabilities have the same mass $q\le1$, each including an all-middle term of mass $\gamma^g\ge1-2g\theta\ge3/4$. Their comparison follows from two separations. Every remaining right sum is at least $A-3>3g$, by which time all the left middle term has arrived. Every remaining left sum is at most $(g-1)A+3<g(A-3)$, the earliest possible right all-middle sum. Hence whenever the right cumulative mass is positive and the left has yet to reach $q$, the left has at least $\gamma^g$ and the right at most $q-\gamma^g$. This proves stochastic comparison at all generators.

At thresholds strictly between zero and one, only the low components contribute. At size $n$ both test integrals there are multiplied by $\theta^n$. Thus (4)–(5) still witness every excluded size arbitrarily close to zero. In particular $1\notin S$ and the left end is adverse for $h_0$. The right end in the first construction is nonadverse because the left law ends at 3 while the right extends beyond 3. In the second construction reflection interchanges the laws and both are atomless. Their cumulative difference satisfies $D(A-s)=D(s)$, so both ends are adverse.

Any $k\in S$ supplies a compact catalyst by (6). Theorem 6 proves the required minimum. For any such catalyst, $h(r)=F_\tau(c+r)$ is a test succeeding at size one. It must be $o(b_0)$, proving (9). In the symmetric case reflecting the noise as well as swapping and reflecting the laws gives another catalyst, proving the upper-end assertion. For comparison, zero accumulation points suffice for distinct ordered point masses. $\square$

# 7. A criterion for finite noise

Define the bilateral transform of the cumulative difference by
$$
 H_D(z)=\int_{\mathbb R} e^{zx} D(x)\,dx\qquad (z\in\mathbb C).
$$
For real $t\ne0$ it equals $(\int e^{tx}\,d\nu(x)-\int e^{tx}\,d\mu(x))/t$ by integration by parts. At zero it is the right mean minus the left mean. In particular its sign on the real line tests every finite real exponential parameter, including the mean at zero.

**Theorem 8 (finitely supported noise).** For distinct compact laws a finitely supported catalyst exists if and only if both of the following hold.

* $H_D(t)>0$ for every real $t$.
* Neither end of $D$ is adverse.

This extends the truncated Gaussian argument of Mu, Pomatto, Strack and Tamuz [5, Theorem 6 and footnote 18, p. 24; proof in Appendix A, pp. 29–31] to nonnegative ends of the cumulative difference, including tied support endpoints. Their noise is a continuous truncated Gaussian, and their sufficient condition includes strict inequalities for the extreme outcomes. Theorem 6 of the present paper supplies the finite support.

**Proof of Theorem 8.** For any compact catalyst $\tau$, $D*\tau$ is nonnegative and nonzero on a set of positive length. Indeed if it were zero almost everywhere then $H_D(t)\int e^{tz}\,d\tau(z)=0$ at every real $t$, contradicting uniqueness of transforms as in Theorem 4. Thus the product is strictly positive for real $t$. Finiteness forces both endpoint conditions by Theorem 6.

For the converse translate the support of $D$ to $[0,L]$, where $L=b-a>0$. This multiplies the real transform by a positive factor. Fix $0<\eta<L/3$ with $D\ge0$ on $[0,\eta]$ and $[L-\eta,L]$. Both $[0,\eta/2]$ and $[L-\eta/2,L]$ have strictly positive integrals of $D$ by the definition of the endpoints. Write $\beta$ for the smaller integral.

Convolve with the density proportional to $e^{-z^2/(2V)}{\bf1}_{|z|\le R}$, $V\ge1$, $R>L$. At cutoff $s$ the sign is that of
$$
 \int_{[s-R,s+R]\cap[0,L]} D(x)e^{t x-x^2/(2V)}\,dx,
 \qquad t=s/V .
$$
For $t\ge T>0$ the interval retains the whole right patch $[L-\eta/2,L]$ whenever it includes a negative value of $D$. Then the positive contribution is at least $\beta e^{-L^2/2}e^{t(L-\eta/2)}$, while all negative contributions have absolute integral at most $Le^{t(L-\eta)}$. For $t\le-T$ use the left patch with lower bound $\beta e^{-L^2/2}e^{t\eta/2}$ against $Le^{t\eta}$. Choose $T$ so the positive bounds exceed the negative ones. This choice is uniform in $V\ge1$.

On $[-T,T]$ the integral over $[0,L]$ tends uniformly to $H_D(t)$ as $V$ grows, so it is strictly positive for sufficiently large $V$. Fix such a $V$ and then $R>VT+L$. This ensures full overlap for $|t|\le T$ and proves comparison everywhere. Theorem 6 finishes the proof. $\square$

The remaining issue is whether strict transform inequalities at every finite real parameter can alone guarantee compact noise at tied ends. The next section gives an exact family where they cannot.

# 8. What complex zeros force

## 8.1 A sharp inequality for a change of the mean

For a nonzero finite positive measure $P$ of compact support on the real line, define
$$
 M(z)=\int e^{zx}\,dP(x),\qquad
 dP_t(x)= e^{tx}\,dP(x)/M(t),\qquad m(t)=\int x\,dP_t(x)
$$
for $z\in\mathbb C$ and real $t$. Then $m=(\log M)'$ on the real axis and $m'(t)=\operatorname{Var}_{P_t} X\ge0$ by differentiating under the integral. The total increase of $m$ is at most the diameter of the support of $P$.

**Theorem 9 (complex zeros and tilted means).** For every real $t$ and $r>0$, with $\sigma^2=\operatorname{Var}_{P_t}X$,
$$
 m(t+r)-m(t-r)\ \ge\ 2\sigma\tanh(r\sigma).
 \tag{10}
$$
If $M(t+i\omega)=0$ for $\omega>0$, then
$$
 m(t+r)-m(t-r)\ \ge\
 \frac{\pi}{\omega}\tanh\!\left(\frac{\pi r}{2\omega}\right).
 \tag{11}
$$
Both inequalities are sharp for every $r$. For nonconstant $X$, equality in (10) holds precisely for two equally weighted outcomes under $P_t$. In (11) the distance between them must also be $\pi/\omega$. For any family of zeros $t_j+i\omega_j$ with $\omega_j>0$ and intervals $[t_j-r_j,t_j+r_j]$ with disjoint interiors, the sum of the right sides of (11) is bounded by the support diameter.

**Proof of Theorem 9.** Work under $P_t$. Choose
$$
 c=\frac{\log \mathbb E e^{rX}-\log \mathbb E e^{-rX}}{2r},
 \qquad Y=X-c,\quad A(s)=\mathbb E\cosh(sY).
$$
Then $\mathbb E e^{rY}=\mathbb E e^{-rY}=A(r)$, so the left side in (10) equals $2A'(r)/A(r)$. Let $v^2=\mathbb E Y^2\ge \sigma^2$. The constant case is immediate. Otherwise $v>0$, and the sequence $\mathbb E Y^{2k}/v^{2k}$ is nondecreasing. Indeed the covariance of $Y^{2k}$ and $Y^2$ is nonnegative, as is seen by taking half the expected product of their differences on two independent draws.

It follows that $A(s)/\cosh(sv)$ is nondecreasing for $s>0$. To see this, expand the two even power series. If their coefficients are $a_k,b_k$ at $s^{2k}$, the numerator of the derivative of the quotient is
$$
 \sum_{k>j\ge0} 2(k-j)(a_k b_j-a_j b_k)s^{2k+2j-1}\ \ge\ 0.
$$
The series converge absolutely, including after differentiation, by boundedness. If $Y^2$ is nonconstant the pair $k=2,j=0$ is strictly positive. Thus $A'(r)/A(r)\ge v\tanh(rv)\ge\sigma\tanh(r\sigma)$. Equality for nonconstant $X$ requires $c=\mathbb E X$ and $Y^2$ constant, which is equivalent to equal weights on two distinct points. Such a pair gives equality directly.

At a zero, $\mathbb E e^{i\omega X}=0$ under $P_t$. Put $a=\pi/2$. The elementary inequality
$$
 \cos z\ \ge\ \frac{a^2-z^2}{2a}
$$
holds on the real line, with equality precisely at $\pm a$. Indeed the difference is even and its derivative on the positive half-line is $z/a-\sin z$, negative on $(0,a)$ by strict concavity of sine there, positive for $z>a$. Taking $z=\omega(X-\mathbb E X)$ gives $\sigma\ge a/\omega$. This is the variance bound in the Mandelstam–Tamm orthogonality inequality, in units $\hbar=1$ (see Levitin and Toffoli [7, equation (1)]). Applying (10) gives (11), with the equality conditions as claimed. For the sum, use monotonicity and telescope over any finite selection of intervals. $\square$

For a finite energy spectrum with weights $w_j>0$, put $Z(\beta)=\sum_j w_j e^{-\beta E_j}$ and $U(\beta)=-(\log Z)'(\beta)$ on the real axis. Taking $X=-E$ in (11), a complex zero $\beta+i\omega$ forces
$$
 U(\beta-r)-U(\beta+r)
 \ \ge\ \frac{\pi}{\omega}\tanh\!\left(\frac{\pi r}{2\omega}\right)
 \qquad (\omega,r>0).
$$
This holds for arbitrary finite positive weights and real inverse temperatures. It concerns finite spectra, with no assertion of a thermodynamic phase transition.

## 8.2 An exact threshold for the existence of bounded noise

If a compact catalyst $\tau$ exists, the nonzero positive measure $(D*\tau)(x)\,dx$ has transform $H_D(z)\int e^{zy}\,d\tau(y)$. Every zero of $H_D$ persists. Thus the sum in Theorem 9 cannot exceed $(b-a)+\operatorname{diam}(\operatorname{supp}\tau)$. This can rule out all compact catalysts at once.

**Theorem 10 (bounded-noise threshold).** Choose positive sequences $a_j,\omega_j$, $0<q_j<1$ with
$$
 \sum_j(a_j+q_j)<\infty,\qquad
 0<\theta_j=a_j\omega_j<\pi/2 .
$$
Put $t_j=\log(1/q_j)/a_j$. Suppose the intervals $[t_j-\omega_j,t_j+\omega_j]$ have disjoint interiors. Form the compact signed measure
$$
 B=\mathop{*}_{j\ge1}
   \left(\delta_0-2q_j\cos\theta_j\,\delta_{a_j}+q_j^2\delta_{2a_j}\right).
 \tag{12}
$$
For any nonnegative, nonzero, smooth compactly supported function $f$ there are two smooth probability densities positive on the interior of a common compact interval whose cumulative difference is $D=\epsilon f*B$ for some $\epsilon>0$. For these laws $H_D(t)>0$ for all real $t$. They admit a compact catalyst if and only if
$$
 \sum_j\frac{1}{\omega_j}<\infty.
 \tag{13}
$$

**Proof of Theorem 10.** The deviations of the factors in (12) from $\delta_0$ have summable total variation at most $\sum_j(2q_j+q_j^2)$. Expanding the product over finite subsets gives absolute convergence in total variation by the bound $\prod_j(1+2q_j+q_j^2)$. The support lies in $[0,2\sum_j a_j]$. The transform of each factor at $z$ is
$$
 1-2q_j\cos\theta_j\, e^{a_jz}+q_j^2e^{2a_jz}.
$$
At real $z$ it is strictly positive, being the squared modulus of $1-q_je^{a_jz+i\theta_j}$. The product is positive since the deviations from 1 are summable at each fixed $z$. At $z=t_j+i\omega_j$ the $j$th factor vanishes. This establishes the transform assertions for $f*B$.

Let $g=f*B$. Take a smooth probability density $w$ on a compact interval strictly containing the support of $g$ in its interior, positive throughout that interior. The densities $w+\epsilon g'$ and $w$ have the desired properties for sufficiently small positive $\epsilon$, since $g'$ is bounded, supported where $w$ has a positive minimum, and has integral zero. Taking $r_j=\omega_j$ in (11) proves necessity of (13).

For sufficiency put $N=\lceil\pi/\theta\rceil$ for one factor, suppressing its index. The polynomial
$$
 C_\theta(y)=\sum_{k=0}^{N-2}
       \frac{\sin((k+1)\theta)}{\sin\theta}\,y^k
$$
has strictly positive coefficients. The sine recurrence gives
$$
 (1-2\cos\theta\,y+y^2)C_\theta(y)
 =1-\frac{\sin(N\theta)}{\sin\theta}y^{N-1}
     +\frac{\sin((N-1)\theta)}{\sin\theta}y^N,
 \tag{14}
$$
with all coefficients nonnegative. The polynomial $C_\theta$ is Meissner's multiplier, as given by Riggs [10, equation (1)], and the degree $\lceil\pi/\theta\rceil$ of the product is the classical least degree recorded in Kepka and Korbelář [8, Theorem 2.2, p. 3]. Only (14) is needed here.

Interpret $y^k$ as $q^k\delta_{ka}$, so multiplication is convolution. Normalize $C_\theta$ to mass one in this interpretation. This law corrects the factor and has support in $[0,(N-2)a]$ of length less than $\pi/\omega$. Under (13) the sum of independent such noises converges with uniformly bounded tails to a compact law $\tau$. For every finite prefix the product of the corrected factors is a positive measure. The signed products converge in total variation and the noise laws converge weakly on a common compact set, so their convolutions converge weakly to $B*\tau$ by testing against continuous functions. This limit is positive. Thus $D*\tau=\epsilon f*(B*\tau)\ge0$. $\square$

For a concrete transition take $a_j=2^{-j}/100$, $q_j=2^{-j}$ and $\omega_j=j^\alpha$ for $j\ge1$ and $0\le\alpha\le2$. The angles are at most $j^2 2^{-j}/100<\pi/2$. The centers $100j2^j\log2$ have successive differences $100(j+2)2^j\log2>j^2+(j+1)^2$, using $2^j\ge j$ and $\log2>1/2$. The real transform is strictly positive throughout the family. A compact catalyst exists exactly for $\alpha>1$. In particular, for $0\le\alpha\le1$ no convolution power can give stochastic comparison, by (6). The strict inequalities here are at finite real parameters. The two extreme outcomes are tied.

# 9. Separating constraints on polynomial coefficients

The correction in (14) leads to a different exact question. Given several real polynomials, what is the least degree of a common nonzero multiple with nonnegative coefficients? A single coefficient can help more than one condition. We show when the minimum is exactly additive. The proof combines the individual linear obstructions into one by changing their relative weights across the coefficient indices.

For a nonconstant real polynomial $p$ with $p(0)\ne0$, define $d(p)$ as the least degree of a nonzero polynomial with nonnegative coefficients divisible by $p$, when one exists. Its quotient by $p$ may have either sign in its coefficients.

**Theorem 11 (separated polynomial multiples).** Fix any finite list $p_1,\ldots,p_m$ as above with finite $d_i=d(p_i)$, and set $N=\sum_i d_i$. There is an explicit $L$ depending only on the list such that for $0<R_1<\cdots<R_m$ and $R_{i+1}/R_i>L$ the least degree of a nonzero nonnegative-coefficient multiple of each $p_i(x/R_i)$ equals $N$. The same answer holds for a multiple of their product.

**Proof of Theorem 11.** Multiplying the rescaled individual optima gives the upper bound. For the reverse inequality work in the finite-dimensional real vector space $V_i=\mathbb R[x]/(p_i)$. Write $X_i$ for the class of $x$. It is invertible since $p_i(0)\ne0$. The convex hull of
$$
 1,X_i,\ldots,X_i^{d_i-1}
$$
excludes zero. A convex combination equal to zero would be a nonzero nonnegative-coefficient multiple of smaller degree. Thus a linear functional $\ell_i$ exists with $\ell_i(X_i^j)\ge1$ for $0\le j<d_i$. For example, choose any Euclidean structure and let $v$ be a point of minimum norm in that compact hull. The derivative of squared norm along the segment from $v$ to any hull point $u$ gives $\langle v,u\rangle\ge\|v\|^2>0$. Use $\ell_i(u)=\langle v,u\rangle/\|v\|^2$.

Put
$$
 B=\max_{i,\ |j|\le N}|\ell_i(X_i^j)|,\qquad
 L=(1+2B)^2,\qquad
 A_i=\sum_{k<i}d_k .
$$
Set $b_1=1$ and $b_i/b_{i-1}=(R_{i-1}/R_i)^{A_i-1/2}$ for $i>1$. For $0\le j<N$ define
$$
 u_j=\sum_{i=1}^m b_i R_i^j\,\ell_i(X_i^{j-A_i}).
 \tag{15}
$$
At an integer $A_i\le j<A_i+d_i$, the $i$th contribution is at least $b_i R_i^j$. The weight of term $k\ne i$ relative to this weight is at most $\rho^{|i-k|}$, where $\rho=\max_{k>1}\sqrt{R_{k-1}/R_k}$, taken as zero for a single factor. Indeed adjacent weights cross at $A_k-1/2$ for indices $k-1,k$. Moving away from $i$ in either direction loses a factor at most $\rho$ at every step. The sum of the absolute values of all other contributions is at most
$$
 b_i R_i^j\, \frac{2B\rho}{1-\rho}< b_i R_i^j .
$$
Hence every $u_j>0$.

If $F(x)=\sum_{j=0}^{N-1} f_jx^j$ is divisible by each rescaled factor, then $F(R_i X_i)=0$ in $V_i$. Therefore
$$
 \sum_{j=0}^{N-1} f_j u_j
 =\sum_i b_i\,\ell_i\big(X_i^{-A_i}F(R_i X_i)\big)=0 .
$$
Nonnegative coefficients now force $F=0$. The argument gives the claimed degree, and (15) is a directly checkable certificate for specific scales even when the sufficient separation bound is too large. $\square$

For instance $p=1-x/2+x^2$ needs degree three, witnessed by $(1+x)p$. When the two scales coincide, $p^2$ has a negative coefficient and $(1+x)p^2$ has none, so the minimum for the product is five. With scales 1 and 1024 it is six. For the latter one can take $\ell(1)=1,\ell(X)=4$, with $\ell(X^{j+2})=\ell(X^{j+1})/2-\ell(X^j)$. It gives $\ell(X^2)=1$ and $B=4$ for $|j|\le6$, so Theorem 11 applies.

**Corollary 12 (minimum diameter of a common noise).** In Theorem 11 suppose each $p_i$ has a minimizing multiple with a nonnegative-coefficient quotient. Write
$$
 p(x)=\prod_i p_i(x/R_i)=\sum_{j=0}^{d}c_jx^j.
$$
There are distinct finite laws whose cumulative difference is a positive multiple of
$$
 D_0(s)=\sum_{j=0}^d c_j {\bf1}_{[j,j+1)}(s).
$$
For these laws the least possible diameter of the support of a compact catalyst, allowing all real-valued noises, is exactly $N-d$.

**Proof of Corollary 12.** The jumps of $D_0$ sum to zero. Normalize the positive and negative jumps by their common absolute total to obtain the two laws. Multiplying the individual rescaled quotients gives a nonnegative polynomial $Q$ of degree $N-d$ with $pQ$ nonnegative in coefficients. Its coefficients normalized to sum one define a noise on the nonnegative integers. The convolution with $D_0$ has the coefficients of $pQ$ as its successive heights up to a positive factor.

Conversely translate any compact catalyst into $[0,W]$, where $W$ is its support diameter, and write $Z$ for a draw. Choose $\alpha$ strictly between the fractional part of $W$ and 1. Then $J=\lceil Z-\alpha\rceil$ lies in $\{0,\ldots,\lfloor W\rfloor\}$. For every integer $k$,
$$
 \mathbb E D_0(k+\alpha-Z)=\mathbb E c_{k-J},
$$
where missing coefficients are zero. The half-open intervals give the same identity at atoms on their boundaries. Hence $p(x)\mathbb E x^J$ has nonnegative coefficients. Its degree is at least $N$ by Theorem 11, giving $W\ge N-d$. This rules out any advantage from a continuous noise. In particular for the separated square example with different scales the minimum diameter is two, while at coincident scales the computation with $p^2$ gives one. $\square$

For the quadratic factors in (14) the hypothesis on the quotients always holds. A nonzero polynomial of degree $n<\pi/\theta$ with nonnegative coefficients cannot vanish at $e^{i\theta}$, since after rotation through $-n\theta/2$ every contributing ray has strictly positive real part. Thus (14) attains the individual minimum, and the separated minimum diameter is $\sum_i(\lceil\pi/\theta_i\rceil-2)$ for these factors.

# 10. Verification

The archive contains five standard-library Python programs in `verify/` (Python 3.10 or later). They use exact integer and rational arithmetic and refuse to run under `python3 -O`, since their checks are assertions. Run in `verify/`; total time under 30 seconds on an Apple Silicon Mac (single thread each; observed times are in `logs/`).

| Command | Last line printed after its checks pass |
|:---|:---|
| `python3 -B check.py` | `Two-point laws: crossing, linear and quadratic tests confirmed.` |
| `python3 -B verify.py` | `Lower prefix sums and quadratic interpolation confirm the two-point example.` |
| `python3 -B products.py` | `The coincident square needs degree 5 instead of 6.` |
| `python3 -B vertices.py` | `Integer vertex enumeration confirms five factors, eight products and the square.` |
| `python3 -B stress.py` | `Exact rounding into integer bins works at fractional and integral boundaries.` |

`check.py` expands integer coefficient polynomials. It tests 53 sizes across seven finite blocks of Lemma 2 with $t=1/(8(H+2)^N)$, asserting success at every generator and, at every missing size $n\le N$, both inequalities (2) literally; it also evaluates every knot and every quadratic piece needed in Proposition 5. With `--base` it checks ordered and reversed point masses as a control. `verify.py`, written separately, enumerates multiplicities of unordered words, compares sorted ranks and lower partial sums of ranks, asserts both inequalities (2) at every missing size again, accumulates signed masses independently for the minima in Proposition 5, and verifies the quadratic pieces by interpolation. For integer-valued laws with equal total weights, comparison of sorted ranks is stochastic order. `products.py` checks matching feasible and excluding certificates (15) for eight separated products in Section 9, built from the factors $1-x/2+x^2$, $1-x+x^2$, $1-4x/3+x^2$, $(1-3x/2+x^2)(1+x)$ and $1-5x/3+x^2$ at successive scale ratio 1024, and checks the coincident square by its coefficients; it checks that every entry of (15) is positive, that the multiple and its quotient have positive leading coefficients, and that the certificate is exactly orthogonal to every shift of the product through the excluded degree. This finite exclusion concerns multiples of the product. `vertices.py` independently recomputes the same optima by enumerating vertices of the feasible polyhedron with integer determinants. `stress.py` runs five deliberate corruptions of the programs themselves, each of which must be rejected by the intended assertion (`check.py --mutate` moves one mass onto the missing equality; `check.py --mutate-tail` and `verify.py --mutate-tail` move mass $7t^2/2$ from location 3 to location 1 in the block for $G=\{2\}$, which must violate the left inequality in (2) at $n=1$; `products.py --mutate` identifies the two scales in the square example; `products.py --mutate-zero` replaces the quotient by zero), the refusal under `python3 -O` of every program, an adaptive test, a perturbed quadratic, three finite levels of (3) with a two-atom common noise, the component mixing of Corollary 7, exact changes of tilted means at radius $\log 2$ (95 half-integer spreads and 759 zero conditions), and rounding with atoms on cell boundaries as in Corollary 12.

What the code does not check: the programs confirm finite constructions and examples at the stated sizes. Every general statement, in particular Theorem 1 for all sizes and tests, the infinite constructions and Theorems 3, 4, 6, 8, 9, 10, 11 and Corollaries 7, 12, rests on the proofs above. The logs in `logs/` come from a fresh unzip of the archive.

# 11. Scope and limits

- Theorem 1 realizes $S$ simultaneously for all tests $h$ with $h\ne o(b)$ for one reference test $b$ fixed in advance, chosen as in Section 2 so that it covers every real power $p\ge0$ and any countable list fixed in advance. By Theorem 3, for a nonempty proper $S$ no pair realizes $S$ for the entire class of tests.
- Theorem 10 rules out bounded noise for an explicit family whose real transforms are strictly positive. A characterization of the existence of compact catalysts for general laws with tied extreme outcomes is not given.
- Theorem 11 gives an explicit but large sufficient separation $L$; for specific scales (15) is a direct certificate.
- Related earlier work (Section 1): Thistle [12] and Hong and Riggs [11] were read in abstract only, Borel [13] in summary only; we do not exclude that parts of Theorems 4, 8, 11 or Corollary 12 follow from them.
- The proofs are on paper. They were checked by AI referees and by the author, not by peer review, and are not formalized. Publication priority is not claimed.

# 12. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] T. Fritz, Resource convertibility and ordered commutative monoids, *Mathematical Structures in Computer Science* 27 (2017), no. 6, 850–938 (online 2015). doi:10.1017/S0960129515000444; arXiv:1504.03661v2; page and remark numbers refer to this version.

[2] G. Aubrun and I. Nechita, Stochastic domination for iterated convolutions and catalytic majorization, *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 45 (2009), no. 3, 611–625. doi:10.1214/08-AIHP175; arXiv:0707.0211v2; page and example numbers refer to this version.

[3] T. Fritz, Characterizing the asymptotic and catalytic stochastic orders on topological abelian groups, *Bernoulli* (2024). doi:10.3150/23-BEJ1700; arXiv:2004.13655v4; theorem and remark numbers refer to this version.

[4] X. Mu, L. Pomatto, P. Strack and O. Tamuz, From Blackwell dominance in large samples to Rényi divergences and back again, *Econometrica* 89 (2021), no. 1, 475–506. doi:10.3982/ECTA17548; arXiv:1906.02838v5; page numbers refer to this version.

[5] X. Mu, L. Pomatto, P. Strack and O. Tamuz, Monotone additive statistics, *Econometrica* (2024). doi:10.3982/ECTA19967; arXiv:2102.00618v5; theorem, footnote and page numbers refer to this version.

[6] T. Ransford, Letter to the Editor: A short complex-variable proof of the Titchmarsh convolution theorem, *Journal of Fourier Analysis and Applications* (2019). doi:10.1007/s00041-019-09679-9; arXiv:2011.05420v1.

[7] L. B. Levitin and T. Toffoli, Fundamental limit on the rate of quantum dynamics: the unified bound is tight, *Physical Review Letters* 103 (2009), 160502. doi:10.1103/PhysRevLett.103.160502; arXiv:0905.3417v2.

[8] T. Kepka and M. Korbelář, The lowest-degree polynomials with non-negative coefficients, arXiv:1210.6868v1 (2012).

[9] A. R. Pullagurla, At which sample sizes can one two-state statistical experiment be more informative than another? All possible patterns for finite and bounded observations, preprint (2026). doi:10.5281/zenodo.25707161.

[10] B. Riggs, A new proof of Meissner's optimal bound on the degree of a Poincaré multiplier and an improved optimal degree multiplier, arXiv:2509.09008v1 (2025).

[11] H. Hong and B. Riggs, Optimality of Curtiss bound on Poincaré multiplier for positive univariate polynomials, arXiv:2301.00331v4 (2023).

[12] P. D. Thistle, Negative moments, risk aversion, and stochastic dominance, *Journal of Financial and Quantitative Analysis* 28 (1993), no. 2, 301–311. doi:10.2307/2331292.

[13] J.-P. Borel, Sur certains ensembles normaux, *Séminaire de Théorie des Nombres de Bordeaux, Série 2*, 1 (1989), no. 1, 67–79. <https://www.numdam.org/item/JTNB_1989__1_1_67_0/>.

[14] D. S. P. Salazar, Bound for the moment generating function from the detailed fluctuation theorem, *Physical Review E* 107 (2023), no. 6, L062103. doi:10.1103/PhysRevE.107.L062103; arXiv:2302.02998v1.
