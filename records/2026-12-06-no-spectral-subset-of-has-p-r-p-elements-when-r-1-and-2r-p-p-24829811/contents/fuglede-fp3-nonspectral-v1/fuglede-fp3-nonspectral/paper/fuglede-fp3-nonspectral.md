---
title: 'No spectral subset of $\mathbb{F}_p^3$ has $(p - r)p$ elements when $r \ge 1$ and $2r^3 \le p^2$ ($p \ge 7$)'
author:
  - "Aditya Reddy Pullagurla"
  - "Independent researcher, Sydney, Australia · ORCID 0009-0005-2870-4637"
date: "5 December 2026 · doi:10.5281/zenodo.24829811 · Preprint, not peer reviewed"
geometry: margin=2.5cm
header-includes:
  - '\emergencystretch=3em'
---

# Abstract

Let $p$ be a prime. By Aten et al. (arXiv:1509.01090v1, Theorem 1.1), a spectral subset of $\mathbb{F}_p^3$ that does not tile has $kp$ elements with $2 \le k \le p - 1$. Malikiosis (arXiv:2212.13592v1, Theorem 1.4) proved, using Delsarte's linear programming bound and bounds for blocking sets in $\mathrm{PG}(2, p)$, that no $A \subset \mathbb{F}_p^3$ with $p^2 - p\sqrt{p} + \sqrt{p} < |A| < p^2$ is spectral, and in the concluding section of the same paper sketches a stronger range, $|A| = (p - r)p$ with $r < 3(p - 1)/(\sqrt{3p - 5} + 1)$, for sets not contained in parallel planes. Both ranges have $r$ of order $\sqrt{p}$. We prove ranges with $r$ of order $p^{2/3}$ and $p^{3/4}$. Theorem 2: for every prime $p \ge 7$, no $A \subset \mathbb{F}_p^3$ with $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$ is spectral; equivalently, no spectral subset has $(p - r)p$ elements when $r \ge 1$ and $2r^3 \le p^2$. Theorem 3: for every prime $p \ge 5$, no $A$ with $p^2 - p^{7/4} + \frac{7}{2}p^{3/2} \le |A| < p^2$ is spectral. Both follow from one criterion (Theorem 1). It combines an upper bound on the number $|\mathcal{E}_A|$ of non-uniform plane directions, obtained from a fourth-moment identity on the projective plane, with a lower bound obtained from moment polynomials that vanish on uniform directions. The lower bound needs a lower bound $d$ on the degree of a non-constant polynomial profile modulo $p$; Theorem 2 uses an elementary root-counting bound and Theorem 3 uses Weil's bound for exponential sums. These proofs are written out in full and do not depend on a computer search. In exact comparisons for the $171$ primes we tested, the criterion of Theorem 1 excludes fewer values of $r$ than the sketched bound for $p = 5, 7$, the same values for $11 \le p \le 43$, and more values for every tested prime $p \ge 47$.

The second part concerns $p = 13$, the smallest prime for which Fuglede's conjecture in $\mathbb{F}_p^3$ is open. Theorem 6 (computer-assisted, partly resting on a single implementation): no subset of $\mathbb{F}_{13}^3$ with $26$ elements is spectral. Its proof combines a hand-proved statement for all primes $p \ge 5$ (Proposition 7: in a spectral pair of size $2p$, no member lies in two parallel planes or has $p$ points in a plane) with finite statements about caps and line-sum functions on $\mathbb{F}_{13}^2$ checked by computer: the cap statements and the line-sum statements with $8$ or more uniform directions by two separately written programs that use different methods, the remaining line-sum statements (with $5$ to $7$ uniform directions) by one exhaustive search in C only, so Theorem 6 is not independently verified in full. With Theorem 1 and Malikiosis's theorem this leaves the sizes $39, 52, 65, 78, 91$ open in $\mathbb{F}_{13}^3$ (Corollary 10). We also prove two partial statements: under the vanishing-moment hypothesis of Ferguson and Iosevich (arXiv:2610.30712v1, Proposition 13.1), a double-counting identity rules out the size $p(p - 1)/2$ for $p = 7$ and every prime $p \ge 13$ (Theorem 8(1), conditional on that hypothesis; its companion Theorem 8(2), for size $p(p + 1)/2$, extends a pair count of Ferguson and Iosevich for $p = 11$ to all primes); and a spectral set of size $39$ in $\mathbb{F}_{13}^3$ that does not lie in three parallel planes has at most $8$ uniform normals on every projective line (Theorem 9, computer-assisted; its finite part is computed by two implementations of one method). All programs use exact integer or rational arithmetic. This preprint has not been peer reviewed.

# 1. Introduction and prior work

Fuglede [6] conjectured that a domain in $\mathbb{R}^n$ tiles by translations if and only if its $L^2$ space has an orthogonal basis of exponentials. The same question is asked for finite abelian groups, where a set $A$ is *spectral* if $L^2(A)$ has an orthogonal basis of characters. Tao [13] found a spectral set of 6 elements in $\mathbb{Z}_3^5$ that does not tile, and from it a counterexample in $\mathbb{R}^5$. Matolcsi [12] gave a spectral non-tile in $\mathbb{R}^4$, Kolountzakis and Matolcsi [9] one in $\mathbb{R}^3$, and Kolountzakis and Matolcsi [8] a tile with no spectrum in $\mathbb{R}^d$ for $d \ge 5$.

Over $\mathbb{F}_p^d$ with $p$ prime the status depends on the dimension:

- In $\mathbb{F}_p^2$ the conjecture holds for every prime $p$ (Iosevich, Mayeli and Pakianathan [7]).
- For odd $p$, the direction "spectral implies tile" fails in $\mathbb{F}_p^d$ for $d \ge 5$, and for $d = 4$ when $p \equiv 3 \pmod 4$ (Aten et al. [1]); Ferguson and Sothanaphan [5] showed that it fails for $d = 4$ and every odd $p$.
- In $\mathbb{F}_p^3$, every tile is spectral, and spectral sets of size $1$, $p$, $p^2$, $p^3$ tile; any other spectral set has $kp$ elements with $2 \le k \le p - 1$ ([1], Theorem 1.1, parts (b), (e), (g), read in arXiv:1509.01090v1).
- The conjecture is proved in $\mathbb{F}_p^3$ for $p = 3$ [1], for $p = 5$ by Birklbauer [15] (exhaustive computer search) and by Fallon, Mayeli and Villano [3], for $p = 7$ by [3], and for $p = 11$ by Ferguson and Iosevich ([4], arXiv:2610.30712v1, Theorems 1.3 and 14.1). It is open for $p = 13$ and all larger primes.

For general $p$, Fallon, Mayeli and Villano ([3], arXiv:1902.02936v2, Corollaries 3 and 5) showed that no spectral set in $\mathbb{F}_p^3$ has size $p(p - 1)$ or $p(p - 2)$. Malikiosis ([11], arXiv:2212.13592v1, Theorem 1.4; journal version 2024) proved that no $A \subset \mathbb{F}_p^3$ with
$$p^2 - p\sqrt{p} + \sqrt{p} < |A| < p^2$$
is spectral, that is, no $A$ with $|A| = (p - r)p$ and $1 \le r < (p - 1)/\sqrt{p}$. In the concluding Section 6 of [11] (equation (6.1)), Malikiosis outlines an improvement using [3], Lemma 3, and a bound on the size of $3$-fold blocking sets: a spectral $A$ with $|A| = kp$ is either contained in $k$ parallel planes or not, and in the latter case $A$ cannot be spectral if
$$p\Bigl(p - \frac{3(p - 1)}{\sqrt{3p - 5} + 1}\Bigr) < |A| < p^2,$$
that is, if $r < 3(p - 1)/(\sqrt{3p - 5} + 1)$. We call this the sketched bound (6.1) of [11] and compare our results with it in Computational result 5. In their proof for $p = 11$, Ferguson and Iosevich ([4], Proposition 8.1) use this bound to exclude $|A| \in \{88, 99, 110\}$, and they exclude $|A| = 77$ separately ([4], Corollary 13.3), using a six-point direction lemma with a finite certificate and an eighth-moment reduction.

**What we use from earlier work.** Our argument uses tools from [3] and [4]: the elementary line and plane bounds ([4], Lemma 8.2), the planar projection identity and Vandermonde argument ([4], Lemma 8.4, stated there for $p = 11$; Lemma 3 below extends it to all primes $p \ge 5$), the polarity incidence framework ([4], Proposition 8.6), and the secant-pencil argument for sets all of whose normals are uniform or full ([4], Proposition 13.1). The degree bound in Lemma 3(1) and Lemma 8 is the projection-polynomial degree bound of Kiss and Somlai [16] for sets in $\mathrm{AG}(2, p)$ (a set with $s \ge 2$ special directions has all projection polynomials of degree at most $s - 2$), which Adriaensen, Szőnyi and Weiner [17] extend to multisets; Ghidelli, Kiss and Somlai [18] combine it with Weil's bound, as Lemma 6 does here. Linear factors of a moment polynomial also appear in [4], Lemma 13.6, for $p = 11$ and $|A| = 66$. To these we add:

1. a fourth-moment identity on the projective plane (Lemma 2), which with the Cauchy–Schwarz inequality gives $|\mathcal{E}_A|, |\mathcal{E}_B| \le M_{\mathrm{up}}(p, k) < (p - k)p + 2(p - k)^2$;
2. a bound on projective lines that meet $\mathcal{E}_B$ in few points (Lemma 4): the moment polynomials $M_j(v) = \sum_{x \in B}(v \cdot x)^j$, $1 \le j \le p - 2$, vanish on uniform and full normals, so each such line gives a linear factor of every $M_j$, and there are at most $p - 1 - d$ such lines;
3. the resulting lower bound $|\mathcal{E}_B| \ge (d + 2)\frac{p^2 - k}{p - k} - (d + 1)(p - 1 - d)$ (Theorem 1);
4. two lower bounds on the degree $d$ of a non-constant plane profile modulo $p$: a root-counting bound (Lemma 5, giving Theorem 2) and a bound from Weil's estimate (Lemma 6, giving Theorem 3).

**The second part ($p = 13$).** Ferguson and Iosevich reduce the case $p = 11$ to the sizes $22, 33, \dots, 77$ ([4], Proposition 8.1) and exclude size $22$ by showing that neither member of a spectral pair of size $22$ lies in two parallel planes ([4], Lemma 9.1) and then bounding uniform directions on lines and plane occupancies step by step with finite computations over $\mathbb{F}_{11}$ ([4], Theorem 9.5). For $p = 13$ we extend their Lemma 9.1 to all primes $p \ge 5$ (Proposition 7), follow the same strategy with new finite computations over $\mathbb{F}_{13}$ (Lemmas 9 and 10), and finish with a count of parallel secants (Step 8 of the proof of Theorem 6). Their Proposition 13.1 shows that, for a set with the plane and line bounds of a spectral set whose mixed moments vanish through degree $p - 3$, the size is $p(p - 1)/2$ or $p(p + 1)/2$; Theorem 8 adds a double-counting identity under the same moment hypothesis.

**Prior-work search.** We found no earlier proof that spectral sets are excluded in $\mathbb{F}_p^3$ for all primes $p$ over the range $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$ or $p^2 - p^{7/4} + \frac{7}{2}p^{3/2} \le |A| < p^2$, or over any range of the form $p^2 - c\,p^{\alpha} \le |A| < p^2$ with $\alpha > 3/2$. Nor did we find an earlier exclusion of spectral sets of size $26$ in $\mathbb{F}_{13}^3$. Theorem 8(2) is the general form of the pair count $u = 64 + 2c$ in [4], Lemma 13.5 ($p = 11$, $|E| = 66$); part 1 applies the same count to the other central size. We searched arXiv (all listings mentioning Fuglede, most recent first, and searches on spectral sets in $\mathbb{F}_p^3$ and $\mathbb{Z}_p^3$), Zenodo (queries "Fuglede", "spectral" with $\mathbb{F}_p^3$ and $\mathbb{F}_{13}$), the web, and the works citing Aten et al. [1], Malikiosis [11] and Ferguson–Iosevich [4] listed by Semantic Scholar, on 4 and 5 December 2026. The newest relevant works we found are [4] (October 2026) and, on special directions in $\mathrm{AG}(2, p)$, [16], [17], [18]. OpenAlex's citing-works listing could not be queried on either day (rate limit). This is not a claim of priority.

# 2. Results

Throughout, $p \ge 5$ is prime and $\mathbb{P} = \mathrm{PG}(2, p)$ is the projective plane of the $q := p^2 + p + 1$ lines through the origin of $\mathbb{F}_p^3$. For $A \subset \mathbb{F}_p^3$ with $|A| = kp$ ($2 \le k \le p - 1$) and a projective normal $\xi \in \mathbb{P}$ (represented by a fixed nonzero vector), write
$$c_{\xi, t}(A) := |\{a \in A : \xi \cdot a = t\}| \qquad (t \in \mathbb{F}_p),$$
$$V_\xi(A) := \sum_{t \in \mathbb{F}_p} \bigl(c_{\xi, t}(A) - k\bigr)^2, \qquad V_{\mathrm{full}} := k(p - k)p.$$
Let $\mathcal{U}_A := \{\xi \in \mathbb{P} : V_\xi(A) = 0\}$ (uniform normals), $\mathcal{E}_A := \mathbb{P} \mathbin{\backslash} \mathcal{U}_A$, $M_A := |\mathcal{E}_A|$, and $F_A := \{\xi \in \mathcal{E}_A : c_{\xi, t}(A) \in \{0, p\} \text{ for all } t\}$ (full normals).

For integers $p \ge 5$ and $1 \le r \le p - 2$ with $k := p - r$, define
$$D(p, r) := p^2 - (r + 2)p + r^2 + r + 1, \qquad M_{\mathrm{up}}(p, k) := \left\lfloor q - \frac{(kp - 1)^2}{D(p, p - k)} \right\rfloor, \qquad M_{\mathrm{lo}}(p, k) := \left\lceil \frac{p^2 - k}{p - k} \right\rceil.$$
For $m \in \{1, \dots, p - 1\}$, call an integer $d \ge 1$ a *profile-degree lower bound* for $(p, m)$ if there is no polynomial $g \in \mathbb{F}_p[T]$ with $1 \le \deg g < d$ for which there are integers $a_t \in \{0, 1, \dots, p\}$ ($t \in \mathbb{F}_p$) with $a_t \equiv g(t) \pmod p$ for all $t$ and $\sum_t a_t = mp$.

**Theorem 1 (criterion).** Let $p \ge 5$ be prime, $2 \le k \le p - 1$, $r := p - k$, $r_{\min} := \min(k, r)$. Let $d \ge 2$ be a profile-degree lower bound for $(p, r_{\min})$ and $t := d + 2$. If $(A, B)$ is a spectral pair in $\mathbb{F}_p^3$ with $|A| = |B| = kp$, then
$$\max\Bigl(M_{\mathrm{lo}}(p, k),\; t \cdot \frac{p^2 - k}{p - k} - (t - 1)(p - 1 - d)\Bigr) \;\le\; |\mathcal{E}_A|,\, |\mathcal{E}_B| \;\le\; M_{\mathrm{up}}(p, k).$$
Hence, if $M_{\mathrm{lo}}(p, k) > M_{\mathrm{up}}(p, k)$ or $t(p^2 - k) > r\bigl(M_{\mathrm{up}}(p, k) + (t - 1)(p - 1 - d)\bigr)$, no subset of $\mathbb{F}_p^3$ with $kp$ elements is spectral.

**Theorem 2.** Let $p \ge 7$ be prime. No subset $A \subset \mathbb{F}_p^3$ with $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$ is spectral. Equivalently, for every integer $r \ge 1$ with $2r^3 \le p^2$, no subset of $\mathbb{F}_p^3$ with $(p - r)p$ elements is spectral.

**Theorem 3.** Let $p \ge 5$ be prime. For every integer $r \ge 1$ with
$$r^2 + 7r\sqrt{p} \;\le\; p^{3/2},$$
no subset of $\mathbb{F}_p^3$ with $(p - r)p$ elements is spectral. In particular, no $A \subset \mathbb{F}_p^3$ with $p^2 - p^{7/4} + \frac{7}{2}p^{3/2} \le |A| < p^2$ is spectral.

(The equivalence in Theorem 2 holds because a spectral set in this range has $|A| = (p - r)p$ with $r \ge 1$ by [1], and $(p - r)p \ge p^2 - 2^{-1/3}p^{5/3}$ is the same as $r \le 2^{-1/3}p^{2/3}$, that is, $2r^3 \le p^2$. Theorem 3 says nothing for $p \le 7$, where its hypothesis has no solution $r \ge 1$.)

**Corollary 4.**

1. *(Small primes.)* Theorem 1 with the bound of Lemma 5 excludes spectral sets of size $kp$ for $p = 5$, $k = 4$; $p = 7$, $k \in \{5, 6\}$; $p = 11$, $k \in \{7, \dots, 10\}$; $p = 13$, $k \in \{8, \dots, 12\}$ (sizes $104, 117, 130, 143, 156$); $p = 17$, $k \in \{11, \dots, 16\}$. For $p \le 11$ these exclusions are already known, since the conjecture is proved there ([1], [3], [4]); the argument here is a different proof of them. For $p = 13$ the sizes $104$ and $117$, and for $p = 17$ the sizes $187$, $204$, $221$, are outside the range of [11], Theorem 1.4, but inside the sketched bound (6.1) of [11] for sets not contained in parallel planes; for these primes Theorem 1 gives a complete proof of the same exclusions.
2. *(Fourier support for small $k$.)* Let $p \ge 5$, $2 \le k \le \frac{p - 3}{2}$, and let $A \subset \mathbb{F}_p^3$ be spectral with $|A| = kp$. For every profile-degree lower bound $d \ge 2$ for $(p, k)$,
   $$|\mathcal{E}_A| \;\ge\; p + d^2 + (k + 2)d + 2k + 1 + \frac{(d + 2)k(k - 1)}{p - k}.$$
   With $d := \max(d_{\mathrm{root}}(p, k), d_{\mathrm{weil}}(p, k))$ (Lemmas 5 and 6) this gives $|\mathcal{E}_A| > p^2/(2k + 1)^2 + p$ and $|\mathcal{E}_A| > k\bigl(1 + \sqrt{p} - \frac{47k}{10\sqrt{p}}\bigr)$. The second bound is of order $p^{3/2}$ when $k = \alpha p$ with fixed $\alpha \in (0, 1/5]$.

**Computational result 5 (comparison table).** The program `verify/verify_all.py` evaluates, in exact integer and rational arithmetic, the exclusion conditions of Malikiosis's theorem, of Theorem 1 with Lemma 5, of Theorem 2, of Theorem 3, and of Theorem 1 with $d = \max(d_{\mathrm{root}}, d_{\mathrm{weil}})$, for all 167 primes $5 \le p \le 1009$ and for $p \in \{5003, 10007, 100003, 1000003\}$, for $1 \le r \le r_{\mathrm{scan}}(p) := \lceil\sqrt{p\lceil\sqrt{p}\rceil}\,\rceil + 5$ (about $p^{3/4}$; larger $r$ were not tested). Within this range, for each prime and each method, the excluded values of $r = p - k$ form an interval $1 \le r \le r_{\max}$ (checked by `verify/independent_check.py`). The table lists $r_{\max}$ for the selected primes shown (these rows are `data/exclusion_table.json`); the last two columns give the smallest excluded $k = p - r_{\max}$.

| $p$ | Malikiosis | Thm 2 | Thm 1 + Lem 5 | Thm 3 | Thm 1 + Lem 5, 6 | min $k$ (Lem 5) | min $k$ (Lem 5, 6) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 0 | 1 | 0 | 1 | 4 | 4 |
| 7 | 2 | 2 | 2 | 0 | 2 | 5 | 5 |
| 11 | 3 | 3 | 4 | 1 | 4 | 7 | 7 |
| 13 | 3 | 4 | 5 | 1 | 5 | 8 | 8 |
| 17 | 3 | 5 | 6 | 2 | 6 | 11 | 11 |
| 19 | 4 | 5 | 6 | 2 | 6 | 13 | 13 |
| 23 | 4 | 6 | 7 | 3 | 7 | 16 | 16 |
| 29 | 5 | 7 | 8 | 3 | 8 | 21 | 21 |
| 31 | 5 | 7 | 8 | 4 | 8 | 23 | 23 |
| 37 | 5 | 8 | 9 | 4 | 9 | 28 | 28 |
| 47 | 6 | 10 | 11 | 5 | 11 | 36 | 36 |
| 101 | 9 | 17 | 19 | 12 | 19 | 82 | 82 |
| 251 | 15 | 31 | 34 | 28 | 39 | 217 | 212 |
| 509 | 22 | 50 | 54 | 54 | 69 | 455 | 440 |
| 1009 | 31 | 79 | 83 | 99 | 120 | 926 | 889 |
| 5003 | 70 | 232 | 243 | 396 | 435 | 4760 | 4568 |
| 10007 | 100 | 368 | 384 | 709 | 765 | 9623 | 9242 |
| 100003 | 316 | 1710 | 1731 | 4624 | 4759 | 98272 | 95244 |
| 1000003 | 1000 | 7937 | 7999 | 28315 | 28647 | 992004 | 971356 |

Columns: "Malikiosis" is $r^2 p < (p - 1)^2$; "Thm 2" is $2r^3 \le p^2$ with $p \ge 7$; "Thm 3" is $r^2 + 7r\sqrt{p} \le p^{3/2}$; the other two columns apply the criterion of Theorem 1 with the stated $d$. For $p \le 11$ the whole conjecture is already known ([1], [3], [4]).

*Comparison with the sketched bound (6.1) of [11].* The program `verify/compare_sketched_bound.py` computes, in exact integer arithmetic, the largest $r$ with $r < 3(p - 1)/(\sqrt{3p - 5} + 1)$ (equivalently $3(p - 1) - r > 0$ and $r^2(3p - 5) < (3(p - 1) - r)^2$) for the same $171$ primes and compares it with the columns above. It is larger than both Theorem 1 columns for $p = 5, 7$, equal to them for $11 \le p \le 43$, and smaller than them for every tested prime $p \ge 47$; Theorem 2 alone exceeds it at $p = 83$ and for every tested prime $p \ge 101$. Selected values:

| $p$ | (6.1) of [11] | Thm 1 + Lem 5 | Thm 1 + Lem 5, 6 |
|---:|---:|---:|---:|
| 5 | 2 | 1 | 1 |
| 7 | 3 | 2 | 2 |
| 13 | 5 | 5 | 5 |
| 43 | 10 | 10 | 10 |
| 47 | 10 | 11 | 11 |
| 101 | 16 | 19 | 19 |
| 1009 | 54 | 83 | 120 |
| 1000003 | 1731 | 7999 | 28647 |

## Spectral sets in $\mathbb{F}_{13}^3$

In this part we write $|E| = mp$ (so $m$ plays the role of $k$ above), and $U_E := \mathcal{U}_E$ for the set of uniform normals.

**Theorem 6 (computer-assisted).** No subset of $\mathbb{F}_{13}^3$ with $26$ elements is spectral.

**Proposition 7.** Let $p \ge 5$ be prime and let $(E, A)$ be a spectral pair in $\mathbb{F}_p^3$ with $|E| = |A| = 2p$. Then (1) neither $E$ nor $A$ is contained in the union of two parallel affine planes, and (2) every affine plane contains at most $p - 1$ points of $E$ and at most $p - 1$ points of $A$.

**Theorem 8 (conditional on vanishing moments).** Let $p \ge 5$ be prime and let $E \subset \mathbb{F}_p^3$ have $mp$ elements, $2 \le m \le p - 1$, with every affine plane meeting $E$ in at most $p$ points and
$$\sum_{x \in E} x^\alpha = 0 \text{ in } \mathbb{F}_p \qquad \text{for every multi-index } \alpha \text{ with } 0 \le |\alpha| \le p - 3.$$
Let $u$ be the number of $[v] \in \mathrm{PG}(2, p)$ with $|\{x \in E : v \cdot x = t\}| = m$ for all $t$, and $c$ the number with $|\{x \in E : v \cdot x = t\}| \in \{0, p\}$ for all $t$.

1. If $m = (p - 1)/2$, then $(p + 1)(u - 2c) = (p - 2)(p - 1)^2$. Hence $(p + 1) \mid 12$, so $p \in \{5, 11\}$: for $p = 7$ and every prime $p \ge 13$ no such $E$ of size $p(p - 1)/2$ exists.
2. If $m = (p + 1)/2$, then $u - 2c = p^2 - 5p - 2$.
3. If moreover every affine line meets $E$ in at most $p - m$ points, then for $p = 7$ and every prime $p \ge 13$ we have $m = (p + 1)/2$ (for $p = 13$: $|E| = 91$ and $u - 2c = 102$).

Theorem 8 does not show that spectral sets satisfy the moment hypothesis; for $p = 11$ and sizes $66$, $77$ Ferguson and Iosevich prove vanishing moments through degree $8$ by a separate argument ([4], Lemma 13.2). For $p = 13$ no such statement is known to us, so Theorem 8 does not exclude any size in $\mathbb{F}_{13}^3$.

**Theorem 9 (computer-assisted).** Let $E \subset \mathbb{F}_{13}^3$ be spectral with $|E| = 39$, and suppose $E$ is not contained in the union of three parallel affine planes. Then every projective line of $\mathrm{PG}(2, 13)$ contains at most $8$ uniform normals of $E$.

**Corollary 10.** A spectral subset of $\mathbb{F}_{13}^3$ that does not tile has $39$, $52$, $65$, $78$ or $91$ elements.

*Proof.* By [1] such a set has $13m$ elements with $2 \le m \le 12$. Malikiosis's theorem excludes $m \in \{10, 11, 12\}$, Corollary 4(1) excludes $m \in \{8, \dots, 12\}$, and Theorem 6 excludes $m = 2$. $\square$

# 3. Proofs

## 3.1. Reductions and incidence identities

For $A \subset \mathbb{F}_p^3$ let $D(A) := \{[a_1 - a_2] \in \mathbb{P} : a_1 \ne a_2 \in A\}$ be its set of difference directions. For a spectral pair $(A, B)$ of size $kp$ the matrix $H_{a, b} = \zeta^{a \cdot b}$ ($\zeta = e^{2\pi i/p}$) satisfies $HH^* = kpI$, hence $H^*H = kpI$, so $(B, A)$ is also a spectral pair. For nonzero $v$, $\sum_{a \in A}\zeta^{v \cdot a} = 0$ if and only if the integer polynomial $\sum_{t=0}^{p-1} c_{[v], t}(A)X^t$ vanishes at $\zeta$, which happens if and only if it is divisible by $1 + X + \dots + X^{p-1}$, that is, $c_{[v], t}(A) = k$ for all $t$. Thus spectrality gives
$$D(A) \subseteq \mathcal{U}_B, \qquad D(B) \subseteq \mathcal{U}_A.$$

**Lemma 1 (cf. [3]; [4], Lemma 8.2).** Let $(A, B)$ be a spectral pair in $\mathbb{F}_p^3$ with $|A| = |B| = kp$, $2 \le k \le p - 1$. Then:

1. Neither $\mathcal{U}_A$ nor $\mathcal{U}_B$ contains a projective line; every affine plane meets $A$ and $B$ in at most $p$ points.
2. Neither $\mathcal{E}_A$ nor $\mathcal{E}_B$ contains a projective line; so every projective line meets $\mathcal{U}_A$ and $\mathcal{E}_A$, and $\mathcal{U}_B$ and $\mathcal{E}_B$.
3. Every affine line meets $A$ and $B$ in at most $\min(k, p - k)$ points.

*Proof.* (1) Let $\ell$ be an affine line with $a = |A \cap \ell|$. The $p + 1$ planes through $\ell$ cover $A \mathbin{\backslash} \ell$ once and $A \cap \ell$ each time, so their occupancies sum to $kp + pa$. If the projective line $\mathrm{dir}(\ell)^\perp$ lay in $\mathcal{U}_A$, all these planes would have occupancy $k$, so $kp + pa = (p + 1)k$, i.e. $pa = k$, impossible for $1 \le k \le p - 1$. The same holds for $\mathcal{U}_B$. If an affine plane $H$ contained at least $p + 1$ points of $A$, then for every direction $v$ parallel to $H$ two of these points would lie on a common line of direction $v$ (pigeonhole over the $p$ parallel lines of $H$), so the whole projective line of directions of $H$ would lie in $D(A) \subseteq \mathcal{U}_B$, a contradiction.

(2) For $v \in \mathbb{P}$, the map $x \mapsto v \cdot x$ sends $B$ to $\mathbb{F}_p$; since $|B| > p$, two points $b_1 \ne b_2$ of $B$ have $v \cdot (b_1 - b_2) = 0$, so $[b_1 - b_2] \in D(B) \cap v^\perp \subseteq \mathcal{U}_A \cap v^\perp$. Hence $v^\perp \not\subseteq \mathcal{E}_A$, and symmetrically for $B$.

(3) Let $\ell$ have direction $v$. By (2) there is $u \in \mathcal{U}_A \cap v^\perp$; the plane through $\ell$ with normal $u$ has occupancy $k$, so $a := |A \cap \ell| \le k$. The other $p$ planes through $\ell$ have occupancy at most $p$ by (1), so $kp + pa \le k + p^2$, i.e. $pa \le (p - k)p + k$; since $k < p$ and $a$ is an integer, $a \le p - k$. $\square$

Let $N$ be the $q \times q$ symmetric incidence matrix of $\mathbb{P}$, $N_{\xi, v} = 1$ if $\xi \cdot v = 0$ and $0$ otherwise. Then
$$N\mathbf{1} = (p + 1)\mathbf{1}, \qquad N^2 = pI + J,$$
where $J = \mathbf{1}\mathbf{1}^T$. For $v \in \mathbb{P}$ let $w_A(v)$ be the number of ordered pairs $(a_1, a_2)$ of distinct points of $A$ with $[a_1 - a_2] = v$. Then $\sum_v w_A(v) = kp(kp - 1)$, and $w_A(v) = 0$ for $v \in \mathcal{E}_B$. Let $v_A \in \mathbb{Z}^{\mathbb{P}}$ have entries $V_\xi(A)$.

**Lemma 2.** Let $(A, B)$ be a spectral pair in $\mathbb{F}_p^3$ with $|A| = |B| = kp$, $2 \le k \le p - 1$, $r := p - k$. Then:

1. $(Nw_A)_\xi = V_\xi(A) + k(k - 1)p$ for all $\xi$, and $\sum_{\xi \in \mathcal{E}_A} V_\xi(A) = kp(p^2 - k)$.
2. $(Nv_A)_v = pw_A(v) + V_{\mathrm{full}}$ for all $v$. With $s_A(\xi) := |\xi^\perp \cap \mathcal{E}_B|$, $\sum_{\xi \in \mathcal{E}_A} s_A(\xi)V_\xi(A) = M_B V_{\mathrm{full}}$.
3. (Fourth moment.) $\sum_{\xi \in \mathcal{E}_A} V_\xi(A)^2 = p\sum_{v \in \mathcal{U}_B} w_A(v)^2 + k^2p^2(p - 1)(p - k^2)$.
4. Every $\xi$ has $V_\xi(A) \le V_{\mathrm{full}}$, with equality if and only if $\xi \in F_A$. Moreover $D(p, r) > 0$ and $M_A, M_B \le M_{\mathrm{up}}(p, k)$. In particular: if $p \ge 7$ and $1 \le r \le \frac{p - 3}{2}$ then $M_{\mathrm{up}}(p, k) < rp + 2r^2$; if $p \ge 11$ and $1 \le r < \frac{p}{7}$ then $M_{\mathrm{up}}(p, k) < rp + \frac{6}{5}r^2$.

*Proof.* (1) Counting ordered pairs of distinct points of $A$ with $\xi \cdot a_1 = \xi \cdot a_2$ by their common value $t$ and by their direction $v \in \xi^\perp$ gives
$$(Nw_A)_\xi = \sum_{v \in \xi^\perp} w_A(v) = \sum_t c_{\xi, t}(A)\bigl(c_{\xi, t}(A) - 1\bigr) = \sum_t c_{\xi, t}(A)^2 - kp = V_\xi(A) + k(k - 1)p,$$
using $\sum_t c_{\xi, t}(A) = kp$ and $V_\xi(A) = \sum_t c_{\xi, t}(A)^2 - k^2p$. Summing over $\xi$:
$$\sum_{\xi \in \mathcal{E}_A} V_\xi(A) = (p + 1)kp(kp - 1) - (p^2 + p + 1)k(k - 1)p = kp(p^2 - k).$$

(2) Apply $N$ to $Nw_A = v_A + k(k - 1)p\mathbf{1}$ and use $N^2 = pI + J$:
$$pw_A + kp(kp - 1)\mathbf{1} = Nv_A + (p + 1)k(k - 1)p\mathbf{1},$$
so $(Nv_A)_v = pw_A(v) + kp\bigl((kp - 1) - (p + 1)(k - 1)\bigr) = pw_A(v) + V_{\mathrm{full}}$. Since $w_A = 0$ on $\mathcal{E}_B$, summing over $v \in \mathcal{E}_B$ gives
$$M_B V_{\mathrm{full}} = \sum_{v \in \mathcal{E}_B}\ \sum_{\xi \in v^\perp \cap \mathcal{E}_A} V_\xi(A) = \sum_{\xi \in \mathcal{E}_A} s_A(\xi)V_\xi(A).$$

(3) Put $c := k(k - 1)p$ and $S_w := \sum_v w_A(v) = kp(kp - 1)$. Since $v_A = Nw_A - c\mathbf{1}$,
$$\sum_{\xi} V_\xi(A)^2 = \langle w_A, N^2 w_A\rangle - 2c\langle Nw_A, \mathbf{1}\rangle + qc^2 = p\sum_v w_A(v)^2 + S_w^2 - 2c(p + 1)S_w + qc^2,$$
and
$$S_w^2 - 2c(p + 1)S_w + qc^2 = k^2p^2\Bigl[(kp - 1)^2 - 2(k - 1)(p + 1)(kp - 1) + (p^2 + p + 1)(k - 1)^2\Bigr] = k^2p^2(p - 1)(p - k^2).$$
Since $w_A = 0$ outside $\mathcal{U}_B$, the sum of $w_A(v)^2$ runs over $\mathcal{U}_B$.

(4) By Lemma 1(1), $0 \le c_{\xi, t}(A) \le p$, so $c_{\xi, t}(A)^2 \le p\,c_{\xi, t}(A)$, with equality iff $c_{\xi, t}(A) \in \{0, p\}$. Summing over $t$, $V_\xi(A) \le kp^2 - k^2p = V_{\mathrm{full}}$, with equality iff $\xi \in F_A$. So $\sum_{\mathcal{E}_A} V_\xi^2 \le V_{\mathrm{full}} \cdot kp(p^2 - k)$. With (3) and the Cauchy–Schwarz inequality on $\mathcal{U}_B$ (which has $q - M_B > 0$ elements),
$$\frac{pS_w^2}{q - M_B} \;\le\; p\sum_{v \in \mathcal{U}_B} w_A(v)^2 \;\le\; V_{\mathrm{full}} \cdot kp(p^2 - k) - k^2p^2(p - 1)(p - k^2) = k^2p^3 D(p, r),$$
where the last equality is $(p - k)(p^2 - k) - (p - 1)(p - k^2) = p\bigl(p^2 - (k + 1)p + k^2 - k + 1\bigr)$ and $p^2 - (k + 1)p + k^2 - k + 1 = D(p, r)$. Since $D(p, r) = \bigl(p - \frac{r + 2}{2}\bigr)^2 + \frac{3}{4}r^2 > 0$, dividing gives $q - M_B \ge (kp - 1)^2/D(p, r)$, so $M_B \le M_{\mathrm{up}}(p, k)$; symmetrically $M_A \le M_{\mathrm{up}}(p, k)$.

Put $N_{\mathrm{up}} := qD(p, r) - (kp - 1)^2$. Expanding,
$$(rp + 2r^2)D(p, r) - N_{\mathrm{up}} = p^2(p - 2r - 2) + r^2p(p - r - 4) + (3r + 1)p + r(2r^3 + 2r^2 + r - 1).$$
For $p \ge 7$ and $1 \le r \le \frac{p - 3}{2}$ we have $p - 2r - 2 \ge 1$ and $p - r - 4 \ge \frac{p - 5}{2} \ge 1$, so all terms are positive and $M_{\mathrm{up}}(p, k) \le N_{\mathrm{up}}/D(p, r) < rp + 2r^2$. Similarly
$$5\Bigl((rp + \tfrac{6}{5}r^2)D(p, r) - N_{\mathrm{up}}\Bigr) = \bigl(p^2(5p - 10r - 10) - 12r^2p\bigr) + r^2p(p - r) + (15r + 5)p + r(6r^3 + 6r^2 + r - 5).$$
For $p \ge 11$ and $1 \le r < p/7$ we have $7r \le p - 1$, hence $12r^2p < 2rp^2$ and $5p - 12r - 10 \ge 5p - \frac{12}{7}(p - 1) - 10 = \frac{23p - 58}{7} > 0$, so the first bracket is positive, every other term is positive, and $M_{\mathrm{up}}(p, k) < rp + \frac{6}{5}r^2$. $\square$

*Remark (computational).* Lemma 2(1) with $V_\xi \le V_{\mathrm{full}}$ gives $M_B \ge M_{\mathrm{lo}}(p, k)$. For each of the 171 primes of Computational result 5, the condition $M_{\mathrm{lo}}(p, k) > M_{\mathrm{up}}(p, k)$ alone excludes every $r$ in Malikiosis's range $r^2p < (p - 1)^2$ (checked by `verify/independent_check.py`). We have not proved this for all primes.

## 3.2. Plane profiles and lines with few non-uniform points

**Lemma 3 (extends [4], Lemma 8.4, from $p = 11$ to all primes $p \ge 5$).** Let $(A, B)$ be a spectral pair in $\mathbb{F}_p^3$ with $|A| = |B| = kp$, $2 \le k \le p - 1$, $r_{\min} := \min(k, p - k)$, and let $d \ge 1$ be a profile-degree lower bound for $(p, r_{\min})$. For $\alpha \in \mathbb{P}$ let $s := |\alpha^\perp \cap \mathcal{E}_B|$. Then $1 \le s \le p$, and:

1. for every $\eta \in \alpha^\perp \cap \mathcal{E}_B$, the polynomial $P_\eta \in \mathbb{F}_p[T]$ of degree at most $p - 1$ with $P_\eta(t) \equiv c_{\eta, t}(B) \pmod p$ for all $t$ has $\deg P_\eta \le \max(0, s - 2)$;
2. if $s = 1$, the point of $\alpha^\perp \cap \mathcal{E}_B$ lies in $F_B$, so $\alpha^\perp \subseteq \mathcal{U}_B \cup F_B$;
3. if $s \ge 2$, some $\eta \in \alpha^\perp \cap \mathcal{E}_B$ has non-constant $P_\eta$, and therefore $s \ge d + 2$.

*Proof.* By Lemma 1, $\alpha^\perp$ meets both $\mathcal{U}_B$ and $\mathcal{E}_B$, so $1 \le s \le p$. Pick $\eta_0$ representing a point of $\alpha^\perp \cap \mathcal{U}_B$ and $\eta'$ with $\{\eta_0, \eta'\}$ a basis of $\alpha^\perp$. The points of $\alpha^\perp$ are $[\eta_0]$ and $[\eta' - \lambda\eta_0]$, $\lambda \in \mathbb{F}_p$.

Project $B$ by $\pi(x) := (\eta_0 \cdot x, \eta' \cdot x) \in \mathbb{F}_p^2$, with fibre sizes $f(u, w)$. The $p + 1$ lines of $\mathbb{F}_p^2$ through $(u, w)$ are $\{U = u\}$, of $B$-mass $k$ since $[\eta_0] \in \mathcal{U}_B$, and $\{W - \lambda U = w - \lambda u\}$, of mass $c_\lambda(w - \lambda u) := |\{x \in B : (\eta' - \lambda\eta_0) \cdot x = w - \lambda u\}|$. These lines cover $(u, w)$ $p + 1$ times and every other point once, so
$$k + \sum_{\lambda \in \mathbb{F}_p} c_\lambda(w - \lambda u) = kp + pf(u, w).$$
Let $S := \{\lambda : [\eta' - \lambda\eta_0] \in \mathcal{E}_B\}$, so $|S| = s$. For $\lambda \notin S$, $c_\lambda \equiv k$; subtracting these terms,
$$\sum_{\lambda \in S} c_\lambda(w - \lambda u) = k(s - 1) + pf(u, w) \qquad \text{for all } (u, w) \in \mathbb{F}_p^2.$$

For $\lambda \in S$ let $P_\lambda(T) = \sum_{j=0}^{p-1} a_{\lambda, j}T^j$ agree with $c_\lambda \bmod p$ on $\mathbb{F}_p$, and put $Q(U, W) := \sum_{\lambda \in S} P_\lambda(W - \lambda U) - k(s - 1)$. Then $Q$ has degree at most $p - 1$ in each variable and vanishes on $\mathbb{F}_p^2$. For fixed $u$, $Q(u, W)$ has degree at most $p - 1$ and $p$ roots, so it is zero; hence each coefficient of $W^m$ is a polynomial in $U$ of degree at most $p - 1$ vanishing on $\mathbb{F}_p$, and $Q \equiv 0$. For $1 \le j \le p - 1$ and $0 \le h \le j$ the coefficient of $U^hW^{j-h}$ is
$$(-1)^h\binom{j}{h}\sum_{\lambda \in S} a_{\lambda, j}\lambda^h = 0.$$
Since $\binom{j}{h} \not\equiv 0 \pmod p$ for $0 \le h \le j \le p - 1$, we get $\sum_{\lambda \in S} a_{\lambda, j}\lambda^h = 0$ for $0 \le h \le j$. If $j \ge \max(1, s - 1)$, this holds for $h = 0, \dots, s - 1$, and the invertible $s \times s$ Vandermonde matrix $(\lambda^h)$ forces $a_{\lambda, j} = 0$ for all $\lambda \in S$. Hence $\deg P_\lambda \le \max(0, s - 2)$. Rescaling a normal by an element of $\mathbb{F}_p^\times$ rescales $T$ and keeps the degree. This proves (1).

If $P_\lambda$ is constant for some $\lambda \in S$, then $c_\lambda(t) \in \{0, \dots, p\}$ takes a single residue mod $p$; since $\sum_t c_\lambda(t) = kp$ and $c_\lambda \not\equiv k$, the only possibility is $c_\lambda(t) \in \{0, p\}$ for all $t$, so $P_\lambda \equiv 0$ and $[\eta' - \lambda\eta_0] \in F_B$. If $s = 1$, (1) makes $P_\lambda$ constant, which proves (2). If $s \ge 2$ and every $P_\lambda$ were constant, all would be $0$, and the identity above reduced mod $p$ would give $k(s - 1) \equiv 0$, impossible for $1 \le k \le p - 1$ and $2 \le s \le p$. So some $P_\lambda$ is non-constant, of degree $d_0$ with $1 \le d_0 \le s - 2$. Both $c_\lambda(t)$ (sum $kp$, congruent to $P_\lambda$) and $p - c_\lambda(t)$ (sum $(p - k)p$, congruent to $-P_\lambda$) are lifts with values in $\{0, \dots, p\}$; one of them has sum $r_{\min}p$, so $d_0 \ge d$ and $s \ge d + 2$. $\square$

**Lemma 4 (cf. [4], Lemma 13.6).** Under the hypotheses of Lemma 3 with $d \ge 2$, put $t := d + 2$ and $T_B := \{\alpha \in \mathbb{P} : |\alpha^\perp \cap \mathcal{E}_B| < t\}$. Then $|T_B| \le p - 1 - d$.

*Proof.* By Lemma 3, every $\alpha \in T_B$ has $|\alpha^\perp \cap \mathcal{E}_B| = 1$ and $\alpha^\perp \subseteq \mathcal{U}_B \cup F_B$.

For $1 \le j \le p - 2$ let $M_j(v) := \sum_{b \in B}(v \cdot b)^j \in \mathbb{F}_p[v_1, v_2, v_3]$. For $v \ne 0$, $M_j(v) = \sum_{u \in \mathbb{F}_p} c_{[v], u}(B)\,u^j$. If $[v] \in \mathcal{U}_B$ this is $k\sum_u u^j = 0$ (as $1 \le j \le p - 2$); if $[v] \in F_B$ every $c_{[v], u}(B) \equiv 0$. So $M_j$ vanishes on $\alpha^\perp$ for every $\alpha \in T_B$.

Fix $\alpha \in T_B$ and $\ell_\alpha(v) := \alpha_1v_1 + \alpha_2v_2 + \alpha_3v_3$. After permuting coordinates and scaling, $\alpha_3 = 1$. Dividing $M_j$ by $v_3 + \alpha_1v_1 + \alpha_2v_2$ in $(\mathbb{F}_p[v_1, v_2])[v_3]$ leaves the binary form $R(v_1, v_2) := M_j(v_1, v_2, -\alpha_1v_1 - \alpha_2v_2) = \sum_{i=0}^j c_iv_1^{j-i}v_2^i$. For each $u \in \mathbb{F}_p$ the nonzero vector $(1, u, -\alpha_1 - \alpha_2u)$ lies in $\alpha^\perp$, so $\sum_i c_iu^i = 0$ for all $u$; as $j \le p - 2$, all $c_i = 0$ and $\ell_\alpha \mid M_j$. The $\ell_\alpha$, $\alpha \in T_B$, are pairwise non-associate irreducibles, so $\prod_{\alpha \in T_B}\ell_\alpha$ divides every $M_j$, $1 \le j \le p - 2$.

Suppose $|T_B| \ge p - d$. For $1 \le j \le p - 1 - d$ (note $p - 1 - d \le p - 3$), $\deg M_j = j < |T_B|$, so $M_j \equiv 0$. Hence, for every normal $v$,
$$\sum_{u \in \mathbb{F}_p} u^j c_{v, u}(B) = 0 \quad \text{in } \mathbb{F}_p \qquad (0 \le j \le p - 1 - d),$$
where $j = 0$ holds because $|B| = kp$. Write $c_{v, u}(B) \equiv \sum_{m=0}^{p-1} a_mu^m$ (with $0^0 := 1$). For $0 \le e \le 2p - 3$, $\sum_{u} u^e$ is $-1$ if $e = p - 1$ and $0$ otherwise. Since $m + j \le 2p - 2 - d \le 2p - 4$, this gives
$$0 = \sum_u u^j\sum_m a_mu^m = -a_{p-1-j} \qquad (j = 0, \dots, p - 1 - d).$$
So $a_m = 0$ for $m \ge d$, every profile has degree at most $d - 1$, and by the definition of $d$ no profile is non-constant. Hence every $v \in \mathbb{P}$ lies in $\mathcal{U}_B \cup F_B$.

Now follow the secant-pencil argument of [4], Proposition 13.1. Take two points of $B$ and the affine line $\ell$ through them, with $a := |B \cap \ell|$. By Lemma 1(3), $2 \le a \le p - k$ (already impossible if $k = p - 1$). Every plane through $\ell$ is nonempty, so has occupancy $k$ or $p$. If $u$ of the $p + 1$ planes have occupancy $k$, then $kp + pa = ku + p(p + 1 - u)$, i.e. $(p - k)u = p(p + 1 - k - a)$. Since $\gcd(p, p - k) = 1$, $p \mid u$, so $u = 0$ (then $a = p + 1 - k > p - k$) or $u = p$ (then $a = 1$). Both contradict $2 \le a \le p - k$. $\square$

## 3.3. Proof of Theorem 1

By Lemma 2(4), $|\mathcal{E}_A|, |\mathcal{E}_B| \le M_{\mathrm{up}}(p, k)$, and Lemma 2(1) with $V_\xi \le V_{\mathrm{full}}$ gives $|\mathcal{E}_A| \ge M_{\mathrm{lo}}(p, k)$ (and likewise for $B$). Split $\mathcal{E}_A$ into $\mathcal{E}_A \cap T_B$ and $\mathcal{E}_A \mathbin{\backslash} T_B$. Each $\alpha \in \mathcal{E}_A \mathbin{\backslash} T_B$ has $s_A(\alpha) \ge t$; each $\alpha \in \mathcal{E}_A \cap T_B$ has $s_A(\alpha) \ge 1$ (Lemma 1(2)) and $V_\alpha(A) \le V_{\mathrm{full}}$. By Lemma 2(1), (2) and Lemma 4,
$$\begin{aligned}
M_B V_{\mathrm{full}} &= \sum_{\alpha \in \mathcal{E}_A} s_A(\alpha)V_\alpha(A) \;\ge\; t\sum_{\alpha \in \mathcal{E}_A} V_\alpha(A) - (t - 1)\sum_{\alpha \in \mathcal{E}_A \cap T_B} V_\alpha(A) \\
&\ge t \cdot kp(p^2 - k) - (t - 1)(p - 1 - d)V_{\mathrm{full}}.
\end{aligned}$$
Dividing by $V_{\mathrm{full}} = k(p - k)p$ gives $|\mathcal{E}_B| \ge t\frac{p^2 - k}{p - k} - (t - 1)(p - 1 - d)$; exchanging $A$ and $B$ gives the same for $\mathcal{E}_A$. Comparing with $M_{\mathrm{up}}$ and multiplying by $r = p - k$ gives the exclusion criterion. $\square$

For Theorems 2 and 3 we use the function
$$f_{p, r}(x) := (x + 2)\frac{p^2 - p + r}{r} - (x + 1)(p - 1 - x) = x\frac{(p - 1)(p - r)}{r} + \frac{2p^2 - (r + 2)p + 3r}{r} + x^2 + 2x,$$
which is the lower bound of Theorem 1 at $d = x$, $k = p - r$. For $1 \le r \le p - 2$ and $x \ge 0$, $f'_{p, r}(x) = \frac{(p - 1)(p - r)}{r} + 2x + 2 > 0$. So if $d \ge \max(2, x_0)$ with $x_0 > 0$, then $f_{p, r}(d) \ge f_{p, r}(x_0) > x_0\frac{(p - 1)(p - r)}{r} + \frac{2p^2 - (r + 2)p + 3r}{r}$.

## 3.4. Root-counting bound and proof of Theorem 2

**Lemma 5.** Let $p \ge 5$ be prime and $1 \le m \le p - 1$. Let $d_{\mathrm{root}}(p, m)$ be the least integer $d \ge 1$ with
$$d\binom{\lfloor p/d \rfloor}{2} + (p \bmod d)\lfloor p/d \rfloor \;\le\; mp.$$
Then $d_{\mathrm{root}}(p, m)$ is a profile-degree lower bound for $(p, m)$, and $d_{\mathrm{root}}(p, m) \ge \lceil p/(2m + 1) \rceil$.

*Proof.* Let $g$ have degree $d \in [1, p - 1]$ and let $a_t \in \{0, \dots, p\}$ satisfy $a_t \equiv g(t)$ and $\sum_t a_t = mp$. For each residue $v$, $g - v$ has at most $d$ roots. So at most $d$ indices have $a_t = 0$ (as $a_t = 0$ forces $g(t) = 0$), and for each $v \in \{1, \dots, p - 1\}$ at most $d$ indices have $a_t = v$. Write $p = dq_0 + u_0$ with $0 \le u_0 < d$. The smallest possible sum of $p$ such integers takes $d$ copies of each of $0, \dots, q_0 - 1$ and $u_0$ copies of $q_0$, so $mp \ge d\binom{q_0}{2} + u_0q_0$ and $d \ge d_{\mathrm{root}}(p, m)$. Moreover
$$2d\Bigl(d\binom{q_0}{2} + u_0q_0\Bigr) - p(p - d) = u_0(d - u_0) \ge 0,$$
so $2dmp \ge p(p - d)$, i.e. $(2m + 1)d \ge p$. $\square$

*Proof of Theorem 2.* Let $p \ge 7$ and suppose $A$ is spectral with $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$. By [1], $|A| = (p - r)p$ with $r \ge 1$ and $2r^3 \le p^2$.

First, $2r \le p - 3$: if $r \ge \frac{p - 1}{2}$ then $2r^3 \ge \frac{(p - 1)^3}{4}$, and $(p - 1)^3 - 4p^2 = p^2(p - 7) + (3p - 1) > 0$ for $p \ge 7$, contradicting $2r^3 \le p^2$. So $r_{\min} = r$ and Lemma 5 gives the profile-degree lower bound $d := \lceil p/(2r + 1) \rceil \ge 2$.

By Lemma 2(4), $M_{\mathrm{up}}(p, p - r) < rp + 2r^2$. With $x_0 := \frac{p}{2r + 1} \le d$,
$$f_{p, r}(d) - M_{\mathrm{up}}(p, p - r) \;>\; f_{p, r}(x_0) - x_0^2 - 2x_0 - (rp + 2r^2) \;=\; \frac{P_B(p, r)}{r(2r + 1)},$$
where
$$\begin{aligned}
P_B(p, r) &:= p(p - 1)(p - r) + (2r + 1)\bigl(2p^2 - (r + 2)p + 3r - r^2p - 2r^3\bigr) \\
&= (p + 2r + 1)(p^2 - 2r^3) + rp(p - 3r - 4) - 2p + 6r^2 + 3r.
\end{aligned}$$
We show $P_B(p, r) > 0$ for all integers $p \ge 7$, $r \ge 1$ with $2r^3 \le p^2$.

- If $r \ge 8$: $p^2 \ge 2r^3 \ge 16r^2$ gives $p \ge 4r$, so $p - 3r - 4 \ge r - 4 \ge 4$ and $rp(p - 3r - 4) - 2p \ge (4r - 2)p > 0$; the other terms are nonnegative or positive.
- If $1 \le r \le 7$: for $p \ge \max(7, \sqrt{2r^3})$ we have $p^2 \ge 2r^3$ and $p \ge 2r + 1$ (for $r \le 3$ since $7 \ge 2r + 1$; for $4 \le r \le 7$ since $2r^3 \ge 8r^2 > (2r + 1)^2$). Then
  $$\begin{aligned}\frac{\partial P_B}{\partial p} &= 3p^2 + 2(3r + 1)p - (2r^3 + 3r^2 + 4r + 2) \\ &\ge 2p^2 + 6r(2r + 1) + 2p - (3r^2 + 4r + 2) = 2p^2 + 9r^2 + 2r + 2p - 2 > 0,\end{aligned}$$
  so $P_B$ increases in $p$ and it suffices to check $p_0(r) := \max(7, \lceil\sqrt{2r^3}\rceil)$: $P_B(7, 1) = 465$, $P_B(7, 2) = 370$, $P_B(8, 3) = 77$, $P_B(12, 4) = 228$, $P_B(16, 5) = 55$, $P_B(21, 6) = 372$, $P_B(27, 7) = 2445$.

Thus $f_{p, r}(d) > M_{\mathrm{up}}(p, p - r)$, contradicting Theorem 1. $\square$

## 3.5. Weil bound and proof of Theorem 3

**Lemma 6.**

1. For every real $t \in [0, 1]$, $1 - \cos(2\pi t) \le \frac{47}{10}t$.
2. For every prime $p \ge 5$ and $1 \le m \le p - 1$,
   $$d_{\mathrm{weil}}(p, m) := \max\Bigl(1, \Bigl\lceil 1 + \sqrt{p} - \frac{47m}{10\sqrt{p}}\Bigr\rceil\Bigr)$$
   is a profile-degree lower bound for $(p, m)$.

*Proof.* (1) Let $x = 2\pi t \ge 0$. We show $1 - \cos x \le \frac{37}{50}x$ for $x \ge 0$. If $x \ge \frac{100}{37}$, then $1 - \cos x \le 2 \le \frac{37}{50}x$. If $0 \le x < \frac{100}{37} < 3$, the terms $x^{2n}/(2n)!$ of the alternating series for $\cos x$ decrease for $n \ge 1$ (their ratio is $\frac{x^2}{(2n + 1)(2n + 2)} < \frac{9}{12}$), so
$$1 - \cos x \;\le\; \frac{x^2}{2} - \frac{x^4}{24} + \frac{x^6}{720} = x\,g(x), \qquad g(x) := \frac{x}{2} - \frac{x^3}{24} + \frac{x^5}{720}.$$
Here $g'(x) = \frac{1}{144}(x^2 - 6)(x^2 - 12)$, so on $[0, \frac{100}{37}]$ (inside $[0, \sqrt{12}]$) $g \le g(\sqrt{6}) = \frac{3}{10}\sqrt{6}$, and $\bigl(\frac{3}{10}\sqrt{6}\bigr)^2 = \frac{1350}{2500} < \frac{1369}{2500} = \bigl(\frac{37}{50}\bigr)^2$. Hence $1 - \cos x \le \frac{37}{50}x$. With $\pi < \frac{22}{7}$,
$$1 - \cos(2\pi t) \le \frac{37}{50} \cdot 2\pi t \le \frac{37}{25} \cdot \frac{22}{7}t = \frac{814}{175}t \le \frac{47}{10}t,$$
since $814 \cdot 10 = 8140 < 8225 = 47 \cdot 175$.

(2) Let $g$ have degree $d \in [1, p - 1]$ and $a_t \in \{0, \dots, p\}$ with $a_t \equiv g(t)$ and $\sum_t a_t = mp$. Since $\gcd(d, p) = 1$, Weil's bound [14] (see also [10], Chapter 5) gives
$$\Bigl|\sum_{t \in \mathbb{F}_p} e^{2\pi i g(t)/p}\Bigr| \le (d - 1)\sqrt{p}.$$
As $e^{2\pi i a_t/p} = e^{2\pi i g(t)/p}$, taking real parts and applying (1) to $a_t/p \in [0, 1]$:
$$p - (d - 1)\sqrt{p} \;\le\; \sum_{t}\Bigl(1 - \cos\frac{2\pi a_t}{p}\Bigr) \;\le\; \frac{47}{10}\sum_t \frac{a_t}{p} = \frac{47}{10}m.$$
So $d \ge 1 + \sqrt{p} - \frac{47m}{10\sqrt{p}}$, and $d \ge d_{\mathrm{weil}}(p, m)$ by integrality. $\square$

*Proof of Theorem 3.* Let $r \ge 1$ satisfy $r^2 + 7r\sqrt{p} \le p^{3/2}$ and put $s := \sqrt{p}$. Then $7s < s^3$, so $p > 7$, hence $p \ge 11$ and $s > 3$. Also $7rs < s^3$ gives $r < p/7$ (so $r_{\min} = r$), and $r^2 < s^3$.

Put $x_0 := 1 + s - \frac{47r}{10s}$. Since $r < s^2/7$, $x_0 > 1 + \frac{23}{70}s$, and $s \ge \sqrt{11}$ gives $\bigl(\frac{23}{70}s\bigr)^2 \ge \frac{5819}{4900} > 1$, so $x_0 > 2$. Hence $d := d_{\mathrm{weil}}(p, r) = \lceil x_0 \rceil \ge 3$ is a profile-degree lower bound for $(p, r)$ by Lemma 6(2).

By Lemma 2(4) ($p \ge 11$, $r < p/7$), $M_{\mathrm{up}}(p, p - r) < rp + \frac{6}{5}r^2$. By monotonicity of $f_{p, r}$ and $x_0^2 + 2x_0 > 0$,
$$f_{p, r}(d) - M_{\mathrm{up}}(p, p - r) \;>\; f_{p, r}(x_0) - x_0^2 - 2x_0 - \Bigl(rp + \frac{6}{5}r^2\Bigr) \;=\; \frac{Q_C(s, r)}{10rs},$$
with $Q_C(s, r) := (10s^2 + 10s - 47r)(s^2 - 1)(s^2 - r) + 10s\bigl(2s^4 - (r + 2)s^2 + 3r\bigr) - 10r^2s^3 - 12r^3s$. Expanding,
$$Q_C(s, r) = 10s^3(s^3 - 7rs - r^2) + 12rs(s^3 - r^2) + 10s^3(3s^2 - s - 3 - 2r) + rs^4 + 47r^2(s^2 - 1) + 57rs^2 + 40rs.$$
By hypothesis $s^3 - 7rs - r^2 \ge 0$ and $s^3 - r^2 > 0$; and since $r < s^2/7$ and $s > 3$,
$$3s^2 - s - 3 - 2r > \frac{19}{7}s^2 - s - 3 = s\Bigl(\frac{19}{7}s - 1\Bigr) - 3 > 3\Bigl(\frac{57}{7} - 1\Bigr) - 3 = \frac{129}{7} > 0.$$
The remaining terms are positive, so $Q_C(s, r) > 0$ and $f_{p, r}(d) > M_{\mathrm{up}}(p, p - r)$, contradicting Theorem 1.

Finally, if $p^2 - p^{7/4} + \frac{7}{2}p^{3/2} \le |A| < p^2$ and $A$ is spectral, then $|A| = (p - r)p$ with $1 \le r \le p^{3/4} - \frac{7}{2}p^{1/2}$, and
$$r^2 + 7r\sqrt{p} \le \Bigl(p^{3/4} - \frac{7}{2}\sqrt{p}\Bigr)^2 + 7\sqrt{p}\Bigl(p^{3/4} - \frac{7}{2}\sqrt{p}\Bigr) = p^{3/2} - \frac{49}{4}p < p^{3/2},$$
so the first part applies. $\square$

## 3.6. Proof of Corollary 4

(1) For each listed $(p, k)$ with $r = p - k$, either $M_{\mathrm{lo}}(p, k) > M_{\mathrm{up}}(p, k)$ or, with $d = d_{\mathrm{root}}(p, r)$, $(d + 2)(p^2 - k) > r\bigl(M_{\mathrm{up}}(p, k) + (d + 1)(p - 1 - d)\bigr)$. The cases not covered by Theorem 2 are:

- $(p, k) = (11, 7)$, $r = 4$: $D(11, 4) = 76$, $M_{\mathrm{up}}(11, 7) = \lfloor 133 - 76^2/76 \rfloor = 57$; $d_{\mathrm{root}}(11, 4) = 2$ (since $2\binom{5}{2} + 1 \cdot 5 = 25 \le 44$, while $d = 1$ gives $55 > 44$); $t = 4$ and $4(121 - 7) = 456 > 4(57 + 3 \cdot 8) = 324$.
- $(p, k) = (13, 8)$, $r = 5$: $D(13, 5) = 109$, $M_{\mathrm{up}}(13, 8) = \lfloor 183 - 103^2/109 \rfloor = 85$; $d_{\mathrm{root}}(13, 5) = 2$ ($2\binom{6}{2} + 6 = 36 \le 65$, while $d = 1$ gives $78 > 65$); $4(169 - 8) = 644 > 5(85 + 3 \cdot 10) = 575$.
- $(p, k) = (17, 11)$, $r = 6$: $D(17, 6) = 196$, $M_{\mathrm{up}}(17, 11) = \lfloor 307 - 186^2/196 \rfloor = 130$; $d_{\mathrm{root}}(17, 6) = 2$ ($2\binom{8}{2} + 8 = 64 \le 102$, while $d = 1$ gives $136 > 102$); $4(289 - 11) = 1112 > 6(130 + 3 \cdot 14) = 1032$.

The other listed $k$ are covered by Theorem 2 for $p \ge 7$, and $(p, k) = (5, 4)$ by $M_{\mathrm{lo}}(5, 4) > M_{\mathrm{up}}(5, 4)$ (checked by both programs).

(2) For $2 \le k \le \frac{p - 3}{2}$, $r_{\min} = k$ and $\frac{p^2 - k}{p - k} = p + k + \frac{k(k - 1)}{p - k}$, so the lower bound of Theorem 1 equals
$$(d + 2)\frac{p^2 - k}{p - k} - (d + 1)(p - 1 - d) = p + d^2 + (k + 2)d + 2k + 1 + \frac{(d + 2)k(k - 1)}{p - k}.$$
Take $d := \max(d_{\mathrm{root}}(p, k), d_{\mathrm{weil}}(p, k))$. By Lemmas 5 and 6 this is a profile-degree lower bound for $(p, k)$, and $d \ge \lceil p/(2k + 1) \rceil \ge 2$ since $2k + 1 \le p - 2$. Dropping positive terms gives $|\mathcal{E}_A| > p + d^2 \ge p^2/(2k + 1)^2 + p$ and $|\mathcal{E}_A| > kd \ge k\bigl(1 + \sqrt{p} - \frac{47k}{10\sqrt{p}}\bigr)$. $\square$

For comparison: $\mathcal{E}_A$ meets every projective line and contains none (Lemma 1(2)), so it is a nontrivial blocking set of $\mathrm{PG}(2, p)$, and Blokhuis's theorem [2] gives $|\mathcal{E}_A| \ge \frac{3}{2}(p + 1)$. The bound $p^2/(2k + 1)^2 + p$ is larger than this when $(2k + 1)^2 < 2p^2/(p + 3)$.

# 4. Proofs for $\mathbb{F}_{13}^3$

Throughout this section $|E| = mp$. Lemma 1 applies with $k = m$: every affine plane contains at most $p$ points of either member of a spectral pair, every affine line at most $\min(m, p - m)$, and neither $U_E$ nor $U_A$ contains a projective line. For an affine plane $\Pi$ let $\Pi^0$ be its direction space and $\mathbb{P}(\Pi^0) \subset \mathrm{PG}(2, p)$ the projective line of its directions. For a spectral pair, $D(E) \subseteq U_A$ and $D(A) \subseteq U_E$ (Section 3.1). A subset of an affine plane with no three collinear points is a *cap*; a $k$-cap has $k$ points.

**Lemma 7 ([4], Lemma 8.3; after [3]).** Let $E \subset \mathbb{F}_p^3$ have $mp$ elements, $2 \le m \le p - 1$, with every affine plane containing at most $p$ points of $E$. If at least $p - 1$ uniform normals of $E$ lie in a two-dimensional subspace $P$, then projection along $P^\perp$ is injective on $E$, and $E$ is contained in $m$ parallel affine planes whose normal direction lies in $P$.

(We use Lemma 7 as stated in [4], where it is proved for every prime $p$.)

**Lemma 8 (planar projection identity; for $p = 11$ this is [4], Lemma 8.4).** Let $E \subset \mathbb{F}_p^3$ have $mp$ elements, let $v_0 \ne 0$, and let $f : \mathbb{F}_p^2 \to \mathbb{Z}_{\ge 0}$ be the multiplicity function of the projection of $E$ along $\langle v_0 \rangle$. Suppose $K \ge 1$ points of the projective line $L = \mathbb{P}(v_0^\perp)$ lie in $U_E$ (equivalently, the corresponding line families of $\mathbb{F}_p^2$ have all line sums $m$), and put $\ell := p + 1 - K$. Choose coordinates so that one uniform family is vertical, let $s_1, \dots, s_\ell \in \mathbb{F}_p$ be the slopes of the other families and $g_i(t) := \sum_{y - s_i x = t} f(x, y)$. Then
$$\sum_{i=1}^{\ell} g_i(y - s_i x) = m(\ell - 1) + p f(x, y) \qquad \text{for all } (x, y) \in \mathbb{F}_p^2. \tag{4.1}$$
If $g_i \bmod p$ is written as $\sum_{j=0}^{p-1} c_{i, j}t^j$, then $c_{i, j} = 0$ for $j \ge \ell - 1$; for $1 \le j \le \ell - 2$, $c_{i, j} = w_i Q_j(s_i)$ with $w_i = \prod_{r \ne i}(s_i - s_r)^{-1}$ and $\deg Q_j \le \ell - j - 2$; and $\sum_i c_{i, 0} \equiv m(\ell - 1) \pmod p$.

*Proof.* The $p + 1$ lines through $(x, y)$ carry total mass $mp + pf(x, y)$; removing the $K$ uniform families, each of mass $m$, gives (4.1). Reducing (4.1) modulo $p$ and arguing as in the proof of Lemma 3, the degree-$j$ part gives $\sum_i c_{i, j}s_i^h = 0$ for $0 \le h \le j$. For $j \ge \ell - 1$ the Vandermonde system forces $c_{i, j} = 0$. For $1 \le j \le \ell - 2$ the solution space has dimension $\ell - j - 1$, and the vectors $(w_iQ(s_i))_i$ with $\deg Q \le \ell - j - 2$ form a space of that dimension inside it, by the identities $\sum_i w_i s_i^r = 0$ ($0 \le r \le \ell - 2$). The constant terms give the last congruence. $\square$

*Translation gauge.* Let $D := \max_i \deg(g_i \bmod p)$ with $2 \le D \le \ell - 2$. Translating the projected plane by $(u, v)$ replaces $g_i(t)$ by $g_i(t + v - s_iu)$; this fixes $Q_D$ and changes $Q_{D-1}$ to $Q_{D-1} + DvQ_D - Du\,sQ_D$. If $D = \ell - 2$, then $Q_D$ is a nonzero constant and $\deg Q_{D-1} \le 1$, so one translation makes $c_{i, D-1} = 0$ for all $i$ simultaneously.

## 4.1. Proof of Proposition 7

(1) This extends [4], Lemma 9.1 ($p = 11$), with the same argument. Suppose $E$ lies in two parallel planes with normal $n$. By Lemma 1 each of the two slices has exactly $p$ points with no three collinear. A $p$-cap has $\binom{p}{2}$ pairs and at most $(p - 1)/2$ disjoint secants in each direction, so it determines at least $p$ directions of $\mathbb{P}(n^\perp)$. These directions lie in $D(E) \subseteq U_A$, which contains no projective line, so both slices determine the same $p$ directions, and in each of them each slice has exactly $(p - 1)/2$ secants and one leftover point. By Lemma 7 (applied to $A$, with $p \ge p - 1$ uniform normals in $n^\perp$), $A$ also lies in two parallel planes.

Fix one of these $p$ directions $d$. Then $E$ consists of $p - 1$ secants parallel to $d$ and two leftover points, one in each slice. Let $v \in U_E$ with $v \cdot d = 0$. Each plane $v \cdot x = t$ contains exactly two points of $E$, and each secant parallel to $d$ lies in one such plane, so the $p - 1$ secants fill $p - 1$ of these planes and the two leftover points lie in the remaining one; hence $v \cdot s = 0$ for their difference $s$. As $s \notin n^\perp$ and $d \in n^\perp$, the vectors $d$ and $s$ are independent, so at most one point of $U_E$ lies on the line $d^\perp$. The $p + 1$ lines of $\mathrm{PG}(2, p)$ through $[n]$ (note $[n] \notin U_E$) are the lines $d^\perp$ for $d \in \mathbb{P}(n^\perp)$; $p$ of them meet $U_E$ at most once and the last at most $p$ times (Lemma 1). So $|D(A)| \le |U_E| \le 2p$.

Write the slices of $A$ as $P \times \{0\}$ and $Q \times \{1\}$ in suitable affine coordinates. Their in-plane differences give at least $p$ directions, and the cross differences give the directions $[(q - x, 1)]$, which are distinct for distinct vectors $q - x$. If $|Q - P| = p$, then $Q - x$ is the same set for every $x \in P$, so $Q$ is invariant under translation by a nonzero difference of $P$ and is therefore a line, contradicting that $Q$ is a cap ($p \ge 5$). So $|D(A)| \ge p + (p + 1) > 2p$, a contradiction. The same argument applies with $E$ and $A$ exchanged.

(2) If a plane $\Pi$ contained $p$ points of $E$, they would form a $p$-cap determining at least $p$ directions of $\mathbb{P}(\Pi^0)$, all in $U_A$; by Lemma 7, $A$ would lie in two parallel planes, contradicting (1). The same holds with $E$ and $A$ exchanged. $\square$

## 4.2. Finite statements over $\mathbb{F}_{13}$

We identify a projective line with $\mathrm{PG}(1, 13) = \mathbb{F}_{13} \cup \{\infty\}$ by slopes, a direction $(1, s)$ having slope $s$ and $(0, 1)$ slope $\infty$. Affine maps of $\mathbb{F}_{13}^2$ act on directions through $\mathrm{PGL}(2, 13)$, so statements about direction sets of caps, or about the set of uniform line families of a function $f$ on $\mathbb{F}_{13}^2$, depend only on the $\mathrm{PGL}(2, 13)$-orbit of the set. The $k$-subsets of $\mathrm{PG}(1, 13)$ form $3$, $5$, $5$, $5$ orbits for $k = 5, 6, 7, 8$. Put
$$\begin{gathered} O_6 = \{0, 1, 2, 3, 8, \infty\}, \qquad O_7 = \{0, 1, 2, 4, 5, 6, \infty\}, \\ O_8^{\mathrm{cap}} = \{0, 1, 2, 3, 4, 5, 6, \infty\}, \qquad O_8^{\mathrm{rad}} = \{0, 1, 2, 3, 5, 6, 9, \infty\};\end{gathered}$$
the last two lie in different orbits.

**Lemma 9 (caps in $\mathbb{F}_{13}^2$; computer-checked).**

1. Every $8$-cap determines at least $10$ directions.
2. Every $7$-cap that determines at most $8$ directions determines exactly $7$, and its direction set lies in the orbit of $O_7$. Every $8$-set containing a set of the orbit of $O_7$ lies in the orbit of $O_8^{\mathrm{cap}}$.
3. No $6$-cap has all its directions in $O_8^{\mathrm{rad}}$. Of the $13^3$ sets $\{(0, 0), (0, 1), (1, 0), (5, z_2), (8, z_3), (12, z_4)\}$, exactly $464$ are $6$-caps, and each of them determines at least $8$ directions.
4. Every $5$-cap determines at least $6$ directions. The direction set of a $5$-cap or a $6$-cap that determines at most $6$ directions lies in the orbit of $O_6$.
5. If $C$ is a cap such that any two parallel chords $q - p$, $q' - p'$ of $C$ satisfy $q' - p' = \pm(q - p)$, then $|C| \le 7$.

**Lemma 10 (line-sum functions on $\mathbb{F}_{13}^2$ with $m = 2$; computer-checked).** Consider $f : \mathbb{F}_{13}^2 \to \{0, 1, 2\}$ such that the line sums of $f$ equal $2$ in every direction of a set $U \subseteq \mathrm{PG}(1, 13)$ and are at most $B$ in every other direction. In parts 3–5 we require in addition that $U$ is *exactly* the set of directions in which all line sums equal $2$.

1. If $|U| \ge 9$ and $B = 12$, no such $f$ exists.
2. If $|U| = 8$ and $B = 12$, such $f$ exist only for $U$ in the orbit of $O_8^{\mathrm{rad}}$. For $U = O_8^{\mathrm{rad}}$ every such $f$ takes the value $2$ at exactly one point $(x_0, y_0)$ and the value $1$ at $24$ points, and each of the $6$ lines through $(x_0, y_0)$ with slope outside $U$ contains exactly $4$ points with $f = 1$, whose $x$-offsets from $x_0$ form a set $c \cdot \{1, 5, 8, 12\}$, $c \in \mathbb{F}_{13}^\times$.
3. If $U$ is in the orbit of $O_7$ and $B = 7$, or $|U| = 7$ and $B = 6$, no such $f$ exists.
4. If $U$ is in the orbit of $O_6$ and $B = 6$, or $|U| = 6$ and $B = 4$, no such $f$ exists.
5. If $|U| = 5$ and $B = 4$, no such $f$ exists.

The exactness condition matters: for $U = O_8^{\mathrm{rad}}$ there is an $f$ as in part 2 whose other line sums are all at most $6$ (every solution in part 2 has line sums $6$ through its point of weight $2$), so the statement "$|U| \ge 7$ and $B = 6$" would be false. The proof of Theorem 6 uses parts 3–5 only when $U_E \cap L$ has exactly the stated size.

How these were checked is described in Section 5. The exhaustive search of the first program works with the polynomial profiles of Lemma 8; for example, it finds that no non-constant polynomial of degree at most $3$ over $\mathbb{F}_{13}$ has a lift with values in $\{0, \dots, 12\}$ and sum $26$, which gives part 1 directly.

## 4.3. Proof of Theorem 6

Let $(E, A)$ be a spectral pair in $\mathbb{F}_{13}^3$ with $|E| = |A| = 26$. By Lemma 1 and Proposition 7, both are caps in every plane (every affine line meets them in at most $2$ points), and every affine plane meets them in at most $12$ points. If $L = \mathbb{P}(v_0^\perp)$ is a projective line and we project $E$ along $v_0$, the multiplicity function $f$ takes values in $\{0, 1, 2\}$ (fibres are affine lines), its line sums are the occupancies of the planes containing the direction $v_0$, and the line families with sum $2$ correspond to the points of $U_E \cap L$. So Lemma 10 applies with $U$ the image of $U_E \cap L$ and $B$ any bound on plane occupancies. The same holds for $A$. Each step below holds for $E$ and $A$ alike.

*Step 1: $|U_E \cap L| \le 8$ for every projective line $L$.* Lemma 10(1).

*Step 2: every affine plane meets $E$ and $A$ in at most $7$ points.* If a plane $\Pi$ contained $8$ points of $A$, they would form an $8$-cap with at least $10$ directions (Lemma 9(1)), all in $U_E \cap \mathbb{P}(\Pi^0)$, contradicting Step 1.

*Step 3: at most $6$ points.* If $\Pi$ contains $7$ points of $A$, their direction set lies in $U_E \cap \mathbb{P}(\Pi^0)$, which has at most $8$ points, so by Lemma 9(2) it has $7$ points and lies in the orbit of $O_7$. If $|U_E \cap \mathbb{P}(\Pi^0)| = 7$, the set $U_E \cap \mathbb{P}(\Pi^0)$ equals the direction set of $A \cap \Pi$, which is in the orbit of $O_7$, and this contradicts Lemma 10(3) with $B = 7$ (Step 2). If $|U_E \cap \mathbb{P}(\Pi^0)| = 8$, the set contains a set of the orbit of $O_7$, so it lies in the orbit of $O_8^{\mathrm{cap}}$ (Lemma 9(2)), not in that of $O_8^{\mathrm{rad}}$, contradicting Lemma 10(2).

*Step 4: $|U_E \cap L| \ne 7$.* Lemma 10(3) with $B = 6$ (Step 3).

*Step 5: $|U_E \cap L| \ne 8$.* Suppose $|U_E \cap L| = 8$ with $L = \mathbb{P}(v_0^\perp)$. By Lemma 10(2) we may choose coordinates in which the image of $U_E \cap L$ is $O_8^{\mathrm{rad}}$, and the projection $f$ has one point $(x_0, y_0)$ of weight $2$. Take one of the six lines $\lambda$ through $(x_0, y_0)$ with slope outside $O_8^{\mathrm{rad}}$, and the plane $\Pi_b$ above it; $S := E \cap \Pi_b$ has $6$ points, two above $(x_0, y_0)$ and one above each of the four points with $f = 1$ on $\lambda$. In affine coordinates $(u, z)$ on $\Pi_b$, with $z$ along $v_0$, the two points above $(x_0, y_0)$ at $(0, 0)$ and $(0, 1)$, $u$ rescaled so that the other four points have $u \in \{1, 5, 8, 12\}$, and after the shear $(u, z) \mapsto (u, z - z_1u)$ that moves the point above $u = 1$ to $(1, 0)$, we get $S = \{(0, 0), (0, 1), (1, 0), (5, z_2), (8, z_3), (12, z_4)\}$. $S$ is a cap, so by Lemma 9(3) it determines at least $8$ directions, all in $U_A \cap \mathbb{P}(\Pi_b^0)$, which has at most $8$ points by Step 1. Hence $U_A \cap \mathbb{P}(\Pi_b^0)$ equals the direction set of $S$ and has $8$ points; by Lemma 10(2) applied to $A$ it lies in the orbit of $O_8^{\mathrm{rad}}$, and by Lemma 9(3) no $6$-cap has all its directions in such a set. This contradiction shows $|U_E \cap L| \le 6$.

*Step 6: at most $4$ points in a plane.* If $\Pi$ contains $5$ or $6$ points of $A$, their direction set has at least $6$ points (Lemma 9(4)) inside $U_E \cap \mathbb{P}(\Pi^0)$, which has at most $6$ (Step 5). So the two sets are equal, of size $6$, and in the orbit of $O_6$ (Lemma 9(4)); this contradicts Lemma 10(4) with $B = 6$ (Step 3).

*Step 7: $|U_E \cap L| \le 4$.* Lemma 10(4) and (5) with $B = 4$ (Step 6).

*Step 8: counting secants.* This step follows the secant count in the proof of [4], Theorem 9.5. Since $D(E) \subseteq U_A$, every projective line contains at most $4$ points of $D(E)$ (Step 7). Counting along the $14$ lines through one point of $D(E)$ gives $|D(E)| \le 1 + 14 \cdot 3 = 43$.

Four points of $E$ in a plane form a $4$-cap whose directions lie in a set of at most $4$ points (Step 7). A direction occurs at most twice among the $6$ pairs (pairs with the same direction are disjoint), so at least two directions occur twice, and the four points form a parallelogram (the two diagonals of a parallelogram are not parallel in odd characteristic, so the doubly occurring directions are the two pairs of opposite sides). Fix $d \in D(E)$ and let $r_d$ be the number of pairs of $E$ with direction $d$. Any two of these secants span a plane with exactly $4$ points of $E$ (Step 6), which form a parallelogram with the two secants as opposite sides; so all of them can be written $\{b_i, b_i + v\}$, $1 \le i \le r_d$, for one vector $v$ in direction $d$. Project $\{b_1, \dots, b_{r_d}\}$ along $v$ to a set $C \subset \mathbb{F}_{13}^2$ with $r_d$ points. $C$ is a cap, since three collinear points of $C$ would give $6$ points of $E$ in a plane. Let $w = b_j - b_i$ and $w' = b_l - b_k = \lambda w + \mu v$ ($\lambda \ne 0$) project to parallel chords of $C$. The four points $b_i, b_i + v, b_j, b_j + v$ determine the four directions $[v], [w], [w + v], [w - v]$, which are therefore all the points of $D(E)$ on the line $\mathbb{P}(\langle v, w \rangle)$. The points $b_k, b_k + v, b_l, b_l + v$ determine $[v], [w'], [w' + v], [w' - v]$ on the same line, so $\{\mu/\lambda, (\mu + 1)/\lambda, (\mu - 1)/\lambda\} = \{0, 1, -1\}$ in $\mathbb{F}_{13}$. Summing gives $3\mu/\lambda = 0$, so $\mu = 0$; summing squares gives $2/\lambda^2 = 2$, so $\lambda = \pm 1$. Thus parallel chords of $C$ agree up to sign, and $r_d = |C| \le 7$ by Lemma 9(5). Counting pairs of $E$ by direction,
$$325 = \binom{26}{2} = \sum_{d \in D(E)} r_d \le 7 \cdot 43 = 301,$$
a contradiction. $\square$

## 4.4. Proof of Theorem 8

Fix $[v] \in \mathrm{PG}(2, p)$ and put $n_t := |\{x \in E : v \cdot x = t\}|$. Expanding $(v \cdot x)^j$ shows that the vanishing moments give $\sum_t t^jn_t = 0$ in $\mathbb{F}_p$ for $0 \le j \le p - 3$. The evaluation vectors of $1, t, \dots, t^{p-3}$ span a space of dimension $p - 2$ in $\mathbb{F}_p^p$ whose orthogonal complement is spanned by the evaluations of $1$ and $t$, so $n_t \equiv a_vt + b_v \pmod p$ (this is the first step of the proof of [4], Proposition 13.1). Since $0 \le n_t \le p$ and $\sum_t n_t = mp$, each $[v]$ is of one of three types: *uniform* ($a_v = 0 \ne b_v$; then $n_t = m$ for all $t$ and $\sum_t n_t^2 = pm^2$); *concentrated* ($a_v = b_v = 0$; $n_t \in \{0, p\}$, $\sum_t n_t^2 = mp^2$); or *linear* ($a_v \ne 0$; the residues $n_t \bmod p$ are $0, \dots, p - 1$ once each, the nonzero ones lift uniquely, and the zero residue lifts to $0$ if $m = (p - 1)/2$ and to $p$ if $m = (p + 1)/2$; for other $m$ there are no linear normals). Counting ordered pairs $(x, y) \in E^2$ together with the normals $[v]$ with $v \cdot x = v \cdot y$ (all $p^2 + p + 1$ of them if $x = y$, and $p + 1$ otherwise),
$$\sum_{[v]}\sum_t n_t^2 = (p^2 + p + 1)|E| + (p + 1)|E|(|E| - 1). \tag{4.2}$$

If $m = (p - 1)/2$, the three types contribute $S_{\mathrm{lin}} = \sum_{r=0}^{p-1} r^2 = \frac{p(p-1)(2p-1)}{6}$, $S_{\mathrm{unif}} = \frac{p(p-1)^2}{4}$ and $S_{\mathrm{conc}} = \frac{p^2(p-1)}{2}$. Multiplying (4.2) by $12/(p(p - 1))$ these become $4p - 2$, $3p - 3$ and $6p$, and the right-hand side becomes $3p^3 + 6p^2 - 3p$. Hence
$$(p^2 + p + 1)(4p - 2) - (p + 1)u + 2(p + 1)c = 3p^3 + 6p^2 - 3p,$$
that is, $(p + 1)(u - 2c) = p^3 - 4p^2 + 5p - 2 = (p - 2)(p - 1)^2$. Modulo $p + 1$ the right side is $(-3)(-2)^2 = -12$, so $(p + 1) \mid 12$, and for primes $p \ge 5$ this means $p \in \{5, 11\}$.

If $m = (p + 1)/2$, the contributions are $\sum_{r=1}^{p} r^2 = \frac{p(p+1)(2p+1)}{6}$, $\frac{p(p+1)^2}{4}$ and $\frac{p^2(p+1)}{2}$; after multiplying by $12/(p(p + 1))$ they are $4p + 2$, $3p + 3$, $6p$, and the right-hand side is $3p^3 + 12p^2 + 3p$. Hence $(p - 1)(u - 2c) = (p^2 + p + 1)(4p + 2) - (3p^3 + 12p^2 + 3p) = (p - 1)(p^2 - 5p - 2)$.

Under the additional line bound, [4], Proposition 13.1, gives $m \in \{(p - 1)/2, (p + 1)/2\}$, and part 1 removes $m = (p - 1)/2$ for $p = 7$ and $p \ge 13$. $\square$

(At $p = 5$ and $p = 11$ part 1 gives $u - 2c = 8$ and $u - 2c = 75$.)

## 4.5. Proof of Theorem 9

Let $E$ be as in Theorem 9 ($m = 3$, $p = 13$), and suppose a projective line $L = \mathbb{P}(v_0^\perp)$ contains $K \ge 9$ uniform normals. If $K \ge 12$, Lemma 7 puts $E$ in three parallel planes, which is excluded; so $K \in \{9, 10, 11\}$ and $\ell = 14 - K \in \{3, 4, 5\}$. In Lemma 8 every $g_i$ takes values in $\{0, \dots, 13\}$ (Lemma 1) with sum $39$. No $g_i$ is constant modulo $13$: a constant nonzero residue $r$ forces $g_i \equiv r$ and $13r = 39$, so $r = 3$ and $s_i$ would be uniform; residue $0$ forces values in $\{0, 13\}$, i.e. three full parallel planes containing $E$. So every $g_i \bmod 13$ is non-constant of degree at most $\ell - 2$ (Lemma 8), and its values agree with the least residues except that some zeros may be lifted to $13$. The exhaustive search of Section 5 finds: no polynomial of degree $1$, and no polynomial of degree $2$ after centering (every quadratic can be centered by a translation of $t$), has such a lift with sum $39$; this excludes $K = 11$ and $K = 10$. For $K = 9$ all five profiles have degree exactly $3$, and by the translation gauge we may assume all are centered. Among the $12 \cdot 13^2 = 2028$ centered cubics exactly $8$ admit a lift with sum $39$, none uses the value $13$, and each has constant term $3$ or $9$. Then $\sum_{i=1}^5 c_{i, 0} \equiv 3(5 - j) + 9j = 15 + 6j \pmod{13}$ for some $0 \le j \le 5$, which takes the values $2, 8, 1, 7, 0, 6$, never the required $m(\ell - 1) = 12$. $\square$


# 5. Verification

**First part (Theorems 1–3, Corollary 4, Computational result 5).** The package contains two programs, both Python 3 standard library only. From the package root:
```
bash reproduce.sh
```
This runs `verify/verify_all.py`, confirms that it regenerates `data/exclusion_table.json` byte for byte, runs a static check that `verify/verify_all.py` contains no floating-point literals or float functions, and then runs `verify/independent_check.py` and `verify/compare_sketched_bound.py`. It exits with status 0 only if every assertion holds. On an Apple M5 Max (Python 3.9.6, one thread) the whole script took 4 to 10 s of wall-clock time (about 2.5 s of CPU time) in our runs from a fresh unzip of the archive (logs in `logs/`).

`verify/verify_all.py` (exact `int` and `fractions.Fraction` arithmetic only) checks:

- Lemmas 2–4 on 24 explicit subsets of $\mathbb{F}_p^3$, $p \in \{3, 5, 7, 11\}$ (181 planar projections, 392 moment evaluations); these are arbitrary sets, which tests the parts of the lemmas whose proofs do not use spectrality;
- the polynomial identities in Lemmas 2 and 6, Theorems 2 and 3 and Corollary 4(2); the seven values $P_B(p_0(r), r)$; the three cases of Corollary 4(1);
- the exclusion conditions for all 171 primes of Computational result 5, including that Theorem 1 with Lemma 5 excludes every $r$ that Malikiosis's bound excludes, and writes `data/exclusion_table.json`;
- Lemma 5 exhaustively for all polynomials of degree $1 \le d < d_{\mathrm{root}}$ over $\mathbb{F}_p$, $p \in \{5, 7, 11, 13\}$ (46,192 polynomials);
- six altered statements (a sign change in the fourth-moment identity, Theorem 2 at $(p, r) = (5, 2)$, the constant $7$ in Theorem 3 replaced by $6$ at $p = 1000003$, the constant $\frac{47}{10}$ replaced by $\frac{45}{10}$, $M_{\mathrm{up}} < rp$ at $(7, 2)$, and $d = 1$ at $(7, 3)$), each of which must be rejected.

`verify/independent_check.py` was written separately and shares no code with `verify_all.py`. It rechecks the identities in an exact multivariate polynomial ring over $\mathbb{Q}$ and asserts that the printed values of $P_B$ and Corollary 4(1) match; checks Lemma 6(1) on $[0, 1]$ with 50-digit decimal interval arithmetic; checks the identities of Lemma 2(1)–(3), the degree bound of Lemma 3(1) and the divisibilities of Lemma 4, none of whose proofs uses spectrality, on 18 sets of size $kp$ (not spectral), including 32 exact divisions $\ell_\alpha \mid M_j$; confirms that 12 explicit pairs of sizes $p$ and $p^2$ are spectral pairs (this tests its spectrality routine only, as these sizes are outside the range $2 \le k \le p - 1$ of the lemmas); checks Weil's bound on 7,014 polynomials with floating-point complex sums (a sanity check, not part of any proof); recomputes all 171 rows (for $r \le r_{\mathrm{scan}}(p)$), checks that the excluded values of $r$ form an interval there, and compares the rows with `data/exclusion_table.json` and with the table in this paper; asserts the Remark after Lemma 2 for these 171 primes; and rejects eight altered statements.

As a further test, we changed one cell of `data/exclusion_table.json` and, separately, one entry of the table in this paper; `independent_check.py` failed on each. We also replaced the constant $\frac{47}{10}$ by $\frac{45}{10}$ where `verify_all.py` computes $d_{\mathrm{weil}}$ for the table. `verify_all.py` alone still finished without error (the larger $d$ only enlarges the last column), but `reproduce.sh` failed because the regenerated table no longer matched the shipped one. The table entries are therefore protected by the byte comparison and by `independent_check.py`, not by assertions inside `verify_all.py`.

**What these programs do not check.** They do not check the proofs of Lemmas 1–6 and Theorems 1–3 for general $p$; those are the hand proofs in Section 3. They do not prove Weil's theorem. The finite-field checks test the lemmas on examples only.

**Second part (Lemmas 9 and 10, Theorems 6, 8, 9).** `reproduce.sh` then runs the programs in `verify/f13/`.

- `verify_f13.py` (Python standard library, no floating point and no division; an abstract-syntax-tree check enforces this) compiles and runs `verify_radon_f13.c` (C11, integer arithmetic only, compiled with `clang -O3 -std=c11 -Wall -Wextra -Werror`) and asserts its output. Together they compute the $\mathrm{PGL}(2, 13)$-orbits on $k$-subsets of $\mathrm{PG}(1, 13)$, check Lemma 9 by depth-first search over caps containing $(0, 0), (1, 0), (0, 1)$ (every cap with at least $3$ points is affinely equivalent to one of these), and check Lemma 10 and the finite part of Theorem 9 by enumerating the polynomial profiles of Lemma 8 (all lifts with the required sum and bound) and all solutions of identity (4.1) for every set of bad slopes up to $\mathrm{PGL}(2, 13)$. The Python part recomputes the profile catalogue in degrees $1$ to $4$, the case $|U| = 8$ and the census of Theorem 9 independently of the C program; parts 3 to 5 of Lemma 10 are computed by the C program only. It also checks the identities of Theorem 8 for the $167$ primes $5 \le p \le 1009$, and runs ten control checks: the no-floating-point guards reject injected floating-point code, relaxed versions of the searches do find solutions (for example a $4$-cap with $4$ directions, and an $8$-cap on a parabola that violates the condition of Lemma 9(5)), and the final counts fail when a bound is weakened by one. Output: `verify/f13/summary.json`.
- Two further programs were written later, from the statements of Lemmas 9 and 10 and Theorem 9 only, without reading the programs above; both recompute the $\mathrm{PGL}(2, 13)$-orbits from the $2184$ Möbius maps. `sat_check_f13.py` checks Lemma 9 by encoding each statement as a Boolean satisfiability problem on the $169$ points of $\mathbb{F}_{13}^2$ (a cap is a set with at most $2$ points on each of the $182$ lines; every exclusion is an unsatisfiable instance, every existence statement a satisfiable one whose witness is re-checked), and decides them with the CaDiCaL solver through the PySAT package (`pip install python-sat`); it relies on the solver's answers, and no proof certificates are produced. It also finds a function as in Lemma 10(2) for $U = O_8^{\mathrm{rad}}$, checks the example after Lemma 10 (a function with uniform set in the orbit of $O_8^{\mathrm{rad}}$ and all other line sums at most $6$, found by an independent referee), and rechecks the identities of Theorem 8. `column_check_f13.py` checks Lemma 10(1) and (2) with `column_search_f13.c` (C11, integer arithmetic), which does not use the polynomial profiles of Lemma 8: with the vertical direction in $U$, it fills the $13$ columns of $\mathbb{F}_{13}^2$ one at a time with mass $m$, keeping all $182$ line sums and pruning when a bound is exceeded, and normalises by a translation so that $f(0, 0) \ge 1$. It searches for $f$ with *at least* a given set of uniform directions, one set from each orbit of $9$-sets and of $8$-sets, which covers all larger sets as well. For $U = O_8^{\mathrm{rad}}$ it lists all solutions and checks the structure in Lemma 10(2) on each. We also ran this search on the cases of Lemma 10(3)–(5) and of Theorem 9; with fewer uniform directions (or $m = 3$) the search tree is much larger, and these runs did not finish within an hour per case, so we do not use them.

Thus Lemma 9 and Lemma 10(1)–(2) are each checked by two programs that use different methods. Lemma 10(3)–(5) are checked by the C part of the first program only, so Theorem 6 rests in part on a single implementation. The finite part of Theorem 9 (the counts quoted in Section 4.5) is computed by both the C and the Python parts of the first program, which use the same method. On an Apple M5 Max, `verify_f13.py` takes about $6$ s of CPU time, `sat_check_f13.py` about $140$ s of CPU time, and `column_check_f13.py` about $74$ min of CPU time ($12.5$ min wall-clock with $8$ searches in parallel; logs in `logs/`); `reproduce.sh` runs the last one only when `RUN_LONG=1` is set. As mutation tests we asked `sat_check_f13.py` for $7$-caps instead of $8$-caps in Lemma 9(1) (it fails, since such caps exist), and made `column_check_f13.py` expect the offsets $\{1, 2, 8, 12\}$ instead of $\{1, 5, 8, 12\}$ in Lemma 10(2) (it fails).

**What these programs do not check.** Proposition 7, Lemmas 7 and 8, the reduction steps in the proofs of Theorems 6 and 9, and the proof of Theorem 8 for general $p$ are hand proofs. The programs check only the finite statements over $\mathbb{F}_{13}$ and the identities of Theorem 8 for small primes.

# 6. Scope and limits

- Theorem 3 rests on Weil's bound [14]. Theorems 1 and 2 and Corollary 4(1) do not use it.
- Theorems 6 and 9 are computer-assisted. Lemma 9 and Lemma 10(1)–(2) are checked by two programs with different methods (one of them trusts a SAT solver without proof certificates); Lemma 10(3)–(5) are checked by one C program only, and the finite part of Theorem 9 by two implementations of the same method (Section 5).
- Theorem 8 assumes vanishing mixed moments through degree $p - 3$; we do not know whether spectral sets of size $78$ or $91$ in $\mathbb{F}_{13}^3$ satisfy this, so Theorem 8 does not exclude any size there. Theorem 9 does not cover spectral sets of size $39$ contained in three parallel planes, and does not exclude size $39$.
- In $\mathbb{F}_{13}^3$ the sizes $39, 52, 65, 78, 91$ remain open.
- We did not read Weil [14], Lidl–Niederreiter [10] or Blokhuis [2]; we use the standard statements of Weil's bound for additive characters and Blokhuis's bound for nontrivial blocking sets in $\mathrm{PG}(2, p)$, $p$ prime. We did not read the journal version of Malikiosis [11]; we read arXiv:2212.13592v1; all theorem and lemma numbers for [1], [3], [4], [11] refer to the arXiv versions named in the references, read in their LaTeX sources.
- The proofs have not been formalised in a proof assistant and have not been reviewed by specialists.
- For general $p$, the ranges left open are $|A| = kp$ with $2 \le k$ below the thresholds above; for example $k \in \{2, \dots, 7\}$ for $p = 13$. The method is limited by Weil's bound for polynomials of degree near $\sqrt{p}$ and by the upper bound $M_{\mathrm{up}}(p, k)$.
- The Remark after Lemma 2 is checked for 171 primes only.
- All text and code in the package were written for this work; no third-party code is included (`sat_check_f13.py` imports the PySAT library).

# 7. AI disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

# References

1. C. Aten, B. Ayachi, E. Bau, D. FitzPatrick, A. Iosevich, H. Liu, A. Lott, I. MacKinnon, S. Maimon, S. Nan, J. Pakianathan, G. Petridis, C. Rojas Mena, A. Sheikh, T. Tribone, J. Weill, C. Yu, *Tiling sets and spectral sets over finite fields*, J. Funct. Anal. 273 (2017), no. 8, 2547–2577, doi:10.1016/j.jfa.2016.10.018; arXiv:1509.01090v1.
2. A. Blokhuis, *On the size of a blocking set in $\mathrm{PG}(2, p)$*, Combinatorica 14 (1994), 111–114, doi:10.1007/BF01305953.
3. T. Fallon, A. Mayeli, D. Villano, *The Fuglede conjecture holds in $\mathbb{F}_p^3$ for $p = 5, 7$*, arXiv:1902.02936v2 (2019).
4. S. J. Ferguson, J. Iosevich, *Fuglede's conjecture holds in $\mathbb{F}_p^d$ for $p = 2$, $d = 8$ and $p = 11$, $d = 3$*, arXiv:2610.30712v1 (2026).
5. S. J. Ferguson, N. Sothanaphan, *Fuglede's conjecture fails in 4 dimensions over odd prime fields*, Discrete Math. 343 (2020), 111507, doi:10.1016/j.disc.2019.04.026.
6. B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic problem*, J. Funct. Anal. 16 (1974), 101–121, doi:10.1016/0022-1236(74)90072-X.
7. A. Iosevich, A. Mayeli, J. Pakianathan, *The Fuglede conjecture holds in $\mathbb{Z}_p \times \mathbb{Z}_p$*, Anal. PDE 10 (2017), 757–764, doi:10.2140/apde.2017.10.757.
8. M. N. Kolountzakis, M. Matolcsi, *Tiles with no spectra*, Forum Math. 18 (2006), no. 3, doi:10.1515/forum.2006.026; arXiv:math/0406127v1.
9. M. N. Kolountzakis, M. Matolcsi, *Complex Hadamard matrices and the spectral set conjecture*, arXiv:math/0411512v1 (2004).
10. R. Lidl, H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997.
11. R. D. Malikiosis, *A linear programming approach to Fuglede's conjecture in $\mathbb{Z}_p^3$*, Sampl. Theory Signal Process. Data Anal. 22 (2024), no. 1, Article 3, doi:10.1007/s43670-023-00078-2; arXiv:2212.13592v1.
12. M. Matolcsi, *Fuglede's conjecture fails in dimension 4*, Proc. Amer. Math. Soc. 133 (2005), no. 10, 3021–3026, doi:10.1090/S0002-9939-05-07874-3; arXiv:math/0611936v1.
13. T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Math. Res. Lett. 11 (2004), no. 2, 251–258, doi:10.4310/MRL.2004.v11.n2.a8; arXiv:math/0306134v2.
14. A. Weil, *On some exponential sums*, Proc. Natl. Acad. Sci. USA 34 (1948), 204–207, doi:10.1073/pnas.34.5.204.
15. P. Birklbauer, *The Fuglede conjecture holds in $\mathbb{Z}_5^3$*, arXiv:1902.01916v1 (2019).
16. G. Kiss, G. Somlai, *Special directions on the finite affine plane*, Des. Codes Cryptogr. 92 (2024), no. 9, 2587–2597, doi:10.1007/s10623-024-01404-y.
17. S. Adriaensen, T. Szőnyi, Zs. Weiner, *Multisets with few special directions and small weight codewords in Desarguesian planes*, Des. Codes Cryptogr. 94 (2026), Article 35, doi:10.1007/s10623-025-01777-8; arXiv:2411.19201v1.
18. L. Ghidelli, G. Kiss, G. Somlai, *Non-existence of sets with few special directions*, arXiv:2609.21779v1 (2026).
