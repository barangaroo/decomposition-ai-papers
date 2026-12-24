---
title: "Bodies of constant width in $\\mathbb{R}^5$ have X-ray number at most 12 and illumination number at most 21 (computer-assisted)"
title-meta: "Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 21 (computer-assisted)"
author-meta: "Aditya Reddy Pullagurla"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · Version 2 · Zenodo preprint, DOI 10.5281/zenodo.25592447 (version 1: doi:10.5281/zenodo.24834848) · Preprint, not peer reviewed"
geometry: margin=2.5cm
fontsize: 11pt
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{tikz}
 - \usepackage{microtype}
 - \usepackage{xurl}
 - \setlength{\emergencystretch}{3em}
 - \sloppy
---

# Abstract

We prove that every convex body $W \subset \mathbb{R}^5$ of constant width has illumination number $I(W) \le 21$, hence Hadwiger covering number $c(W) \le 21$ by the equivalence of illumination and covering [2, Section 1]. Version 1 of this record proved $X(W) \le 12$ and $I(W) \le 24$; those results and their proofs are kept unchanged here. The previous bounds in dimension $5$ before version 1 were $X(W) \le 15$ and $I(W) \le 30$, from the spherical coverings of Bondarenko, Prymak and Radchenko (arXiv:2011.06398v3, Theorem 1).

The new bound (Theorem 5) uses an explicit set $D_{21}$ of $21$ unit directions, given by integer rows. We show that for a Haar-random rotation $Q \in \mathrm{SO}(5)$ the $21$ directions $-Qp$, $p \in D_{21}$, illuminate $W$ with probability at least $3/5$. Normal cones whose smallest enclosing cap has squared sine radius at most $189/500$ are illuminated by every rotation, because every unit vector makes an angle less than $\arccos\sqrt{189/500}$ with some direction of $D_{21}$. A wider normal cone contains a spherical cap of explicit radius, and the probability that a rotation fails on it is less than $4/5$ of its area. Since the normal cones of positive measure and their antipodes have disjoint interiors, the total failure probability is at most $2/5$.

The proof of Theorem 5 is on paper except for two finite computations: a facet enumeration of the convex hull of $D_{21}$ (exact integers), and upper bounds on the measure of the set of unit vectors that no direction of $D_{21}$ approaches within a given angle (exact integer arithmetic on charts of $S^4$). Two separately written programs perform each computation and agree. We also note (Proposition 10) that a body of constant width in $\mathbb{R}^5$ invariant under two reflections with independent normals has $X(W) = 5$. This is a preprint, not peer reviewed.

# 1. Introduction and prior work

Let $K \subset \mathbb{R}^d$ be a convex body (compact, convex, with nonempty interior). A direction $v \ne 0$ *illuminates* a boundary point $x$ if the ray $\{x + tv : t > 0\}$ meets the interior of $K$, and the line $\mathbb{R}v$ *X-rays* $x$ if the line $\{x + tv : t \in \mathbb{R}\}$ meets the interior. The illumination number $I(K)$ and the X-ray number $X(K)$ are the least numbers of directions, respectively lines, that do this for every boundary point; the notion of illumination by directions is due to Boltyanski [4] (as cited in [2, Section 1]). Illumination by $n$ directions is equivalent to covering by $n$ smaller positive homothets, so $I(K)$ equals the least number $c(K)$ of smaller positive homothets of $K$ that cover $K$ (Bezdek and Khan [2, Section 1], who refer to Boltyanski, Martini and Soltan, *Excursions into Combinatorial Geometry*, for details). For every convex body, $d \le X(K) \le I(K) \le 2X(K)$ [1, Section 1]; [3].

For bodies of constant width $W \subset \mathbb{R}^d$ the known results are as follows.

- **Dimension 3.** $X(W) = 3$ (Bezdek and Kiss [1], §3, via Theorem 2.3) and $I(W) \le 4$ (our record [6]; Wu and Zhang [9] give a proof that $I(W) = 4$).
- **Dimension 4.** Bezdek and Kiss proved $X(W) \le 6$ and $I(W) \le 12$ [1, Theorem 3.2 and Corollary 3.3]. Our record [7] gives a computer-assisted proof of $X(W) = 4$ and $I(W) \le 8$.
- **Dimension 5.** Bezdek and Kiss proved $X(W) \le 16$ [1, Theorem 3.2], hence $I(W) \le 32$. Bondarenko, Prymak and Radchenko [3, Theorem 1] constructed an origin-symmetric set of $30$ points on $S^4$ with covering radius at most $\arccos\sqrt{2/5}$, that is $w_5 \le 30$. By the reduction of Bezdek and Kiss [1, Lemma 3.1] (Lemma 1 in [3]), this gives $X(W) \le 15$ and $I(W) \le 30$. Version 1 of this record gave $X(W) \le 12$ and $I(W) \le 24$.
- **Large dimensions.** Schramm proved an upper bound of order $(3/2)^{d/2}$ up to polynomial factors [5]. Our record [8] gives an asymptotic exponential rate with constants that are not explicit, so it says nothing about dimension $5$.

Table 1 collects the bounds in dimension $5$.

| Source | $X(W)$ | $I(W) = c(W)$ | Method |
|---|---:|---:|---|
| Bezdek and Kiss (2009) [1, Theorem 3.2, Corollary 3.3] | $\le 16$ | $\le 32$ | fixed antipodal set, covering radius $\le \arccos\sqrt{2/5}$ |
| Bondarenko, Prymak and Radchenko (2022) [3, Theorem 1] | $\le 15$ | $\le 30$ | fixed antipodal set of $30$ points |
| Version 1 of this record (2026), Theorem 1 | $\le 12$ | $\le 24$ | Haar average, $12$ lines |
| This version (2026), Theorem 5 | — | $\le 21$ | Haar average, $21$ directions |
| Lower bound for every convex body in $\mathbb{R}^5$ | $\ge 5$ | $\ge 6$ | — |

: Upper bounds for bodies of constant width in $\mathbb{R}^5$. The lower bound $I(K) \ge d+1$ holds for every convex body in $\mathbb{R}^d$ ($d$ directions all lie in a closed half-space bounded by a hyperplane through the origin, so some boundary point is not illuminated); $X(K) \ge d$ is Theorem 1. For $d = 5, 6$ Corollary 3.3 of [1] is printed as $X(W) \le 2^d$, evidently meaning $I(W)$; $I(W) \le 32$ also follows from $X(W) \le 16$ and $I \le 2X$. No bound in the table is known to be sharp.

The covering method of [1] and [3] needs a fixed antipodal point set whose covering radius is at most $\pi/2 - r_{d-1}$, where $r_{d-1}$ is the circumradius of a regular spherical $(d-1)$-simplex of edge $\pi/3$. In squared sine terms the condition is that every unit vector $u$ has $\max_\ell \langle u, \ell\rangle^2 \ge \frac{d-1}{2d}$, which is $2/5$ for $d = 5$. Here we use the averaging method of [6] and [7] (compare the probabilistic argument behind Schramm's bound [5]): we only need the weaker threshold $\frac{d-2}{2(d-1)}$ ($3/8$ for $d = 5$), which handles normal cones of measure zero, and then a comparison of areas for normal cones of positive measure. For lines (Theorem 1) the comparison uses the volume bound of Theorem 2. For directions (Theorem 5) a cruder cap bound suffices, because only $21$ directions are needed and the failure set of a direction set does not have the symmetry $u \mapsto -u$ that a line set has.

**Prior-work search.** We found no proof of $I(W) \le 23$, or of any bound below $I(W) \le 24$, for bodies of constant width in $\mathbb{R}^5$ other than this record. On 24 December 2026 we searched arXiv (author listings of Prymak, Radchenko and Bondarenko; titles and abstracts on constant width with illumination or X-ray), the works citing [3] as listed by OpenAlex ($14$ works), Zenodo (titles containing "constant width", "illuminating", "X-ray number", "X-rayed", and relevance searches), the Hexagon catalogue (hexagonmath.org: searches for constant width, illumination, illuminating, X-ray, Hadwiger, Borsuk, Bezdek and the author Prymak), TheoremSearch, zbMATH Open, GitHub (repositories, issues and the formal-conjectures project) and the web. Several automated queries to arXiv, OpenAlex, Semantic Scholar and zbMATH were refused by rate limits that day; the searches above were repeated by hand where possible, and the search log in the archive names the channels that failed. This is not a claim of priority.

# 2. Results

Let $\mu$ be the Haar probability measure on $\mathrm{SO}(5)$, let $\sigma_4$ be surface measure on $S^4$ (total mass $8\pi^2/3$) and let $\tilde\sigma_4 = \sigma_4/(8\pi^2/3)$. Let $z_1 = 19/40$ and $r_1 = \sqrt{1 - z_1^2} = \sqrt{1239}/40$. Define
$$L_8 = \{(0,0,1,0,0)\} \cup \Big\{\big(r_1\cos\tfrac{2\pi j}{7},\ r_1\sin\tfrac{2\pi j}{7},\ z_1,\ 0,\ 0\big) : j = 0,\dots,6\Big\},$$
$$L_4 = \Big\{\big(0,0,0,\cos\tfrac{k\pi}{4},\ \sin\tfrac{k\pi}{4}\big) : k = 0,1,2,3\Big\}, \qquad L_{12} = L_8 \cup L_4.$$
For a nonempty compact $C \subset S^4$ let
$$p(C) = \mu\{Q \in \mathrm{SO}(5) : \text{for every } \ell \in L_{12} \text{ there is } u \in C \text{ with } \langle Q\ell, u\rangle = 0\}.$$

Theorems 1–3 and Computational result 4 are those of version 1, unchanged.

**Theorem 1.** *Let $W \subset \mathbb{R}^5$ be a convex body of constant width. Then the set of $Q \in \mathrm{SO}(5)$ such that the $12$ lines $\{Q\ell : \ell \in L_{12}\}$ X-ray every boundary point of $W$ has positive Haar measure. Consequently $5 \le X(W) \le 12$ and $I(W) \le 24$ (the $24$ directions $\pm Q\ell$ illuminate $W$), and $c(W) \le 24$.*

The bound $c(W) \le 24$ follows from $I(W) \le 24$ by the equivalence of illumination and covering [2, Section 1]; the Lean development also proves it directly from the $24$ illuminating directions.

**Theorem 2.** *Let $d \ge 4$ and let $C \subset S^{d-1}$ be nonempty, compact and spherically convex, with $\langle u, v\rangle \ge 1/2$ for all $u, v \in C$. Let $s = \sin^2 r$, where $r$ is the radius of a smallest spherical cap containing $C$.*

1. *If $C$ lies in a hyperplane through the origin, then $s \le \frac{d-2}{2(d-1)}$.*
2. *In all cases $s \le \frac{d-1}{2d}$. If $\frac{d-2}{2(d-1)} < s \le \frac{d-1}{2d}$, then*
$$\begin{aligned}2\tilde\sigma_{d-1}(C) \ &\ge\ 2V^{(d)}(s)\\ &:= \frac{2\,d^{d/2}}{(d-1)!\,2^{(d-1)/2}\,\sigma_{d-1}(S^{d-1})}\sqrt{1-s}\,(1-2s)^{(d-2)/2}\sqrt{2(d-1)s-(d-2)}.\end{aligned}$$
*For $d = 5$ this reads $2V^{(5)}(s) = \frac{25\sqrt5}{128\pi^2}\sqrt{(1-s)(1-2s)^3(8s-3)}$, which is increasing on $[3/8, 2/5]$.*

The inequality in part 2 is strict, because the proof bounds the gnomonic Jacobian from below by its smallest value on the simplex. The Euclidean simplex bound inside the proof (Step 4 of Section 3.2) is attained by the regular simplex at $s = \frac{d-1}{2d}$.

**Theorem 3.** *Let $s_0 = \min_{u \in S^4}\max_{\ell \in L_{12}}\langle u, \ell\rangle^2$. Then $s_0 \ge 38267/100000 > 3/8$. Every nonempty compact spherically convex $C \subset S^4$ with $\langle u, v\rangle \ge 1/2$ on $C$ and $\sigma_4(C) > 0$ satisfies $p(C) < 2\tilde\sigma_4(C)$.*

**Computational result 4.** *The program `cert/certify_cw5_x12.c`, using only 64- and 128-bit integer arithmetic with outward rounding (scale $2^{30}$), checks:*

1. *$s_0 \ge 0.382673039 \ge 38267/100000$;*
2. *$P(2/5) \le 0.000085457 < 0.000978983 \le 2V^{(5)}(38267/100000)$, where $P(s)$ is the failure probability for a cap defined in Section 3.3 (ratio at most $0.0873$);*
3. *the same comparison on $16$ consecutive subintervals of $[38267/100000, 2/5]$, with worst ratio at most $0.0627$.*

*Two Python programs check the same inequalities with different grids and arithmetic (Section 6.3).*

The following results are new in version 2. Let $B = 100002$ and let $R_{21} \subset \mathbb{Z}^5$ be the $21$ integer rows of `data/D21_rows.txt`, each of Euclidean norm at most $B$. Write $P_{21} = \{r/B : r \in R_{21}\}$ for the scaled rows (norm at most $1$) and $D_{21} = \{r/\|r\| : r \in R_{21}\}$ for the unit directions.

**Theorem 5.** *Let $W \subset \mathbb{R}^5$ be a convex body of constant width. For a Haar-random $Q \in \mathrm{SO}(5)$, the probability that the $21$ directions $\{-Qp : p \in D_{21}\}$ illuminate every boundary point of $W$ is at least $3/5$. Consequently $I(W) \le 21$ and $c(W) \le 21$.*

For a nonempty compact $C \subset S^4$ with $\langle u, v\rangle \ge 1/2$ on $C$, let $c(C)$ be the centre and $s(C) = \sin^2 r$ the squared sine radius of the smallest spherical cap containing $C$ (it is unique; see the proof of Lemma 7), and for $0 < b < 1$ let
$$H(b) = \{c \in S^4 : \langle p, c\rangle \le \sqrt b \text{ for every } p \in P_{21}\}.$$

**Lemma 6.** *Let $W$ have constant width $2$ and let $N(x) \subset S^4$ be the set of outer unit normals at $x \in \partial W$. (i) A direction $v$ illuminates $x$ if and only if $\langle v, u\rangle < 0$ for every $u \in N(x)$. (ii) $\langle u, u'\rangle \ge 1/2$ for $u, u' \in N(x)$. (iii) The boundary points with $\sigma_4(N(x)) > 0$ are countably many, and $\sum_{x} \tilde\sigma_4(N(x)) \le 1/2$ over them.*

**Lemma 7.** *Let $C \subset S^4$ be a normal cone $N(x)$ of a body of constant width. The smallest closed cap containing $C$ is unique, and its centre $c = c(C)$ and squared sine radius $s = s(C)$ satisfy $s \le 2/5$. If $s > 3/8$, then $\sigma_4(C) > 0$ and the interior of $C$ contains the open cap of centre $c$ and angular radius $\arctan T$ for every $0 < T \le \sqrt{(s - 3/8)/(1-s)}$; its normalised area is at least $3T^4/(16(1+T^2)^3)$.*

**Lemma 8.** *Let $C = N(x)$ with $s = s(C)$, let $p$ be a unit vector and suppose $\langle p, c(C)\rangle > \sqrt{s}$. Then $\langle p, u\rangle > 0$ for every $u \in C$. Consequently, for $s(C) \le b$,*
$$\mu\{Q : \text{for every } p \in D_{21} \text{ some } u \in C \text{ has } \langle Qp, u\rangle \le 0\} \ \le\ \tilde\sigma_4(H(b)).$$

**Computational result 9.** *(i) The convex hull of $P_{21}$ contains the origin in its interior, and the least distance from the origin to its boundary is $\sqrt{s_a}$ with $s_a = 0.378192181\ldots > 189/500$. Hence $\max_{p \in P_{21}}\langle p, c\rangle > \sqrt{189/500}$ for every unit $c$, and $H(b) = \emptyset$ for $b \le 189/500$. (ii) For the four bands $[a, b]$ of Table 2, $\tilde\sigma_4(H(b)) < \tfrac45 \cdot \frac{3T^4}{16(1+T^2)^3}$ with the listed $T \le \sqrt{(a - 3/8)/(1-a)}$.*

| band $[a,b]$ | $T$ | area $>$ | hole $<$ | ratio $<$ |
|---|---:|---:|---:|---:|
| $[189/500, 191/500]$ | $69/1000$ | $1/240000$ | $1/900000$ | $0.267$ |
| $[191/500, 97/250]$ | $53/500$ | $1/45000$ | $1/90000$ | $0.500$ |
| $[97/250, 197/500]$ | $29/200$ | $1/13000$ | $1/19000$ | $0.685$ |
| $[197/500, 2/5]$ | $177/1000$ | $1/6000$ | $1/7600$ | $0.790$ |

: The four bands of Computational result 9 as certified by the first program (`verify/check21.py` with `verify/hole21.c`). The exact upper bounds for $\tilde\sigma_4(H(b))$ computed by the first program are $14298456/13194139533312$, $145354832/13194139533312$, $677102408/13194139533312$ and $6922357474/52776558133248$, in the order of the rows. The last column bounds the ratio (hole bound)/(cap area) by the two rational comparisons of its row; for example $\frac{1/7600}{1/6000} = 0.789\ldots$. The second program (`verify/check21b.py` with `verify/hole21b.c`) certifies the same four comparisons with the sharper ratios 0.0498, 0.1725, 0.2970 and 0.4914.

**Proposition 10.** *Let $W \subset \mathbb{R}^5$ be a body of constant width that is invariant under the reflections in two hyperplanes through a common point with linearly independent normals $n_1, n_2$. Then $X(W) = 5$: the lines $\mathbb{R}n_1$, $\mathbb{R}n_2$ and almost every orthonormal frame of three lines in the common fixed $3$-space of the reflections X-ray $W$.*

Proposition 10 is a small observation, recorded because the same reduction may be useful elsewhere; it is independent of Theorems 1 and 5. Bodies of revolution of constant width (for example the body obtained by revolving a planar Reuleaux triangle about one of its symmetry axes, in $\mathbb{R}^5$ with symmetry group $O(4)$) satisfy its hypothesis.

Figure 1 shows the comparison behind Theorem 5.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\footnotesize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Exact data for Theorem 5, drawn by \texttt{paper/figures/make\_fig1.py} from the certified values (logarithmic vertical scale). Horizontal axis: the squared sine radius $s$ of the smallest enclosing cap of a normal cone, on $[3/8, 2/5]$. Solid curve: the lower bound $3T^4/(16(1+T^2)^3)$ of Lemma 7 for the normalised area of a normal cone, with $T^2 = (s - 3/8)/(1-s)$; dotted curve: $4/5$ of it. Thick steps: the upper bounds for the failure probability $\tilde\sigma_4(H(b))$ on each band $[a,b]$ from the first program; thin steps: the same from the second program. On every band the step lies below $4/5$ of the area bound at the left end $a$. Dashed vertical lines: the band ends; left of the first one, at $s = 189/500 < s_a$, every rotation succeeds.}
\end{figure}

# 3. Proofs of Theorems 1–3 (from version 1)

## 3.1 Proof of Theorem 1 from Theorems 2 and 3

This argument is formalised in Lean 4 as the theorem `constant_width_5d_x12_main` (Section 6.1). That theorem takes as hypotheses the covering claim of Theorem 3 (`hCov`) and the volume inequality of Theorem 3 (`hPosVol`), for an arbitrary family of $12$ unit vectors.

Scale $W$ to width $2$. For $x \in \partial W$ let $N(x) \subset S^4$ be its set of outer unit normals. A line $\mathbb{R}v$ X-rays $x$ if and only if $\langle v, u\rangle \ne 0$ for every $u \in N(x)$.

1. **Lower bound.** Four directions in $\mathbb{R}^5$ are orthogonal to some $v \ne 0$. At a point of $W$ maximising $\langle v, \cdot\rangle$, all four lines lie in the supporting hyperplane, so they miss the interior. Hence $X(W) \ge 5$ (Lean: `constant_width_5d_lower_bound_xray`).
2. **Geometry of constant width.** $W$ has nonempty interior and diameter $2$; for $x \in \partial W$ and $u \in N(x)$ the point $x - 2u$ lies on $\partial W$ with $-u \in N(x - 2u)$; $W$ is strictly convex, so different boundary points have normal cones that meet in no point; and $\langle u_1, u_2\rangle \ge 1/2$ for $u_1, u_2 \in N(x)$ (Lean: `constant_width_5d_stage1_geometry`).
3. **Cones of measure zero.** Suppose $\sigma_4(N(x)) = 0$. The set $[0,1]\cdot N(x)$ is convex with Lebesgue measure zero, so $N(x)$ lies in a hyperplane $n^\perp$. By Theorem 2, part 1 (Lean: `spherical_jung_hyperplane_bound_all_d`), there is a unit $c$ with $\langle c, u\rangle \ge \sqrt{5/8}$ for all $u \in N(x)$. For any $Q \in \mathrm{SO}(5)$, the covering claim of Theorem 3 applied to $Q^{-1}c$ gives $\ell \in L_{12}$ with $|\langle Q\ell, c\rangle| \ge \sqrt{s_0} > \sqrt{3/8}$. If $|\langle q, c\rangle| > \sqrt{s}$, then $q$ is orthogonal to no unit $u$ with $\langle c, u\rangle \ge \sqrt{1-s}$ (Lean: `small_cap_kill_general_d`). So $Q\ell$ X-rays $x$, for every $Q$.
4. **Cones of positive measure.** The points $x$ with $\sigma_4(N(x)) > 0$ are countably many. If $u$ is interior to $N(x)$, then $x - 2u$ has normal cone $\{-u\}$. Hence the interiors of the cones $N(x)$ and of their negatives $-N(x)$ are pairwise disjoint, and
$$\sum_{x:\ \sigma_4(N(x)) > 0} 2\tilde\sigma_4(N(x)) \le 1.$$
A rotation $Q$ fails for $W$ only if it fails for some cone of positive measure. By Theorem 3 and countable subadditivity, the failure set has measure less than $1$ (if there is at least one such cone; otherwise it is empty). So the good rotations have positive measure. For a good $Q$, the $12$ lines give $X(W) \le 12$ and the $24$ directions $\pm Q\ell$ give $I(W) \le 24$. The Lean proof derives the covering by $24$ smaller homothets directly (file `Solution/Stage1.lean`).

## 3.2 Proof of Theorem 2

Let $C$ be as in Theorem 2 and $f(x) = \min_{u \in C}\langle x, u\rangle$.

1. **Hyperplane case** (Lean: `spherical_jung_hyperplane_bound_all_d`, all $d \ge 2$). Let $C \subset n^\perp$. Maximise $f$ over the unit sphere of $n^\perp$, at $c$ with value $m = \sqrt{1-s}$. Write the contact points $u$ with $\langle c, u\rangle = m$ as $u = m c + \sqrt{s}\,t$ with unit $t \in \{c, n\}^\perp$. If $0$ were not in the closed convex hull of these $t$, tilting $c$ towards a separating direction would increase $f$. So $0$ is in the closed hull. By Carathéodory's theorem in the $(d-2)$-dimensional space $\{c,n\}^\perp$, points of the hull arbitrarily close to $0$ are convex combinations of at most $d-1$ of the $t_i$. Since $\langle u_i, u_j\rangle \ge 1/2$ gives $\langle t_i, t_j\rangle \ge 1 - \frac{1}{2s}$, and $\sum w_i^2 \ge \frac{1}{d-1}$,
$$\Big\|\sum w_i t_i\Big\|^2 \ge \frac{1}{2s(d-1)} + 1 - \frac{1}{2s}.$$
The left side can be made arbitrarily small, so $s \le \frac{d-2}{2(d-1)}$.
2. **Contact simplex** (on paper). Maximising $f$ over all of $S^{d-1}$ gives a smallest enclosing cap with centre $c$ and the same contact structure in $c^\perp$, which has dimension $d-1$. Here the hull of the contact directions is compact, and Carathéodory gives $t_1,\dots,t_d$ and weights $w_i \ge 0$, $\sum w_i = 1$, $\sum w_i t_i = 0$, with $\langle t_i, t_j\rangle \ge -\alpha$, $\alpha := \frac{1}{2s} - 1$. Expanding $0 = \|\sum w_i t_i\|^2$ and using $\sum w_i^2 \ge 1/d$ gives $s \le \frac{d-1}{2d}$.
3. **Weights and spectral bound** (Lean: `jung_spectral_theorem_all_d`, all $d \ge 2$). Let $\frac{d-2}{2(d-1)} < s \le \frac{d-1}{2d}$. Then: $w_i \le 1 - 2s$; $\sum_i w_i\langle t_i, x\rangle^2 \le \alpha\|x\|^2$ for all $x$; all $w_i > 0$, since otherwise $d-1$ contacts would force $s \le \frac{d-2}{2(d-1)}$ as in Step 1; and $\prod w_i \le d^{-d}$ by the AM–GM inequality.
4. **Determinant bound** (two Lean lemmas, `eigenvalue_product_lower_bound_all_d` and
   `block_covariance_det_identity_all_d`; the link between them is on paper). In an orthonormal basis of $c^\perp$ let $T = [t_1,\dots,t_d]$ and $M = T\,\mathrm{diag}(w)\,T^\top$. By Step 3 the eigenvalues of $M$ lie in $[0, \alpha]$ and sum to $\operatorname{tr} M = 1$. Since $(d-2)\alpha < 1$,
$$\det M \ \ge\ \alpha^{d-2}\big(1 - (d-2)\alpha\big) = \frac{(1-2s)^{d-2}\big(2(d-1)s-(d-2)\big)}{(2s)^{d-1}} > 0.$$
With $A$ the $d \times d$ matrix whose top row is $(1,\dots,1)$ and whose other rows are $T$, one has $\det M = (\prod w_i)(\det A)^2$. So the $t_i$ are affinely independent, and the simplex $\Delta = \operatorname{conv}(t_1,\dots,t_d)$ has
$$\operatorname{Vol}_{d-1}(\Delta) = \frac{|\det A|}{(d-1)!} \ \ge\ \frac{d^{d/2}}{(d-1)!}\cdot\frac{(1-2s)^{(d-2)/2}\sqrt{2(d-1)s-(d-2)}}{(2s)^{(d-1)/2}}.$$
5. **Gnomonic projection** (on paper; monotonicity in Lean: `two_V_CB_5_mono`). The map $g(u) = u/\langle c, u\rangle - c$ sends $C$ to a convex subset of $c^\perp$ containing $\sqrt{s/(1-s)}\,\Delta$, on which $\|y\|^2 \le s/(1-s)$. The inverse map has Jacobian $(1+\|y\|^2)^{-d/2} \ge (1-s)^{d/2}$ there. Hence
$$\sigma_{d-1}(C) \ \ge\ (1-s)^{d/2}\Big(\frac{s}{1-s}\Big)^{(d-1)/2}\operatorname{Vol}_{d-1}(\Delta),$$
which gives $2\tilde\sigma_{d-1}(C) \ge 2V^{(d)}(s)$. For $d = 5$ and $s = 2/5 - t$,
$$(1-s)(1-2s)^3(8s-3) = \tfrac{3}{3125} - \tfrac{1}{125}t - \tfrac{22}{25}t^2 - 12t^3 - 56t^4 - 64t^5,$$
so $2V^{(5)}$ is increasing on $[3/8, 2/5]$. $\square$

## 3.3 Proof of Theorem 3

Let $C$ be as in Theorem 3, with smallest enclosing cap of centre $c$ and $s = \sin^2 r \le 2/5$.

1. **Reduction to caps** (on paper). $p(C) \le P(s)$, where $P(s)$ is the same failure probability for the whole cap. The hyperplane $(Q\ell)^\perp$ meets the cap exactly when $|\langle Q\ell, c\rangle| \le \sqrt{s}$. With $u = Q^{-1}c$, which is uniform on $S^4$,
$$P(s) = \tilde\sigma_4\{u \in S^4 : \max_{\ell \in L_{12}}|\langle u, \ell\rangle| \le \sqrt{s}\}.$$
In particular $P(s) = 0$ for $s < s_0$, so then $p(C) = 0 < 2\tilde\sigma_4(C)$.
2. **Splitting** (on paper). Write $u = (\sqrt{a}\,w_1, \sqrt{1-a}\,w_2)$ with $w_1 \in S^2$, $w_2 \in S^1$. Then $a$, $w_1$, $w_2$ are independent, $w_1$ and $w_2$ are uniform, and $a$ has density $\frac32\sqrt a$ on $[0,1]$. Since $L_{12}$ splits orthogonally,
$$P(s) = \int_0^1 \tfrac32\sqrt a\ F_2\big(\sqrt{s/a}\big)\,F_1\big(\sqrt{s/(1-a)}\big)\,da,$$
where $F_2(t)$ is the probability that $\max_{\ell \in L_8}|\langle w_1, \ell\rangle| \le t$ and $F_1(t)$ is the same for $L_4$. For the octagon, $F_1(t) = \max(0, 1 - \frac8\pi\arccos t)$ and the covering cosine is $c_2 = \cos(\pi/8)$. Writing $c_1 = \min_{w_1}\max_{\ell \in L_8}|\langle w_1, \ell\rangle|$, the same splitting gives $s_0 = (1/c_1^2 + 1/c_2^2)^{-1}$.
3. **Symmetry reduction on $S^2$** (on paper). The function $\max_{\ell \in L_8}|\langle w_1, \ell\rangle|$ is invariant under $w_1 \mapsto -w_1$, rotation by $2\pi/7$ about the third axis, and reflection in the plane spanned by the coordinate axes $e_1$ and $e_3$. A fundamental region is $0 \le \phi \le \pi/7$, $0 \le z \le 1$ in cylindrical coordinates, and by Archimedes' theorem the coordinates $(7\phi/\pi, z)$ carry the uniform measure on $[0,1]^2$. On this region the function is at least the maximum of $z$, $\langle w_1, v_0\rangle$ and $\langle w_1, -v_4\rangle$, each of which has an explicit monotone lower bound on every grid cell.
4. **Certification.** Computational result 4 bounds $c_1$ from below on a $2048 \times 2048$ grid, giving $s_0 \ge 38267/100000$. It bounds $F_2$ and $F_1$ from above (the latter through a lower bound for $\arccos$), and integrates over $8192$ subintervals in $a$ with exact weights $a_U^{3/2} - a_L^{3/2}$. Since $P$ is nondecreasing in $s$ and $2V^{(5)}$ is increasing, $P(s_U) < 2V^{(5)}(s_L)$ on each subinterval $[s_L, s_U]$ gives, for every $s \in [s_0, 2/5]$, $p(C) \le P(s) < 2V^{(5)}(s) < 2\tilde\sigma_4(C)$ by Theorem 2. $\square$

# 4. Proof of Theorem 5 (new in version 2)

## 4.1 Proof of Lemma 6

Part (ii) and the antipodal facts below are Step 2 of Section 3.1. For (i): if the ray $x + tv$ meets the interior at $x + t_0v$, then $\langle u, x + t_0 v\rangle < h(u) = \langle u, x\rangle$ for every $u \in N(x)$, where $h$ is the support function, so $\langle v, u\rangle < 0$. Conversely, suppose $\langle v, u\rangle < 0$ on the compact set $N(x)$. By continuity $\langle v, u\rangle < 0$ on an open neighbourhood $U$ of $N(x)$ in $S^4$. On the compact set $S^4 \smallsetminus U$ the slack $h(u) - \langle u, x\rangle$ is continuous and positive (a unit vector $u$ with zero slack is an outer normal at $x$), so it has a positive minimum $\delta$. For $0 < t < \delta/(2\|v\|)$ the point $y = x + tv$ has $h(u) - \langle u, y\rangle > 0$ for $u \in U$ (where $\langle u, v\rangle < 0$ and the slack at $x$ is $\ge 0$) and $\ge \delta/2$ off $U$. A continuous positive function on $S^4$ has a positive minimum, so $y$ is an interior point.

For (iii): if $u$ is an interior point of $N(x)$ in $S^4$, then $x - 2u \in \partial W$ has normal cone $\{-u\}$ (Section 3.1, Step 4). Hence the interior of $N(x)$ is disjoint from $-N(x')$ for every $x'$ whose cone has interior, and interiors of distinct cones are disjoint because $W$ is strictly convex. A spherically convex set with nonempty interior has boundary of measure zero, and a spherically convex set with empty interior lies in a hyperplane (as in Section 3.1, Step 3). So the cones of positive measure and their antipodes have disjoint interiors of full measure, there are countably many of them, and $2\sum_x \tilde\sigma_4(N(x)) \le 1$. $\square$

## 4.2 Proof of Lemma 7

Let $C = N(x)$. By Lemma 6(ii), every convex combination $y = \sum \lambda_i u_i$ of points of $C$ has $\|y\|^2 = \sum\lambda_i^2 + \sum_{i \ne j}\lambda_i\lambda_j\langle u_i, u_j\rangle \ge \frac12\big(1 + \sum\lambda_i^2\big) > 0$. Let $y$ be the point of least norm of the convex hull of $C$ (compact), put $c = y/\|y\|$, $m = \|y\|$ and $s = 1 - m^2$. Minimality gives $\langle u, y\rangle \ge \|y\|^2$ for every $u \in C$ (differentiate $\|y + \tau(u - y)\|^2$ at $\tau = 0^+$), that is $\langle u, c\rangle \ge m = \sqrt{1-s}$: the closed cap of centre $c$ and squared sine radius $s$ contains $C$. It is a smallest such cap: if a cap of centre $c'$ and value $\min_C\langle u, c'\rangle = m' > m$ contained $C$, then $\langle y, c'\rangle \ge m' > m = \|y\|$, impossible for a unit $c'$. It is the only smallest cap: if a cap of centre $c'$ with $m' = m$ contains $C$, then $\langle y, c'\rangle \ge m = \|y\|$, so equality holds in the Cauchy–Schwarz inequality and $c' = y/\|y\| = c$. So $c(C) = c$ and $s(C) = s$.

Write $y$ as a convex combination with positive weights of as few points $u_1, \dots, u_k$ of $C$ as possible. Since $\langle u_i, c\rangle \ge m$ and the weighted average of $\langle u_i, c\rangle$ is $m$, all $\langle u_i, c\rangle = m$. The $u_i$ are affinely independent (otherwise an affine dependence would shorten the combination) and lie in the affine hyperplane $\{v : \langle v, c\rangle = m\}$ of dimension $4$, so $k \le 5$, and
$$1 - s = \|y\|^2 \ \ge\ \tfrac12\big(1 + \textstyle\sum\lambda_i^2\big) \ \ge\ \tfrac12\big(1 + \tfrac1k\big).$$
Hence $s \le \frac{k-1}{2k} \le \frac25$, and $s > \frac38$ forces $k = 5$.

Let $k = 5$ and $s > 3/8$. Write $u_i = \sqrt{1-s}\,c + \sqrt s\,t_i$ with unit $t_i \perp c$. Then $\sum \lambda_i t_i = 0$ with $\lambda_i > 0$, and $\langle u_i, u_j\rangle \ge \frac12$ gives $\langle t_i, t_j\rangle \ge 1 - \frac1{2s}$ for $i \ne j$. The five $t_i$ are affinely independent in the $4$-dimensional space $c^\perp$, so they span a $4$-simplex $\Delta$ with $0$ in its interior. A point of a facet of $\Delta$ is $\sum_{i \in F} a_i t_i$ with $|F| = 4$, $a_i \ge 0$, $\sum a_i = 1$, and since $a_ia_j \ge 0$,
$$\Big\|\sum_{i\in F} a_it_i\Big\|^2 \ \ge\ \sum a_i^2 + \Big(1 - \frac1{2s}\Big)\Big(1 - \sum a_i^2\Big) \ =\ 1 - \frac1{2s} + \frac{\sum a_i^2}{2s} \ \ge\ 1 - \frac{3}{8s}.$$
So $\Delta$ contains the open ball of radius $\rho = \sqrt{1 - 3/(8s)}$ about $0$. The points $c + \sqrt{s/(1-s)}\,z$ with $z \in \Delta$ are positive multiples of convex combinations of the $u_i$ (because $c + \sqrt{s/(1-s)}\,t_i = u_i/\sqrt{1-s}$), and $C$ is a convex cone intersected with $S^4$, so their normalisations lie in $C$. The open ball of radius $\sqrt{s/(1-s)}\,\rho = \sqrt{(s - 3/8)/(1-s)}$ about $0$ in $c^\perp$ is therefore mapped by $z \mapsto (c+z)/\|c+z\|$ onto an open cap of centre $c$ and angular radius $\arctan\sqrt{(s-3/8)/(1-s)}$ inside $C$, and $\sigma_4(C) > 0$.

The normalised area of a cap of angular radius $\theta_0$ on $S^4$ is $\frac34\int_0^{\theta_0}\sin^3\theta\,d\theta$ (the total is $\int_0^\pi \sin^3 = \frac43$). With $z = \tan\theta$, $\sin^3\theta\,d\theta = z^3(1+z^2)^{-5/2}\,dz$, so for $\theta_0 = \arctan T$,
$$\frac34\int_0^T \frac{z^3\,dz}{(1+z^2)^{5/2}} \ \ge\ \frac34\cdot\frac{T^4}{4(1+T^2)^{5/2}} \ \ge\ \frac{3T^4}{16(1+T^2)^3}. \qquad\square$$

## 4.3 Proof of Lemma 8

Let $r$ be the angular radius of the cap of Lemma 7, so $\sin r = \sqrt s$ and $\langle p, c\rangle > \sqrt s = \cos(\pi/2 - r)$ means that the angle between $p$ and $c$ is less than $\pi/2 - r$. Every $u \in C$ is within angle $r$ of $c$, so the angle between $p$ and $u$ is less than $\pi/2$, that is $\langle p, u\rangle > 0$.

Now let $s(C) \le b$ and suppose that for a rotation $Q$ and every $p \in D_{21}$ some $u \in C$ has $\langle Qp, u\rangle \le 0$. By the first part, applied to each $Qp$, $\langle Qp, c\rangle \le \sqrt{s} \le \sqrt b$ for every $p \in D_{21}$. For a row $r$ with $\langle r, Q^{-1}c\rangle > 0$ we have $\langle r/B, Q^{-1}c\rangle \le \langle r/\|r\|, Q^{-1}c\rangle$ since $\|r\| \le B$; so $Q^{-1}c \in H(b)$. When $Q$ is Haar-distributed, $Q^{-1}c$ is uniformly distributed on $S^4$, and the event has probability at most $\tilde\sigma_4(H(b))$. The event is measurable: $\min_{u \in C}\langle Qp, u\rangle$ is continuous in $Q$. $\square$

## 4.4 Proof of Computational result 9

*(i) Facets.* An affinely independent $5$-subset of $P_{21}$ spans a hyperplane; it supports the convex hull when all $21$ points lie weakly on one side. Every facet of a $5$-dimensional polytope contains $5$ affinely independent vertices, so enumerating the $\binom{21}{5} = 20{,}349$ subsets finds every facet. The first program computes each normal from the signed $4 \times 4$ minors of the differences (exact integers, Bareiss elimination), checks that the origin lies strictly inside every supporting hyperplane, and takes the least squared distance; there are $156$ supporting subsets. The second program computes, for each linearly independent $5$-subset, the rational vector $n$ with $\langle n, r\rangle = 1$ on its five rows, and also checks that no hyperplane through the origin spanned by $5$ affinely independent rows supports the hull. Both obtain the same rational number $s_a = 0.378192181\ldots$. Since the origin is interior, $\min_{\|c\|=1}\max_{p \in P_{21}}\langle p, c\rangle$ equals the least distance to a facet, $\sqrt{s_a} > \sqrt{189/500}$.

*(ii) Hole bounds.* Cover $S^4$ by the ten radial images of the facets $\{u_i = \pm1\}$ of the cube $[-1,1]^5$; a point $z \in [-1,1]^4$ of a chart gives $u$ (with $\pm1$ inserted in position $i$) and $c = u/\|u\|$, and the images overlap only in null sets. The area element is $(1+\|z\|^2)^{-5/2}\,dz$ (radial projection from the hyperplane $u_i = \pm1$ to $S^4$). For a row $r$ the function $\langle r, u\rangle - B\sqrt b\,\|u\|$ is concave in $z$, so if it is positive at the $16$ corners of a box, it is positive on the box, and no point of the box lies in $H(b)$; at a corner, positivity is the exact integer test $\langle r, u\rangle > 0$ and $\mathrm{den}(b)\,\langle r,u\rangle^2 > \mathrm{num}(b)\,B^2\|u\|^2$. Boxes that are not excluded at the final subdivision are charged their full chart volume times an upper bound for the area element on the box, divided by a lower bound for $\sigma_4(S^4)$.

The first program (`hole21.c`) bisects the four axes in turn to depth $32$ or $34$ and visits all ten charts. It bounds the area element by $(1+m)^{-5/2} \le 4/(v^2(3+v))$, $v = 1 + m$, $m$ the least $\|z\|^2$ on the box (from $\sqrt v \ge 1 + (v-1)/4$ on $[1,5]$), with $v$ rounded down to $10^{-4}$ and the bound rounded up to $2^{-10}$, and uses $\sigma_4(S^4) = 8\pi^2/3 > 24$. It checks that covered and charged volumes add up to the whole chart exactly. The second program (`hole21b.c`) refines all four axes at once to level $9$ (boxes of side $2^{-8}$), visits all ten charts, bounds the area element by $U^5/(Q^2\lfloor\sqrt Q\rfloor)$ where $Q = U^2(1+m)$ in integer units $U = 512$, accumulates the charges as integers in units of $2^{-64}$ rounded up, and uses $\pi > 314159/100000$. Neither program uses floating point. Table 2 lists the first program's bounds; the comparisons with the cap areas at the left ends are exact rational comparisons made by `check21.py` and `check21b.py`. $\square$

## 4.5 Proof of Theorem 5

Scale $W$ to width $2$ (illumination is invariant under homothety). Let $x \in \partial W$ and $C = N(x)$. By Lemma 6(i), the directions $-Qp$ ($p \in D_{21}$) fail to illuminate $x$ exactly when for every $p$ some $u \in C$ has $\langle Qp, u\rangle \le 0$; this is the event of Lemma 8.

If $s(C) \le 189/500$, Computational result 9(i) applied to the unit vector $Q^{-1}c(C)$ gives $p' \in P_{21}$ with $\langle p', Q^{-1}c\rangle > \sqrt{189/500} \ge \sqrt{s(C)}$; the unit vector $p = p'/\|p'\|$ has an even larger positive product, so by the first part of Lemma 8 the direction $-Qp$ illuminates $x$, for every $Q$. This covers all cones of measure zero (they have $s(C) \le 3/8$ by Lemma 7).

The remaining cones have $189/500 < s(C) \le 2/5$ (Lemma 7), positive measure, and are countably many (Lemma 6(iii)). For such a cone let $[a, b]$ be a band of Table 2 containing $s(C)$. By Lemma 8 the failure probability for $C$ is at most $\tilde\sigma_4(H(b))$, and by Lemma 7 (with $s(C) \ge a$) and Computational result 9(ii),
$$\tilde\sigma_4(H(b)) \ <\ \tfrac45\cdot\frac{3T^4}{16(1+T^2)^3} \ \le\ \tfrac45\,\tilde\sigma_4(C).$$
By countable subadditivity and Lemma 6(iii), the probability that some boundary point is not illuminated is less than $\frac45\sum_C\tilde\sigma_4(C) \le \frac45\cdot\frac12 = \frac25$ (or zero if there is no such cone). So the success probability is at least $3/5$; any successful $Q$ gives $21$ illuminating directions, and $c(W) = I(W) \le 21$ by the equivalence of illumination and covering [2, Section 1]. $\square$

# 5. Proof of Proposition 10 (new in version 2)

Let $R_1, R_2$ be the reflections, put the common point at the origin, and let $F = n_1^\perp \cap n_2^\perp$, a $3$-dimensional subspace fixed pointwise by both. Scale $W$ to width $1$.

*Strict convexity.* The points of $W$ are at distance at most $1$ from each other, so for an outer unit normal $u$ at $x$ every minimiser of $\langle u, \cdot\rangle$ on $W$ equals $x - u$, and in turn every maximiser equals $x$. So supporting hyperplanes meet $W$ in single points, and the open segment between two distinct points of $W$ lies in the interior.

*Points off $F$.* If $x \in W \smallsetminus F$, some $\langle n_j, x\rangle \ne 0$, so $R_jx = x - 2\langle n_j, x\rangle n_j/\|n_j\|^2$ is a point of $W$ different from $x$ on the line $x + \mathbb{R}n_j$. The midpoint is interior, so the line $\mathbb{R}n_j$ X-rays $x$.

*Points on $F$.* For $x \in W$, the compact convex set $W \cap (x + F^\perp)$ is mapped to itself by $R_1$ and $R_2$ (both fix $F$ and move points along $F^\perp$). Its point of least norm is unique, hence fixed by both reflections, hence in $F \cap (x + F^\perp) = \{P_Fx\}$. So $P_F(W) = W \cap F$. In particular $W \cap F$ is a convex body in $F$ of constant width $1$ (its width in a direction of $F$ equals that of the projection). The centroid of $W$ is fixed by both reflections and is an interior point, so $F$ meets the interior of $W$ and the relative interior of $W \cap F$ is $F \cap \operatorname{int}W$. A line of $F$ that X-rays a point of $W \cap F$ within $F$ therefore X-rays it in $W$.

*Three orthogonal lines in dimension three.* Let $K \subset \mathbb{R}^3$ have constant width $1$. A line $\mathbb{R}q$ fails to X-ray $x \in \partial K$ exactly when some outer unit normal at $x$ is orthogonal to $q$ (project along $q$ to $q^\perp$: the projection of the interior is the interior of the projection, and a boundary point of the projection has a supporting line whose normal lifts to a normal at $x$; conversely a line orthogonal to a normal stays in the supporting plane). Suppose $x$ fails for the three lines of an orthonormal frame $e_1, e_2, e_3$. Choose normals $v_i$ at $x$ with $\langle v_i, e_i\rangle = 0$. Then $\|v_1 + v_2 + v_3\|^2 = 3 + 2\sum_{i<j}\langle v_i, v_j\rangle \ge 6$, while in each coordinate $k$ only two of the three entries are nonzero, so $\|\sum v_i\|^2 \le 2\sum_i\|v_i\|^2 = 6$ by the two-term Cauchy–Schwarz inequality. Equality forces $\langle v_i, v_j\rangle = \frac12$ and equal nonzero entries in each coordinate, so the rows are $(0,\beta,\gamma), (\alpha,0,\gamma), (\alpha,\beta,0)$ in the frame, with $\alpha^2 = \beta^2 = \gamma^2 = \frac12$. These three vectors span $\mathbb{R}^3$, so $N(x)$ has nonempty interior, and $x$ is one of countably many such points. Moreover $v_1$ lies on the boundary of $N(x)$: otherwise moving $v_1$ slightly inside $N(x)$ away from $v_2$ would give two normals with product below $\frac12$. For a Haar-random frame and each of the $8$ sign choices, the vector $(0, \beta, \gamma)$ in the frame is uniformly distributed on $S^2$, so it lies on the boundary of a fixed spherically convex set (a null set) with probability $0$. A countable union of null events is null, so almost every frame X-rays $K$.

Applying this to $K = W \cap F$ in $F$, almost every orthonormal frame of $F$ together with $\mathbb{R}n_1$ and $\mathbb{R}n_2$ X-rays $W$; so $X(W) \le 5$, and $X(W) \ge 5$ by Theorem 1. The same argument gives $X(W) = d$ for a body of constant width in $\mathbb{R}^d$ ($d \ge 3$) invariant under $d - 3$ reflections with linearly independent normals. $\square$

# 6. Verification

`bash reproduce.sh` runs the checks of version 1 (`reproduce_v1.sh`: the C99 certifier, a scan for floating-point code and six mutation tests, the standard-library Python verifier with three mutation tests, the Lean build with a scan for forbidden tokens, and a kernel check of the Lean statements and their axioms) and then the three new programs of Section 6.4. The program logs in `logs/` come from a fresh unpacking of this archive on an Apple M5 Max (macOS, Apple clang 21, Python 3.15). The Lean logs come from a copy of `lean/` identical to the archived files, built with the Mathlib dependencies linked from a local build rather than downloaded.

## 6.1 Lean 4 (version 1, unchanged)

Lean `v4.33.1` and Mathlib `v4.33.1`. Commands, run in `lean/`:
```
lake build ConstantWidth5dX12Challenge ConstantWidth5dX12Solution
python3 -B scripts/check_clean.py .
```
`ConstantWidth5dX12Challenge.lean` states ten theorems using Mathlib definitions only, each proved by `sorry`. `ConstantWidth5dX12Solution.lean` and `Solution/` prove them. The last stage of `reproduce_v1.sh` loads both files, asserts that each of the ten declarations is a theorem whose kernel type is the same in both, and asserts that each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; any failure raises an error. The scan `check_clean.py` finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the solution files. For version 2 the project was rebuilt (Lean v4.33.1, 2790 jobs, 34 s) and its theorems were also exported and replayed through a current Lean kernel (all 73 theorems of the project exported and accepted by the Lean v4.37.0 kernel, also in paranoid mode, and by the independent checkers nanoda, con-ron and con-leche; the checker lean4lean could not load a library built with Lean v4.33.1); logs `logs/lean_*.log`, `logs/axioms.log`.

The ten statements, in the words of the challenge file:

1. `constant_width_5d_lower_bound_xray`: no four directions X-ray a convex body in $\mathbb{R}^5$ with nonempty interior.
2. `constant_width_5d_stage1_geometry`: for a compact convex $W \subset \mathbb{R}^5$ of constant width $2$: nonempty interior, diameter at most $2$, the antipodal point $x - 2u$, strict convexity, and $\langle u_1, u_2\rangle \ge 1/2$ for normals at one point.
3. `constant_width_5d_so5_haar_exists_unique`: there is a unique left-invariant Borel probability measure on $\mathrm{SO}(5)$.
4. `small_cap_kill_general_d`: in $\mathbb{R}^d$, if $\sqrt{s} < |\langle q, c\rangle|$ then $q$ is orthogonal to no unit $u$ with $\sqrt{1-s} \le \langle c, u\rangle$.
5. `spherical_jung_hyperplane_bound_all_d`: Theorem 2, part 1, for all $d \ge 2$.
6. `jung_spectral_theorem_all_d`: Step 3 of Section 3.2, for all $d \ge 2$.
7. `eigenvalue_product_lower_bound_all_d`: if $0 \le \lambda_i \le \alpha$, $\sum_{i=1}^k \lambda_i = 1$ and $(k-1)\alpha < 1$, then $\prod\lambda_i \ge \alpha^{k-1}(1 - (k-1)\alpha)$.
8. `block_covariance_det_identity_all_d`: $\det(T\,\mathrm{diag}(w)\,T^\top) = (\prod w_j)(\det A)^2$ when $\sum w_j = 1$ and $Tw = 0$.
9. `two_V_CB_5_mono`: $2V^{(5)}$ is monotone on $[3/8, 2/5]$.
10. `constant_width_5d_x12_main`: let $\mu$ be a left-invariant Borel probability measure on $\mathrm{SO}(5)$ and $L$ any $12$ unit vectors in $\mathbb{R}^5$. Assume (`hCov`) there is $s_0 > 3/8$ such that every unit $u$ has $\sqrt{s_0} \le |\langle u, L_j\rangle|$ for some $j$; and (`hPosVol`) every nonempty compact $C \subset S^4$ that is closed under normalised positive combinations, has $\langle u, v\rangle \ge 1/2$ on $C$ and positive surface measure satisfies $\frac{8\pi^2}{3}\,\mu\{Q : \forall j\ \exists u \in C,\ \langle QL_j, u\rangle = 0\} < 2\,\sigma_4(C)$. Then every compact convex $W \subset \mathbb{R}^5$ of constant width $d > 0$ satisfies: every boundary point whose normal cone has measure zero is X-rayed by $QL$ for every $Q$; the set of $Q$ for which $QL$ X-rays $W$ has positive $\mu$-measure; some $12$ nonzero directions X-ray $W$; no $4$ directions do; some $24$ nonzero directions illuminate $W$; and $W \subseteq \bigcup_{i=1}^{24}(rW + v_i)$ for some $0 < r < 1$ and vectors $v_i$.

**What is formal and what is not.** Lean checks the reduction of Theorem 1 to the two hypotheses `hCov` and `hPosVol` for an arbitrary family of $12$ unit vectors, and the listed general lemmas. The explicit family $L_{12}$ does not appear in Lean. That $L_{12}$ satisfies `hCov` and `hPosVol` is Theorem 3, proved on paper with the numerical inequalities of Computational result 4. The following steps are on paper only: the existence of the contact simplex for cones of positive measure (Section 3.2, Step 2), the passage from statements 6–8 to the determinant bound through the spectral theorem (Step 4), the gnomonic volume bound (Step 5), and the reduction to caps, the splitting and the symmetry reduction of Section 3.3. Helper lemmas in `Solution/` are checked by the build but are not part of the audited list of ten statements. Theorem 5 and Proposition 10 are not formalised.

## 6.2 C99 certifier for Theorem 3 (version 1, unchanged)

```
cd cert
clang -O3 -Wall -Wextra -Werror certify_cw5_x12.c -o certify_cw5_x12
./certify_cw5_x12
bash test_mutations.sh
```
The program uses `uint64_t` and `unsigned __int128` with scale $2^{30}$, rounds every bound outward and prints upper bounds rounded up and lower bounds rounded down. At start-up it checks its constants: bounds for $\pi$ by a Machin series, $\sqrt2$, $\sqrt5$, $1600 r_1^2 = 1239$, the minimal polynomial $8c^3 - 4c^2 - 4c + 1$ of $\cos(\pi/7)$, and $\cos^2(\pi/8) = (2+\sqrt2)/4$. It checks that the $4{,}194{,}304$ grid cells and $8{,}192$ subintervals cover their domains exactly. Every conclusion is an assertion that stops the program with a nonzero exit code if it fails. The $16$ subintervals of Computational result 4 give, with $s$ in units of $10^{-5}$, upper bounds for $P(s_U)$ rising from $0.000000001$ on $[38267, 38375]$ to $0.000085457$ on $[39891, 40000]$, against lower bounds for $2V^{(5)}(s_L)$ rising from $0.000978983$ to $0.001364040$; the ratios rise from $0.0001$ to $0.0627$ (`logs/cert_v1.log` lists all sixteen).

`test_mutations.sh` scans the source (outside comments and strings) and the binary symbols for floating-point types and `libm` functions and finds none. It then makes six changed copies, each of which must fail: wrong $\pi$ bound, wrong $\sqrt5$ bound, $z_1 = 3/5$, an $11$-line configuration with a hexagon, and $2V^{(5)}$ divided by $15$ and by $20$. All six exit with an error at the expected stage.

## 6.3 Python verifiers for Theorem 3 (version 1)

`verify/independent_verifier.py` uses only the Python standard library (`fractions.Fraction` and 40-digit `decimal.Decimal` with directed rounding) and shares no code with the C program. On a $256 \times 256$ grid with $1024$ subintervals it confirms $s_0 \ge 0.382246992 \ge 1911/5000$, the single-interval ratio at most $0.1218$ and, on $4$ subintervals, ratio at most $0.0873$. It checks the exact identities above, the block determinant identity on rational simplices for $k = 3, 4, 5$, and that the Euclidean simplex bound of Step 4 is attained by the regular simplex at $s = \frac{d-1}{2d}$ for $d = 3,\dots,8$. Three mutations are rejected. It also prints a floating-point check, not part of the proof, that the unrotated $L_{12}$ X-rays the six vertices of a regular simplex in $\mathbb{R}^5$.

`verify/second_verifier.py` was written separately by an AI referee and shares no code with the other two programs. It needs `mpmath` and `numpy`. It uses 50-digit interval arithmetic (`mpmath.iv`) on a $300 \times 300$ grid with $1500$ subintervals and confirms $s_0 \ge 0.382300393 \ge 3823/10000$, single-interval ratio at most $0.1133$ and worst ratio at most $0.0803$ on $8$ subintervals; four mutations are rejected. Its other checks are floating-point and only numerical: the symmetry of $\max_{\ell \in L_8}|\langle w, \ell\rangle|$ over all $28$ fundamental regions; a Monte Carlo estimate with $2\cdot10^6$ points directly on $S^4$; tests of the bounds of Theorem 2 on random simplices in dimensions $4$ to $6$; and a numerical integral on the regular contact simplex at $s = 2/5$.

In version 2 both Python files gained two lines at the top that refuse to run under `python3 -O` (which would skip their assertions); nothing else in them changed.

## 6.4 Programs for Theorem 5 (new in version 2)

```
cd verify
python3 -B check21.py    # first check (with hole21.c)
python3 -B check21b.py   # second check (with hole21b.c)
python3 -B stress.py     # stress file
```
`check21.py` and `hole21.c` form the first check: the facet enumeration of Computational result 9(i) and the four hole bounds of Table 2, compared exactly with the cap areas of Lemma 7. `check21b.py` and `hole21b.c` form the second check and share no code with the first. For the cap area the second check uses the exact formula $\frac34\big(\frac23 - \cos\theta_0 + \frac13\cos^3\theta_0\big)$ with $\cos^2\theta_0 = 8(1-a)/5$ (from $\tan^2\theta_0 = (a - 3/8)/(1-a)$), with $\cos\theta_0$ rounded up, which is sharper than the bound of Lemma 7. Its ratios are 0.0498, 0.1725, 0.2970 and 0.4914 on the four bands, so it alone gives success probability at least 0.7543. Run times on an Apple M5 Max (macOS, Apple clang 21, Python 3.15): 3.5 s, 19 s and 51 s.

`stress.py` checks that the two facet computations give the same rational $s_a$; that both give exactly $1/5$ for the ten directions $\pm e_i$ (where $\min_c\max_i|c_i| = 1/\sqrt5$), and that both hole programs return $0$ for them at $b = 1/6$; that for the row $e_1$ alone and for $\pm e_1$ at $b = 1/4$, where the hole has the exact measures $27/32$ and $11/16$ (the coordinate $c_1$ has density $\frac34(1-t^2)$ on $S^4$), the programs return valid upper bounds within a factor $3/2$ of them (0.9721, 0.8093 and 0.9825); that removing any one of the $21$ rows lowers the squared cutoff to at most 0.1630, below $3/8$, so step (i) needs all $21$ rows; a Monte Carlo estimate (floating point, not part of the proof) of $\tilde\sigma_4(H(2/5))$, about $5.3\cdot10^{-5}$, below both certified bounds; and 12 mutations, each of which must be refused: a cutoff claimed above its value, $20$ rows, half the hole budget, a coarse subdivision, a tangent radius too large and a band beyond $2/5$ in the band table of the first check (rejected by its own band checks), the second check's cap area taken at the wrong end of a band, the cap taken at $s = 3/8$, a row longer than the scale (three programs), and half the rows negated. All are refused. Every verifier refuses to run under `python3 -O`.

## 6.5 What the code does not check

No program checks the paper steps of Sections 3.2–3.3, 4.1–4.3, 4.5 and 5, and nothing links the outputs of the certifiers to the Lean hypotheses `hCov` and `hPosVol` mechanically; the link is by hand. The formula $s_0 = (1/c_1^2 + 1/c_2^2)^{-1}$ and the three lower bounds on the fundamental region are used by the programs but proved on paper. For Theorem 5 the programs check the two finite statements of Computational result 9; that the chart decomposition, the concavity test and the area-element bounds are correct is argued in Section 4.4.

# 7. Scope and limits

- The main theorems are not machine-checked as a whole. Theorem 1 is proved in Lean from `hCov` and `hPosVol`, which are established on paper and by computation (Section 6.1). Theorem 5 and Proposition 10 are proved on paper, with the two finite computations of Computational result 9 checked by two separately written programs.
- Steps proved on paper only are listed in Sections 6.1 and 6.5. Specialists in convex geometry have not reviewed them.
- The $21$ directions were found by a numerical search (pruning a $22$-direction configuration) that is not part of the proof and is not included; the proof uses only the integer rows.
- Boltyanski (1960) and Schramm (1988) were not read in full; the equivalence of illumination and covering is cited as in Bezdek and Khan [2, Section 1].
- The bounds are not known to be sharp. The only lower bounds we have are $X(W) \ge 5$ and $I(W) \ge 6$, which hold for every convex body in $\mathbb{R}^5$. Theorem 5 gives no X-ray bound: the $21$ directions do not form antipodal pairs.
- Version 1 was read by an AI referee (a separate model instance, not a human reviewer), who reran the programs and wrote the second verifier; two errors it found were corrected before version 1. Version 2 was read by an independent reviewer, a separate AI model instance with no access to the earlier work (not a human reviewer). It reran the programs, tested the new results with an independent convex-hull computation, an exact base case and Monte Carlo sampling, found no mathematical error, and asked for changes of presentation and of test coverage, which are made in this text.
- All code was written for this work. It depends on Lean 4 and Mathlib (Apache 2.0), the Python standard library, `mpmath` and `numpy` (second verifier of version 1 only), and a C compiler.

# 8. Changes from version 1

Added: Theorem 5 ($I(W) \le 21$, $c(W) \le 21$), Lemmas 6–8, Computational result 9 and their proofs (Section 4); Proposition 10 and its proof (Section 5); Table 1, Table 2 and Figure 1; the data file `data/D21_rows.txt`; the programs `verify/check21.py`, `verify/hole21.c`, `verify/check21b.py`, `verify/hole21b.c` and `verify/stress.py`; the Wu–Zhang reference [9]; a new prior-work search dated 24 December 2026. The title now states $21$ in place of $24$. Changed: the version-1 script `reproduce.sh` is kept as `reproduce_v1.sh`, unchanged, and a new `reproduce.sh` runs it followed by the new programs; two lines refusing `python3 -O` were added to each version-1 Python verifier. Unchanged: Theorems 1–3, Computational result 4, their proofs, the Lean project and the C99 certifier.

# 9. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

1. K. Bezdek and Gy. Kiss, On the X-ray number of almost smooth convex bodies and of convex bodies of constant width, *Canadian Mathematical Bulletin* 52(3) (2009), 342–348. doi:10.4153/CMB-2009-037-0, arXiv:0903.4830v1.
2. K. Bezdek and M. A. Khan, The geometry of homothetic covering and illumination, in *Discrete Geometry and Symmetry*, Springer Proceedings in Mathematics & Statistics 234 (2018), 1–30. doi:10.1007/978-3-319-78434-2_1, arXiv:1602.06040v2.
3. A. Bondarenko, A. Prymak and D. Radchenko, Spherical coverings and X-raying convex bodies of constant width, *Canadian Mathematical Bulletin* 65(4) (2022), 860–866. doi:10.4153/S0008439521001016, arXiv:2011.06398v3.
4. V. G. Boltyanski, The problem of illuminating the boundary of a convex body (in Russian), *Izv. Mold. Fil. AN SSSR* 76 (1960), 77–84. Cited as in [2].
5. O. Schramm, Illuminating sets of constant width, *Mathematika* 35(2) (1988), 180–189. doi:10.1112/S0025579300015175.
6. A. R. Pullagurla, Bodies of constant width in $\mathbb{R}^3$ can be illuminated by four directions, Zenodo (2026). doi:10.5281/zenodo.24763919.
7. A. R. Pullagurla, Bodies of constant width in $\mathbb{R}^4$ have X-ray number 4 and illumination number at most 8 (computer-assisted), Zenodo (2026). doi:10.5281/zenodo.24805997.
8. A. R. Pullagurla, Exponential rate for spherical polars and constant-width illumination: base $C_* < 1.204$, Zenodo (2026). doi:10.5281/zenodo.24733815.
9. S. Wu and L. Zhang, Illumination of three-dimensional bodies of constant width by four directions, preprint (2026), arXiv:2612.18165v1.
