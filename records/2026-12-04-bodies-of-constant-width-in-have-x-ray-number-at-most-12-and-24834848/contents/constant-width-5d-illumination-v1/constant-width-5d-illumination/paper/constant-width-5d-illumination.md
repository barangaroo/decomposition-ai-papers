---
title: "Bodies of constant width in $\\mathbb{R}^5$ have X-ray number at most 12 and illumination number at most 24 (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · doi:10.5281/zenodo.24834848 · Preprint, not peer reviewed"
---

# Abstract

We prove that every convex body $W \subset \mathbb{R}^5$ of constant width has X-ray number $X(W) \le 12$ and illumination number $I(W) \le 24$. By Boltyanski's equivalence of illumination and covering, the Hadwiger covering number is also $c(W) \le 24$. The previous bounds in dimension $5$ were $X(W) \le 15$ and $I(W) \le 30$, from the spherical coverings of Bondarenko, Prymak and Radchenko (arXiv:2011.06398v3, Theorem 1). We use an explicit set $L_{12}$ of $12$ lines in $\mathbb{R}^5$: eight lines with dihedral symmetry in a $3$-dimensional coordinate subspace and the four lines of a regular octagon in the complementary plane. We show that a set of rotations $Q \in \mathrm{SO}(5)$ of positive Haar measure has the property that the lines $QL_{12}$ X-ray $W$, so the $24$ directions $\pm Q\ell$ illuminate $W$. The argument averages over rotations; probabilistic arguments of this kind go back to Schramm's bound [5] (which we have not read in full), and our version follows our three- and four-dimensional records [6, 7]. It adds a lower bound for the volume of a spherically convex set of diameter at most $\pi/3$ in terms of its circumradius.

The proof has three parts. (i) Lean 4 checks ten statements, including a main theorem that derives the conclusions for any $12$ unit vectors satisfying two hypotheses: a covering condition and a volume inequality. (ii) That $L_{12}$ satisfies these two hypotheses is proved on paper, (iii) with the numerical inequalities checked by a C99 program in integer interval arithmetic and by two separate Python programs. So the main theorem is not machine-checked as a whole. This is a preprint, not peer reviewed.

# 1. Introduction and prior work

Let $K \subset \mathbb{R}^d$ be a convex body (compact, convex, with nonempty interior). A direction $v \ne 0$ *illuminates* a boundary point $x$ if the ray $\{x + tv : t > 0\}$ meets the interior of $K$, and the line $\mathbb{R}v$ *X-rays* $x$ if the line $\{x + tv : t \in \mathbb{R}\}$ meets the interior. The illumination number $I(K)$ and the X-ray number $X(K)$ are the least numbers of directions, respectively lines, that do this for every boundary point. Boltyanski showed that $I(K)$ equals the least number $c(K)$ of smaller positive homothets of $K$ that cover $K$ (cited as in Bezdek and Khan [2], Section 1). For every convex body, $d \le X(K) \le I(K) \le 2X(K)$ [1, Section 1]; [3].

For bodies of constant width $W \subset \mathbb{R}^d$ the known results are as follows.

- **Dimension 3.** $X(W) = 3$ (Bezdek and Kiss [1], §3, via Theorem 2.3) and $I(W) \le 4$ (our record [6]).
- **Dimension 4.** Bezdek and Kiss proved $X(W) \le 6$ and $I(W) \le 12$ [1, Theorem 3.2 and Corollary 3.3]. Our record [7] gives a computer-assisted proof of $X(W) = 4$ and $I(W) \le 8$.
- **Dimension 5.** Bezdek and Kiss proved $X(W) \le 16$ [1, Theorem 3.2], hence $I(W) \le 32$. Bondarenko, Prymak and Radchenko [3, Theorem 1] constructed an origin-symmetric set of $30$ points on $S^4$ with covering radius at most $\arccos\sqrt{2/5}$, that is $w_5 \le 30$. By the reduction of Bezdek and Kiss [1, Lemma 3.1] (Lemma 1 in [3]), this gives $X(W) \le 15$ and $I(W) \le 30$. These are the strongest bounds we found.
- **Large dimensions.** Schramm proved an upper bound of order $(3/2)^{d/2}$ up to polynomial factors [5]. Our record [8] gives an asymptotic exponential rate with constants that are not explicit, so it says nothing about dimension $5$.

The covering method of [1] and [3] needs a fixed antipodal point set whose covering radius is at most $\pi/2 - r_{d-1}$, where $r_{d-1}$ is the circumradius of a regular spherical $(d-1)$-simplex of edge $\pi/3$. In squared sine terms the condition is that every unit vector $u$ has $\max_\ell \langle u, \ell\rangle^2 \ge \frac{d-1}{2d}$, which is $2/5$ for $d = 5$. Here we use the averaging method of [6] and [7] (compare the probabilistic argument behind Schramm's bound [5]): we only need the weaker threshold $\frac{d-2}{2(d-1)}$ ($3/8$ for $d = 5$), which handles normal cones of measure zero, and then a volume comparison for normal cones of positive measure.

**Prior-work search.** We found no earlier proof of $X(W) \le 14$ or $I(W) \le 29$, or of any bound below $X(W) \le 15$ and $I(W) \le 30$, for bodies of constant width in $\mathbb{R}^5$. We searched arXiv (including all recent papers of Prymak and of Bondarenko, and the math.MG listings to 3 December 2026), Semantic Scholar (works citing [3] and works citing Bezdek and Kiss [1]), Zenodo and the web on 4 December 2026. OpenAlex was not reachable that day because of a rate limit. This is not a claim of priority.

# 2. Results

Let $\mu$ be the Haar probability measure on $\mathrm{SO}(5)$, let $\sigma_4$ be surface measure on $S^4$ (total mass $8\pi^2/3$) and let $\tilde\sigma_4 = \sigma_4/(8\pi^2/3)$. Let $z_1 = 19/40$ and $r_1 = \sqrt{1 - z_1^2} = \sqrt{1239}/40$. Define
$$L_8 = \{(0,0,1,0,0)\} \cup \Big\{\big(r_1\cos\tfrac{2\pi j}{7},\ r_1\sin\tfrac{2\pi j}{7},\ z_1,\ 0,\ 0\big) : j = 0,\dots,6\Big\},$$
$$L_4 = \Big\{\big(0,0,0,\cos\tfrac{k\pi}{4},\ \sin\tfrac{k\pi}{4}\big) : k = 0,1,2,3\Big\}, \qquad L_{12} = L_8 \cup L_4.$$
For a nonempty compact $C \subset S^4$ let
$$p(C) = \mu\{Q \in \mathrm{SO}(5) : \text{for every } \ell \in L_{12} \text{ there is } u \in C \text{ with } \langle Q\ell, u\rangle = 0\}.$$

**Theorem 1.** *Let $W \subset \mathbb{R}^5$ be a convex body of constant width. Then the set of $Q \in \mathrm{SO}(5)$ such that the $12$ lines $\{Q\ell : \ell \in L_{12}\}$ X-ray every boundary point of $W$ has positive Haar measure. Consequently $5 \le X(W) \le 12$ and $I(W) \le 24$ (the $24$ directions $\pm Q\ell$ illuminate $W$), and $c(W) \le 24$.*

The bound $c(W) \le 24$ follows from $I(W) \le 24$ by Boltyanski's equivalence; the Lean development also proves it directly from the $24$ illuminating directions.

**Theorem 2.** *Let $d \ge 4$ and let $C \subset S^{d-1}$ be nonempty, compact and spherically convex, with $\langle u, v\rangle \ge 1/2$ for all $u, v \in C$. Let $s = \sin^2 r$, where $r$ is the radius of a smallest spherical cap containing $C$.*

1. *If $C$ lies in a hyperplane through the origin, then $s \le \frac{d-2}{2(d-1)}$.*
2. *In all cases $s \le \frac{d-1}{2d}$. If $\frac{d-2}{2(d-1)} < s \le \frac{d-1}{2d}$, then*
$$2\tilde\sigma_{d-1}(C) \ \ge\ 2V^{(d)}(s) := \frac{2\,d^{d/2}}{(d-1)!\,2^{(d-1)/2}\,\sigma_{d-1}(S^{d-1})}\sqrt{1-s}\,(1-2s)^{(d-2)/2}\sqrt{2(d-1)s-(d-2)}.$$
*For $d = 5$ this reads $2V^{(5)}(s) = \frac{25\sqrt5}{128\pi^2}\sqrt{(1-s)(1-2s)^3(8s-3)}$, which is increasing on $[3/8, 2/5]$.*

The inequality in part 2 is strict, because the proof bounds the gnomonic Jacobian from below by its smallest value on the simplex. The Euclidean simplex bound inside the proof (Step 4 of Section 3.2) is attained by the regular simplex at $s = \frac{d-1}{2d}$.

**Theorem 3.** *Let $s_0 = \min_{u \in S^4}\max_{\ell \in L_{12}}\langle u, \ell\rangle^2$. Then $s_0 \ge 38267/100000 > 3/8$. Every nonempty compact spherically convex $C \subset S^4$ with $\langle u, v\rangle \ge 1/2$ on $C$ and $\sigma_4(C) > 0$ satisfies $p(C) < 2\tilde\sigma_4(C)$.*

**Computational result 4.** *The program `cert/certify_cw5_x12.c`, using only 64- and 128-bit integer arithmetic with outward rounding (scale $2^{30}$), checks:*

1. *$s_0 \ge 0.382673039 \ge 38267/100000$;*
2. *$P(2/5) \le 0.000085457 < 0.000978983 \le 2V^{(5)}(38267/100000)$, where $P(s)$ is the failure probability for a cap defined in Section 3.3 (ratio at most $0.0873$);*
3. *the same comparison on $16$ consecutive subintervals of $[38267/100000, 2/5]$, with worst ratio at most $0.0627$.*

*Two Python programs check the same inequalities with different grids and arithmetic (Section 4.3).*

# 3. Proofs

## 3.1 Proof of Theorem 1 from Theorems 2 and 3

This argument is formalised in Lean 4 as the theorem `constant_width_5d_x12_main` (Section 4.1). That theorem takes as hypotheses the covering claim of Theorem 3 (`hCov`) and the volume inequality of Theorem 3 (`hPosVol`), for an arbitrary family of $12$ unit vectors.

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

# 4. Verification

`bash reproduce.sh` runs five stages: the C99 certifier; a scan for floating-point code and six mutation tests; the standard-library Python verifier with three mutation tests; the Lean build with a scan for forbidden tokens; and a kernel check of the Lean statements and their axioms. On an Apple M5 Max (macOS, Apple clang 21.0.0, Python 3.9.6) the run from a fresh unpacking of the archive took 44 s of wall-clock time, most of it the Lean build. The build prints a `sorry` warning for each of the ten statements of the challenge file, as intended; the solution files have none. The Lean dependencies were linked from a local Mathlib build rather than downloaded. The log is `logs/reproduce.log`.

## 4.1 Lean 4

Lean `v4.33.1` and Mathlib `v4.33.1`. Commands, run in `lean/`:
```
lake build ConstantWidth5dX12Challenge ConstantWidth5dX12Solution
python3 -B scripts/check_clean.py .
```
`ConstantWidth5dX12Challenge.lean` states ten theorems using Mathlib definitions only, each proved by `sorry`. `ConstantWidth5dX12Solution.lean` and `Solution/` prove them. The last stage of `reproduce.sh` loads both files, asserts that each of the ten declarations is a theorem whose kernel type is the same in both, and asserts that each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; any failure raises an error. The scan `check_clean.py` finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the solution files.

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

**What is formal and what is not.** Lean checks the reduction of Theorem 1 to the two hypotheses `hCov` and `hPosVol` for an arbitrary family of $12$ unit vectors, and the listed general lemmas. The explicit family $L_{12}$ does not appear in Lean. That $L_{12}$ satisfies `hCov` and `hPosVol` is Theorem 3, proved on paper with the numerical inequalities of Computational result 4. The following steps are on paper only: the existence of the contact simplex for cones of positive measure (Section 3.2, Step 2), the passage from statements 6–8 to the determinant bound through the spectral theorem (Step 4), the gnomonic volume bound (Step 5), and the reduction to caps, the splitting and the symmetry reduction of Section 3.3. Helper lemmas in `Solution/` are checked by the build but are not part of the audited list of ten statements.

## 4.2 C99 certifier

```
cd cert
clang -O3 -Wall -Wextra -Werror certify_cw5_x12.c -o certify_cw5_x12
./certify_cw5_x12
bash test_mutations.sh
```
The program uses `uint64_t` and `unsigned __int128` with scale $2^{30}$, rounds every bound outward and prints upper bounds rounded up and lower bounds rounded down. At start-up it checks its constants: bounds for $\pi$ by a Machin series, $\sqrt2$, $\sqrt5$, $1600 r_1^2 = 1239$, the minimal polynomial $8c^3 - 4c^2 - 4c + 1$ of $\cos(\pi/7)$, and $\cos^2(\pi/8) = (2+\sqrt2)/4$. It checks that the $4{,}194{,}304$ grid cells and $8{,}192$ subintervals cover their domains exactly. Every conclusion is an assertion that stops the program with a nonzero exit code if it fails. It runs in about 0.01 s on one thread.

| $[s_L, s_U]$ ($\times 10^{-5}$) | upper bound for $P(s_U)$ | lower bound for $2V^{(5)}(s_L)$ | ratio at most |
|---|---:|---:|---:|
| $[38267, 38375]$ | 0.000000001 | 0.000978983 | 0.0001 |
| $[38375, 38483]$ | 0.000000015 | 0.001030332 | 0.0001 |
| $[38483, 38591]$ | 0.000000079 | 0.001075941 | 0.0001 |
| $[38591, 38700]$ | 0.000000257 | 0.001116619 | 0.0003 |
| $[38700, 38808]$ | 0.000000639 | 0.001153304 | 0.0006 |
| $[38808, 38916]$ | 0.000001350 | 0.001185817 | 0.0012 |
| $[38916, 39025]$ | 0.000002560 | 0.001214913 | 0.0022 |
| $[39025, 39133]$ | 0.000004442 | 0.001241146 | 0.0036 |
| $[39133, 39241]$ | 0.000007243 | 0.001264310 | 0.0058 |
| $[39241, 39350]$ | 0.000011287 | 0.001284895 | 0.0088 |
| $[39350, 39458]$ | 0.000016837 | 0.001303259 | 0.0130 |
| $[39458, 39566]$ | 0.000024339 | 0.001319242 | 0.0185 |
| $[39566, 39675]$ | 0.000034421 | 0.001333175 | 0.0259 |
| $[39675, 39783]$ | 0.000047482 | 0.001345298 | 0.0353 |
| $[39783, 39891]$ | 0.000064214 | 0.001355510 | 0.0474 |
| $[39891, 40000]$ | 0.000085457 | 0.001364040 | 0.0627 |

`test_mutations.sh` scans the source (outside comments and strings) and the binary symbols for floating-point types and `libm` functions and finds none. It then makes six changed copies, each of which must fail: wrong $\pi$ bound, wrong $\sqrt5$ bound, $z_1 = 3/5$, an $11$-line configuration with a hexagon, and $2V^{(5)}$ divided by $15$ and by $20$. All six exit with an error at the expected stage.

## 4.3 Python verifiers

`verify/independent_verifier.py` uses only the Python standard library (`fractions.Fraction` and 40-digit `decimal.Decimal` with directed rounding) and shares no code with the C program. On a $256 \times 256$ grid with $1024$ subintervals it confirms $s_0 \ge 0.382246992 \ge 1911/5000$, the single-interval ratio at most $0.1218$ and, on $4$ subintervals, ratio at most $0.0873$. It checks the exact identities above, the block determinant identity on rational simplices for $k = 3, 4, 5$, and that the Euclidean simplex bound of Step 4 is attained by the regular simplex at $s = \frac{d-1}{2d}$ for $d = 3,\dots,8$. Three mutations are rejected. It also prints a floating-point check, not part of the proof, that the unrotated $L_{12}$ X-rays the six vertices of a regular simplex in $\mathbb{R}^5$.

`verify/second_verifier.py` was written separately by an AI referee and shares no code with the other two programs. It needs `mpmath` and `numpy`. It uses 50-digit interval arithmetic (`mpmath.iv`) on a $300 \times 300$ grid with $1500$ subintervals and confirms $s_0 \ge 0.382300393 \ge 3823/10000$, single-interval ratio at most $0.1133$ and worst ratio at most $0.0803$ on $8$ subintervals; four mutations are rejected. Its other checks are floating-point and only numerical: the symmetry of $\max_{\ell \in L_8}|\langle w, \ell\rangle|$ over all $28$ fundamental regions; a Monte Carlo estimate with $2\cdot10^6$ points directly on $S^4$, without the splitting or the symmetry reduction, giving $\min_u\max_\ell\langle u,\ell\rangle^2 \approx 0.3856$ on the sample and $P(2/5) \approx 0.000071 \pm 0.000006$; tests of the bounds of Theorem 2 on $290$ random simplices in dimensions $4$ to $6$; and a numerical integral showing that on the regular contact simplex at $s = 2/5$ the true value of $2\tilde\sigma_4$ is about $2.80$ times $2V^{(5)}(2/5)$. It ran in 4.3 s; its log is `logs/second_verifier.log`.

## 4.4 What the code does not check

No program checks the paper steps of Sections 3.2–3.3, and nothing links the outputs of the certifiers to the Lean hypotheses `hCov` and `hPosVol` mechanically; the link is by hand. The formula $s_0 = (1/c_1^2 + 1/c_2^2)^{-1}$ and the three lower bounds on the fundamental region are used by the programs but proved on paper.

# 5. Scope and limits

- The main theorem is not machine-checked as a whole: Lean proves it from `hCov` and `hPosVol`, which are established on paper and by computation (Section 4.1).
- Steps proved on paper only: listed in Section 4.1. Specialists in convex geometry have not reviewed them.
- Boltyanski (1960) and Schramm (1988) were not read in full; Boltyanski's theorem is cited as in Bezdek and Khan [2].
- The bounds are not known to be sharp. The only lower bound we have is $X(W) \ge 5$, which holds for every convex body in $\mathbb{R}^5$.
- An AI referee (a separate model instance, not a human reviewer) read the argument and the code, reran the programs and wrote the second verifier. Two errors it found were corrected before this version: an incorrect claim of equality in Theorem 2, and output rounding that printed some upper bounds rounded down (the comparisons inside the programs were not affected).
- All code was written for this work. It depends on Lean 4 and Mathlib (Apache 2.0), the Python standard library, `mpmath` and `numpy` (second verifier only), and a C compiler.

# 6. AI disclosure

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
