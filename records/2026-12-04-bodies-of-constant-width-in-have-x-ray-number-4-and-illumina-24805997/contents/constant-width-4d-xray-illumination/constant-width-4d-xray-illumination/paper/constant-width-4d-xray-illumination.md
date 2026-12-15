---
title: "Every four-dimensional convex body of constant width has X-ray number four and illumination number at most eight (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · doi:10.5281/zenodo.24805997 · Preprint, not peer reviewed"
---

# Abstract

We prove that every compact convex body $W \subset \mathbb{R}^4$ of constant width has exact X-ray number $X(W) = 4$, illumination number $I(W) \le 8$, and Hadwiger covering number $c(W) \le 8$. Moreover, a set of strictly positive $\mathrm{SO}(4)$-Haar measure of orthonormal frames $\{Q e_1, Q e_2, Q e_3, Q e_4\}$ simultaneously X-rays $W$ along four pairwise orthogonal lines and illuminates $W$ via the eight signed directions $\{\pm Q e_1, \pm Q e_2, \pm Q e_3, \pm Q e_4\}$. The strongest published bounds previously known in dimension $4$ were $X(W) \le 6$ and $I(W) \le 12$, proved by Bezdek and Kiss (2009).

The proof averages over $\mathrm{SO}(4)$ via Haar measure, combining the antipodal smoothness half-sphere volume bound $\sum_{x \in \mathcal{V}_+(W)} \tilde{\sigma}_3(N_W(x)) \le 1/2$ with a sharp spherical Jung spectral analysis of positive-volume normal cones $C \subset S^3$ of diameter at most $\pi/3$. The proof has three kinds of parts. (i) Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) checks $11$ statements: the lower bound $X(W) \ge 4$, the constant-width geometry, existence and uniqueness of Haar measure on $\mathrm{SO}(4)$, the zero-volume trace bound $s \ge 1/3$, the Jung spectral theorem, the small-cap kill, the symmetric conic-slab kill, the contact predicate for every convex combination of contact directions, and the global reduction. The Lean form of the global reduction takes Theorem 2 and Proposition 3.3 below as hypotheses, so the main theorem itself is not machine-checked. (ii) Proposition 3.3 ($\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$), the equality case of the trace bound, the gnomonic volume lower bounds, the asymmetric conic-slab bound and the range $s \in [1/4, 265/1000]$ are proved on paper (the range $s < 1/4$ is the Lean small-cap kill). (iii) The range $s \in [265/1000, 3/8]$ is certified by three pure-integer C99 interval programs (`certify_thin.c`, `certify_slab.c`, `certify_sep2.c`) that contain no floating-point types and link without `-lm`. Preprint, not peer reviewed.

# 1. Introduction and prior work

A compact convex body $K \subset \mathbb{R}^n$ with nonempty interior is *illuminated* by a nonzero direction $v \in \mathbb{R}^n \smallsetminus \{0\}$ at a boundary point $x \in \partial K$ if the open ray $\{x + t v : t > 0\}$ meets $\operatorname{int}(K)$, and *X-rayed* along the line direction $v$ at $x$ if the line $\{x + t v : t \in \mathbb{R}\}$ meets $\operatorname{int}(K)$. The illumination number $I(K)$ (respectively, the X-ray number $X(K)$) is the minimum cardinality of a set of nonzero directions illuminating (respectively, X-raying) every boundary point of $K$. By Boltyanski's theorem, $I(K)$ equals the Hadwiger covering number $c(K)$, the minimum number of smaller positive homothets of $K$ whose union covers $K$. Every compact convex body in $\mathbb{R}^n$ satisfies the elementary bounds
$$n \le X(K) \le I(K) \le 2 X(K)$$
(see Bezdek and Kiss, arXiv:0903.4830v1, Section 1).

For convex bodies of constant width $W \subset \mathbb{R}^n$:

- **Asymptotic upper bound.** Schramm (1988) proved $I(W) < 5 n \sqrt{n} (4 + \ln n) (3/2)^{n/2}$ for all $n \ge 3$ (cited as in Bezdek and Kiss, arXiv:0903.4830v1, Section 3).
- **Dimension $3$.** Every three-dimensional body of constant width is almost smooth, yielding $X(W) = 3$ and $I(W) \le 6$ (Bezdek and Kiss, arXiv:0903.4830v1, Theorem 2.3 and Section 3). Pullagurla (2026) gave a computer-assisted proof of $I(W) \le 4$ (doi:10.5281/zenodo.24763919).
- **Dimension $4$ (strongest prior bound).** Bezdek and Kiss (2009; arXiv:0903.4830v1, Theorem 3.2 and Corollary 3.3) proved $X(W) \le 6$ and $I(W) \le 12$ for every convex body of constant width $W \subset \mathbb{R}^4$, using two totally orthogonal regular hexagons in $S^3$ whose covering radius equals the spherical Jung complement $\arccos\sqrt{3/8}$. The survey of Bezdek and Khan records $4 \le X(W) \le 6$ and $5 \le I(W) \le 12$ in $\mathbb{R}^4$ (arXiv:1602.06040v2, Theorem 3.6 and Corollary 3.7).
- **Dimensions $5 \le n \le 15$.** Bondarenko, Prymak, and Radchenko (2022; arXiv:2011.06398v3, Theorem 1) improved the constant-width illumination and X-ray bounds for $5 \le n \le 15$ (for example, $I(W) \le 30$ and $X(W) \le 15$ for $n = 5$), leaving dimension $n = 4$ unchanged at $X(W) \le 6$ and $I(W) \le 12$.

Our Haar-averaging framework extends the probabilistic normal-cone averaging method used in dimension $3$ (doi:10.5281/zenodo.24763919) to $\mathrm{SO}(4)$ with the four orthogonal coordinate axes $\{Q e_1, Q e_2, Q e_3, Q e_4\}$, replacing worst-case spherical covering radii with pointwise comparison between the failure probability $p_8(N_W(x))$ and twice the normalized spherical volume $2\tilde{\sigma}_3(N_W(x))$.

**Prior-work search.** We found no earlier proof of $X(W) = 4$ or $I(W) \le 8$ for four-dimensional bodies of constant width (searched arXiv, OpenAlex and Semantic Scholar including the works citing Bezdek and Kiss 2009 and Bondarenko, Prymak, and Radchenko 2022, Zenodo, and the web on 3 and 4 December 2026); this is not a claim of priority.

# 2. Results

Let $\mu_{\mathrm{SO}(4)}$ denote the unique left-invariant Borel probability Haar measure on $\mathrm{SO}(4)$, let $\sigma_3$ denote the standard $3$-dimensional surface measure on $S^3 \subset \mathbb{R}^4$ with total mass $\sigma_3(S^3) = 2\pi^2$, and let $\tilde{\sigma}_3 = \sigma_3 / (2\pi^2)$ be the normalized spherical probability measure on $S^3$. For any nonempty compact set $C \subset S^3$, define its orthogonal-frame X-ray failure probability
$$p_8(C) := \mu_{\mathrm{SO}(4)}\!\Big(\big\{Q \in \mathrm{SO}(4) : \forall j \in \{1, 2, 3, 4\},\; (Q e_j)^\perp \cap C \neq \emptyset\big\}\Big).$$

**Theorem 1 (Main theorem).** *Let $W \subset \mathbb{R}^4$ be any compact convex body of constant width $d > 0$. Then:*
1. *The set of rotations $Q \in \mathrm{SO}(4)$ whose four orthogonal coordinate axes $\{Q e_1, Q e_2, Q e_3, Q e_4\}$ X-ray every boundary point of $W$ has strictly positive Haar measure.*
2. *The X-ray number of $W$ is exactly $X(W) = 4$ (four orthogonal lines X-ray $W$, and no three lines in $\mathbb{R}^4$ X-ray $W$).*
3. *The illumination number satisfies $I(W) \le 8$ (attained by the eight orthogonal signed directions $\{\pm Q e_j\}_{j=1}^4$).*
4. *The Hadwiger covering number satisfies $c(W) \le 8$ (there exist $r \in (0, 1)$ and translates $v_1, \dots, v_8 \in \mathbb{R}^4$ such that $W \subseteq \bigcup_{i=1}^8 (r W + v_i)$).*

This improves the published four-dimensional upper bounds of Bezdek and Kiss (2009; arXiv:0903.4830v1, Theorem 3.2 and Corollary 3.3) from $X(W) \le 6$ to the exact value $X(W) = 4$ (a reduction of $2$) and from $I(W) \le 12$ to $I(W) \le 8$ (a reduction of $4$).

**Theorem 2 (Key spherical-cone inequality).** *For every nonempty compact spherically convex set $C \subset S^3$ satisfying $\langle u, v \rangle \ge 1/2$ for all $u, v \in C$ and $\sigma_3(C) > 0$,*
$$p_8(C) < 2\tilde{\sigma}_3(C).$$

**Computational result 3 (Pure-integer C99 certification on $s \in [265/1000, 3/8]$).** *Three standalone pure-integer C99 programs (`certify_thin.c`, `certify_slab.c`, `certify_sep2.c`), compiled with `-O3 -Wall -Wextra -Werror` and no `-lm`, certify in exact outward-rounded fixed-point arithmetic (scale $Q = 2^{30}$, exact `unsigned __int128` volume and area conservation) that $p_8(C) < 2\tilde{\sigma}_3(C)$ holds for every positive-volume compact spherically convex $C \subset S^3$ of diameter at most $\pi/3$ whose minimal enclosing spherical cap has squared sin-radius $s = \sin^2 r \in [265/1000, 3/8]$.*

# 3. Proofs

## 3.1 Reduction to $p_8(C) < 2\tilde{\sigma}_3(C)$ and $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$

The steps in this subsection are formalized in Lean 4 (`lean/ConstantWidth4dX4Challenge.lean`, proved in `lean/ConstantWidth4dX4Solution.lean` and `lean/Solution/`). The Lean theorem `constant_width_4d_flyspeck_main` derives Theorem 1 from two hypotheses, `hPosVol` (Theorem 2) and `hZeroVol` (Proposition 3.3); these two hypotheses are proved in Sections 3.2–3.5, on paper and by the C99 certifiers, not in Lean.

1. **Lower bound $X(W) \ge 4$ (`constant_width_4d_lower_bound_xray`).** Given any three directions $d_1, d_2, d_3 \in \mathbb{R}^4$, their linear span is contained in a $3$-dimensional hyperplane $v^\perp$ for some nonzero $v \in \mathbb{R}^4$. Compactness of $W$ yields a boundary point $x \in \partial W$ maximizing $\langle v, \cdot \rangle$ on $W$. Every line $x + t d_i$ lies in the supporting hyperplane $\{y : \langle v, y \rangle = \langle v, x \rangle\}$, which is disjoint from $\operatorname{int}(W)$. Hence no three directions X-ray $W$.

2. **Constant-width geometry (`constant_width_4d_stage1_geometry`).** Rescaling $W$ to constant width $d = 2$:
   - $W$ has nonempty interior and $\operatorname{diam}(W) \le 2$.
   - For every $x \in \partial W$ and unit outward normal $u \in N_W(x) := \{u \in S^3 : \forall z \in W,\; \langle u, z \rangle \le \langle u, x \rangle\}$, the antipodal point $y = x - 2u$ lies in $\partial W$ and satisfies $-u \in N_W(y)$.
   - $W$ is strictly convex: every $u \in S^3$ determines a unique support point $g(u) \in \partial W$ with $u \in N_W(g(u))$. Consequently, the normal cones $\{N_W(x)\}_{x \in \partial W}$ are pairwise disjoint compact spherically convex subsets of $S^3$.
   - For any $x \in \partial W$ and $u_1, u_2 \in N_W(x)$, the antipodal points $x - 2 u_1, x - 2 u_2 \in W$ satisfy $\|2 u_1 - 2 u_2\| \le \operatorname{diam}(W) \le 2$, so $\langle u_1, u_2 \rangle \ge 1/2$, i.e., $\operatorname{diam}_{S^3}(N_W(x)) \le \pi/3$.

3. **Antipodal smoothness half-sphere volume bound (`constant_width_4d_flyspeck_main`).** Let $\mathcal{V}_+(W) := \{x \in \partial W : \sigma_3(N_W(x)) > 0\}$. Since the sets $\{N_W(x)\}_{x \in \mathcal{V}_+(W)}$ are pairwise disjoint measurable subsets of $S^3$ of positive measure, $\mathcal{V}_+(W)$ is countable. Moreover, for any $x \in \mathcal{V}_+(W)$ and any $u \in N_W(x)$, the antipodal point $y = x - 2u$ cannot lie in $\mathcal{V}_+(W)$: if $v \in N_W(y)$ is any outward normal at $y$, then for every $u' \in N_W(x)$ we have $x - 2 u' \in W$, so $\langle v, (x - 2 u') - (x - 2u) \rangle \le 0$, i.e., $\langle v, u - u' \rangle \le 0$ for all $u' \in N_W(x)$. Because $N_W(x)$ has positive $3$-volume in $S^3$, it contains a nonempty open ball in $S^3$; choosing $u$ in the interior of $N_W(x)$ forces $v = -u$, so $N_W(y) = \{-u\}$ has $\sigma_3$-measure $0$. Consequently, for $x, x' \in \mathcal{V}_+(W)$, $N_W(x)$ contains no point $-u'$ with $u'$ in the interior of $N_W(x')$ (otherwise $x = g(-u') = x' - 2u'$ would have a singleton normal cone), so $N_W(x) \cap (-N_W(x'))$ lies in the boundary of $-N_W(x')$, a set of $\sigma_3$-measure $0$. Hence the sets $\{N_W(x)\}_{x \in \mathcal{V}_+(W)}$ and $\{-N_W(x)\}_{x \in \mathcal{V}_+(W)}$ are pairwise disjoint up to sets of measure $0$ in $S^3$, giving
   $$\sum_{x \in \mathcal{V}_+(W)} \tilde{\sigma}_3(N_W(x)) \le \frac{1}{2}.$$

4. **Haar averaging (`constant_width_4d_so4_haar_exists_unique`, `constant_width_4d_flyspeck_main`).** A line along $Q e_j$ fails to X-ray $x \in \partial W$ if and only if $Q e_j$ lies in a supporting hyperplane at $x$, i.e., $(Q e_j)^\perp \cap N_W(x) \neq \emptyset$. Therefore, the bad rotation set $B(W) := \{Q \in \mathrm{SO}(4) : \{Q e_j\} \text{ fails to X-ray } W\}$ decomposes as
   $$B(W) = B_0(W) \cup \bigcup_{x \in \mathcal{V}_+(W)} B(N_W(x)),$$
   where $B(C) := \{Q \in \mathrm{SO}(4) : \forall j,\; (Q e_j)^\perp \cap C \neq \emptyset\}$ and $B_0(W) := \bigcup_{x \in \partial W \smallsetminus \mathcal{V}_+(W)} B(N_W(x))$. If $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$ and Theorem 2 holds, then by countable subadditivity,
   $$\mu_{\mathrm{SO}(4)}(B(W)) \le \sum_{x \in \mathcal{V}_+(W)} p_8(N_W(x)) < \sum_{x \in \mathcal{V}_+(W)} 2\tilde{\sigma}_3(N_W(x)) \le 1$$
   whenever $\mathcal{V}_+(W) \neq \emptyset$ (and $\mu_{\mathrm{SO}(4)}(B(W)) = 0 < 1$ when $\mathcal{V}_+(W) = \emptyset$). Thus $\mu_{\mathrm{SO}(4)}(\mathrm{SO}(4) \smallsetminus B(W)) > 0$. Any $Q \notin B(W)$ gives four orthogonal lines X-raying $W$, eight signed directions $\{\pm Q e_j\}$ illuminating $W$, and (by compactness of $\partial W$ and openness of illumination, proved directly in Lean) eight uniform smaller homothets covering $W$.

## 3.2 Zero-volume normal-cone bad set $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$ (paper proof)

We prove $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$ unconditionally for every compact convex body $W \subset \mathbb{R}^4$ of constant width $d > 0$ (rescaled to $d = 2$).

**Lemma 3.1 (Lipschitz continuity of the inverse Gauss map).** *The map $g : S^3 \to \partial W$ sending each unit normal $u \in S^3$ to its unique support point $x = g(u) \in \partial W$ satisfies $\|g(u_1) - g(u_2)\| \le 2 \|u_1 - u_2\|$ for all $u_1, u_2 \in S^3$.*

*Proof.* Let $x_i = g(u_i)$ and $y_i = x_i - 2 u_i \in W$ ($i = 1, 2$). Since $\operatorname{diam}(W) \le 2$, we have $\|x_2 - y_1\|^2 \le 4$ and $\|x_1 - y_2\|^2 \le 4$. Expanding $\|x_2 - x_1 + 2 u_1\|^2 \le 4$ gives $\|x_2 - x_1\|^2 + 4 \langle u_1, x_2 - x_1 \rangle \le 0$, and symmetrically $\|x_1 - x_2\|^2 + 4 \langle u_2, x_1 - x_2 \rangle \le 0$. Adding the two inequalities yields $2 \|x_1 - x_2\|^2 \le 4 \langle u_1 - u_2, x_1 - x_2 \rangle \le 4 \|u_1 - u_2\| \|x_1 - x_2\|$. $\square$

**Lemma 3.2 (Exact algebraic characterization of $B_0(W)$).** *Suppose $x \in \partial W$ has $\sigma_3(N_W(x)) = 0$ and $Q \in B(N_W(x))$. Then there exist distinct indices $a, b \in \{1, 2, 3, 4\}$, signs $\epsilon_a, \epsilon_b \in \{\pm 1\}$, and a unit vector $p_3 \in \{Q e_a, Q e_b\}^\perp \cap S^3$ such that the three unit vectors*
$$v_3 := \frac{\epsilon_a Q e_a + \epsilon_b Q e_b}{\sqrt{2}}, \qquad v_1 := \frac{\epsilon_b Q e_b + p_3}{\sqrt{2}}, \qquad v_2 := \frac{\epsilon_a Q e_a + p_3}{\sqrt{2}}$$
*all belong to $N_W(x)$.*

*Proof.* If $N_W(x)$ is a single point $u$, then $Q \in B(N_W(x))$ requires $u \perp Q e_j$ for all $j$, which is impossible; so $N_W(x)$ has at least two points. Since $N_W(x) \subset S^3$ is compact, nonempty, spherically convex, and has $\sigma_3(N_W(x)) = 0$, the closed convex cone generated by $N_W(x)$ has empty interior in $\mathbb{R}^4$, so $N_W(x) \subset n_x^\perp \cap S^3 \cong S^2$ for some $n_x \in S^3$. By the $2$-dimensional spherical Jung theorem (proven identically to Lemma 3.4 below inside the $3$-dimensional space $n_x^\perp$), because $\langle u, v \rangle \ge 1/2$ on $N_W(x)$, there exists $c_x \in n_x^\perp \cap S^3$ and $s_x \in [0, 1/3]$ such that $N_W(x) \subseteq \{u \in n_x^\perp \cap S^3 : \langle c_x, u \rangle \ge \sqrt{1 - s_x}\}$.

Since $N_W(x)$ has at least two points, $s_x > 0$, and the Lean-verified trace bound (`constant_width_4d_zero_volume_trace_bound`) shows that $Q \in B(N_W(x))$ forces $s_x \ge 1/3$, hence $s_x = 1/3$ exactly. Writing $q_j := Q e_j$, $\alpha_j := \langle q_j, c_x \rangle$, $\beta_j := \langle q_j, n_x \rangle$, and $w_j$ for the orthogonal projection of $q_j$ onto the $2$-plane $P_x := \{c_x, n_x\}^\perp$, the per-coordinate inequality $\alpha_j^2 \le \frac{1}{3}(1 - \beta_j^2)$ holds for every $j$ (this is the internal Lean lemma `inner_cap_plane_sq_le`, which is not part of the audited statement list; the equality-case analysis below is on paper), with sum $1 = \sum \alpha_j^2 \le \frac{1}{3}(4 - \sum \beta_j^2) = 1$. Hence equality holds for every $j$:
1. $\alpha_j^2 = \frac{1}{3}(1 - \beta_j^2)$ and $\|w_j\|^2 = 1 - \alpha_j^2 - \beta_j^2 = 2\alpha_j^2$. Let $J_+ := \{j \in \{1, 2, 3, 4\} : \alpha_j \neq 0\}$. Since $\alpha_j = 0$ implies $\beta_j^2 = 1$ and $\sum_{j=1}^4 \beta_j^2 = 1$, at most one index has $\alpha_j = 0$ (for which $w_j = 0$ and $q_j = \pm n_x$), so $|J_+| \in \{3, 4\}$.
2. For every $j \in J_+$, every $u_j \in N_W(x) \cap q_j^\perp$ satisfies $\langle c_x, u_j \rangle = \sqrt{2/3}$ (otherwise $0 = \langle q_j, u_j \rangle = \alpha_j \langle c_x, u_j \rangle + \langle w_j, u_j \rangle$ with $\|w_j\| = \sqrt{2}|\alpha_j| > 0$ would force $\alpha_j^2 < \frac{1}{3}(1 - \beta_j^2)$), so $u_j = \sqrt{2/3}\, c_x + \sqrt{1/3}\, t(u_j)$ for a unit vector $t(u_j) \in P_x$.
3. Because $s_x = 1/3$ is minimal, the contact set $T_x := \{t \in P_x \cap S^3 : \sqrt{2/3}\, c_x + \sqrt{1/3}\, t \in N_W(x)\}$ has $0 \in \operatorname{conv}(T_x)$ and pairwise inner products $\langle t, t' \rangle \ge -1/2$ (since $\langle u, u' \rangle = \frac{2}{3} + \frac{1}{3}\langle t, t' \rangle \ge \frac{1}{2}$). On the unit circle $P_x \cap S^3$, the angular separation between any two points of $T_x$ is at most $2\pi/3$, while $0 \in \operatorname{conv}(T_x)$ requires no open semicircle to be empty. The unique such configuration is a regular equilateral triple $T_x = \{t_1, t_2, t_3\}$ separated by $2\pi/3$, corresponding to three vertices $v_k = \sqrt{2/3}\, c_x + \sqrt{1/3}\, t_k \in N_W(x)$ ($k = 1, 2, 3$).
4. For each $j \in J_+$, choosing $u_j = v_{i(j)} \in N_W(x) \cap q_j^\perp$ gives $0 = \langle q_j, v_{i(j)} \rangle = \sqrt{2/3}\,\alpha_j + \sqrt{1/3}\,\langle w_j, t_{i(j)} \rangle$, forcing $\langle w_j, t_{i(j)} \rangle = -\sqrt{2}\,\alpha_j = \pm \|w_j\|$, hence $w_j = -\sqrt{2}\,\alpha_j t_{i(j)}$.

Since $\{q_1, q_2, q_3, q_4\}$ is an orthonormal basis of $\mathbb{R}^4$ and $w_j = 0$ for $j \notin J_+$, the projections $w_j$ onto $P_x$ satisfy the frame identity
$$I_{P_x} = \sum_{j=1}^4 w_j w_j^T = \sum_{j \in J_+} w_j w_j^T = \sum_{k=1}^3 \Big(2 \sum_{j \in S_k} \alpha_j^2\Big) t_k t_k^T,$$
where $S_1, S_2, S_3$ partition $J_+$ according to $i(j) \in \{1, 2, 3\}$. Because the rank-one matrices $t_1 t_1^T, t_2 t_2^T, t_3 t_3^T$ form a linear basis of $\operatorname{Sym}^2(P_x)$ with unique identity decomposition $\frac{2}{3}(t_1 t_1^T + t_2 t_2^T + t_3 t_3^T) = I_{P_x}$, we obtain $\sum_{j \in S_k} \alpha_j^2 = 1/3$ for each $k = 1, 2, 3$. In particular, every $S_k$ is nonempty. Partitioning $|J_+| \in \{3, 4\}$ into three positive integers yields either $1 + 1 + 1$ or $1 + 1 + 2$; in both cases at least two of $S_1, S_2, S_3$ are singletons. Relabeling $\{v_1, v_2, v_3\}$ so that $S_1 = \{a\}$ and $S_2 = \{b\}$ are singletons yields $\alpha_a^2 = \alpha_b^2 = 1/3$, hence $\beta_a = \beta_b = 0$. Setting $\epsilon_a = \operatorname{sgn}(\alpha_a)$ and $\epsilon_b = \operatorname{sgn}(\alpha_b)$ gives
$$\epsilon_a q_a = \frac{1}{\sqrt{3}}(c_x - \sqrt{2}\, t_1) = \frac{v_2 + v_3 - v_1}{\sqrt{2}} =: p_1, \qquad \epsilon_b q_b = \frac{1}{\sqrt{3}}(c_x - \sqrt{2}\, t_2) = \frac{v_1 + v_3 - v_2}{\sqrt{2}} =: p_2.$$
Defining $p_3 := \frac{v_1 + v_2 - v_3}{\sqrt{2}}$, direct inner-product calculation using $\langle v_i, v_j \rangle = 1/2$ ($i \neq j$) shows that $\{p_1, p_2, p_3\}$ are pairwise orthogonal unit vectors, so $p_3 \in \{q_a, q_b\}^\perp \cap S^3$, and $v_3 = (p_1 + p_2)/\sqrt{2}$, $v_1 = (p_2 + p_3)/\sqrt{2}$, $v_2 = (p_1 + p_3)/\sqrt{2}$. $\square$

**Proposition 3.3.** *$\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$.*

*Proof.* For each of the $48$ tuples $(a, b, \epsilon_a, \epsilon_b)$ ($a \neq b \in \{1, 2, 3, 4\}$, $\epsilon_a, \epsilon_b \in \{\pm 1\}$), define the continuous map $\Phi : \mathrm{SO}(4) \to V_2(\mathbb{R}^4)$ into the Stiefel manifold of orthonormal pairs in $\mathbb{R}^4$ by
$$u(Q) := \frac{\epsilon_a Q e_a + \epsilon_b Q e_b}{\sqrt{2}}, \qquad w(Q) := \frac{\epsilon_a Q e_a - \epsilon_b Q e_b}{\sqrt{2}}.$$
Let $K_{a,b,\epsilon_a,\epsilon_b}$ be the set of $Q \in \mathrm{SO}(4)$ for which there exist $x \in \partial W$ and $p_3 \in \{Q e_a, Q e_b\}^\perp \cap S^3$ with $\{u(Q), (\epsilon_b Q e_b + p_3)/\sqrt{2}, (\epsilon_a Q e_a + p_3)/\sqrt{2}\} \subset N_W(x)$. Since $\partial W$, $S^3$, and the graph $\{(x, v) \in \partial W \times S^3 : v \in N_W(x)\}$ are compact, $K_{a,b,\epsilon_a,\epsilon_b}$ is compact (hence Borel) in $\mathrm{SO}(4)$. Moreover, because $g : S^3 \to \partial W$ is continuous (Lemma 3.1) and $x \mapsto N_W(x)$ has closed graph, the map $u \mapsto \sigma_3(N_W(g(u)))$ is upper semicontinuous (if $u_k \to u$, the closed graph and compactness of $S^3$ give, for every open $U \supseteq N_W(g(u))$, $N_W(g(u_k)) \subseteq U$ for all large $k$; outer regularity of $\sigma_3$ then gives $\limsup_k \sigma_3(N_W(g(u_k))) \le \sigma_3(N_W(g(u)))$), so $Z := \{u \in S^3 : \sigma_3(N_W(g(u))) = 0\}$ is a $G_\delta$ (Borel) subset of $S^3$. Thus
$$F_{a,b,\epsilon_a,\epsilon_b} := K_{a,b,\epsilon_a,\epsilon_b} \cap \{Q \in \mathrm{SO}(4) : u(Q) \in Z\}$$
is Borel, and Lemma 3.2 yields $B_0(W) \subseteq \bigcup_{a \neq b, \epsilon_a, \epsilon_b} F_{a,b,\epsilon_a,\epsilon_b}$.

Now define $\tilde{F}_{a,b,\epsilon_a,\epsilon_b} := \Phi(K_{a,b,\epsilon_a,\epsilon_b}) \cap \{(u, w) \in V_2(\mathbb{R}^4) : u \in Z\}$. Because $K_{a,b,\epsilon_a,\epsilon_b}$ is compact and $\Phi$ is continuous, $\Phi(K_{a,b,\epsilon_a,\epsilon_b})$ is compact in $V_2(\mathbb{R}^4)$, so $\tilde{F}_{a,b,\epsilon_a,\epsilon_b}$ is a Borel subset of $V_2(\mathbb{R}^4)$ satisfying $F_{a,b,\epsilon_a,\epsilon_b} \subseteq \Phi^{-1}(\tilde{F}_{a,b,\epsilon_a,\epsilon_b})$. For every $(u, w) \in \tilde{F}_{a,b,\epsilon_a,\epsilon_b}$, choosing $Q \in K_{a,b,\epsilon_a,\epsilon_b}$ with $\Phi(Q) = (u, w)$, strict convexity forces $x = g(u)$, and $v_2 - v_1 = w \in \operatorname{span}(N_W(g(u)))$, which is a proper linear subspace of $\mathbb{R}^4$ (contained in some hyperplane $n_{g(u)}^\perp$) because $u \in Z$. By left $\mathrm{SO}(4)$-invariance of $\mu_{\mathrm{SO}(4)}$, the pushforward $\Phi_* \mu_{\mathrm{SO}(4)}$ is the uniform probability measure on $V_2(\mathbb{R}^4)$: $u \sim \tilde{\sigma}_3$ on $S^3$, and conditionally on $u$, $w$ is uniform on the $2$-sphere $u^\perp \cap S^3$. For every fixed $u \in Z$, the intersection $n_{g(u)}^\perp \cap u^\perp \cap S^3$ is a great circle of $2$-dimensional measure $0$ in $u^\perp \cap S^3$. Applying Tonelli's theorem to the Borel set $\tilde{F}_{a,b,\epsilon_a,\epsilon_b} \subset V_2(\mathbb{R}^4)$ gives $\mu_{\mathrm{SO}(4)}(F_{a,b,\epsilon_a,\epsilon_b}) \le (\Phi_* \mu_{\mathrm{SO}(4)})(\tilde{F}_{a,b,\epsilon_a,\epsilon_b}) = 0$, and summing over the $48$ tuples yields $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$. $\square$

## 3.3 Spherical Jung reduction and spectral bounds on $S^3$

Let $C \subset S^3$ be compact, nonempty, spherically convex, with $\sigma_3(C) > 0$ and $\langle u, v \rangle \ge 1/2$ for all $u, v \in C$.

**Lemma 3.4 (Spherical Jung contacts in $S^3$).** *There exist a center $c \in S^3$ and minimal spherical circumradius $r = \arcsin\sqrt{s}$ with $s \in (0, 3/8]$ such that $C \subseteq \operatorname{Cap}(c, r) := \{u \in S^3 : \langle c, u \rangle \ge \sqrt{1 - s}\}$. Moreover, there exist at most $4$ contact points $v_i = \sqrt{1-s}\, c + \sqrt{s}\, t_i \in C$ ($t_i \in S^2_c := c^\perp \cap S^3$) and barycentric weights $w_i \ge 0$ ($\sum_{i=1}^4 w_i = 1$) such that $\sum_{i=1}^4 w_i t_i = 0$ and $\langle t_i, t_j \rangle \ge -\alpha$ for all $i \neq j$ with $w_i, w_j > 0$, where $\alpha := \frac{1}{2s} - 1$.*

*Proof.* Compactness of $C$ and $S^3$ guarantees a maximizer $c \in S^3$ of $\min_{u \in C} \langle c, u \rangle =: \cos r$. Since $\langle u, v \rangle \ge 1/2$ on $C$, taking any $u_0 \in C$ shows $\cos r \ge 1/2 > 0$, so $r \in [0, \pi/3]$. Let $K_{\partial} := \{u \in C : \langle c, u \rangle = \cos r\}$ and let $T_{\partial} := \{\frac{u - (\cos r) c}{\sin r} : u \in K_{\partial}\} \subset S^2_c$ (assuming $r > 0$, as $\sigma_3(C) > 0$). If $0 \notin \operatorname{conv}(T_{\partial})$, the Hahn-Banach separation theorem in $c^\perp \cong \mathbb{R}^3$ produces a unit vector $d \in c^\perp$ with $\langle d, t \rangle > 0$ for all $t \in T_{\partial}$; tilting $c$ to $\frac{c + \varepsilon d}{\sqrt{1 + \varepsilon^2}}$ strictly increases $\min_{u \in C} \langle c, u \rangle$ for small $\varepsilon > 0$, contradicting maximality of $c$. By Carathéodory's theorem in $\mathbb{R}^3$, there exist $m \le 4$ points $t_1, \dots, t_m \in T_{\partial}$ (padded with zero weights to $4$ if $m < 4$) and weights $w_i \ge 0$ with $\sum_{i=1}^4 w_i = 1$ and $\sum_{i=1}^4 w_i t_i = 0$.

For any distinct contacts $v_i, v_j \in K_{\partial}$, $\frac{1}{2} \le \langle v_i, v_j \rangle = (1 - s) + s \langle t_i, t_j \rangle$ gives $\langle t_i, t_j \rangle \ge 1 - \frac{1}{2s} = -\alpha$. Finally, expanding $0 = \|\sum_{i=1}^4 w_i t_i\|^2 = \sum w_i^2 + \sum_{i \neq j} w_i w_j \langle t_i, t_j \rangle \ge \sum w_i^2 - \alpha(1 - \sum w_i^2) = (1 + \alpha)\sum w_i^2 - \alpha$ and applying Cauchy-Schwarz $\sum_{i=1}^4 w_i^2 \ge 1/4$ yields $\alpha \ge \frac{1}{3}$, i.e., $s \le 3/8$. (See Dekster 1995 for general spaces of constant curvature.) $\square$

For $s \in (1/4, 3/8]$, our Lean-verified **Spectral Theorem** (`constant_width_4d_jung_spectral_theorem`) establishes for the contact covariance matrix $W := \sum_{i=1}^4 w_i t_i t_i^T$ on $c^\perp$:
1. Every weight satisfies $w_i \le 1 - 2s$.
2. Every unit vector $x \in c^\perp$ satisfies $\langle x, W x \rangle \le \alpha = \frac{1}{2s} - 1$, so the eigenvalues $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge 0$ of $W$ ($\sum \lambda_k = 1$) satisfy $\lambda_1 \le \alpha$.
3. There exists a separated pair $i \neq j$ with $w_i, w_j > 0$ and $\langle t_i, t_j \rangle \le -1/3$.
4. When all four weights are strictly positive (automatic for $s > 1/3$, where $\lambda_3 \ge 1 - 2\alpha = \frac{3s - 1}{s} > 0$), the contact centroid satisfies $\|\sum_{i=1}^4 t_i\| \le M(s) := \frac{3 - 8s}{1 - 2s}$.

## 3.4 Exact gnomonic volume lower bounds (paper proofs)

Project $C \subset \{u \in S^3 : \langle c, u \rangle \ge \sqrt{1 - s}\}$ into the tangent hyperplane $c^\perp \cong \mathbb{R}^3$ via the gnomonic map $g(u) := \frac{u}{\langle c, u \rangle} - c$. Spherical convexity of $C$ implies Euclidean convexity of $g(C) \subset c^\perp$. The Jacobian of $g^{-1}(y) = \frac{c + y}{\sqrt{1 + \|y\|^2}}$ gives
$$2 \tilde{\sigma}_3(C) = \frac{1}{\pi^2} \int_{g(C)} \frac{dy}{(1 + \|y\|^2)^2}.$$
For any measurable subset $P \subseteq g(C)$ of positive volume, Jensen's inequality applied to the strictly convex function $\phi(r) = (1 + r)^{-2}$ on $[0, \infty)$ yields
$$2 \tilde{\sigma}_3(C) \ge \frac{\operatorname{Vol}_3(P)}{\pi^2 (1 + E_P)^2}, \qquad E_P := \frac{1}{\operatorname{Vol}_3(P)} \int_P \|y\|^2 \, dy.$$
For any $3$-simplex $T_g = \operatorname{conv}(p_1, p_2, p_3, p_4) \subset \mathbb{R}^3$, exact barycentric quadrature gives
$$1 + E_{T_g} = \frac{1}{10} \Big(\sum_{i=1}^4 (1 + \|p_i\|^2) + \sum_{1 \le i < j \le 4} (1 + \langle p_i, p_j \rangle)\Big) = \frac{1}{10} \Big(\sum_{i=1}^4 \frac{1}{\langle c, u_i \rangle^2} + \sum_{1 \le i < j \le 4} \frac{\langle u_i, u_j \rangle}{\langle c, u_i \rangle \langle c, u_j \rangle}\Big),$$
where $p_i = g(u_i)$.

**Lemma 3.5 (Contact face-area lower bound and slab volume coefficient $c_{\mathrm{slab}}(s)$).** *Let $s \in (1/4, 3/8]$ and $\alpha = \frac{1}{2s} - 1$. Among the four triangular faces $F_m = \operatorname{conv}(\{t_r : r \neq m\})$ of $T = \operatorname{conv}(t_1, t_2, t_3, t_4)$ (or the single triangle if $w_4 = 0$), at least one face $F_{m^*}$ has Euclidean area*
$$\operatorname{Area}(F_{m^*}) \ge A_{\mathrm{lb}}(s) := 2\sqrt{p(\alpha)}, \qquad p(\alpha) := \begin{cases} \alpha(1 - \alpha) & \alpha \ge 1/2, \\ \alpha(2 - 3\alpha) & \alpha < 1/2. \end{cases}$$
*Let $n \in S^2_c$ be a unit normal to the plane of $F_{m^*}$, and let $\tilde{h}_+ := \max_{u \in C} \frac{\langle n, u \rangle}{\langle c, u \rangle}$ and $\tilde{h}_- := \max_{u \in C} \frac{-\langle n, u \rangle}{\langle c, u \rangle}$. Then*
$$2\tilde{\sigma}_3(C) \ge c_{\mathrm{slab}}(s) \cdot (\tilde{h}_+ + \tilde{h}_-), \qquad c_{\mathrm{slab}}(s) := \frac{s(1 - s) A_{\mathrm{lb}}(s)}{3 \pi^2 D_{\mathrm{slab}}(s)^2},$$
*where $D_{\mathrm{slab}}(s) := \frac{1}{10}\!\big(7 - 2\sqrt{3}\, s A_{\mathrm{lb}}(s) + \sqrt{9 - 4\sqrt{3}\, s A_{\mathrm{lb}}(s)}\big)$. Moreover, $c_{\mathrm{slab}}(s)$ is strictly increasing on $(1/4, 3/8]$.*

*Proof.* The second elementary symmetric polynomial $e_2(W) = \lambda_1\lambda_2 + \lambda_2\lambda_3 + \lambda_3\lambda_1 = \frac{1}{2}(1 - \sum_{k=1}^3 \lambda_k^2)$ is concave on the polytope $\{0 \le \lambda_k \le \alpha,\, \sum \lambda_k = 1\}$, so it attains its minimum at an extreme point: $(\alpha, 1 - \alpha, 0)$ for $\alpha \ge 1/2$ and $(\alpha, \alpha, 1 - 2\alpha)$ for $\alpha < 1/2$, proving $e_2(W) \ge p(\alpha)$.

Next, compute $e_2(W)$ via Cauchy-Binet on $W = \sum_{i=1}^4 w_i t_i t_i^T$:
$$e_2(W) = \sum_{1 \le i < j \le 4} w_i w_j \|t_i \times t_j\|^2.$$
Let $\mathbf{a}_m$ be the oriented face area vector of $F_m$ ($\|\mathbf{a}_m\| = \operatorname{Area}(F_m)$, $\sum_{m=1}^4 \mathbf{a}_m = 0$; e.g., $\mathbf{a}_4 = \frac{1}{2}(t_2 - t_1) \times (t_3 - t_1)$ and $\mathbf{a}_3 = \frac{1}{2}(t_1 - t_2) \times (t_4 - t_2)$). Substituting $w_3 t_3 + w_4 t_4 = -(w_1 t_1 + w_2 t_2)$ yields the exact identity
$$2(w_3 \mathbf{a}_4 - w_4 \mathbf{a}_3) = (w_3 + w_4)(t_1 \times t_2) + t_2 \times (w_3 t_3 + w_4 t_4) + (w_3 t_3 + w_4 t_4) \times t_1 = (w_1 + w_2 + w_3 + w_4)(t_1 \times t_2) = t_1 \times t_2,$$
and analogously for all six pairs $(i, j)$ (including the degenerate case $w_4 = 0$, where $t_1 \times t_2 = 2 w_3 \mathbf{a}_4$). Squaring and summing with weights $w_i w_j$, and using $-2\sum_{k < l} \langle \mathbf{a}_k, \mathbf{a}_l \rangle = \sum_{m=1}^4 \|\mathbf{a}_m\|^2$ from $\sum \mathbf{a}_m = 0$, the cross terms cancel identically:
$$e_2(W) = 4 \sum_{m=1}^4 \Big[\Big(\prod_{r \neq m} w_r\Big)(1 - w_m) + w_1 w_2 w_3 w_4\Big] \|\mathbf{a}_m\|^2 = 4 \sum_{m=1}^4 \Big(\prod_{r \neq m} w_r\Big) \operatorname{Area}(F_m)^2.$$
By Maclaurin's inequality on $\sum_{r=1}^4 w_r = 1$ ($w_r \ge 0$), $\sum_{m=1}^4 \prod_{r \neq m} w_r \le 4(1/4)^3 = 1/16$, whence $e_2(W) \le \frac{1}{4} \max_m \operatorname{Area}(F_m)^2$ and $\max_m \operatorname{Area}(F_m) \ge 2\sqrt{e_2(W)} \ge A_{\mathrm{lb}}(s)$.

Let $g(F_{m^*}) = \operatorname{conv}(g(v_1), g(v_2), g(v_3)) \subset g(C)$ be the gnomonic image of $F_{m^*}$, which lies in a horizontal plane $\langle n, y \rangle = z_0 \in [-\tilde{h}_-, \tilde{h}_+]$ with area $\frac{s}{1-s} \operatorname{Area}(F_{m^*})$. Choosing $y_\pm = g(u_\pm) \in g(C)$ attaining $\langle n, y_+ \rangle = \tilde{h}_+$ and $\langle n, y_- \rangle = -\tilde{h}_-$, the two pyramids $P_\pm = \operatorname{conv}(g(F_{m^*}), y_\pm) \subset g(C)$ have disjoint interiors and combined volume $\operatorname{Vol}_3(P_+ \cup P_-) = \frac{1}{3} \frac{s}{1-s} \operatorname{Area}(F_{m^*}) (\tilde{h}_+ + \tilde{h}_-)$. For each pyramid $P_\pm$, since $\langle c, v_i \rangle = \sqrt{1-s}$, $\langle c, u_\pm \rangle \ge \sqrt{1-s}$, and $\langle u_\pm, v_i \rangle \ge 1/2 > 0$,
$$1 + E_{P_\pm} \le \frac{1}{10(1-s)}\Big(4 + \sum_{1 \le i < j \le 3} \langle v_i, v_j \rangle + \|v_1 + v_2 + v_3\|\Big).$$
By Weitzenböck's inequality on the Euclidean triangle $(t_1, t_2, t_3)$, $6 - 2\sum_{1 \le i < j \le 3} \langle t_i, t_j \rangle = \sum_{i < j} \|t_i - t_j\|^2 \ge 4\sqrt{3} \operatorname{Area}(F_{m^*})$, so $\sum_{i < j} \langle v_i, v_j \rangle = 3(1-s) + s \sum_{i < j} \langle t_i, t_j \rangle \le 3 - 2\sqrt{3}\, s A_{\mathrm{lb}}(s)$ and $\|v_1 + v_2 + v_3\|^2 = 3 + 2\sum_{i < j} \langle v_i, v_j \rangle \le 9 - 4\sqrt{3}\, s A_{\mathrm{lb}}(s)$. Hence $1 + E_{P_\pm} \le D_{\mathrm{slab}}(s) / (1 - s)$, and Jensen's inequality gives $2\tilde{\sigma}_3(C) \ge c_{\mathrm{slab}}(s)(\tilde{h}_+ + \tilde{h}_-)$. Finally, on $(1/4, 3/8]$, $\alpha(s)$ decreases from $1$ to $1/3$, $p(\alpha)$ decreases in $\alpha$ (so $A_{\mathrm{lb}}(s)$ increases in $s$), $s(1-s)$ increases in $s$, and $D_{\mathrm{slab}}(s)$ decreases in $s A_{\mathrm{lb}}(s)$, so $c_{\mathrm{slab}}(s)$ is strictly increasing in $s$. $\square$

**Lemma 3.6 (Four-contact gnomonic volume lower bound $V_{\mathrm{lb}}^{(4)}(s_0, s_1)$).** *For every $[s_0, s_1] \subset (1/3, 3/8]$ and every $s \in [s_0, s_1]$,*
$$2\tilde{\sigma}_3(C) \ge V_{\mathrm{lb}}^{(4)}(s_0, s_1) := \frac{4(1 - 2 s_1)\sqrt{(1 - s_1)(3 s_0 - 1)}}{3 \pi^2 D_4(s_0, s_1)^2}, \qquad D_4(s_0, s_1) := 1 - \frac{4 s_0}{5} + \frac{s_1 M(s_0)^2}{20}.$$

*Proof.* Partitioning $T = \operatorname{conv}(t_1, t_2, t_3, t_4)$ from the origin $0 = \sum w_i t_i$ shows $|\det(T_{-m})| = 6 w_m \operatorname{Vol}_3(T)$ for each $3 \times 3$ minor $T_{-m}$ omitting $t_m$. By Cauchy-Binet on $W = T \operatorname{diag}(w) T^T$,
$$\det(W) = \sum_{m=1}^4 \Big(\prod_{r \neq m} w_r\Big) (6 w_m \operatorname{Vol}_3(T))^2 = 36 w_1 w_2 w_3 w_4 \operatorname{Vol}_3(T)^2.$$
Using $w_1 w_2 w_3 w_4 \le 1/256$ and $\det(W) = \lambda_1\lambda_2\lambda_3 \ge \alpha^2(1 - 2\alpha) = \frac{(1 - 2s)^2(3s - 1)}{4 s^3}$ (minimized at the extreme point $(\alpha, \alpha, 1 - 2\alpha)$ since $\log \lambda$ is concave) gives $\operatorname{Vol}_3(T) \ge \frac{4(1 - 2s)\sqrt{3s - 1}}{3 s^{3/2}}$. Scaling by $(s/(1-s))^{3/2}$ yields $\operatorname{Vol}_3(T_g) \ge \frac{4(1 - 2s)\sqrt{3s - 1}}{3(1 - s)^{3/2}}$ for $T_g = \operatorname{conv}(g(v_1), \dots, g(v_4)) \subset g(C)$. For the barycentric quadrature denominator,
$$(1 - s)(1 + E_{T_g}) = \frac{1}{10}\Big(4 + 6(1 - s) + \frac{s}{2}\Big(\Big\|\sum_{i=1}^4 t_i\Big\|^2 - 4\Big)\Big) = 1 - \frac{4s}{5} + \frac{s}{20}\Big\|\sum_{i=1}^4 t_i\Big\|^2 \le D_4(s_0, s_1),$$
using the Lean-verified centroid bound $\|\sum t_i\| \le M(s) \le M(s_0)$ (since $M'(s) = -2/(1-2s)^2 < 0$). Applying Jensen's inequality and monotonicity on $[s_0, s_1]$ completes the proof. $\square$

## 3.5 Complete partition of $s \in [0, 3/8]$

Fix $c, n \in S^3$ ($c \perp n$) from Lemma 3.5, and let $\tilde{h}_+, \tilde{h}_-$ be the extremal conic heights of $C$ along $\pm n$. Both are nonnegative because $c \in C$: since $\sum_i w_i t_i = 0$, the convex combination $\sum_i w_i v_i$ of contact points equals $\sqrt{1-s}\, c$, so $c$ is a positive multiple of a convex combination of points of the spherically convex set $C$ and lies in $C$; its gnomonic image is $0$. Set $\tilde{W} := \tilde{h}_+ + \tilde{h}_-$ and $h := \max(\tilde{h}_+, \tilde{h}_-)$. Replacing $n$ by $-n$ if necessary, assume $\tilde{h}_+ \ge \tilde{h}_-$, so $h = \tilde{h}_+$.

### Regime 0 ($s \in [0, 1/4]$): pure analytic kill

- For $s < 1/4$, the Lean-verified `constant_width_4d_small_cap_kill` shows $p_8(C) = 0 < 2\tilde{\sigma}_3(C)$.
- For $s = 1/4$, any failing rotation $Q$ must satisfy $\alpha_j^2 := \langle Q e_j, c \rangle^2 \le 1/4$ for all $j = 1, 2, 3, 4$, forcing $\alpha_j = \pm 1/2$ (16 isolated points in $S^3$ of $\tilde{\sigma}_3$-measure $0$), so $p_8(C) = 0 < 2\tilde{\sigma}_3(C)$.

### Regime A ($s \in (1/4, 265/1000]$): pure analytic cap-vs-slab kill

**Lemma 3.7 (Asymmetric conic-slab trace bound).** *If $Q \in B(C)$ and $s \in (1/4, 1/3)$, then $\tilde{W} = \tilde{h}_+ + \tilde{h}_- \ge \frac{1 - 3s}{1 - s}$.*

*Proof.* For each $j \in \{1, 2, 3, 4\}$, pick $u_j \in C \cap (Q e_j)^\perp$ and write $u_j = \lambda_j c + \tau_j \lambda_j n + w_j$ with $\lambda_j \ge \sqrt{1-s}$, $\tau_j \in [-\tilde{h}_-, \tilde{h}_+]$, and $w_j \perp \{c, n\}$. By Cauchy-Schwarz on $0 = \langle Q e_j, u_j \rangle$, setting $\alpha_j = \langle Q e_j, c \rangle$ and $\beta_j = \langle Q e_j, n \rangle$,
$$\alpha_j^2 \le (1 - \beta_j^2) - \lambda_j^2\big[(1 - \beta_j^2) + 2\alpha_j\beta_j\tau_j + (1 - \alpha_j^2)\tau_j^2\big].$$
The bracket equals $(1 - \alpha_j^2 - \beta_j^2)(1 + \tau_j^2) + (\alpha_j + \beta_j\tau_j)^2 \ge 0$, so replacing $\lambda_j^2$ by its lower bound $1 - s$ and dropping the nonpositive term $-(1-s)(1-\alpha_j^2)\tau_j^2$ gives
$$\alpha_j^2 \le s(1 - \beta_j^2) - 2(1 - s)\alpha_j\beta_j\tau_j \le s(1 - \beta_j^2) + 2(1 - s)\big(\tilde{h}_-(\alpha_j\beta_j)^+ + \tilde{h}_+(\alpha_j\beta_j)^-\big).$$
Since $\sum_{j=1}^4 \alpha_j\beta_j = \langle c, n \rangle = 0$, we have $\sum (\alpha_j\beta_j)^+ = \sum (\alpha_j\beta_j)^- = \frac{1}{2}\sum |\alpha_j\beta_j| \le \frac{1}{2}\|\alpha\|\|\beta\| = \frac{1}{2}$. Summing over $j = 1, 2, 3, 4$ yields $1 \le 3s + (1 - s)(\tilde{h}_+ + \tilde{h}_-)$, i.e., $\tilde{W} \ge \frac{1 - 3s}{1 - s}$. $\square$

**Proposition 3.8 (Pure analytic proof of Regime A).** *For all $s \in (1/4, 265/1000]$, $p_8(C) < 2\tilde{\sigma}_3(C)$.*

*Proof.* If $p_8(C) = 0$ the claim is immediate; otherwise Lemma 3.7 gives $\tilde{W} \ge \frac{1 - 3s}{1 - s}$, so $2\tilde{\sigma}_3(C) \ge c_{\mathrm{slab}}(s) \frac{1 - 3s}{1 - s}$. Set $\varepsilon := 4s - 1 \in (0, 3/50]$.
- *Upper bound on $p_8(C) \le p_{\mathrm{cap}}(s) := \tilde{\sigma}_3(\{a \in S^3 : \max_j a_j^2 \le s\})$.* By $16$-orthant symmetry, restrict to $a_j \ge 0$ with $a_j^2 \le s$. Concavity of $x \mapsto \sqrt{x}$ on $\{0 \le x_j \le s,\, \sum x_j = 1\}$ minimizes $\sum a_j$ at $(s, s, s, 1-3s)$, so with $u_0 = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$,
  $$\langle a, u_0 \rangle \ge \frac{3\sqrt{s} + \sqrt{1 - 3s}}{2} = \frac{3\sqrt{1+\varepsilon} + \sqrt{1 - 3\varepsilon}}{4} =: \cos\theta(s).$$
  Simplifying gives $\sin^2\theta(s) = \frac{3\varepsilon^2}{2(1 - \varepsilon + \sqrt{1 - 2\varepsilon - 3\varepsilon^2})}$. For $\varepsilon \in (0, 3/50]$, $1 - \varepsilon + \sqrt{1 - 2\varepsilon - 3\varepsilon^2} \ge 0.94 + \sqrt{0.8692} > 1.87$, hence $\sin\theta(s) < 0.9\,\varepsilon$ and $\cos\theta(s) > 0.998$. Since each orthant lies inside the geodesic ball $B(u_0, \theta(s)) \subset S^3$ of normalized volume $\frac{2}{\pi}\int_0^{\theta} \sin^2 t \, dt \le \frac{2 \sin^3\theta}{3\pi \cos\theta}$, summing over $16$ orthants gives
  $$p_{\mathrm{cap}}(s) \le \frac{32 \sin^3\theta(s)}{3\pi \cos\theta(s)} < \frac{32 (0.9)^3}{3\pi (0.998)} \varepsilon^3 < 2.5\,\varepsilon^3 \le 2.5(0.06)^{5/2} \sqrt{\varepsilon} < 0.0023 \sqrt{\varepsilon}.$$
- *Lower bound on $2\tilde{\sigma}_3(C)$.* Here $\alpha = \frac{1-\varepsilon}{1+\varepsilon}$, so $\alpha(1-\alpha) = \frac{2\varepsilon(1-\varepsilon)}{(1+\varepsilon)^2} > 1.67\varepsilon$ and $A_{\mathrm{lb}}(s) > 2.58\sqrt{\varepsilon}$. Since $s(1-s) \ge 3/16$ and $D_{\mathrm{slab}}(s) \le (4 + 3 + 3)/10 = 1$, we obtain $c_{\mathrm{slab}}(s) > \frac{(3/16)(2.58)\sqrt{\varepsilon}}{3\pi^2} > 0.0163\sqrt{\varepsilon}$. Multiplying by $\frac{1 - 3s}{1 - s} \ge \frac{205}{735} > 0.278$ gives $2\tilde{\sigma}_3(C) > 0.0045\sqrt{\varepsilon} > 0.0023\sqrt{\varepsilon} > p_{\mathrm{cap}}(s)$. $\square$

### Thin-slab kill ($h \in (0, 4/1000]$, $s \in [265/1000, 344/1000]$): `certify_thin.c`

For $h = \max(\tilde{h}_+, \tilde{h}_-) \in (0, h_0]$ with $h_0 = 4/1000$ and $s \in [265/1000, 344/1000]$:
- If $s < s_{\min}(h_0) := \frac{1 - 2 h_0}{3 - 2 h_0} \ge 331550 / 10^6$, then $2h \le 2 h_0 < \frac{1 - 3s}{1 - s}$, so $p_8(C) = 0$ by Lemma 3.7.
- If $s \in (1/3, 344/1000]$, combining $\operatorname{Vol}_3(T) \ge \frac{4(1-2s)\sqrt{3s-1}}{3 s^{3/2}}$ (Lemma 3.6) with $\operatorname{Area}(F_{m^*}) \le \frac{3\sqrt{3}}{4}$ (maximum area of a triangle in $S^2$) and $3\sqrt{3}\, s\sqrt{1-s} \le 2$ gives
  $$2h \ge \tilde{W} \ge \sqrt{\frac{s}{1-s}}\,\frac{3\operatorname{Vol}_3(T)}{\operatorname{Area}(F_{m^*})} \ge \frac{16(1-2s)}{3\sqrt{3}\, s\sqrt{1-s}}\sqrt{3s - 1} \ge 8(1 - 2s)\sqrt{3s - 1} > \frac{2}{3}\sqrt{3s - 1},$$
  so $s - 1/3 < 3 h^2 \le 3 h_0 h$.
- Setting $x_j := \alpha_j^2 - b_j^2$ where $b_j := \sqrt{(1 - \beta_j^2)/3}$, we have $\sum_{j=1}^4 x_j = 0$, and the proof of Lemma 3.7 yields $x_j \le (s - 1/3)(1 - \beta_j^2) + 2(1-s) h |\alpha_j \beta_j|$. With $K_0 := \frac{4}{3 - 2 h_0} \ge 2(1 - s)$, $B_0 := \frac{K_0}{2} + 3 h_0$, and $A_0 := K_0 + 9 h_0$, using $|\alpha_j \beta_j| \le 1/2$ and $\sum |\alpha_j \beta_j| \le 1$ gives $x_j^+ \le B_0 h$, $\sum x_j^+ = \sum x_j^- \le A_0 h$, and
  $$\sum_{j=1}^4 x_j^2 = \sum (x_j^+)^2 + \sum (x_j^-)^2 \le (B_0 h)(A_0 h) + (A_0 h)^2 = A_0(A_0 + B_0) h^2 =: S_0 h^2.$$
- Conditioning on $\beta \in S^3$ (so $\alpha$ is uniform on $S^2_\beta := \beta^\perp \cap S^3$):
  - **Case 1** (when $\min_j b_j^2 > 2 A_0 h_0$): every $\alpha_j^2 \ge b_j^2 - A_0 h_0 > 0$, so $\|\alpha - \sigma \odot b\|_2 \le c_1 h$ with $c_1 = \sqrt{S_0}/(b_{\min} + \sqrt{b_{\min}^2 - A_0 h_0})$. Since $\|\sigma \odot b\|_2 = 1$, decomposing $\sigma \odot b = \gamma \beta + \sqrt{1 - \gamma^2}\,\hat{q}_\sigma$ shows the cap is empty unless $|\gamma| \le c_1 h_0$, and each surviving antipodal pair $\{\pm \sigma\}$ contributes normalized $S^2_\beta$-area at most $\frac{c_1^2}{2} h^2$.
  - **Case 2** (valid on the entire Weyl chamber $\beta_0 \ge \beta_1 \ge \beta_2 \ge \beta_3 \ge 0$, where $\beta_0 \ge 1/2$ and $b_1^2, b_2^2, b_3^2 \ge 1/6 \gg A_0 h_0$): expressing $\alpha_0 = -\frac{1}{\beta_0}\sum_{k=1}^3 \beta_k \alpha_k$ yields $\|\alpha - q_\sigma\|_2 \le c_2 h$ for each of the $8$ sign triples $\sigma \in \{\pm 1\}^3$ with $c_2 = \sqrt{S_0} / (\beta_0 \min_{k=1,2,3}(b_k + \sqrt{b_k^2 - A_0 h_0}))$. Since $\|q_\sigma\|_2 \ge 1 - c_2 h_0 > 1/2$, AM-GM gives $\langle \alpha, q_\sigma / \|q_\sigma\| \rangle \ge 1 - \frac{c_2^2 h^2}{2(1 - c_2 h_0)}$, so all $8$ sign triples contribute at most $\frac{2 c_2^2}{1 - c_2 h_0} h^2$.

Integrating over $\beta \in S^3$ in exact outward-rounded integer arithmetic (`certify_thin.c`) proves $p_8(C) \le C_{\mathrm{thin}}(h_0) h^2$ for all $h \in (0, h_0]$, with $C_{\mathrm{thin}}(h_0) h_0 \le 6125 / 10^6 < 10504 / 10^6 \le c_{\mathrm{slab}}(s_{\min}(h_0))$, so $p_8(C) < c_{\mathrm{slab}}(s) h \le 2\tilde{\sigma}_3(C)$ for all $h \in (0, 4/1000]$.

### Regimes B and C ($s \in [265/1000, 3/8]$): `certify_sep2.c` and `certify_slab.c`

To parameterize $\mathrm{SO}(4)$ via unit quaternions and left-invariant Haar measure: fix $c = e_1 \in S^3$. Every rotation $Q \in \mathrm{SO}(4)$ maps $c$ to $a = Q^T c \in S^3$ (uniform on $S^3$), and conditionally on $a$, the remaining columns of $Q^T$ act on $c^\perp \cong \mathbb{R}^3$ via an independent uniform rotation $R \in \mathrm{SO}(3)$ composed with the right-quaternion orthonormal frame $L(a) : \mathbb{R}^3 \to a^\perp$,
$$L(a) = \begin{pmatrix} -a_2 & -a_3 & -a_4 \\ a_1 & a_4 & -a_3 \\ -a_4 & a_1 & a_2 \\ a_3 & -a_2 & a_1 \end{pmatrix}.$$
By the $384$-element signed-permutation symmetry of $\{\pm e_1, \pm e_2, \pm e_3, \pm e_4\}$, we restrict $a$ to the fundamental chamber $a_1 \ge a_2 \ge a_3 \ge a_4 \ge 0$, parameterized gnomonically by $a = (1, z_2, z_3, z_4)/\sqrt{D}$ on $[0, 1]^3$ ($D = 1 + z_2^2 + z_3^2 + z_4^2$) with Jacobian density $\frac{32 \cdot \mathrm{mult}}{\pi^2 D^2}\, dz_2\, dz_3\, dz_4$ (where $\mathrm{mult} \in \{1, 3, 6\}$ accounts for $S_3$ coordinate-ordering orbits inside $[0, 1]^3$).

1. **Two-contact + barycentric-antipode upper bound (`certify_sep2.c`).** Choose a separated contact pair $t_1, t_2 \in S^2_c$ with $\tau = \langle t_1, t_2 \rangle \in [1 - \frac{1}{2s}, -\frac{1}{3}]$ (Lean-verified `jung_spectral_theorem`). Write $g_i(Q)_j := \langle Q e_j, t_i \rangle$ ($i = 1, 2$). Let $u \in C \cap (Q e_j)^\perp$ and $w = \sum_i \lambda_i t_i \in \operatorname{conv}(t_1, t_2, t_3, t_4)$ with $\|w\|^2 = 1 - c_w$. Each contact point $v_i = \sqrt{1-s}\, c + \sqrt{s}\, t_i$ lies in $C$, so $\langle v_i, u \rangle \ge 1/2$, and by the Lean-verified `constant_width_4d_contact_convex_combination` also $\langle \sqrt{1-s}\, c + \sqrt{s}\, w, u \rangle \ge 1/2$. The Lean-verified `constant_width_4d_contact_predicate_general` (its hypotheses are: $c$, $q = Q e_j$ and $u$ are unit vectors, $s \in (1/4, 3/8]$, $w \perp c$, $\|w\|^2 = 1 - c_w$, this inequality, $\langle c, u \rangle \ge \sqrt{1-s}$, $q \perp u$ and $\alpha_j = \langle q, c \rangle \ge 0$; the two-point case is `constant_width_4d_two_contact_predicate`; when Lemma 3.4 gives fewer than four contact points, the list is padded by repeating one of them, so the Lean lemma with $t : \mathrm{Fin}\,4$ applies) then gives, for every coordinate $j$ with $\alpha_j \ge 0$,
   $$\langle Q e_j, w \rangle \le H(\alpha_j, s, c_w) := \min\big(g_L(\alpha_j, s, c_w),\; g_R(\alpha_j, s, c_w)\big),$$
   where $g_L(\alpha, s, c_w) = \frac{\sqrt{3/4 - s c_w} - \alpha\sqrt{1-s}}{\sqrt{s}}$ and (whenever $\alpha^2(3 - 4 s c_w) \ge 1 - s$)
   $$g_R(\alpha, s, c_w) = \frac{(1/2 - s)\alpha\sqrt{1-s}}{s^{3/2}} + \sqrt{\Big(\frac{s - 1/4}{s^2} - c_w\Big)\Big(1 - \frac{\alpha^2}{s}\Big)}.$$
   We apply this predicate to the five vectors $w = \lambda t_1 + (1 - \lambda) t_2$ for $\lambda \in \{0, 1/4, 1/2, 3/4, 1\}$ ($c_w = 2\lambda(1-\lambda)(1-\tau)$) and, on bands $[s_0, s_1]$ with $6 s_0 > 2 + 1/200$ and $\rho_p(s_0) > 1/50$, to the **barycentric antipode** $w_{\mathrm{ant}} := -\rho_p(s_0)(t_1 + t_2)$, where $\rho_p(s) := \frac{6s - 2}{5 - 12s}$ and the program uses a value rounded down. Since $\rho_p$ is increasing, $0 < \rho_p(s_0) \le \rho_p(s)$ for every $s$ in the band, which is all the argument below needs. To verify $w_{\mathrm{ant}} \in \operatorname{conv}(t_1, t_2, t_3, t_4)$: by `jung_spectral_theorem`, every $w_k \le 1 - 2s$, so $m := \min(w_1, w_2) \ge 1 - 3(1-2s) = 6s - 2 > 0$. Subtracting $m(t_1 + t_2)$ from $0 = \sum w_i t_i$ gives $-\frac{m}{1 - 2m}(t_1 + t_2) = \frac{w_1 - m}{1 - 2m} t_1 + \frac{w_2 - m}{1 - 2m} t_2 + \frac{w_3}{1 - 2m} t_3 + \frac{w_4}{1 - 2m} t_4 \in \operatorname{conv}(t_1, t_2, t_3, t_4)$. Since $0 \in \operatorname{conv}(t_1, t_2, t_3, t_4)$ and $0 < \rho_p(s_0) \le \rho_p(s) \le \frac{m}{1-2m}$, convexity gives $w_{\mathrm{ant}} \in \operatorname{conv}(t_1, t_2, t_3, t_4)$, with $c_{\mathrm{ant}} = 1 - 2\rho_p(s_0)^2(1 + \tau)$.

   *Interval monotonicity check for $H(\alpha, s, c_w)$.* On $s \in [s_{\mathrm{lo}}, s_{\mathrm{hi}}] \subseteq (1/4, 3/8]$ and $\alpha \in [\alpha_{\mathrm{lo}}, \sqrt{s}]$:
   - $\partial_s g_L = \frac{1}{2 s^2}\big(\frac{\alpha}{\sqrt{1/s - 1}} - \frac{3/4}{\sqrt{3/(4s) - c_w}}\big) \le \frac{1}{2 s^2}\big(\frac{s}{\sqrt{1-s}} - \frac{\sqrt{3s}}{2}\big) < 0$ because $s \le 3/8 < 3/7$, and $\partial_\alpha g_L < 0$, $\partial_{c_w} g_L < 0$. Thus $g_L(\alpha, s, c_w) \le g_L(\alpha_{\mathrm{lo}}, s_{\mathrm{lo}}, c_{\min})$.
   - Whenever $\alpha_{\mathrm{lo}}^2(3 - 4 s_{\mathrm{hi}} c_{\max}) \ge 1 - s_{\mathrm{lo}}$, every point $(\alpha, s, c_w)$ in the box with $\alpha^2 \le s$ satisfies $1 - s \le \alpha^2(3 - 4 s c_w) \le s(3 - 4 s c_w)$, hence $s - 1/4 - s^2 c_w \ge 0$. A direct algebraic identity gives $\partial_\alpha g_R \le 0$ for all $\alpha^2 \ge \alpha_*^2 := \frac{s A^2}{A^2 + B^2/s}$ where $A = \frac{(1/2 - s)\sqrt{1-s}}{s^{3/2}}$ and $B^2/s = \frac{s - 1/4 - s^2 c_w}{s^3}$; comparing against $\alpha_0^2 = \frac{1-s}{3 - 4 s c_w}$ yields
     $$(A^2 + B^2/s)(1 - s) - s A^2 (3 - 4 s c_w) = \frac{4 s(1 - s)^2 (s - 1/4 - s^2 c_w)}{s^3} \ge 0,$$
     so $\alpha_*^2 \le \alpha_0^2 \le \alpha_{\mathrm{lo}}^2$. Hence $g_R$ is strictly decreasing in $\alpha$ across the entire active box: $g_R(\alpha, s, c_w) \le g_R(\alpha_{\mathrm{lo}}, s, c_w) \le \frac{(1/2 - s_{\mathrm{lo}})\alpha_{\mathrm{lo}}\sqrt{1 - s_{\mathrm{lo}}}}{s_{\mathrm{lo}}^{3/2}} + \sqrt{(\frac{s_{\mathrm{hi}} - 1/4}{s_{\mathrm{hi}}^2} - c_{\min})(1 - \frac{\alpha_{\mathrm{lo}}^2}{s_{\mathrm{hi}}})}$.

   For fixed $a \in S^3$ and $t_1$-image $w_1 \in S^2$ (discretized on a $3$-level cube-face hierarchy $8 \to 32 \to 64$ per face of $S^2$ with exact rational solid angles), the remaining $S^1$ rotation of $t_2$ is integrated analytically by exact intersection of at most $8$ circular arcs on $[0, 2\pi]$. This yields a rigorous upper bound $p_8(C) \le U_{\mathrm{2ct}}(s_0, s_1)$:
   - On **Regime C** ($s \in [340/1000, 3/8]$, split into $27$ contiguous bands), `certify_sep2.c` directly certifies $U_{\mathrm{2ct}}(s_0, s_1) < V_{\mathrm{lb}}^{(4)}(s_0, s_1) \le 2\tilde{\sigma}_3(C)$ on every band.
   - On **Regime B** ($s \in [265/1000, 340/1000]$, split into $16$ contiguous bands), whenever $\tilde{W} \ge W_*(s_0, s_1) := U_{\mathrm{2ct}}(s_0, s_1) / c_{\mathrm{slab}}(s_0)$, we immediately have $p_8(C) \le U_{\mathrm{2ct}}(s_0, s_1) \le c_{\mathrm{slab}}(s_0)\tilde{W} \le 2\tilde{\sigma}_3(C)$.

2. **Conic-slab upper bound for $\tilde{W} < W_*(s_0, s_1)$ (`certify_slab.c`).** For the remaining pairs $(\tilde{h}_+, \tilde{h}_-)$ with $\tilde{h}_+ \ge \tilde{h}_- \ge 0$, $\tilde{h}_+ \ge 4/1000$ (below $4/1000$ is certified by `certify_thin.c`), $\tilde{h}_+ + \tilde{h}_- < W_*(s_0, s_1)$, and $\tilde{h}_+ + \tilde{h}_- \ge \max(0, \frac{1 - 3 s_1}{1 - s_1})$ (Lemma 3.7):
   Solving the quadratic inequality from Lemma 3.7 for $\beta_j = \langle Q e_j, n \rangle$ gives $-\beta_{\max}(\alpha_j, s, \tilde{h}_+) \le \beta_j \le \beta_{\max}(\alpha_j, s, \tilde{h}_-)$, where
   $$\beta_{\max}(\alpha, s, t) = \begin{cases} \sqrt{1 - \alpha^2}, & \alpha^2 \le \frac{t^2}{1 + t^2}, \\ \frac{(1 - s)\alpha t + \sqrt{(s - \alpha^2)(s - (1 - s)t^2)}}{s}, & \alpha^2 > \frac{t^2}{1 + t^2}. \end{cases}$$
   *Monotonicity check.* The nestedness of conic slabs gives monotonicity in $s$ and $t$ (maximized at $s_1$ and $t_{\mathrm{hi}}$). For $\alpha$: the second branch has unique critical point $\alpha_*^2 = \frac{(1-s)^2 t^2}{1 - (1-s)t^2}$, which satisfies $\alpha_*^2 \le \frac{t^2}{1 + t^2}$ whenever $(1-s)t^2 \le s$, and the two branches match continuously at $\alpha_0 = \frac{t}{\sqrt{1+t^2}}$. Hence $\beta_{\max}(\alpha, s_1, t_{\mathrm{hi}})$ is strictly decreasing in $\alpha$ on all of $[0, \sqrt{s_1}]$, so evaluating at $\alpha_{\mathrm{lo}}$ is a sound upper bound on every cube.

   `certify_slab.c` integrates over $S^2$ using exact rational quadratic cylindrical Archimedes strips $t = \pm(1 - (k/M)^2)$ ($M \in \{32, 128\}$, exact weights $(2k+1)/(2M^2)$ summing identically to $Q = 2^{30}$) paired with exact $8$-arc $S^1$ intersection, and adaptively bisects the 2D $(\tilde{h}_+, \tilde{h}_-)$ box until every sub-box satisfies $p_{\mathrm{slab}}(s_1, \tilde{h}_{+,1}, \tilde{h}_{-,1}) < \max(c_{\mathrm{slab}}(s_0)(\tilde{h}_{+,0} + \tilde{h}_{-,0}),\, V_{\mathrm{lb}}^{(4)}(s_0, s_1))$.

Combining Regimes 0, A, B, C and the thin-slab kill completes the proof of Theorem 2 and therefore Theorem 1. $\square$

# 4. Verification

All computational and formal checks were executed on an Apple M5 Max (18 CPU cores, 128 GiB RAM, macOS) using Apple clang 21.0.0 (`clang-2100.4.1.1`) and Lean 4 `v4.33.1` (Mathlib `v4.33.1`).

## 4.1 Lean 4 formal verification

The Lean 4 package lives in `lean/`:
- **Challenge interface (`lean/ConstantWidth4dX4Challenge.lean`):** zero custom definitions; imports standard Mathlib only; states $11$ theorems (`constant_width_4d_lower_bound_xray`, `constant_width_4d_stage1_geometry`, `constant_width_4d_so4_haar_exists_unique`, `constant_width_4d_zero_volume_trace_bound`, `constant_width_4d_jung_spectral_theorem`, `constant_width_4d_small_cap_kill`, `constant_width_4d_conic_slab_kill`, `constant_width_4d_two_contact_predicate`, `constant_width_4d_contact_predicate_general`, `constant_width_4d_contact_convex_combination`, `constant_width_4d_flyspeck_main`). Lemmas used inside the solution files (for example `inner_cap_plane_sq_le`) are proved but their statements are not part of this list.
- **Solution implementation (`lean/ConstantWidth4dX4Solution.lean`, `lean/Solution.lean`, `lean/Solution/Stage1.lean`, `lean/Solution/Analytic.lean`, `lean/Solution/SO4Haar.lean`, `lean/Solution/TwoContactVec.lean`):** 7 files, 3,310 total lines (3,000 non-comment lines).

Build and integrity commands:
```bash
cd lean
lake build ConstantWidth4dX4Challenge ConstantWidth4dX4Solution
python3 scripts/check_clean.py .
```
Observed results:
- `lake build`: completed with 2,790 jobs, 0 errors, and 0 warnings across all solution modules (the challenge file reports one `sorry` warning per statement, as intended).
- `check_clean.py`: `CLEAN: 7 files, 3310 total lines, 3000 non-comment lines.` (zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `set_option` in any solution file).
- Axiom audit (`#print axioms` on all 11 theorems): every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- Kernel `Expr` identity check (`Environment.find?` comparing `levelParams` and `type` of all 11 declarations in `ConstantWidth4dX4Challenge` against `ConstantWidth4dX4Solution`): all 11 match exactly.

## 4.2 Pure-integer C99 interval certifiers

The three C99 certifiers in `cert/` contain no floating-point types (`float`, `double`), include no `<math.h>`, link without `-lm`, verify all mathematical constants (`PI_LO/HI`, `PI2_LO/HI`, `SQRT3_LO/HI`, and a self-verified $17$-point $\arctan(i/16)$ table cross-checked against Machin's formula) in pure integer arithmetic at startup, and assert exact `unsigned __int128` volume and area conservation on every run.

Build and run commands:
```bash
cd cert
clang -O3 -Wall -Wextra -Werror certify_thin.c -o certify_thin && ./certify_thin
clang -O3 -Wall -Wextra -Werror -pthread certify_sep2.c -o certify_sep2 && ./certify_sep2
clang -O3 -Wall -Wextra -Werror -pthread certify_slab.c -o certify_slab && ./certify_slab
bash test_mutations.sh
```

1. **`certify_thin` (1 thread, $< 0.1$ s):**
   - `h0 = 4/1000`, `s_min(h0) >= 331550/1e6`, `leaves = 21624 (case2 = 220)`.
   - Exact `u128` volume conservation (`sum == Q^3`).
   - `C_thin(h0) <= 15312 / 1e4`, `C_thin(h0) * h0 <= 6125 / 1e6 < 10504 / 1e6 <= c_slab(s_min)`. Exit code `0`.

2. **`certify_sep2` (4 threads, 18m 08.28s wall clock, 4319.10s user):**
   - Covers $[265/1000, 375/1000]$ contiguously in $43$ bands across two passes: Pass 1 (level-6 $S^3$, $5{,}774$ leaves) covering $[265/1000, 335/1000]$ ($11$ Regime B bands) and $[344/1000, 375/1000]$ ($21$ Regime C bands); Pass 2 (level-7 $S^3$, $19{,}658$ leaves) covering $[335/1000, 340/1000]$ ($5$ Regime B bands) and $[340/1000, 344/1000]$ ($6$ Regime C bands).
   - Exact `u128` volume conservation (`sum == Q^3`) holds on all $43$ bands. All $27$ Regime C bands on $[340/1000, 375/1000]$ strictly satisfy $U_{\mathrm{2ct}} < V_{\mathrm{lb}}^{(4)}$. Exit code `0`.

| Band $[s_0, s_1]$ | Level | Cap ($10^{-6}$) | $U_{\mathrm{2ct}}$ ($10^{-6}$) | $V_{\mathrm{lb}}^{(4)}$ ($10^{-6}$) | $c_{\mathrm{slab}}$ ($10^{-6}$) | $W_*$ ($10^{-4}$) | Leaves | Regime |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $[265/1000, 275/1000]$ | 6 | 302 | 302 | 0 | 4906 | 615 | 102 | B |
| $[275/1000, 285/1000]$ | 6 | 813 | 803 | 0 | 6399 | 1254 | 215 | B |
| $[285/1000, 295/1000]$ | 6 | 1721 | 1665 | 0 | 7561 | 2201 | 404 | B |
| $[295/1000, 305/1000]$ | 6 | 3154 | 2973 | 0 | 8493 | 3501 | 667 | B |
| $[305/1000, 315/1000]$ | 6 | 5263 | 4796 | 0 | 9241 | 5190 | 1017 | B |
| $[315/1000, 322/1000]$ | 6 | 7235 | 6218 | 0 | 9831 | 6325 | 1331 | B |
| $[322/1000, 328/1000]$ | 6 | 9321 | 7633 | 0 | 10160 | 7513 | 1642 | B |
| $[328/1000, 332/1000]$ | 6 | 10954 | 8508 | 0 | 10390 | 8189 | 1879 | B |
| $[332/1000, 1/3]$ | 6 | 11553 | 8559 | 0 | 10518 | 8138 | 1970 | B |
| $[1/3, 3334/10000]$ | 6 | 11583 | 8415 | 0 | 10556 | 7972 | 1974 | B |
| $[3334/10000, 335/1000]$ | 6 | 12337 | 9050 | 914 | 10566 | 8564 | 2079 | B |
| $[335/1000, 337/1000]$ | 7 | 13033 | 8590 | 4533 | 10816 | 7941 | 15740 | B |
| $[337/1000, 338/1000]$ | 7 | 13548 | 8689 | 6727 | 11114 | 7818 | 16248 | B |
| $[338/1000, 339/1000]$ | 7 | 14078 | 8940 | 7565 | 11258 | 7941 | 16784 | B |
| $[3390/10000, 3395/10000]$ | 7 | 14350 | 8751 | 8337 | 11399 | 7677 | 17051 | B |
| $[3395/10000, 3400/10000]$ | 7 | 14625 | 8876 | 8683 | 11468 | 7739 | 17346 | B |
| $[3400/10000, 3405/10000]$ | 7 | 14904 | 9000 | 9013 | 11536 | 7802 | 17618 | C ($U < V$) |
| $[3405/10000, 3410/10000]$ | 7 | 15187 | 9125 | 9329 | 11603 | 7864 | 17895 | C ($U < V$) |
| $[3410/10000, 3415/10000]$ | 7 | 15474 | 9251 | 9632 | 11670 | 7927 | 18183 | C ($U < V$) |
| $[3415/10000, 3420/10000]$ | 7 | 15765 | 9377 | 9924 | 11736 | 7990 | 18467 | C ($U < V$) |
| $[3420/10000, 3430/10000]$ | 7 | 16359 | 9723 | 10169 | 11800 | 8239 | 19041 | C ($U < V$) |
| $[3430/10000, 3440/10000]$ | 7 | 16968 | 9980 | 10702 | 11928 | 8367 | 19658 | C ($U < V$) |
| $[344/1000, 345/1000]$ | 6 | 17985 | 11010 | 11202 | 12052 | 9135 | 2828 | C ($U < V$) |
| $[345/1000, 346/1000]$ | 6 | 18634 | 11293 | 11673 | 12173 | 9277 | 2909 | C ($U < V$) |
| $[346/1000, 347/1000]$ | 6 | 19300 | 11576 | 12118 | 12291 | 9418 | 2998 | C ($U < V$) |
| $[347/1000, 348/1000]$ | 6 | 19985 | 11861 | 12541 | 12406 | 9560 | 3085 | C ($U < V$) |
| $[348/1000, 350/1000]$ | 6 | 21392 | 12672 | 12846 | 12518 | 10123 | 3252 | C ($U < V$) |
| $[350/1000, 352/1000]$ | 6 | 22873 | 13245 | 13587 | 12732 | 10402 | 3437 | C ($U < V$) |
| $[352/1000, 354/1000]$ | 6 | 24411 | 13808 | 14264 | 12935 | 10675 | 3613 | C ($U < V$) |
| $[354/1000, 356/1000]$ | 6 | 26004 | 14360 | 14885 | 13126 | 10940 | 3806 | C ($U < V$) |
| $[356/1000, 358/1000]$ | 6 | 27658 | 14904 | 15455 | 13305 | 11202 | 4001 | C ($U < V$) |
| $[358/1000, 360/1000]$ | 6 | 29376 | 15443 | 15980 | 13473 | 11462 | 4191 | C ($U < V$) |
| $[360/1000, 362/1000]$ | 6 | 31147 | 15972 | 16462 | 13630 | 11718 | 4395 | C ($U < V$) |
| $[362/1000, 364/1000]$ | 6 | 32986 | 16498 | 16905 | 13776 | 11975 | 4592 | C ($U < V$) |
| $[364/1000, 366/1000]$ | 6 | 34877 | 17015 | 17310 | 13911 | 12231 | 4801 | C ($U < V$) |
| $[366/1000, 367/1000]$ | 6 | 35841 | 17117 | 17828 | 14035 | 12196 | 4902 | C ($U < V$) |
| $[367/1000, 368/1000]$ | 6 | 36828 | 17351 | 18003 | 14093 | 12311 | 5000 | C ($U < V$) |
| $[368/1000, 369/1000]$ | 6 | 37828 | 17570 | 18169 | 14149 | 12418 | 5120 | C ($U < V$) |
| $[369/1000, 370/1000]$ | 6 | 38839 | 17710 | 18326 | 14201 | 12471 | 5220 | C ($U < V$) |
| $[370/1000, 371/1000]$ | 6 | 39865 | 17765 | 18475 | 14251 | 12465 | 5336 | C ($U < V$) |
| $[371/1000, 372/1000]$ | 6 | 40903 | 17744 | 18616 | 14299 | 12409 | 5441 | C ($U < V$) |
| $[372/1000, 373/1000]$ | 6 | 41961 | 17659 | 18748 | 14344 | 12311 | 5549 | C ($U < V$) |
| $[373/1000, 375/1000]$ | 6 | 44108 | 18125 | 18707 | 14386 | 12599 | 5774 | C ($U < V$) |

3. **`certify_slab` (4 threads, 4m 06.45s wall clock, 751.68s user):**
   - Covers all $16$ Regime B bands on $[265/1000, 340/1000]$, using width thresholds $W_*$ strictly exceeding the certified `certify_sep2` output on every matching band.
   - Exact `u128` 2D $(\tilde{h}_+, \tilde{h}_-)$-area conservation and exact `u128` $S^3$-volume conservation hold on every band; every leaf box satisfies $p_{\mathrm{slab}} < \mathrm{budget}$ strictly in $Q = 2^{30}$ units (entries displaying `10000` in the `max_ratio(1e-4)` column reflect upward rounding of a strict ratio in $(0.9999, 1)$ to four decimal places). Exit code `0`.

| Band $[s_0, s_1]$ | Input $W_*$ ($10^{-4}$) | Boxes checked | Boxes pruned | Max ratio ($10^{-4}$, rounded up) |
|---|---:|---:|---:|---:|
| $[265/1000, 275/1000]$ | 616 | 0 | 0 | 0 |
| $[275/1000, 285/1000]$ | 1255 | 0 | 0 | 0 |
| $[285/1000, 295/1000]$ | 2202 | 1 | 0 | 3744 |
| $[295/1000, 305/1000]$ | 3502 | 6 | 1 | 8724 |
| $[305/1000, 315/1000]$ | 5191 | 21 | 4 | 9494 |
| $[315/1000, 322/1000]$ | 6326 | 31 | 6 | 9750 |
| $[322/1000, 328/1000]$ | 7514 | 48 | 9 | 9939 |
| $[328/1000, 332/1000]$ | 8190 | 99 | 16 | 10000 |
| $[332/1000, 1/3]$ | 8139 | 107 | 16 | 9993 |
| $[1/3, 3334/10000]$ | 7973 | 107 | 16 | 9919 |
| $[3334/10000, 335/1000]$ | 8565 | 134 | 23 | 9985 |
| $[335/1000, 337/1000]$ | 7942 | 133 | 20 | 9993 |
| $[337/1000, 338/1000]$ | 7819 | 119 | 20 | 9992 |
| $[338/1000, 339/1000]$ | 7942 | 150 | 25 | 10000 |
| $[3390/10000, 3395/10000]$ | 7678 | 98 | 19 | 9999 |
| $[3395/10000, 3400/10000]$ | 7740 | 98 | 23 | 10000 |

4. **Binary symbol audit and mutation tests (`cert/test_mutations.sh`, 59.14s wall clock):**
   - Source grep and `nm -u` verify zero floating-point tokens and zero floating-point or `libm` symbols in all three binaries (only integer helper `___divti3`).
   - All four non-vacuity mutation tests exited with non-zero status as required: (A) corrupted `h0 = 20/1000` in `certify_thin.c`, (B) corrupted `PI_LO` aborted in `verify_constants()`, (C) corrupted `c_slab` budget (`/ 100`) in `certify_slab.c`, and (D) halved `Vlb4` budget on $[373/1000, 375/1000]$ in `certify_sep2.c`. Exit code `0`.

**What the code checks and does not check.** The Lean 4 kernel checks all 11 statements listed in Section 4.1 against standard Mathlib definitions. The C99 certifiers evaluate the exact outward-rounded integral bounds and 2D box subdivisions for $s \in [265/1000, 3/8]$; they do not verify the analytic reductions of Sections 3.2–3.5, which are proved in prose (or in Lean 4 where indicated). The certifiers are linked to each other and to the paper by hand: the thresholds $W_*$ in `certify_slab.c` are the `certify_sep2` outputs rounded up by $10^{-4}$ and typed into the source, and $h_0 = 4/1000$ is set separately in `certify_thin.c` and `certify_slab.c`. No program checks that the certified inequality is the Lean hypothesis `hPosVol`.

# 5. Scope and limits

- **The main theorem is not machine-checked as a whole.** Lean checks the reduction of Theorem 1 to Theorem 2 and Proposition 3.3, and the $10$ supporting statements listed in Section 4.1. Proved on paper only, not in Lean 4: Proposition 3.3 ($\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$, including the equality case of Lemma 3.2), Lemma 3.4 (spherical Jung contact existence on $S^3$), Lemmas 3.5 and 3.6 (gnomonic volume lower bounds $c_{\mathrm{slab}}(s)$ and $V_{\mathrm{lb}}^{(4)}(s_0, s_1)$), Lemma 3.7 (asymmetric conic-slab trace bound; Lean formalizes the symmetric case), Proposition 3.8 (Regime A on $(1/4, 265/1000]$), the thin-slab quadratic reduction of `certify_thin.c`, the barycentric antipode inclusion $w_{\mathrm{ant}} \in \operatorname{conv}(t_1, \dots, t_4)$, the quaternion Haar Jacobian and $8$-arc $S^1$ interval geometry, and the link between the Lean hypothesis `hPosVol` and the three C99 certifiers. Specialists in convex geometry have not reviewed these steps.
- **Small margins.** In three `certify_slab` bands the largest ratio of failure bound to volume budget is above $0.9999$, and in a fourth it is above $0.9998$ (all strictly below $1$ in exact integer arithmetic), and on the `certify_sep2` band $[3400/10000, 3405/10000]$ the certified bound is $U_{\mathrm{2ct}} = 9000 \cdot 10^{-6}$ against $V_{\mathrm{lb}}^{(4)} = 9013 \cdot 10^{-6}$. The result therefore depends on every analytic constant in Sections 3.4–3.5 being exactly as stated.
- **Independent check.** An independent AI referee (a separate model instance without access to the author's own checks, not a human reviewer) read the argument and the code, re-derived most analytic constants of Sections 3.4–3.5, and reran `certify_thin` and `certify_slab` with identical output; a second AI referee checked the revisions; the full pipeline, including `certify_sep2` and the Lean build, was rerun from the published archive (Section 4). The referee did not check the internals of `certify_sep2` in full.
- **Unread sources:** Schramm (1988) and Dekster (1995) were not read in full; Schramm (1988) is cited via Bezdek and Kiss (arXiv:0903.4830v1, Section 3) for the asymptotic bound, and Dekster (1995) is cited for general constant-curvature context while Lemma 3.4 is proved directly here.
- **Cases not covered:** This paper addresses only dimension $n = 4$ and bodies of constant width. The upper bound $I(W) \le 8$ is not known to be sharp; whether $I(W) \le 5$ holds for every four-dimensional body of constant width remains open.
- **Provenance:** All Lean 4 files, C99 certifiers, mutation tests, and reproduction scripts in this package were authored for this work, depending only on Lean 4 `v4.33.1`, Mathlib `v4.33.1` (Apache 2.0), and standard POSIX/C99 system headers.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

1. Károly Bezdek and György Kiss, *On the X-ray number of almost smooth convex bodies and of convex bodies of constant width*, Canadian Mathematical Bulletin **52**(3) (2009), 342–348. doi:10.4153/CMB-2009-037-0, arXiv:0903.4830v1.
2. Károly Bezdek and Muhammad A. Khan, *The geometry of homothetic covering and illumination*, in: Discrete Geometry and Symmetry, Springer Proceedings in Mathematics & Statistics **234** (2018), 1–30. doi:10.1007/978-3-319-78434-2_1, arXiv:1602.06040v2.
3. Andriy V. Bondarenko, Andriy Prymak, and Danylo Radchenko, *Spherical coverings and X-raying convex bodies of constant width*, Canadian Mathematical Bulletin **65**(4) (2022), 860–866. doi:10.4153/S0008439521001016, arXiv:2011.06398v3.
4. Oded Schramm, *Illuminating sets of constant width*, Mathematika **35**(2) (1988), 180–189. doi:10.1112/S0025579300015175.
5. B. V. Dekster, *The Jung theorem for spherical and hyperbolic spaces*, Acta Mathematica Hungarica **67**(4) (1995), 315–331. doi:10.1007/BF01874495.
6. Aditya Reddy Pullagurla, *Bodies of constant width in $\mathbb{R}^3$ can be illuminated by four directions (computer-assisted)*, Zenodo (2026). doi:10.5281/zenodo.24763919 (concept doi:10.5281/zenodo.24763918).
