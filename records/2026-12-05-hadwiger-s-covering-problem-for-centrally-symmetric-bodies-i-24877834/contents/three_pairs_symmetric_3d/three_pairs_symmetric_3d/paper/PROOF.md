---
title: "Hadwiger's Covering Problem for Centrally Symmetric Bodies in $\\mathbb{R}^3$: Parallelepipeds Need 8 Smaller Homothets, Every Other Body Needs at Most 6 (Lean 4 Verified), with an Application to Six Smaller Balls in Three-Dimensional Normed Spaces"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
header-includes:
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}\sloppy}
date: "v5, 5 December 2026 · concept DOI 10.5281/zenodo.24734429 · Preprint, not peer reviewed"
---

Let $K \subset \mathbb{R}^3$ be a compact, convex, centrally symmetric set with nonempty interior ($K = -K$ after translation). Denote by $c(K)$ the Hadwiger covering number (the minimum number of smaller positive homothetic copies of $K$ needed to cover $K$, equivalently the minimum number of directions illuminating $\partial K$), and by $c_\pm(K)$ the minimum number of directions in **antipodal pairs** $\{\pm u_1, \dots, \pm u_m\}$ that illuminate $\partial K$.

The illumination formulation of the problem goes back to Hadwiger's note [Hadwiger 1960] and to Boltyanski [1960]. Hadwiger's covering problem asks whether every convex body $K \subset \mathbb{R}^n$ is covered by $2^n$ smaller homothets, and whether parallelepipeds are the only bodies that need $2^n$. Lassak [Lassak 1984] proved $c(K) \le 8$ for every centrally symmetric $K \subset \mathbb{R}^3$; as reported in [Sun–Vritsiou 2024b], the proof illuminates $K$ by 4 pairs of opposite directions, and Lassak asked whether illumination by pairs of opposite directions is also possible in higher dimensions (as reported in [Sun–Vritsiou 2024a, 2024b]). As Sun and Vritsiou note, this proves the conjecture for symmetric bodies in $\mathbb{R}^3$ except for the equality cases. Sun and Vritsiou [2024b, Theorem 1] proved that every 1-unconditional convex body in $\mathbb{R}^3$ other than a parallelepiped is illuminated by 6 directions forming 3 opposite pairs; Theorem 2 below extends this to all centrally symmetric bodies in $\mathbb{R}^3$, and so answers the equality-case question of Hadwiger's problem for this class: only parallelepipeds need 8, all others need at most 6. Earlier, $c(K) \le 6$ was known for other classes of 3D bodies (zonotopes and belt bodies, bodies of constant width, cap bodies, including the centrally symmetric cap bodies of Ivanov–Strachan [2021]). Livshyts and Tikhomirov [2019] showed that non-symmetric bodies arbitrarily close to the cube can need $2^n - 1 = 7$ directions in $\mathbb{R}^3$, so central symmetry is essential for the bound 6. For general 3D convex bodies without symmetry, Aiger, Har-Peled, and Žužić [`arXiv:2611.32334`, v1 24 November 2026] proved $c(K) \le 8$ by showing that every non-parallelepiped convex body in John's position admits a segment-free direction $w_* \in \mathcal{S}(K)$ whose shadow boundary $\Sigma(K, w_*)$ has $S$-length strictly less than $12$ (where $S = \frac{1}{2}(K - K)$), and splitting $\Sigma(K, w_*)$ into six arcs of $S$-length strictly less than $2$.

Here we prove a sharp 2-cut theorem for centrally symmetric shadow boundaries: whenever $K = -K \subset \mathbb{R}^3$ is a compact centrally symmetric convex body and $w \in \mathcal{S}(K)$ is any segment-free direction, if $\Sigma(K, w)$ cannot be illuminated by two pairs of opposite directions $\{\pm u_1, \pm u_2\}$, then the $K$-length of $\Sigma(K, w)$ is at least $12$. Combining this with the short-shadow theorem of Aiger–Har-Peled–Žužić yields Theorem 2 for all centrally symmetric convex bodies in $\mathbb{R}^3$.


Section "Six smaller balls in three-dimensional normed spaces" (new in this version) records a consequence for diameters. Let $A$ be a centrally symmetric compact convex set of diameter $D > 0$ in a three-dimensional real normed space with unit ball $B$. Theorem 3 shows that $A$ is covered by six closed balls of a common diameter smaller than $D$, unless $A$ and $B$ are homothetic parallelepipeds, in which case eight sets of diameter smaller than $D$ are necessary and sufficient. When $B$ is not a parallelepiped this follows at once from Theorem 2 and a standard inclusion; the new ingredient is an explicit six-ball cover when $B$ is a parallelepiped and $A$ is not a homothet of $B$, with a radius that is attained. Corollary 5 extends the count to bounded centrally symmetric sets through their closed convex hulls.

---

## Main Theorems

**Theorem 1 (Sharp 12-Length 2-Cut Shadow Theorem).**
*Let $K \subset \mathbb{R}^3$ be a compact centrally symmetric convex body with $0 \in \operatorname{int}(K)$, and let $w \in \mathcal{S}(K)$ be any segment-free direction of $K$. Let $\gamma : \mathbb{R} \to \Sigma(K, w)$ be the radial parametrization of the shadow boundary ($\gamma(\theta + \pi) = -\gamma(\theta)$). If the $K$-variation satisfies*
$$L_K(\gamma|_{[0, 2\pi]}) < 12,$$
*then there exist two nonzero directions $u_1, u_2 \in \mathbb{R}^3 \setminus \{0\}$ such that $\{\pm u_1, \pm u_2\}$ illuminates $\Sigma(K, w)$ in $K$.*

More precisely, if $\Sigma(K, w)$ is non-planar and admits no contiguous 2-cut, then its reach function $R$ satisfies $R^3(t_0) \le t_0 + \pi$ for some $t_0 \in \mathbb{R}$, giving three consecutive unilluminable arcs of $K$-length at least $2$ each on a half-circle, hence $L_K(\gamma|_{[0, 2\pi]}) \ge 12$. Equality $L_K(\gamma|_{[0, 2\pi]}) = 12$ with no 2-cut is attained by the cube $[-1, 1]^3$ with $w = (1, 1, 1)/\sqrt{3}$.

**Theorem 2 (Three Opposite Pairs for Centrally Symmetric 3D Convex Bodies).**
*Let $K \subset \mathbb{R}^3$ be a compact centrally symmetric convex body ($K = -K$, $0 \in \operatorname{int}(K)$) that is not a parallelepiped. Then:*
1. *There exist three nonzero directions $u_1, u_2, u_3 \in \mathbb{R}^3 \setminus \{0\}$ such that $\{\pm u_1, \pm u_2, \pm u_3\}$ illuminates $\partial K$.*
2. *Equivalently, there exist a scalar $\lambda \in (0, 1)$ and three translation vectors $v_1, v_2, v_3 \in \mathbb{R}^3$ such that*
   $$K \subseteq \bigcup_{i=1}^3 \Big( (\lambda K + v_i) \cup (\lambda K - v_i) \Big).$$
3. *In particular, $c(K) \le c_\pm(K) = 6$, while every parallelepiped satisfies $c(K) = c_\pm(K) = 8$.*

**Theorem 3 (Six Smaller Balls in Three-Dimensional Normed Spaces).** *See the section of that name below: a centrally symmetric compact convex set in a three-dimensional normed space is covered by six closed balls of smaller diameter, unless it and the unit ball are homothetic parallelepipeds, which need eight.*

---

## Preliminaries

Let $K = -K \subset \mathbb{R}^3$ be a compact centrally symmetric convex body with $0 \in \operatorname{int}(K)$.

- **Polar body and Minkowski norm.** Define $K^\circ := \{y \in \mathbb{R}^3 : \langle y, x \rangle \le 1\ \forall x \in K\}$. Then $K^\circ = -K^\circ$ is compact and convex with $0 \in \operatorname{int}(K^\circ)$, and the Minkowski norm $\|x\|_K := \inf\{t > 0 : x \in tK\}$ satisfies $\|x\|_K = \max_{y \in K^\circ} \langle y, x \rangle$.
- **Active dual face and illumination criterion.** For $x \in \partial K$, let $F_x(K) := \{y \in K^\circ : \langle y, x \rangle = 1\}$, which is nonempty, compact, and convex with $F_{-x}(K) = -F_x(K)$. A nonzero vector $u \in \mathbb{R}^3 \setminus \{0\}$ illuminates $x \in \partial K$ (i.e., $x + \tau u \in \operatorname{int}(K)$ for some $\tau > 0$) if and only if $\langle y, u \rangle < 0$ for all $y \in F_x(K)$.
  - *Proof.* If $x + \tau u \in \operatorname{int}(K)$ ($\tau > 0$), then $\|x + \tau u\|_K < 1$, so for any $y \in F_x(K)$, $1 + \tau \langle y, u \rangle = \langle y, x + \tau u \rangle \le \|x + \tau u\|_K < 1$, whence $\langle y, u \rangle < 0$. Conversely, if $x + \frac{1}{n} u \notin \operatorname{int}(K)$ for all $n \ge 1$, then $\|x + \frac{1}{n}u\|_K \ge 1$, so there exists $y_n \in K^\circ$ with $\langle y_n, x + \frac{1}{n}u \rangle \ge 1$. Passing to a convergent subsequence $y_{n_k} \to y \in K^\circ$ gives $\langle y, x \rangle \ge 1$ (so $y \in F_x(K)$) and $\frac{1}{n_k}\langle y_{n_k}, u \rangle \ge 1 - \langle y_{n_k}, x \rangle \ge 0$, whence $\langle y, u \rangle \ge 0$. $\square$
- **Compact-set illumination and Carathéodory circuits.** For any nonempty compact set $A \subset \partial K$, the union $F(A) := \bigcup_{x \in A} F_x(K)$ is compact in $K^\circ$, so $\operatorname{conv}(F(A))$ is compact. By strict hyperplane separation, $A$ is illuminated by a single direction $u \in \mathbb{R}^3 \setminus \{0\}$ if and only if $0 \notin \operatorname{conv}(F(A))$. Equivalently, $A$ is unilluminable if and only if there exist $k \in \{2, 3, 4\}$, points $x_1, \dots, x_k \in A$, $y_i \in F_{x_i}(K)$, and weights $\lambda_i > 0$ ($\sum_{i=1}^k \lambda_i = 1$) such that $\sum_{i=1}^k \lambda_i y_i = 0$. Moreover, if $u$ illuminates a compact set $A \subset \partial K$, then by compactness of $K^\circ$ there exists $\delta > 0$ such that $u$ illuminates every $x' \in \partial K$ with $\operatorname{dist}(x', A) < \delta$.
- **Shadow boundary parametrization.** Fix a segment-free unit direction $w \in \mathcal{S}(K)$, let $\pi_w : \mathbb{R}^3 \to w^\perp$ be orthogonal projection, and set $M := \pi_w(K) = -M \subset w^\perp$ ($0 \in \operatorname{int}_{w^\perp}(M)$). Fix an orthonormal basis $(e_1, e_2)$ of $w^\perp$, put $u(\theta) := \cos\theta\, e_1 + \sin\theta\, e_2$, and set $p(\theta) := \mu_M(u(\theta))^{-1} u(\theta) \in \partial_{w^\perp}(M)$. Define the concave upper height function $f(q) := \max\{z \in \mathbb{R} : q + z w \in K\}$ on $M$, so that $K = \{q + z w : q \in M,\ -f(-q) \le z \le f(q)\}$. Since $w \in \mathcal{S}(K)$, each boundary fiber $K \cap \pi_w^{-1}(q)$ ($q \in \partial_{w^\perp}(M)$) is a singleton, so $f(-q) = -f(q)$ on $\partial_{w^\perp}(M)$. The radial shadow curve $\gamma(\theta) := p(\theta) + f(p(\theta)) w$ is continuous on $\mathbb{R}$, satisfies $\gamma(\theta + \pi) = -\gamma(\theta)$ and $\gamma([0, 2\pi]) = \Sigma(K, w)$.

---

## Proof of Theorem 1

We organize the proof into seven short lemmas.

### Lemma 1 (Planar Shadow Boundary)
*If $\Sigma(K, w)$ lies in a 2-dimensional plane $P \subset \mathbb{R}^3$ through $0$, then there exist $u_1, u_2 \in \mathbb{R}^3 \setminus \{0\}$ such that $\{\pm u_1, \pm u_2\}$ illuminates $\Sigma(K, w)$ in $K$.*

*Proof.* Because $\pi_w(\Sigma(K, w)) = \partial_{w^\perp}(M)$ spans $w^\perp$, we have $w \notin P$, so $P = \{q + \langle \xi, q \rangle w : q \in w^\perp\}$ for a unique $\xi \in w^\perp$. Applying the invertible linear shear $q + z w \mapsto q + (z - \langle \xi, q \rangle) w$ (which fixes $w$ and preserves central symmetry, $\pi_w$, $\Sigma(K, w)$, and illumination), we may assume $P = w^\perp$, i.e., $\Sigma(K, w) = \partial_{w^\perp}(M) \subset K$ and $M = \operatorname{conv}(\partial_{w^\perp}(M)) \subset K$.

For every $p \in \partial_{w^\perp}(M)$ and every $y = q + \zeta w \in F_p(K)$ ($q \in w^\perp$, $\zeta \in \mathbb{R}$), we have $\langle q, p \rangle = \langle y, p \rangle = 1$ and $\langle q, p' \rangle = \langle y, p' \rangle \le 1$ for all $p' \in M$, so $q \in F_p(M) := \{q \in M^\circ : \langle q, p \rangle = 1\} \subset w^\perp$. Hence a horizontal vector $u \in w^\perp \setminus \{0\}$ illuminates $p$ in $K$ whenever $\langle q, u \rangle < 0$ for all $q \in F_p(M)$.

- **Case 1:** Every $p \in \partial_{w^\perp}(M)$ has a unique $q_p \in F_p(M)$. Take $u_1 := e_1$, $u_2 := e_2$. Since $\langle q_p, p \rangle = 1$, $q_p \neq 0$, so either $\langle q_p, u_1 \rangle \neq 0$ or $\langle q_p, u_2 \rangle \neq 0$; thus $\{\pm u_1, \pm u_2\}$ illuminates $\partial_{w^\perp}(M)$.
- **Case 2:** Some $p_1 \in \partial_{w^\perp}(M)$ admits two distinct functionals $q_1, q_2 \in F_{p_1}(M)$. Note that $q_1, q_2$ are linearly independent in $w^\perp$ (if $q_2 = c q_1$, then $1 = \langle q_2, p_1 \rangle = c \langle q_1, p_1 \rangle = c$). Set $v_1 := \frac{1}{2}(q_1 + q_2) \in F_{p_1}(M)$ (nonzero since $\langle v_1, p_1 \rangle = 1$), choose $u_2 \in w^\perp \setminus \{0\}$ with $\langle u_2, v_1 \rangle = 0$, and set $u_1 := -p_1$.
  - For $p = \pm p_1$ and any $q \in F_{\pm p_1}(M)$, $\langle \pm u_1, q \rangle = -1 < 0$, so $\pm u_1$ illuminates $\pm p_1$.
  - For any $p \in \partial_{w^\perp}(M) \setminus \{\pm p_1\}$, we claim $\langle u_2, q \rangle \neq 0$ for all $q \in F_p(M)$. Indeed, if $\langle u_2, q \rangle = 0$ for some $q \in F_p(M)$, then $q = \lambda v_1$ for some $\lambda \neq 0$. Replacing $(p, q, \lambda)$ by $(-p, -q, -\lambda)$ if $\lambda < 0$, we have $\lambda > 0$, whence
    $$1 = \langle q, p \rangle = \lambda \langle v_1, p \rangle \le \lambda = \lambda \langle v_1, p_1 \rangle = \langle q, p_1 \rangle \le 1,$$
    so $\lambda = 1$ and $\langle v_1, p \rangle = 1$. Since $\langle q_1, p \rangle \le 1$ and $\langle q_2, p \rangle \le 1$, their average equals $1$ only if $\langle q_1, p \rangle = \langle q_2, p \rangle = 1$. Linear independence of $q_1, q_2$ in $w^\perp$ forces $p = p_1$, contradiction. Since $F_p(M)$ is convex and $\langle u_2, \cdot \rangle$ never vanishes on it, either $+u_2$ or $-u_2$ illuminates $p$. $\square$

---

### Lemma 2 (Flat-Side Affineness)
*If $q_1, q_2 \in \partial_{w^\perp}(M)$ satisfy $[q_1, q_2] \subset \partial_{w^\perp}(M)$, then $f$ is affine on $[q_1, q_2]$: for every $\lambda \in [0, 1]$, $f((1 - \lambda)q_1 + \lambda q_2) = (1 - \lambda)f(q_1) + \lambda f(q_2)$.*

*Proof.* Set $q_\lambda := (1 - \lambda)q_1 + \lambda q_2 \in \partial_{w^\perp}(M)$. Concavity of $f$ on $M$ gives $f(q_\lambda) \ge (1 - \lambda)f(q_1) + \lambda f(q_2)$. Since $-q_1, -q_2, -q_\lambda \in \partial_{w^\perp}(M)$ and $f(-q) = -f(q)$ on $\partial_{w^\perp}(M)$, concavity at $-q_\lambda$ gives $-f(q_\lambda) = f(-q_\lambda) \ge (1 - \lambda)f(-q_1) + \lambda f(-q_2) = -(1 - \lambda)f(q_1) - \lambda f(q_2)$, proving equality. $\square$

---

### Lemma 3 (Short-Arc Illumination)
*Every closed arc $\gamma([a, b])$ ($a < b$) with $L_K(\gamma|_{[a, b]}) < 2$ is illuminated in $K$ by the single nonzero direction $u := -(\gamma(a) + \gamma(b))$. Consequently, every unilluminable closed arc $\gamma([a, b])$ has $L_K(\gamma|_{[a, b]}) \ge 2$.*

*Proof.* For every $t \in [a, b]$ and every $y \in F_{\gamma(t)}(K)$, we have $\langle y, \gamma(t) \rangle = 1$ and $|\langle y, z \rangle| \le \|z\|_K$ for all $z \in \mathbb{R}^3$. Using $\gamma(a) + \gamma(b) = 2\gamma(t) - (\gamma(t) - \gamma(a)) - (\gamma(t) - \gamma(b))$,
$$\begin{aligned}
\langle y, \gamma(a) + \gamma(b) \rangle &= 2 - \langle y, \gamma(t) - \gamma(a) \rangle - \langle y, \gamma(t) - \gamma(b) \rangle \\
&\ge 2 - \|\gamma(t) - \gamma(a)\|_K - \|\gamma(b) - \gamma(t)\|_K \\
&\ge 2 - L_K(\gamma|_{[a, t]}) - L_K(\gamma|_{[t, b]}) = 2 - L_K(\gamma|_{[a, b]}) > 0.
\end{aligned}$$
In particular $\gamma(a) + \gamma(b) \neq 0$, and $\langle y, u \rangle < 0$ for all $t \in [a, b]$ and $y \in F_{\gamma(t)}(K)$. $\square$

---

### Lemma 4 (The Reach Function $R$)
*For $a \le b$, write $\operatorname{Ill}(a, b)$ if $\gamma([a, b])$ is illuminated by a single nonzero direction in $K$. Define*
$$R(a) := \sup\{b \in [a, a + \pi] : \operatorname{Ill}(a, b)\} \qquad (a \in \mathbb{R}).$$
*Then:*
1. *$R$ is nondecreasing, left-continuous ($\lim_{a' \uparrow a} R(a') = R(a)$), and satisfies $R(a + \pi) = R(a) + \pi$ and $a < R(a) \le a + \pi$.*
2. *For every $a \in \mathbb{R}$, the closed arc $\gamma([a, R(a)])$ is unilluminable in $K$.*
3. *If $R^2(t_0) > t_0 + \pi$ for some $t_0 \in \mathbb{R}$, then there exist $u_1, u_2 \in \mathbb{R}^3 \setminus \{0\}$ such that $\{\pm u_1, \pm u_2\}$ illuminates $\Sigma(K, w)$.*

*Proof.*
- *(1)* Since $\operatorname{Ill}(a, b)$ is monotone under subintervals ($[a', b'] \subseteq [a, b] \implies (\operatorname{Ill}(a, b) \implies \operatorname{Ill}(a', b'))$) and $\operatorname{Ill}(a + \pi, b + \pi) \iff \operatorname{Ill}(a, b)$ (by central symmetry $\gamma(t + \pi) = -\gamma(t)$), $R$ is nondecreasing and satisfies $R(a + \pi) = R(a) + \pi$. Since any singleton $\{\gamma(a)\}$ is illuminated by $-\gamma(a)$, openness of illumination gives $\operatorname{Ill}(a, a + \delta)$ for small $\delta > 0$, hence $a < R(a) \le a + \pi$. For left-continuity, $L := \lim_{a' \uparrow a} R(a') \le R(a)$; if $L < R(a)$, pick $b \in (L, R(a))$. Then $\operatorname{Ill}(a, b)$ holds by some $u \neq 0$. By openness of illumination and continuity of $\gamma$, $u$ illuminates $\gamma([a - \delta, b])$ for some $\delta > 0$, giving $R(a - \delta) \ge b > L$, contradiction.
- *(2)* Note $\operatorname{Ill}(a, a + \pi)$ is false, since any $y \in F_{\gamma(a)}(K)$ satisfies $-y \in F_{\gamma(a + \pi)}(K)$. Thus if $\operatorname{Ill}(a, R(a))$ held by some $u \neq 0$, then $R(a) < a + \pi$, and openness of illumination would give $\operatorname{Ill}(a, R(a) + \delta)$ for small $\delta > 0$, contradicting the supremum definition of $R(a)$.
- *(3)* Suppose $R^2(t_0) > t_0 + \pi$, and set $b_0 := R(t_0) > t_0$. By left-continuity of $R$ at $b_0$, there exists $s_1 \in (t_0, b_0)$ such that $R(s_1) > t_0 + \pi$. Since $s_1 < R(t_0)$ and $t_0 + \pi < R(s_1)$, there exist $u_1, u_2 \in \mathbb{R}^3 \setminus \{0\}$ illuminating $\gamma([t_0, s_1])$ and $\gamma([s_1, t_0 + \pi])$, respectively. By central symmetry, $-u_1$ illuminates $\gamma([t_0 + \pi, s_1 + \pi])$ and $-u_2$ illuminates $\gamma([s_1 + \pi, t_0 + 2\pi])$. Together these four closed arcs cover $[t_0, t_0 + 2\pi]$, hence all of $\Sigma(K, w)$. $\square$

---

### Lemma 5 (The Three-Point Supporting Plane of $K_\gamma = \operatorname{conv}(\Sigma(K, w))$)
*Assume $\Sigma(K, w)$ does not lie in any 2-dimensional plane through $0$, and set $K_\gamma := \operatorname{conv}(\Sigma(K, w)) \subseteq K$. Then $0 \in \operatorname{int}(K_\gamma)$, and there exist a supporting functional $n_0 \in K_\gamma^\circ$ with $\langle n_0, w \rangle > 0$ and three parameters $t_1 < t_2 < t_3 < t_1 + \pi$ such that*
$$\langle n_0, \gamma(t_1) \rangle = +1,\qquad \langle n_0, \gamma(t_2) \rangle = -1,\qquad \langle n_0, \gamma(t_3) \rangle = +1.$$

*Proof.* Since $\Sigma(K, w)$ is compact and centrally symmetric, $K_\gamma$ is compact, convex, and centrally symmetric. If $0 \notin \operatorname{int}(K_\gamma)$, then $K_\gamma$ (hence $\Sigma(K, w)$) would lie in a supporting plane through $0$, contrary to assumption. Thus $0 \in \operatorname{int}(K_\gamma)$, so $z_{\max} := \max\{z \in \mathbb{R} : z w \in K_\gamma\} > 0$ and $z_{\max} w \in \partial K_\gamma$.

Choose $n_0 \in F_{z_{\max} w}(K_\gamma) \subset K_\gamma^\circ$, so $\langle n_0, x \rangle \le 1$ for all $x \in K_\gamma$ and $\langle n_0, z_{\max} w \rangle = 1$, whence $\langle n_0, w \rangle = 1/z_{\max} > 0$. Since $z_{\max} w \in \operatorname{conv}(\Sigma(K, w))$, write $z_{\max} w = \sum_{j=1}^r \alpha_j x_j$ with $x_j \in \Sigma(K, w)$, $\alpha_j > 0$, $\sum \alpha_j = 1$. Since $\langle n_0, x_j \rangle \le 1$ and $\sum \alpha_j \langle n_0, x_j \rangle = \langle n_0, z_{\max} w \rangle = 1$, every $x_j$ satisfies $\langle n_0, x_j \rangle = 1$.

Applying $\pi_w$ gives $0 \in \operatorname{conv}(\pi_w(E_+))$, where $E_+ := \{x \in \Sigma(K, w) : \langle n_0, x \rangle = 1\}$. By Carathéodory's theorem in $w^\perp \cong \mathbb{R}^2$, $0 = \sum_{i=1}^k \beta_i \pi_w(v_i)$ for $k \le 3$ points $v_i \in E_+$ with $\beta_i > 0$, $\sum \beta_i = 1$. Here $k \neq 1$ (since $0 \notin \partial_{w^\perp}(M)$) and $k \neq 2$ (if $\beta_1 \pi_w(v_1) + \beta_2 \pi_w(v_2) = 0$ with $\pi_w(v_i) \in \partial_{w^\perp}(M)$, central symmetry of $M$ forces $\pi_w(v_2) = -\pi_w(v_1)$, and $w \in \mathcal{S}(K)$ forces $v_2 = -v_1$, contradicting $\langle n_0, v_1 \rangle = \langle n_0, v_2 \rangle = 1$). Thus $k = 3$ and $0 \in \operatorname{int}_{w^\perp}(\operatorname{conv}\{\pi_w(v_1), \pi_w(v_2), \pi_w(v_3)\})$.

Consequently, the three rays $\mathbb{R}_{>0}\pi_w(v_i)$ positively span $w^\perp$, so the six rays $\{\pm \pi_w(v_1), \pm \pi_w(v_2), \pm \pi_w(v_3)\}$ strictly alternate signs in cyclic order around $\partial_{w^\perp}(M)$. Picking $t_1$ with $\gamma(t_1) = v_1$, the unique representatives in $(t_1, t_1 + \pi)$ of $\{\pm v_2\}$ and $\{\pm v_3\}$ yield $t_1 < t_2 < t_3 < t_1 + \pi$ with $\langle n_0, \gamma(t_1) \rangle = +1$, $\langle n_0, \gamma(t_2) \rangle = -1$, and $\langle n_0, \gamma(t_3) \rangle = +1$. $\square$

---

### Lemma 6 (Circle-Map Dichotomy)
*Suppose $R$ satisfies both:*
$$(\mathrm{H1})\quad \forall t \in \mathbb{R},\ R^2(t) \le t + \pi \qquad\text{and}\qquad (\mathrm{H2})\quad \forall t \in \mathbb{R},\ R^3(t) > t + \pi.$$
*Then for any $t_1 < t_2 < t_3 < t_1 + \pi$, at least one of the three open intervals*
$$I_1 := (t_2, t_1 + \pi),\qquad I_2 := (t_3, t_2 + \pi),\qquad I_3 := (t_1, t_3)$$
*contains a compact subinterval $[a, b] \subset I_j$ such that $\gamma([a, b])$ is unilluminable in $K$.*

*Proof.* Suppose for contradiction that no compact subinterval of $I_1$, $I_2$, or $I_3$ is unilluminable. Then for every $u < v$ with $(u, v) \in \{I_1, I_2, I_3\}$ and every $s \in (u, v)$, every $b \in (s, v)$ satisfies $\operatorname{Ill}(s, b)$, whence $R(s) \ge v$. Thus:
- (i) $\forall s \in (t_1, t_3),\ R(s) \ge t_3$;
- (ii) $\forall s \in (t_2, t_1 + \pi),\ R(s) \ge t_1 + \pi$;
- (iii) $\forall s \in (t_3, t_2 + \pi),\ R(s) \ge t_2 + \pi$.

Note that if $s \ge v$, then $R(s) > s \ge v$ automatically; hence for all $s > t_1$, $R(s) \ge t_3$; for all $s > t_2$, $R(s) \ge t_1 + \pi$; and for all $s > t_3$, $R(s) \ge t_2 + \pi$.

By $(\mathrm{H2})$ applied to $t_1$, we cannot simultaneously have $R(t_1) \le t_2$, $R(t_2) \le t_3$, and $R(t_3) \le t_1 + \pi$ (otherwise monotonicity gives $R^3(t_1) \le R^2(t_2) \le R(t_3) \le t_1 + \pi$, contradicting $(\mathrm{H2})$). By cyclic symmetry of $(t_1, t_2, t_3)$ modulo $\pi$ (using $R(t + \pi) = R(t) + \pi$), assume without loss of generality that $R(t_1) > t_2$.

By left-continuity of $R$ at $t_1$ (Lemma 4(1)), there exists $\eta > 0$ such that $s := R(t_1 - \eta) > t_2$. Then by the remark above for $s > t_2$,
$$R^2(t_1 - \eta) = R(s) \ge t_1 + \pi > (t_1 - \eta) + \pi,$$
contradicting $(\mathrm{H1})$. $\square$

---

### Lemma 7 (Horizontal Rigidity Lemma)
*Let $K_\gamma = \operatorname{conv}(\Sigma(K, w))$ have $0 \in \operatorname{int}(K_\gamma)$, let $n_0 \in K_\gamma^\circ$ with $\langle n_0, w \rangle > 0$, and let $c_1 = \gamma(s_1)$, $c_2 = \gamma(s_2)$ with $s_1 < s_2 < s_1 + \pi$ satisfy $\langle n_0, c_1 \rangle = +1$ and $\langle n_0, c_2 \rangle = -1$. If there exists a compact subinterval $[a, b] \subset (s_2, s_1 + \pi)$ such that $A := \gamma([a, b])$ is unilluminable in $K$, then $n_0 \in K^\circ$.*

*Proof.* Set $p_1 := \pi_w(c_1)$ and $p_2 := \pi_w(c_2)$ in $w^\perp$. Since $s_1 < s_2 < s_1 + \pi$, the vectors $p_1, p_2$ are positively oriented and form a basis of $w^\perp$. Let $L : w^\perp \to \mathbb{R}^2$ be the unique invertible linear map satisfying $L(p_1) = (-1, -1)$ and $L(p_2) = (+1, -1)$. Because $\det\begin{pmatrix}-1 & 1 \\ -1 & -1\end{pmatrix} = +2 > 0$, $L$ preserves counterclockwise cyclic order. Define the linear map $T : \mathbb{R}^3 \to \mathbb{R}^3$ by
$$T(v) := \big(L(\pi_w(v)),\ \langle n_0, v \rangle\big).$$
Since $\langle n_0, w \rangle > 0$, $\ker(T) = \{0\}$, so $T \in \operatorname{GL}_3(\mathbb{R})$ maps $w$ to $(0, 0, \langle n_0, w \rangle)$ with positive third coordinate. Replacing $K$ by $\widetilde{K} := T(K)$ (which preserves central symmetry, the upward vertical direction $+e_3$, $\Sigma$, and illumination, with $M' := L(M) = \pi_{e_3}(\widetilde{K})$ and $\widetilde{K}_\gamma = T(K_\gamma) \subset \{-1 \le z \le 1\}$), we have:
- $\widetilde{c}_1 := T(c_1) = (-1, -1, +1) \in \widetilde{K}$, $\widetilde{c}_2 := T(c_2) = (+1, -1, -1) \in \widetilde{K}$,
- $-\widetilde{c}_1 = (+1, +1, -1) \in \widetilde{K}$, $-\widetilde{c}_2 = (-1, +1, +1) \in \widetilde{K}$,
- $n_0$ transforms to $e_3 = (0, 0, 1)$, and every $\widetilde{a} = (x, y, z) \in \widetilde{A} := T(A) \subset T(\gamma) \subset \widetilde{K}_\gamma$ satisfies $|z| \le 1$, with $(x, y) \in \partial M'$ lying in the open counterclockwise boundary arc from $(+1, -1)$ to $(+1, +1)$.

We claim that every $\widetilde{a} = (x, y, z) \in \widetilde{A}$ satisfies **$x > 1$** and **$|y| < 1$**:
1. *Proof of $x > 1$:* The ray from $(0, 0)$ through $(x, y)$ crosses the chord $S_0 := [(1, -1), (1, 1)] \subset M'$ at a point $(1, y_0)$ with $|y_0| < 1$, so convexity of $M'$ gives $x \ge 1$. If $x = 1$ for some $\widetilde{a}_0 = (1, y_0, z_0) \in \widetilde{A}$, then $(1, y_0) \in \partial M' \cap \operatorname{relint}(S_0)$, so by convexity of $M'$ the entire segment $S_0$ lies in $\partial M'$. By Lemma 2 applied to $\widetilde{K}$, the upper height function $\widetilde{f}$ is affine on $S_0$; since $\widetilde{f}(1, -1) = -1$ and $\widetilde{f}(1, 1) = -1$, we have $\widetilde{f}(1, y) = -1$ for all $y \in [-1, 1]$. Thus every $\widetilde{a} = (1, y, -1) \in \widetilde{A}$ has $|y| < 1$. For any $u = (u_x, u_y, u_z) \in F_{\widetilde{a}}(\widetilde{K})$, we have $u_x + y u_y - u_z = 1$ while $u_x \pm u_y - u_z \le 1$, forcing $u_y = 0$ and $u_x - u_z = 1$. Hence the single vector $(-1, 0, +1)$ satisfies $\langle (-1, 0, 1), u \rangle = -1 < 0$ for all $u \in F(\widetilde{A})$, contradicting unilluminability of $\widetilde{A}$ in $\widetilde{K}$. Therefore $x > 1$ for every $\widetilde{a} \in \widetilde{A}$.
2. *Proof of $|y| < 1$:* Suppose $y \ge 1$ for some $\widetilde{a} = (x, y, z) \in \widetilde{A}$ (with $x > 1$).
   - If $y > 1$, the segment from $(-1, 1) \in M'$ to $(x, y) \in M'$ crosses the line $\{X = 1\}$ at $(1, Y)$ with $Y = 1 + \frac{2}{x + 1}(y - 1) > 1$, and $(1, 1)$ lies strictly between $(1, -1) \in M'$ and $(1, Y)$, hence in the interior of the triangle $\operatorname{conv}\{(-1, 1), (1, -1), (x, y)\} \subseteq M'$, contradicting $(1, 1) \in \partial M'$.
   - If $y = 1$, then $(1, 1) \in \partial M'$ lies in the relative interior of the chord $[(-1, 1), (x, 1)] \subset M'$, so $[(-1, 1), (x, 1)] \subset \partial M'$. By Lemma 2, $\widetilde{f}$ is affine on $[(-1, 1), (x, 1)]$; since $\widetilde{f}(-1, 1) = +1$ and $\widetilde{f}(1, 1) = -1$, we obtain $z = \widetilde{f}(x, 1) = -x < -1$, contradicting $|z| \le 1$.
   - The case $y \le -1$ is identical by reflection $y \mapsto -y$, using $\widetilde{c}_1 = (-1, -1, +1)$ and $\widetilde{c}_2 = (+1, -1, -1)$. Thus $|y| < 1$ for all $\widetilde{a} \in \widetilde{A}$.

Now let $\widetilde{a} = (x, y, z) \in \widetilde{A}$ and let $u = (u_x, u_y, u_z) \in F_{\widetilde{a}}(\widetilde{K}) \subset \widetilde{K}^\circ$. Since $\pm \widetilde{c}_1, \pm \widetilde{c}_2 \in \widetilde{K}$, we have
$$|(u_x - u_z) + u_y| = |\langle u, -\widetilde{c}_1 \rangle| \le 1 \qquad\text{and}\qquad |(u_x - u_z) - u_y| = |\langle u, \widetilde{c}_2 \rangle| \le 1,$$
which combine to $|u_y| + |u_x - u_z| \le 1$. Setting $W := u_x - u_z$ (so $u_z = u_x - W$ and $|u_y| + |W| \le 1$), the active equality $\langle u, \widetilde{a} \rangle = 1$ becomes
$$1 = x u_x + y u_y + z(u_x - W) = (x + z) u_x + y u_y - z W.$$
Since $x > 1$ and $z \ge -1$, we have $x + z > 0$, while $|y| < 1$ and $|z| \le 1$ give
$$(x + z) u_x = 1 - y u_y + z W \ge 1 - |y|\,|u_y| - |z|\,|W| \ge 1 - |u_y| - |W| \ge 0.$$
Hence **$u_x \ge 0$**. Moreover, if $u_x = 0$, every inequality above is an equality: $|y|\,|u_y| = |u_y|$ with $|y| < 1$ forces $u_y = 0$, leaving $-z W = 1$ with $|W| \le 1$ and $|z| \le 1$; since $W = -u_z$, we get $z u_z = 1$ with $|u_z| \le 1$, hence $u_z = z = \pm 1$ and therefore **$u = (0, 0, \pm 1)$**.

Finally, because $\widetilde{A}$ is compact and unilluminable in $\widetilde{K}$, there exist $k \in \{2, 3, 4\}$, points $\widetilde{a}_1, \dots, \widetilde{a}_k \in \widetilde{A}$, normals $u^{(i)} \in F_{\widetilde{a}_i}(\widetilde{K})$, and weights $\lambda_i > 0$ with $\sum_{i=1}^k \lambda_i u^{(i)} = 0$. Taking the first coordinate gives $\sum_{i=1}^k \lambda_i u^{(i)}_x = 0$. Since $\lambda_i > 0$ and $u^{(i)}_x \ge 0$ for every $i$, we have $u^{(i)}_x = 0$ and thus $u^{(i)} \in \{(0, 0, +1), (0, 0, -1)\}$ for every $i$. Since $\sum \lambda_i u^{(i)} = 0$, both $(0, 0, +1)$ and $(0, 0, -1)$ appear in $\widetilde{K}^\circ$. Pulling back via $T^*$ yields $n_0 \in K^\circ$. $\square$

---

### Completion of Proof of Theorem 1

Let $K = -K \subset \mathbb{R}^3$ ($0 \in \operatorname{int}(K)$) and $w \in \mathcal{S}(K)$ with $L_K(\gamma|_{[0, 2\pi]}) < 12$.
- If $\Sigma(K, w)$ lies in a 2-dimensional plane through $0$, Lemma 1 immediately gives $u_1, u_2 \neq 0$ with $\{\pm u_1, \pm u_2\}$ illuminating $\Sigma(K, w)$.
- Assume $\Sigma(K, w)$ is non-planar, and suppose for contradiction that $\{\pm u_1, \pm u_2\}$ fails to illuminate $\Sigma(K, w)$ for all $u_1, u_2 \neq 0$. By Lemma 4(3), the reach function $R$ satisfies $(\mathrm{H1})$: $\forall t \in \mathbb{R},\ R^2(t) \le t + \pi$.
- We claim $(\mathrm{H2})$ also holds: $\forall t \in \mathbb{R},\ R^3(t) > t + \pi$. Indeed, if $R^3(t_0) \le t_0 + \pi$ for some $t_0 \in \mathbb{R}$, set $s_0 := t_0$, $s_1 := R(s_0)$, $s_2 := R(s_1)$, $s_3 := R(s_2) \le s_0 + \pi$. By Lemma 4(2) and Lemma 3, each of the three closed arcs $\gamma([s_0, s_1])$, $\gamma([s_1, s_2])$, $\gamma([s_2, s_3])$ is unilluminable and hence has $K$-variation at least $2$. By additivity of variation and central symmetry $\gamma(t + \pi) = -\gamma(t)$,
  $$L_K(\gamma|_{[0, 2\pi]}) = 2 L_K(\gamma|_{[s_0, s_0 + \pi]}) \ge 2\big(L_K(\gamma|_{[s_0, s_1]}) + L_K(\gamma|_{[s_1, s_2]}) + L_K(\gamma|_{[s_2, s_3]})\big) \ge 2(2 + 2 + 2) = 12,$$
  contradicting $L_K(\gamma|_{[0, 2\pi]}) < 12$.
- Thus both $(\mathrm{H1})$ and $(\mathrm{H2})$ hold. By Lemma 5, there exist $n_0 \in K_\gamma^\circ$ with $\langle n_0, w \rangle > 0$ and $t_1 < t_2 < t_3 < t_1 + \pi$ with $\langle n_0, \gamma(t_1) \rangle = +1$, $\langle n_0, \gamma(t_2) \rangle = -1$, $\langle n_0, \gamma(t_3) \rangle = +1$.
- By Lemma 6, at least one of the three open intervals $I_1 = (t_2, t_1 + \pi)$, $I_2 = (t_3, t_2 + \pi)$, $I_3 = (t_1, t_3)$ contains a compact subinterval $[a, b]$ with $\gamma([a, b])$ unilluminable in $K$.
  - If $[a, b] \subset I_1 = (t_2, t_1 + \pi)$, apply Lemma 7 to $(n_0, t_1, t_2)$.
  - If $[a, b] \subset I_2 = (t_3, t_2 + \pi)$, shift by $+\pi$ to $[a + \pi, b + \pi] \subset (t_3 + \pi, t_2 + 2\pi)$ and apply Lemma 7 to $(n_0, t_2 + \pi, t_3 + \pi)$: indeed $\langle n_0, \gamma(t_2 + \pi) \rangle = -\langle n_0, \gamma(t_2) \rangle = +1$, $\langle n_0, \gamma(t_3 + \pi) \rangle = -\langle n_0, \gamma(t_3) \rangle = -1$, and $\gamma([a + \pi, b + \pi]) = -\gamma([a, b])$ is unilluminable in $K$.
  - If $[a, b] \subset I_3 = (t_1, t_3)$, shift by $+\pi$ to $[a + \pi, b + \pi] \subset (t_1 + \pi, t_3 + \pi)$ and apply Lemma 7 to $(n_0, t_3, t_1 + \pi)$: indeed $\langle n_0, \gamma(t_3) \rangle = +1$, $\langle n_0, \gamma(t_1 + \pi) \rangle = -1$, and $t_3 < t_1 + \pi < t_3 + \pi$.
- In all three cases, Lemma 7 yields **$n_0 \in K^\circ$** (and $-n_0 \in K^\circ$ by central symmetry).
- Therefore $+n_0 \in F_{\gamma(t_1)}(K) \cap F_{\gamma(t_3)}(K)$ and $-n_0 \in F_{\gamma(t_2)}(K) \cap F_{\gamma(t_1 + \pi)}(K)$. Consequently each of the three closed arcs $\gamma([t_1, t_2])$, $\gamma([t_2, t_3])$, and $\gamma([t_3, t_1 + \pi])$ is unilluminable in $K$ (since $0 = \frac{1}{2} n_0 + \frac{1}{2}(-n_0)$), so $R(t_1) \le t_2$, $R(t_2) \le t_3$, and $R(t_3) \le t_1 + \pi$. By monotonicity of $R$, $R^3(t_1) \le t_1 + \pi$, contradicting $(\mathrm{H2})$. $\square$

---

## Proof of Theorem 2

Let $K = -K \subset \mathbb{R}^3$ ($0 \in \operatorname{int}(K)$) be a compact centrally symmetric convex body that is not a parallelepiped.
1. Place $K$ in John's position by an invertible linear map $M_*^{-1} \in \operatorname{GL}_3(\mathbb{R})$ so that $\widetilde{K} := M_*^{-1}(K) = -\widetilde{K}$ satisfies $B^3 \subseteq \widetilde{K}$ (note that the halved difference body is $\widetilde{S} = \frac{1}{2}(\widetilde{K} - \widetilde{K}) = \widetilde{K}$). Since $\widetilde{K}$ is not a parallelepiped, John's mean-width cube rigidity theorem ([Aiger–Har-Peled–Žužić 2026, Theorem 3]) gives $\int_{S^2} h_{\widetilde{K}}(u)\,d\tilde{\sigma}(u) < \frac{3}{2}$.
2. By the short-shadow theorem ([Aiger–Har-Peled–Žužić 2026, Theorem 5]), there exists a segment-free direction $w_* \in \mathcal{S}(\widetilde{K})$ whose radial shadow-boundary curve $\gamma_{w_*} : [0, 2\pi] \to \Sigma(\widetilde{K}, w_*)$ satisfies $L_{\widetilde{K}}(\gamma_{w_*}|_{[0, 2\pi]}) < 12$.
3. By Theorem 1, there exist $u_1, u_2 \in \mathbb{R}^3 \setminus \{0\}$ such that $\{\pm u_1, \pm u_2\}$ illuminates $\Sigma(\widetilde{K}, w_*)$ in $\widetilde{K}$. Meanwhile $\{+w_*, -w_*\}$ illuminates $\partial \widetilde{K} \setminus \Sigma(\widetilde{K}, w_*)$. Hence the three opposite pairs $\{\pm w_*, \pm u_1, \pm u_2\}$ illuminate $\partial \widetilde{K}$.
4. Applying $M_*$ transfers these three opposite pairs to $\{\pm M_* w_*, \pm M_* u_1, \pm M_* u_2\}$ illuminating $\partial K$.
5. To pass to symmetric homothetic covering: by the compactness argument behind the equivalence of covering and illumination ([Hadwiger 1960], [Boltyanski 1960]; in the form of [Aiger–Har-Peled–Žužić 2026, Proposition 1]), for the six directions $\{\pm d_1, \pm d_2, \pm d_3\}$ illuminating $\partial K$ there exists $N \ge 1$ such that $K \subseteq \bigcup_{i=1}^3 \big((\operatorname{int}(K) - \frac{1}{N} d_i) \cup (\operatorname{int}(K) + \frac{1}{N} d_i)\big)$. Setting $v_i := \frac{1}{N} d_i$ and $\lambda := \max\big(\frac{1}{2},\ \max_{x \in K} \min_{i \in \{1,2,3\}, \sigma \in \{\pm 1\}} \|x - \sigma v_i\|_K\big) \in (0, 1)$ yields $K \subseteq \bigcup_{i=1}^3 ((\lambda K + v_i) \cup (\lambda K - v_i))$.
6. For the lower bound $c_\pm(K) \ge 6$: any two opposite pairs $\{\pm d_1, \pm d_2\}$ span at most a 2-dimensional plane $P \subset \mathbb{R}^3$; choosing $n \in P^\perp \setminus \{0\}$ and $x \in \partial K$ maximizing $\langle n, x \rangle$ gives $n / h_K(n) \in F_x(K)$ orthogonal to $\pm d_1, \pm d_2$, so none of the four vectors illuminates $x$. Hence $c_\pm(K) = 6$, and $c(K) \le c_\pm(K) = 6$. $\square$

---

## Six Smaller Balls in Three-Dimensional Normed Spaces

Let $X$ be a three-dimensional real normed space with closed unit ball $B$, and write $B(c, \rho) = c + \rho B$ for the closed ball of radius $\rho$ centred at $c$; its diameter is $2\rho$. For a bounded set $S \subset X$, let $b_X(S)$ be the least number of sets of diameter smaller than $\operatorname{diam}(S)$ whose union is $S$. Boltyanski and Gohberg conjectured that $b_X(S) \le 2^n$ for every bounded set $S$ in an $n$-dimensional normed space, with equality if and only if $\bar S$ and the unit ball are homothetic parallelepipeds, where $\bar S$ denotes, in the words of [Wang–Xue–Zong 2022, Section 1], "the completion of the convex hull of $S$". We use the statement as given there; they cite [Boltyanski–Gohberg 1985, pp. 75, 92] (we have not read the book). The conjecture is open for $n \ge 3$ [Wang–Xue–Zong 2022; Lian–Wu 2021, Conjecture 1]. For a centrally symmetric bounded set $S$ one has $b_X(S) \le b_X(B) \le c(B)$ [Zong 2020, Section 4, (4.6)], so Lassak's bound $c(B) \le 8$ gives $b_X(S) \le 8$ in dimension three (cf. [Zong 2020, Remark 5]). Theorem 3 identifies the equality case for centrally symmetric compact convex sets and lowers the bound to six in all other cases. Part 1 below is an immediate consequence of Theorem 2 and this inclusion; we record it. We found no earlier statement of Theorem 3 or of the six-ball cover in Part 2 (searched arXiv, Zenodo, the web, and the 51 works citing [Lassak 1984] listed by Semantic Scholar, on 5 December 2026; the OpenAlex citation list was not retrievable that day); this is not a claim of priority.

**Theorem 3.** *Let $A \subset X$ be a centrally symmetric compact convex set with $D := \operatorname{diam}(A) > 0$.*

1. *If $B$ is not a parallelepiped, there are $r \in (0, 1)$ and three points $v_1, v_2, v_3$ such that $A$ is covered by the six closed balls of radius $rD/2$ centred at $c \pm (D/2)v_i$, where $c$ is the centre of $A$. Each ball has diameter $rD < D$.*
2. *If $B$ is a parallelepiped and $A$ is not a homothet of $B$, then $A$ is covered by six closed balls of a common radius $(1 - \delta/2)D/2$ for some $\delta \in (0, 1]$ defined in the proof.*
3. *If $A$ and $B$ are homothetic parallelepipeds, $A$ is covered by eight closed balls of radius $D/4$, and any covering of $A$ by sets of diameter smaller than $D$ has at least eight members.*

*Consequently $b_X(A) \le 6$ unless $A$ and $B$ are homothetic parallelepipeds, in which case $b_X(A) = 8$.*

Covering by six closed balls of diameter smaller than $D$ gives a partition into six sets of diameter smaller than $D$ (assign each point to the first ball containing it), which is the last sentence.

*Proof.* Translate the centre of $A$ to $0$ and scale so that $D = 2$; balls and diameters scale with $X$. For $x \in A$ we have $-x \in A$, so $2\|x\| = \|x - (-x)\| \le 2$. Hence $A \subseteq B$.

*Part 1.* In linear coordinates $X = \mathbb{R}^3$ and $B$ is a compact convex set with $B = -B$ and $0 \in \operatorname{int} B$. If $B$ is not a parallelepiped, Theorem 2(2) applied to $K = B$ gives $\lambda \in (0, 1)$ and $v_1, v_2, v_3$ with $B \subseteq \bigcup_i ((\lambda B + v_i) \cup (\lambda B - v_i))$. The sets $\lambda B \pm v_i$ are the closed balls $B(\pm v_i, \lambda)$, and they cover $A \subseteq B$. Take $r = \lambda$.

*Part 3.* If $B$ is a parallelepiped, a linear isomorphism maps $B$ onto the cube $C = [-1, 1]^3$ and the norm onto the maximum norm $\|x\|_\infty = \max_i |x_i|$. If $A$ is a homothet of $C$, then $A = C$ by $A \subseteq C$ and $\operatorname{diam} A = 2$. Two distinct vertices of $C$ differ by $2$ in some coordinate, so the eight vertices are pairwise at distance $2$, and a set of diameter smaller than $2$ contains at most one of them. The eight balls $B(s/2, 1/2)$, $s \in \{\pm 1\}^3$, are the eight octant cubes of $C$ and cover it.

*Part 2.* Keep the coordinates of Part 3 and assume $A \ne C$. If $A$ contained all eight vertices it would contain their convex hull $C$, so some vertex $v \notin A$; then $-v \notin A$ by symmetry. Applying the coordinate sign changes that send $v$ to $\mathbf{1} = (1, 1, 1)$ (these are isometries of $\|\cdot\|_\infty$ that preserve $C$ and central symmetry), we may assume $v = \mathbf{1}$. Put $\delta := \operatorname{dist}_\infty(\mathbf{1}, A)$. Since $A$ is compact and $\mathbf{1} \notin A$, $\delta > 0$; since $0 \in A$, $\delta \le 1$; and $\operatorname{dist}_\infty(-\mathbf{1}, A) = \delta$ by symmetry. Put $e = \delta/2$. For the six sign vectors $s \in \{\pm 1\}^3 \setminus \{\pm \mathbf{1}\}$, the balls $B(es, 1 - e)$ cover $A$:

Let $x \in A$. Call coordinate $i$ *positive-compatible* if $x_i \ge \delta - 1$ and *negative-compatible* if $x_i \le 1 - \delta$. Because $\delta \le 1$, every coordinate is compatible with at least one sign. If no coordinate were positive-compatible, every $x_i < \delta - 1$, so $0 \le x_i + 1 < \delta$ for all $i$ and $\|x - (-\mathbf{1})\|_\infty < \delta$, contradicting $\operatorname{dist}_\infty(-\mathbf{1}, A) = \delta$. Symmetrically, some coordinate is negative-compatible. Choosing for each coordinate a compatible sign, with at least one $+$ and at least one $-$, gives a mixed sign vector $s \ne \pm \mathbf{1}$. For each $i$: if $s_i = +1$, then $\delta - 1 \le x_i \le 1$, so $-(1 - e) \le x_i - e \le 1 - e$; if $s_i = -1$, then $-1 \le x_i \le 1 - \delta$, so $-(1 - e) \le x_i + e \le 1 - e$. Hence $\|x - es\|_\infty \le 1 - e = 1 - \delta/2 < 1$. Undoing the normalisation gives radius $(1 - \delta/2)D/2$ and diameter $(1 - \delta/2)D < D$. $\square$

This covering step is the Lean theorem `LassakSix.cube_cover` (see the Formal Verification section).

**Proposition 4 (the radius in Part 2 is attained).** *For $0 < \delta \le 1$ let*
$$A_\delta := \{x \in [-1, 1]^3 : |x_1 + x_2 + x_3| \le 3(1 - \delta)\}.$$
*Then $\operatorname{dist}_\infty(\pm\mathbf{1}, A_\delta) = \delta$; six closed balls of a common radius $\rho$ cover $A_\delta$ if and only if $\rho \ge 1 - \delta/2$; and in every covering of $A_\delta$ by six closed balls with arbitrary radii, some radius is at least $1 - \delta/2$. For $0 < \delta < 1$, $A_\delta$ is a centrally symmetric convex body of diameter $2$. For $0 < \delta \le 2/3$, $A_\delta$ contains the six vertices $s \ne \pm\mathbf{1}$ of $C$, so it cannot be covered by fewer than six sets of diameter smaller than $2$.*

*Proof.* Every $x \in A_\delta$ has some $x_i \le 1 - \delta$ (otherwise $x_1 + x_2 + x_3 > 3(1 - \delta)$), so $\|x - \mathbf{1}\|_\infty \ge \delta$; the point $p = (1 - \delta)\mathbf{1} \in A_\delta$ attains $\delta$, and $-\mathbf{1}$ follows by symmetry. Put $u = \min(1, 3(1 - \delta))$, so $1 - \delta \le u \le 1$. The point $p$, the three cyclic permutations of $(1, u, -1)$ and their negatives lie in $A_\delta$: all coordinates lie in $[-1, 1]$, the coordinate sum of $p$ is $3(1 - \delta)$, and the other six have coordinate sum $\pm u$ with $u \le 3(1 - \delta)$. These seven points are pairwise at distance at least $2 - \delta$: $p$ is at distance $2 - \delta$ from each of the six (a coordinate $\mp 1$ against $1 - \delta$); an opposite pair, or two distinct cyclic permutations, have a coordinate $1$ against $-1$; a permutation against the negative of a different permutation has distance $\ge 1 + u \ge 2 - \delta$. Among six balls covering seven points, one ball contains two of them, and its radius is at least $(2 - \delta)/2 = 1 - \delta/2$. Conversely the six balls of Part 2 with radius $1 - \delta/2$ cover $A_\delta$ because $A_\delta \subseteq C$ has distance at least $\delta$ from $\pm\mathbf{1}$. The points $(1, u, -1)$ and $(-1, -u, 1)$ are at distance $2$, and $A_\delta \subseteq C$, so the diameter is $2$; for $\delta < 1$ the set has interior points near $0$. For $\delta \le 2/3$ the mixed vertices have coordinate sum $\pm 1$ with $1 \le 3(1-\delta)$, so they lie in $A_\delta$, and they are pairwise at distance $2$. $\square$

The statements on $\operatorname{dist}_\infty(\pm\mathbf{1}, A_\delta) \ge \delta$, the seven-point separation, the radius lower bound with arbitrary radii, and the "if and only if" for a common radius are Lean theorems in `CubeCover.lean`. The diameter, interior and "at least six sets" statements are proved here only.

**Corollary 5 (bounded centrally symmetric sets; proved on paper, not formalised).** *Let $S \subset X$ be a bounded centrally symmetric set with $D := \operatorname{diam}(S) > 0$, and let $\hat S$ be its closed convex hull. Then $b_X(S) \le 6$ unless $\hat S$ and $B$ are homothetic parallelepipeds, in which case $b_X(S) = 8$.*

*Proof.* If $S$ is symmetric about $c$, so are its convex hull and the closure of that hull; $\hat S$ is compact and convex, and $\operatorname{diam}(\hat S) = D$ because the norm is convex and continuous. If $\hat S$ and $B$ are not homothetic parallelepipeds, Theorem 3 covers $\hat S \supseteq S$ by six closed balls of diameter smaller than $D$, so $b_X(S) \le 6$. Otherwise normalise as in the proof of Theorem 3, so that $\hat S = C = [-1, 1]^3$ with the maximum norm and $D = 2$. The eight balls of Part 3 cover $C \supseteq S$, so $b_X(S) \le 8$. For the lower bound, let $\operatorname{cl} S$ be the closure of $S$; it is compact, and in $\mathbb{R}^3$ the convex hull of a compact set is compact, so $\operatorname{conv} \operatorname{cl} S = \hat S = C$. Every extreme point of the convex hull of a set lies in that set, so each vertex $v$ of $C$ lies in $\operatorname{cl} S$. Suppose $S = S_1 \cup \dots \cup S_m$ with $\operatorname{diam}(S_j) < 2$ for all $j$, and put $\eta := 2 - \max_j \operatorname{diam}(S_j) > 0$. For each vertex $v$ choose $s_v \in S$ with $\|s_v - v\|_\infty < \eta/2$. For distinct vertices $v \ne w$, $\|s_v - s_w\|_\infty > \|v - w\|_\infty - \eta = 2 - \eta \ge \operatorname{diam}(S_j)$ for every $j$, so no $S_j$ contains two of the eight points $s_v$. Hence $m \ge 8$, and $b_X(S) = 8$. $\square$

If $\bar S$ in the conjecture above is read as the closed convex hull $\hat S$, Corollary 5 is its three-dimensional case for centrally symmetric sets, including the equality case. We do not claim this reading: "completion" also has the meaning of a diametrically complete superset in normed spaces, and under that meaning the equality clause is a different condition, which we have not examined. The bound $b_X(S) \le 8$ for these sets was known (see above).

*Remarks.* (i) Convexity cannot simply be dropped from the equality case of Theorem 3: the eight vertices of $C$ need eight sets of smaller diameter, but they do not form a parallelepiped; Corollary 5 handles this through $\hat S$. (ii) The radius in Part 2 depends on $\delta$, so there is no uniform ratio $r < 1$ over all sets $A$ in Part 2: by Proposition 4, the best common ratio for $A_\delta$ is $1 - \delta/2 \to 1$ as $\delta \to 0$. (iii) Part 1 uses Theorem 2, whose formal proof builds on the Lean formalization of Aiger, Har-Peled and Žužić (arXiv:2611.32334).

---

## Formal Verification (Lean 4) and Independent Computational Audit

### 1. Lean 4 Formalization (Kernel-Verified, Zero `sorry`)
The complete proofs of Theorem 1, Theorem 2 (for both origin-centered and arbitrary-center centrally symmetric convex bodies in $\mathbb{R}^3$, in both homothetic-covering and opposite-direction illumination forms), and the matching lower bound $c_\pm(K) \ge 6$ are formally verified in Lean `v4.33.1` against stock Mathlib `v4.33.1`, building directly on the verified John-position cube-rigidity and short-shadow-boundary modules of Aiger–Har-Peled–Žužić (`arXiv:2611.32334`):

- `lean/LassakChallenge.lean`: standalone specification with zero custom definitions (imports only `Mathlib.Analysis.Convex.Basic` and `Mathlib.Analysis.InnerProductSpace.PiL2`).
- `lean/LassakSolution.lean` (`218` total / `196` non-comment lines): proves all four theorem statements in `LassakChallenge.lean` verbatim.
- `lean/Solution/Lassak/DualIllum.lean` (`494` total / `460` non-comment lines): polar body $K^\circ$, active dual face $F_x(K)$, dual illumination equivalence, compactness of $\operatorname{conv}(F(A))$, Carathéodory circuit characterization, and openness of compact-set illumination.
- `lean/Solution/Lassak/ReachAndPlanar.lean` (`1,179` total / `1,106` non-comment lines): central symmetry of the radial shadow curve, 2D symmetric 2-pair illumination, Lemma 1, Lemma 2, Lemma 3, Lemma 4 (reach function $R$), and Lemma 6 (circle-map dichotomy).
- `lean/Solution/Lassak/RigidityAndMain.lean` (`1,410` total / `1,303` non-comment lines): Lemma 5 (3-point supporting plane of $K_\gamma$), Lemma 7 (Horizontal Rigidity Lemma via explicit dual basis without matrix inversion), Theorem 1 (`sharp_12_two_cut_shadow`), symmetric Boltyanski equivalence, Theorem 2 (`lassak_1984_three_opposite_pairs`, `lassak_1984_centrally_symmetric_3d_main`), and `two_opposite_pairs_insufficient`.

Verification checks performed (2 December 2026, Apple Silicon macOS):
- `lake build LassakChallenge LassakSolution`: `Build completed successfully (8741 jobs)` with zero errors and zero warnings across all four Lassak proof files (`3,301` total / `3,065` non-comment lines).
- Kernel `#print axioms`: all five theorems (`lassak_1984_origin_symmetric_3d`, `lassak_1984_centrally_symmetric_3d`, `lassak_1984_three_opposite_pairs_illumination`, `lassak_1984_two_opposite_pairs_insufficient`, `Hadwiger3D.Lassak.sharp_12_two_cut_shadow`) depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.
- Kernel `Expr` type check: every theorem in `LassakSolution` has the identical kernel `Expr` type and `levelParams = []` (`kind = thmInfo`) as its counterpart in `LassakChallenge`.
- Static cleanliness check (`scripts/check_clean.py`): `0` forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `#eval`, `run_cmd`, `implemented_by`, `extern`, `unsafe`, `macro`, `elab`, `initialize`) across `LassakSolution.lean` and `Solution/Lassak/*.lean`.

### 2. Independent Numerical Audit (`verify_theorem.py`)
Running `python3 verify/verify_theorem.py` (floating-point LP/Hull audit via SciPy HiGHS; runtime 42.99 s on Apple Silicon macOS in the version-4 run, 265 s in the version-5 fresh run on a shared machine, see `logs/verify_theorem.log`) confirms the following. It tests Theorems 1 and 2 only, not Theorem 3, Proposition 4 or Corollary 5, and it exits with a nonzero code if the benchmark file is missing:
- **Cube sharpness** (`[-1, 1]^3`, $w = (1, 1, 1)/\sqrt{3}$): $L_K(\Sigma(K, w)) = 12.00000000$, cycle length `6`, `has_2cut = False`.
- **Lemma 7 random audit** (`300` random centrally symmetric 3-polytopes, `2,253` active vertex-facet pairs): $\min u_x = -1.951799 \times 10^{-16}$ (nonnegative to floating-point precision), maximum equality error $\|u - (0, 0, \pm 1)\|_2 = 6.284428 \times 10^{-16}$ whenever $u_x < 10^{-6}$, `flat skipped = 0`.
- **Benchmark suite audit** (all centrally symmetric polytopes and their polars from `x60_benchmark_suite.json` across `50` directions): `total = 10,598` `(K, w)` pairs, `no2cut = 1,442`, `min_LK_no2cut = 12.00000000`, `r3_fail = 0` (every non-2-cut pair satisfies $R^3(t_0) \le t_0 + m$), and `H0_supports_K = 224/1442`.

### 3. Lean 4 Check of the Cube Cover (new in v5)

`lean/CubeCover.lean` (imports `Mathlib` only) works in `Fin 3 -> Real` ($\mathbb{R}^3$), whose Mathlib metric is the maximum of the coordinate distances, i.e. the maximum norm. With `center` $\delta$ the six points $(\delta/2)s$ for the mixed sign vectors $s$, it proves:

- `cube_cover`: if $0 < \delta \le 1$, $|x_i| \le 1$ for all $i$, and $x$ is at distance at least $\delta$ from both $(1,1,1)$ and $(-1,-1,-1)$, then $\operatorname{dist}(x, \mathrm{center}(\delta, k)) \le 1 - \delta/2$ for some $k$. This is the covering step of Theorem 3, Part 2.
- `sharpSlab_corner_distances`, `sharpPoint_zero_corner_distance`, `sharpPoint_mem`, `sharpPoint_separated`: the distance statements of Proposition 4 and the seven points with pairwise distance at least $2 - \delta$ (for $0 \le \delta \le 1$).
- `sharpSlab_six_radius_lower_bound`: every covering of $A_\delta$ by six closed balls, with arbitrary centres and radii, has a radius at least $1 - \delta/2$.
- `sharpSlab_cover_radius_iff`: for $0 < \delta \le 1$, six closed balls of a common radius $\rho$ cover $A_\delta$ if and only if $1 - \delta/2 \le \rho$.

These are internal statements of the file; there is no separate challenge file for them, so a reader should compare them with the text directly. Not formalised: the passage from an arbitrary three-dimensional norm to the maximum norm, the inclusion $A \subseteq B$, the choice of an omitted corner and the sign change, Parts 1 and 3 of Theorem 3 (Part 1 is the formal Theorem 2 applied to the unit ball, plus the paper argument), the diameter, interior and six-vertex statements of Proposition 4, and Corollary 5.

Fresh check (6 December 2026, Apple M5 Max, 18 cores, Lean 4.33.1, Mathlib v4.33.1, from a fresh unzip of the archive with Mathlib dependencies copied from a matching local build): `lake build LassakChallenge LassakSolution CubeCover` exited with code 0 (`Build completed successfully (8745 jobs)`, 312 s wall time with the Mathlib build reused). The `#print axioms` lines at the end of `CubeCover.lean` report `[propext, Classical.choice, Quot.sound]` for all seven theorems; `audit/Axioms.lean` reports the same for the four theorems of Theorem 2, and `audit/CompareTypes.lean` (after compiling `audit/ChkStmt.lean` to an `.olean`) reports `typesEqual=true` for all four. In version 5 the docstrings of the statement and solution files no longer name a conjecture; only comments changed, and `CompareTypes.lean` run against the unmodified version-4 `ChkStmt.lean` also reports `typesEqual=true` for all four. The static scan `sh scripts/check_clean_proof_files.sh` (run in `lean/`; it applies `scripts/check_clean.py` to `LassakSolution.lean`, `CubeCover.lean` and `Solution/Lassak/*.lean`) finds none of `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `#eval` and the other listed tokens; the statement file `LassakChallenge.lean` and the audit files contain `sorry` or `#eval` by design and are not scanned. Mutation test: replacing the radius $1 - \delta/2$ in `cube_cover` by $1 - \delta/2 - \delta/8$ makes Lean report errors (exit code 1), and the dependent theorems then depend on `sorryAx`. Logs are in `logs/`.

---

## Scope and Limits

- Theorems 1 and 2 and their Lean proofs are unchanged from version 4. Theorem 2 builds on the Lean formalization of Aiger, Har-Peled and Žužić (arXiv:2611.32334); the John-position and short-shadow modules are theirs.
- In Theorem 3, the reduction from an arbitrary three-dimensional norm to the formal statements, Parts 1 and 3, parts of Proposition 4, and all of Corollary 5 are proved on paper only (listed in Section 3 of the Formal Verification).
- Theorem 3 assumes central symmetry. The general Boltyanski–Gohberg question for sets that are not centrally symmetric is not addressed, nor is $c(K) \le 6$ for non-symmetric bodies.
- In the parallelepiped case the covering radius depends on the distance $\delta$ to an omitted corner; there is no uniform ratio below $1$.
- We could not read Lassak (1984) or the Boltyanski–Gohberg book; statements attributed to them are as reported in the sources named in the text.
- The numerical audit (`verify_theorem.py`) uses floating point, is not part of the proof, and does not test Theorem 3, Proposition 4 or Corollary 5.
- Specialists have not reviewed this note.

## AI Disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

---

## References

- D. Aiger, S. Har-Peled, and G. Žužić, *Hadwiger's Covering Conjecture in Three Dimensions*, arXiv:2611.32334 (v1 24 November 2026, v3 27 November 2026).
- V. G. Boltyanski, *The problem of illuminating the boundary of a convex body*, Izv. Moldav. Fil. AN SSSR 76 (1960), 77–84.
- V. Boltyanski and I. Gohberg, *Results and Problems in Combinatorial Geometry*, Cambridge University Press (1985); not read, cited as in [Wang–Xue–Zong 2022] and [Lian–Wu 2021].
- H. Hadwiger, *Ungelöste Probleme Nr. 20*, Elem. Math. 12 (1957), 121.
- H. Hadwiger, *Ungelöste Probleme Nr. 38*, Elem. Math. 15 (1960), 130–131.
- F. John, *Extremum problems with inequalities as subsidiary conditions*, in *Studies and Essays Presented to R. Courant*, Interscience (1948), 187–204.
- J. Wang, F. Xue and C. Zong, *Borsuk's problem in metric spaces*, arXiv:2210.06264v1 (2022). Published as *On Boltyanski and Gohberg's partition conjecture*, Bull. London Math. Soc. 56 (2024), 140–149, doi:10.1112/blms.12919 (we read the arXiv version; the published abstract was checked).
- C. Zong, *A computer program for Borsuk's conjecture*, arXiv:2001.03720v1 (2020).
- W. R. Sun and B.-H. Vritsiou, *On the illumination of 1-symmetric convex bodies*, arXiv:2407.10314 (2024a).
- W. R. Sun and B.-H. Vritsiou, *Illuminating 1-unconditional convex bodies in $\mathbb{R}^3$ and $\mathbb{R}^4$, and certain cases in higher dimensions*, arXiv:2407.11331 (2024b).
- I. Ivanov and C. Strachan, *On the illumination of centrally symmetric cap bodies in small dimensions*, J. Geom. 112 (2021), Paper 5; arXiv:2007.09765.
- G. Livshyts and K. Tikhomirov, *Cube is a strict local maximizer for the illumination number*, Discrete Comput. Geom. (2019); doi:10.1007/s00454-019-00115-9.
- M. Lassak, *Solution of Hadwiger's covering problem for centrally symmetric convex bodies in $E^3$*, J. London Math. Soc. (2) 30 (1984), 501–511; doi:10.1112/jlms/s2-30.3.501.
- Y. Lian and S. Wu, *Divide bounded sets into sets having smaller diameters*, arXiv:2103.10679v2 (2021).
- F. W. Levi, *Überdeckung eines Eibereiches durch Parallelverschiebungen seines offenen Kerns*, Arch. Math. 6 (1955), 369–370.
- A. R. Pullagurla, *Centrally symmetric 3-polytopes with at most 12 vertices are illuminated by three pairs of opposite directions*, Zenodo (2026), doi:10.5281/zenodo.24587488.

## Acknowledgement

We thank Marek Lassak for pointing out Hadwiger's 1960 note (Ungelöste Probleme Nr. 38) as the source of the illumination approach.
