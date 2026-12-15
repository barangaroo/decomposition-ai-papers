# Detailed proof of Theorem C and Corollary D (R^3)

Supplement to hadwiger-near-cube-explicit.pdf. In the main paper, Theorem I below is Theorem C, Theorem II is Lemma B' (n = 3) with the difference-body form of Theorem C, and Theorem III is Corollary D. The direction family follows Livshyts and Tikhomirov (arXiv:1710.05070). The Lean proofs build on the formalization of Aiger, Har-Peled and Zuzic (arXiv:2611.32334).

## 1. Preliminaries: Polar $\ell_1$-Bound and 3-Step Box Interpolation

Let $Q := [-1, 1]^3 \subset \mathbb{R}^3$. For any compact convex body $K \subset \mathbb{R}^3$ with $0 \in \operatorname{int}(K)$, let $K^\circ := \{y \in \mathbb{R}^3 : \langle y, x \rangle \le 1\ \forall x \in K\}$ be its polar body and $F_x(K) := \{y \in K^\circ : \langle y, x \rangle = 1\}$ the active dual face at $x \in \partial K$. Recall from DualIllum.lean that:
- $d \in \mathbb{R}^3 \setminus \{0\}$ illuminates $x \in \partial K$ if and only if $\langle y, d \rangle < 0$ for all $y \in F_x(K)$;
- a nonempty compact set $U \subseteq \partial K$ fails to be illuminated by any single direction if and only if $0 \in \operatorname{conv}\!\left(\bigcup_{x \in U} F_x(K)\right)$.

### Lemma 1.1 (Polar $\ell_1$-Bound)
*If $(1 - \varepsilon) Q \subseteq K$ ($\varepsilon \in (0, 1)$), then every $y \in K^\circ$ satisfies $(1 - \varepsilon)(|y_0| + |y_1| + |y_2|) \le 1$.*

*Proof.* Set $v := (\operatorname{sgn}(y_0), \operatorname{sgn}(y_1), \operatorname{sgn}(y_2)) \in Q$ (taking $\operatorname{sgn}(0) = 1$). Then $(1 - \varepsilon) v \in K$, so $(1 - \varepsilon)(|y_0| + |y_1| + |y_2|) = \langle y, (1 - \varepsilon) v \rangle \le 1$. $\square$

### Lemma 1.2 (3-Step Convex Box Interpolation)
*Let $K \subset \mathbb{R}^3$ be convex and $c \ge 0$. Suppose that for every sign triple $(s_0, s_1, s_2) \in \{-1, +1\}^3$, there exists $p \in K$ with $s_0 p_0 \ge c$, $s_1 p_1 \ge c$, and $s_2 p_2 \ge c$. Then $c Q \subseteq K$.*

*Proof.* Fix any $x \in c Q$, so $-c \le x_k \le c$ for $k = 0, 1, 2$.
1. For each $(s_1, s_2) \in \{-1, +1\}^2$, interpolate between $p_{+, s_1, s_2} \in K$ ($p_0 \ge c$) and $p_{-, s_1, s_2} \in K$ ($p_0 \le -c$) to obtain $q_{s_1, s_2} \in K$ with $(q_{s_1, s_2})_0 = x_0$, $s_1 (q_{s_1, s_2})_1 \ge c$, and $s_2 (q_{s_1, s_2})_2 \ge c$.
2. For each $s_2 \in \{-1, +1\}$, interpolate between $q_{+, s_2}$ and $q_{-, s_2}$ to obtain $r_{s_2} \in K$ with $(r_{s_2})_0 = x_0$, $(r_{s_2})_1 = x_1$, and $s_2 (r_{s_2})_2 \ge c$.
3. Interpolate between $r_+$ and $r_-$ to obtain $x \in K$. $\square$

---

## 2. Theorem I: Asymmetric Near-Cube Hadwiger $c(K) \le 7$ Theorem

**Theorem I.** *Let $K \subset \mathbb{R}^3$ be a compact convex body with nonempty interior that is not a parallelepiped. Suppose there exist an invertible continuous linear map $A : \mathbb{R}^3 \simeq_L \mathbb{R}^3$ and translation $b \in \mathbb{R}^3$ such that*
$$\frac{19}{20} Q \subseteq A(K) + b \subseteq Q.$$
*Then $\partial K$ is illuminated by 7 nonzero directions, and there exist $r \in (0, 1)$ and $v_1, \dots, v_7 \in \mathbb{R}^3$ with $K \subseteq \bigcup_{i=1}^7 (r K + v_i)$ (i.e., $c(K) \le 7$).*

Because illumination, covering, and parallelepipedality are affine invariant, we pass to $K' := A(K) + b$ and assume $\frac{19}{20} Q \subseteq K \subseteq Q$ ($\varepsilon = \frac{1}{20}$), so $0 \in \operatorname{int}(K)$.

For each vertical edge $(s_1, s_2, \pm 1)$ of $Q$ ($s_1, s_2 \in \{-1, +1\}$), define the **6 weighted corner directions** $D_6^{(1/4)}(s_1, s_2) \subset \mathbb{R}^3 \setminus \{0\}$ (shrinking the coordinate opposing the shared edge by $\eta = \frac{1}{4}$):
$$\begin{aligned}
d_0 &= (s_1, s_2, 1), & d_1 &= (s_1, s_2, -1), \\
d_2 &= (\tfrac{1}{4} s_1, -s_2, 1), & d_3 &= (\tfrac{1}{4} s_1, -s_2, -1), \\
d_4 &= (-s_1, \tfrac{1}{4} s_2, 1), & d_5 &= (-s_1, \tfrac{1}{4} s_2, -1),
\end{aligned}$$
and define the compact unilluminated residual
$$U_z(K; s_1, s_2) := \big\{x \in \partial K : \forall i \in \{0, \dots, 5\},\ \neg\mathrm{Illum}(K, d_i, x)\big\}.$$
Applying the cyclic coordinate shifts $E_x(x_0, x_1, x_2) = (x_1, x_2, x_0)$ and $E_y(x_0, x_1, x_2) = (x_2, x_0, x_1)$ gives the corresponding 6-direction sets and residuals for all 12 edges of $Q$. If even one of the 12 residuals is illuminated by a single 7th direction $d_7$, pulling back $D_6^{(1/4)}(e) \cup \{d_7\}$ gives 7 nonzero directions illuminating $\partial K$, hence $c(K) \le 7$.

Assume for contradiction that **all 12 edge residuals are unilluminable**. We prove in three steps that $K$ must be a parallelepiped.

### Step 1: Weighted $D_6^{(1/4)}$ Localization (`residual_z_loc`, `horizontal_active_pos`)
*For every $s_1, s_2 \in \{-1, +1\}$ and every $x \in U_z(K; s_1, s_2)$, we have $s_1 x_0 > \frac{17}{20}$ and $s_2 x_1 > \frac{17}{20}$ (radius $r = \frac{3}{20} = 3\varepsilon$). Moreover, every active functional $y \in F_x(K)$ with $y_2 = 0$ satisfies $s_1 y_0 + s_2 y_1 > 0$.*

*Proof.* By coordinate sign-flip symmetry (`signFlipEquiv`), assume $s_1 = s_2 = 1$. Suppose for contradiction $x_0 \le \frac{17}{20}$, and let $y \in F_x(K)$. Write $y_k = p_k - m_k$ with $p_k = \max(y_k, 0)$ and $m_k = \max(-y_k, 0)$ ($|y_k| = p_k + m_k$). By Lemma 1.1 and $\langle y, x \rangle = 1$,
$$\frac{19}{20}(p_0 + m_0 + p_1 + m_1 + p_2 + m_2) \le y_0 x_0 + y_1 x_1 + y_2 x_2,$$
with $y_0 x_0 \le \frac{17}{20} p_0 + m_0$ (since $x_0 \in [-1, \frac{17}{20}]$). Checking the 4 sign cases of $(x_1, x_2)$:
- If $x_1 \le 0, x_2 \le 0$: $y_1 x_1 \le m_1$ and $y_2 x_2 \le m_2$, yielding $\frac{2}{20} p_0 + \frac{19}{20}(p_1 + p_2) \le \frac{1}{20}(m_0 + m_1 + m_2)$, hence $p_0 + p_1 + p_2 \le \frac{21}{38}(m_0 + m_1 + m_2) < m_0 + m_1 + m_2$ (with $m_0 + m_1 + m_2 > 0$ since $y \neq 0$), so $\langle y, d_0 \rangle = (p_0 + p_1 + p_2) - (m_0 + m_1 + m_2) < 0$. Thus $d_0$ illuminates $x$, contradiction.
- If $x_1 \le 0, x_2 \ge 0$: identically, $d_1 = (1, 1, -1)$ illuminates $x$.
- If $x_1 \ge 0, x_2 \ge 0$: $y_1 x_1 \le p_1$ and $y_2 x_2 \le p_2$, yielding $\frac{2}{20} p_0 + \frac{19}{20}(m_1 + m_2) \le \frac{1}{20}(m_0 + p_1 + p_2)$, whence
  $$\frac{1}{4} p_0 + m_1 + m_2 \le \left(\frac{1}{8} + \frac{1}{19}\right)(m_0 + p_1 + p_2) = \frac{27}{152}(m_0 + p_1 + p_2) < \frac{38}{152}(m_0 + p_1 + p_2) \le \frac{1}{4} m_0 + p_1 + p_2,$$
  so $\langle y, d_3 \rangle = \frac{1}{4} y_0 - y_1 - y_2 < 0$. Thus $d_3$ illuminates $x$, contradiction.
- If $x_1 \ge 0, x_2 \le 0$: identically, $d_2 = (\frac{1}{4}, -1, 1)$ illuminates $x$.

Symmetrically (swapping coordinates $0 \leftrightarrow 1$ and using $d_0, d_1, d_4, d_5$), $x_1 > \frac{17}{20}$. Finally, if $y \in F_x(K)$ has $y_2 = 0$, then $\frac{19}{20}(p_0 + m_0 + p_1 + m_1) \le p_0 + p_1$ gives $m_0 + m_1 \le \frac{1}{19}(p_0 + p_1)$, so $y_0 + y_1 \ge \frac{18}{19}(p_0 + p_1) > 0$. $\square$

### Step 2: 4-Corner Cyclic-Monotonicity Single-Axis Parallel-Slab Rigidity (`four_corner_cyclic_mono`, `single_axis_slab_rigidity`)

Index the 4 vertical corner signs by $\sigma_0 = (1, 1)$, $\sigma_1 = (-1, 1)$, $\sigma_2 = (-1, -1)$, $\sigma_3 = (1, -1)$.

**Lemma 2.1 (4-Corner Cyclic-Monotonicity Coercivity).** *Let $q_0, q_1, q_2, q_3 \in [-1, 1]^2$ satisfy $\sigma_{i, 1} q_{i, 1} \ge \frac{17}{20}$ and $\sigma_{i, 2} q_{i, 2} \ge \frac{17}{20}$ ($r = \frac{3}{20}$), and let $a_0, a_1, a_2, a_3 \in \mathbb{R}^2$ satisfy the 6 pairwise monotonicity inequalities $\langle a_i - a_j, q_i - q_j \rangle \ge 0$ ($i < j$) and the 2 four-cycle inequalities $\sum_{i=0}^3 \langle a_i, q_i - q_{i \pm 1} \rangle \ge 0$. Set $S := \sum_{i=0}^3 \langle a_i, \sigma_i \rangle$ and $M := \max_{i, j \in \{0..3\}} \|a_i - a_j\|_\infty$. Then*
$$\frac{7}{40} M \le S.$$
*In particular, $S \ge 0$, and $S = 0$ forces $a_0 = a_1 = a_2 = a_3$.*

*Proof.* Define the 8 exact unperturbed quantities
$$e_R := a_{0, y} - a_{3, y},\quad e_L := a_{1, y} - a_{2, y},\quad e_T := a_{0, x} - a_{1, x},\quad e_B := a_{3, x} - a_{2, x},$$
$$d_1 := (a_0 - a_2)_x + (a_0 - a_2)_y,\quad d_2 := (a_3 - a_1)_x - (a_3 - a_1)_y,$$
$$c_+ := (a_0 - a_2)_x + (a_1 - a_3)_y,\quad c_- := (a_0 - a_2)_y + (a_3 - a_1)_x.$$
Then $S = e_R + e_L + e_T + e_B = d_1 + d_2 = c_+ + c_-$. Using $|q_i - \sigma_i|_\infty \le r = \frac{3}{20}$ (and shifting $a_i$ by the coordinatewise midpoint $a_{\text{mid}}$ in the 4-cycles so $\|a_i - a_{\text{mid}}\|_\infty \le \frac{M}{2}$):
- Each edge difference $(q_i - q_j) - (\sigma_i - \sigma_j)$ has one coordinate in $[-r, r]$ and the other in $[-2r, 2r]$, so $e_R, e_L, e_T, e_B \ge -\frac{3}{2} r M = -\frac{9}{40} M$.
- Each diagonal error is bounded by $4 r M$, so $d_1, d_2 \ge -2 r M = -\frac{3}{10} M$.
- Each 4-cycle error is bounded by $4 \cdot \frac{M}{2} \cdot 3r = 6 r M$, so $c_+, c_- \ge -3 r M = -\frac{9}{20} M$.

All 24 signed pairwise coordinate differences satisfy exact identities in the 3 dihedral orbits of the square (noting $S = d_1 + d_2 \ge -4 r M$):
- *Aligned edges:* $e_T = S - (e_R + e_L + e_B) \le S + \frac{9}{2} r M$, and $-e_T = S - (d_1 + d_2 + e_T) \le S + \frac{11}{2} r M$ (and identically for $e_B, e_R, e_L$).
- *Diagonals:* $2(a_{0, x} - a_{2, x}) = 2S - (d_2 + c_- + e_L + e_R) \le 2S + 8 r M \implies a_{0, x} - a_{2, x} \le S + 4 r M$; and for the reversed sign, $2(a_{2, x} - a_{0, x}) = S - (e_T + e_B + d_1 + c_+) \le S + 8 r M \implies a_{2, x} - a_{0, x} \le \frac{1}{2} S + 4 r M = S - \frac{1}{2}(d_1 + d_2) + 4 r M \le S + 6 r M$ (and the 6 symmetric permutations).
- *Transverse edges:* $2(a_{0, x} - a_{3, x}) = 2S - (d_2 + c_- + e_L + e_R + 2 e_B) \le 2S + 11 r M \implies a_{0, x} - a_{3, x} \le S + \frac{11}{2} r M$ (and the 7 symmetric permutations).

Taking the maximum over all 24 signed differences initially gives $M \le S + 6 r M = S + \frac{9}{10} M$, whence $\frac{1}{10} M \le S$ and in particular $S \ge 0$. Substituting $S \ge 0$ back into the 4 reversed-diagonal bounds gives $\frac{1}{2} S + 4 r M \le S + 4 r M \le S + \frac{11}{2} r M$, so every one of the 24 signed differences is $\le S + \frac{11}{2} r M = S + \frac{33}{40} M$. Therefore $M \le S + \frac{33}{40} M$, hence $\frac{7}{40} M \le S$. $\square$

**Proposition 2.2 (Single-Axis Parallel-Slab Rigidity).** *If all 4 vertical residuals $U_z(K; \sigma_i)$ ($i = 0, \dots, 3$) are unilluminable, then there exist $a_1, a_2, c_{\mathrm{lo}}, c_{\mathrm{hi}} \in \mathbb{R}$ with $|a_1| + |a_2| \le \frac{1}{36}$ such that $n := (a_1, a_2, 1)$ satisfies $c_{\mathrm{lo}} \le \langle n, x \rangle \le c_{\mathrm{hi}}$ for all $x \in K$, and every $U_z(K; \sigma_i)$ contains both a point attaining $c_{\mathrm{hi}}$ and a point attaining $c_{\mathrm{lo}}$.*

*Proof.* For each $i \in \{0, 1, 2, 3\}$, unilluminability of $U_z(K; \sigma_i)$ gives a finite strictly positive convex combination $\sum_{y \in t_i} w_i(y) y = 0$ with $y \in F_{p_i(y)}(K)$ and $p_i(y) \in U_z(K; \sigma_i)$. Split $t_i = t_i^+ \sqcup t_i^- \sqcup t_i^0$ by the sign of $y_2$. Then $Z_i^+ := \sum_{y \in t_i^+} w_i(y) y_2 = \sum_{y \in t_i^-} w_i(y)(-y_2) =: Z_i^-$. If $Z_i^+ = 0$, then every $y \in t_i$ has $y_2 = 0$, so Step 1 gives $\sum_{y \in t_i} w_i(y)(\sigma_{i,1} y_0 + \sigma_{i,2} y_1) > 0$, contradicting $\sum w_i(y) y = 0$. Hence $Z_i^+ = Z_i^- > 0$, and $t_i^+, t_i^-$ are nonempty.

Define normalized probability weights $w_i^+(y) := \frac{w_i(y) y_2}{Z_i^+}$ on $t_i^+$ and $w_i^-(y) := \frac{w_i(y)(-y_2)}{Z_i^-}$ on $t_i^-$, with slope vectors $a(y) := (y_0 / y_2, y_1 / y_2)$ on $t_i^+$ and $b(y) := (y_0 / (-y_2), y_1 / (-y_2))$ on $t_i^-$. Taking $\langle \cdot, (\sigma_i, 0) \rangle$ of $\sum_{y \in t_i} w_i(y) y = 0$, dividing by $Z_i^+ > 0$, and using $\langle y, (\sigma_i, 0) \rangle > 0$ on $t_i^0$ gives
$$S^+ + S^- := \sum_{i=0}^3 \sum_{y \in t_i^+} w_i^+(y)\langle a(y), \sigma_i \rangle + \sum_{i=0}^3 \sum_{y \in t_i^-} w_i^-(y)\langle b(y), \sigma_i \rangle \le 0.$$
Rewriting $S^+$ as a product-measure expectation over $(y_0, y_1, y_2, y_3) \in \prod_{i=0}^3 t_i^+$:
$$S^+ = \sum_{y_0 \in t_0^+} \dots \sum_{y_3 \in t_3^+} \left(\prod_{i=0}^3 w_i^+(y_i)\right) \sum_{i=0}^3 \langle a(y_i), \sigma_i \rangle.$$
For EVERY 4-tuple $(y_0, y_1, y_2, y_3)$, the supporting-plane inequalities $\langle y_i, p_j(y_j) \rangle \le \langle y_i, p_i(y_i) \rangle$ divide by $y_{i, 2} > 0$ to give $\langle a(y_i), q_i - q_j \rangle \ge z_j - z_i$, so the heights $z_i$ cancel identically on all 6 pairs and both 4-cycles; Lemma 2.1 therefore yields $\sum_{i=0}^3 \langle a(y_i), \sigma_i \rangle \ge \frac{7}{40} M(y_0, \dots, y_3) \ge 0$. By $z$-reflection symmetry, every product-measure term of $S^-$ is likewise $\ge 0$.

Since $S^+ + S^- \le 0$, we obtain $S^+ = S^- = 0$. Every individual product term vanishes, forcing all upper slopes $a(y)$ ($y \in t_i^+$) to equal a single constant $(a_1, a_2) \in \mathbb{R}^2$ and all lower slopes $b(y)$ ($y \in t_i^-$) to equal a single constant $(b_1, b_2) \in \mathbb{R}^2$. Substituting back into the per-edge inequalities yields $\sigma_{i,1}(a_1 + b_1) + \sigma_{i,2}(a_2 + b_2) \le 0$ for all four $\sigma_i \in \{\pm 1\}^2$, forcing $b_1 = -a_1$ and $b_2 = -a_2$.

Set $n := (a_1, a_2, 1)$. For every $i \in \{0, 1, 2, 3\}$, picking $y_i^+ \in t_i^+$ gives $y_i^+ = y_{i, 2}^+ n \in F_{p_i(y_i^+)}(K)$, so $\langle n, x \rangle \le c_{\mathrm{hi}} := 1 / y_{0, 2}^+$ for all $x \in K$, attained at every $p_i(y_i^+) \in U_z(K; \sigma_i)$; symmetrically $y_i^- \in t_i^-$ gives $\langle n, x \rangle \ge c_{\mathrm{lo}} := -1 / (-y_{0, 2}^-)$ attained at every $p_i(y_i^-) \in U_z(K; \sigma_i)$. Finally, evaluating $\langle n, x \rangle \le c_{\mathrm{hi}}$ at $\frac{19}{20}(\operatorname{sgn}(a_1), \operatorname{sgn}(a_2), 1) \in K$ and at $p_{i_{\mathrm{opp}}}(y_{i_{\mathrm{opp}}}^+) \in U_z(K; -\operatorname{sgn}(a_1), -\operatorname{sgn}(a_2))$ (which has $z \le 1$ and opposite horizontal coordinates $> \frac{17}{20}$) yields
$$\frac{19}{20}(|a_1| + |a_2| + 1) \le c_{\mathrm{hi}} \le -\frac{17}{20}(|a_1| + |a_2|) + 1 \implies \frac{36}{20}(|a_1| + |a_2|) \le \frac{1}{20} \implies |a_1| + |a_2| \le \frac{1}{36}. \quad \square$$

### Step 3: 3-Axis Missing-Corner Contraction (`missing_corner_contraction`, `near_cube_standard_illumination`)
Apply Proposition 2.2 to $K$, $E_x(K)$, and $E_y(K)$ to obtain three slab normals
$$n_0 = (1, a_{01}, a_{02}),\quad n_1 = (a_{10}, 1, a_{12}),\quad n_2 = (a_{20}, a_{21}, 1)$$
with off-diagonal $\ell_1$ row sums $\le \frac{1}{36}$, trapping $K$ inside the parallelepiped
$$P := \big\{x \in \mathbb{R}^3 : c_k^{\mathrm{lo}} \le \langle n_k, x \rangle \le c_k^{\mathrm{hi}}\text{ for } k = 0, 1, 2\big\}.$$
We show that every one of the 8 corners of $P$ belongs to $K$. By sign-flip symmetry (`signFlipEquiv`), it suffices to prove this for the $(+1, +1, +1)$ corner $v_{+++}$ solving $\langle n_k, v_{+++} \rangle = c_k^{\mathrm{hi}}$ ($k = 0, 1, 2$).

From the 3 slab-rigidity applications at the $(+1, +1)$ edges, we obtain 3 points $q_0, q_1, q_2 \in K$ hitting $\langle n_k, q_k \rangle = c_k^{\mathrm{hi}}$ ($k = 0, 1, 2$). By Step 1 and $|a_{ij}|$ bounds, $q_0, q_1, q_2 \in [0, 1]^3$. Because $q_0 \in U_x(K; 1, 1)$, $q_1 \in U_y(K; 1, 1)$, and $q_2 \in U_z(K; 1, 1)$, each $q_k$ fails the two shrunk edge-adjacent directions pointing away from the other two axes, giving for every ordered pair $i \neq j \in \{0, 1, 2\}$ an active dual functional $y^{(i, j)} \in F_{q_i}(K)$ satisfying $\frac{1}{4} y_j^{(i, j)} \ge y_i^{(i, j)} + y_k^{(i, j)}$ (where $\{i, j, k\} = \{0, 1, 2\}$).

Define the nonnegative slacks $s_k(x) := c_k^{\mathrm{hi}} - \langle n_k, x \rangle \ge 0$ on $K$ (so $s_0(q_0) = s_1(q_1) = s_2(q_2) = 0$) and let
$$M := \max\big(s_1(q_0),\ s_2(q_0),\ s_0(q_1),\ s_2(q_1),\ s_0(q_2),\ s_1(q_2)\big) \ge 0.$$
Because $N_{\mathrm{mat}}^T = I + A^T$ satisfies $\|A^T \beta\|_1 \le \frac{1}{36}\|\beta\|_1$, every $y \in \mathbb{R}^3$ expands uniquely as $y = \beta_0 n_0 + \beta_1 n_1 + \beta_2 n_2$ with $\|\beta - y\|_1 \le \frac{1}{35}\|y\|_1$ (`near_id_basis_expand`). For $y = y^{(i, j)} \in F_{q_i}(K)$:
- Because $q_i \in [0, 1]^3$, Lemma 1.1 yields $\sum_{l} m_l \le \frac{1}{19} \sum_l p_l$.
- Combined with $\frac{1}{4} y_j \ge y_i + y_k$, we obtain $y_j > 0$, $p_i + p_k \le \frac{1/4 + 1/19}{18/19} y_j = \frac{23}{72} y_j$, and $\|\beta - y\|_1 \le \frac{1}{35}\|y\|_1$, which yields exact rational bounds $\beta_j > 0$ and
  $$|\beta_i| + |\beta_k| \le \frac{54}{121} \beta_j < \frac{1}{2} \beta_j.$$
- Evaluating $\langle y, q_j - q_i \rangle \le 0$ in the $\{n_0, n_1, n_2\}$ basis (using $s_i(q_i) = s_j(q_j) = 0$ and $|s_k(q_j) - s_k(q_i)| \le M$ since $s_k(q_j), s_k(q_i) \in [0, M]$):
  $$\beta_j s_j(q_i) \le \beta_i s_i(q_j) + \beta_k(s_k(q_j) - s_k(q_i)) \le (|\beta_i| + |\beta_k|) M \le \frac{1}{2} \beta_j M \implies s_j(q_i) \le \frac{1}{2} M.$$

Taking the maximum over all 6 ordered pairs $(i, j)$ gives $M \le \frac{1}{2} M$, forcing $M = 0$. Hence $s_0(q_0) = s_1(q_0) = s_2(q_0) = 0$, so $q_0 = v_{+++} \in K$. Repeating for all 8 sign flips shows that all 8 corners of $P$ lie in $K$. By Lemma 1.2 (in the invertible slab coordinates $x \mapsto D^{-1}(N_{\mathrm{mat}} x - m)$), $P \subseteq K \subseteq P$, so $K = P$ is a parallelepiped, contradicting our hypothesis. Thus at least one of the 12 edges admits a 7-direction illumination of $\partial K$, and standard illumination-to-covering equivalence (`covering_of_illuminatesBoundary`) gives $c(K) \le 7$. $\square$

---

## 3. Theorem II: Difference-Body Cube Stability

**Theorem II.** *Let $K \subset \mathbb{R}^3$ be a compact convex body with nonempty interior, and let $S := \frac{1}{2}(K - K)$. If $(1 - \alpha) Q \subseteq S \subseteq Q$ ($0 \le \alpha \le \frac{1}{2}$), then there exists $t \in \mathbb{R}^3$ such that $(1 - 2\alpha) Q \subseteq K + t \subseteq Q$. Consequently, if $K$ is not a parallelepiped and $\frac{39}{40} Q \subseteq A(S) \subseteq Q$ for an invertible linear map $A$, then $\partial K$ is illuminated by 7 nonzero directions and $c(K) \le 7$.*

*Proof* (`diff_body_cube_stability`, `near_cube_diff_body_c7`).
For each coordinate $k \in \{0, 1, 2\}$, let $M_k := \max_{x \in K} x_k$ and $m_k := \min_{x \in K} x_k$, and translate by $t_k := -\frac{1}{2}(M_k + m_k)$. Because $\frac{1}{2}(x_{\max} - x_{\min}) \in S \subseteq Q$, we have $M_k - m_k \le 2$, so $K + t \subseteq Q$. For each corner $\sigma \in \{-1, +1\}^3$, since $(1 - \alpha)\sigma \in S = \frac{1}{2}(K - K)$, there exist $a, b \in K + t \subseteq Q$ with $\frac{1}{2}(a - b) = (1 - \alpha)\sigma$. For every coordinate $k \in \{0, 1, 2\}$, since $-\sigma_k b_k \le 1$, we get $\sigma_k a_k = 2(1 - \alpha) + \sigma_k b_k \ge 1 - 2\alpha$. Applying Lemma 1.2 to $K + t$ gives $(1 - 2\alpha) Q \subseteq K + t \subseteq Q$. Setting $\alpha = \frac{1}{40}$ gives $1 - 2\alpha = \frac{19}{20}$, and Theorem I concludes $c(K) \le 7$. $\square$

---

## 4. Theorem III: High Mean-Width John Rigidity ($I_S > \frac{3}{2} - 10^{-12} \implies c(K) \le 7$)

**Theorem III.** *Let $K \subset \mathbb{R}^3$ be a non-parallelepiped compact convex body with nonempty interior whose halved difference body $S = \frac{1}{2}(K - K)$ is in John's position: $B^3 \subseteq S$, with unit contact vectors $v_1, \dots, v_r \in S^2$ ($r \ge 3$) and positive weights $c_1, \dots, c_r > 0$ satisfying $\sum_{s=1}^r c_s = 3$, $\sum_{s=1}^r c_s \langle v_s, x \rangle \langle v_s, y \rangle = \langle x, y \rangle$, and $|\langle v_s, x \rangle| \le 1$ for all $x \in S$. If*
$$I_S := \int_{S^2} h_S(u)\, d\tilde{\sigma}(u) > \frac{3}{2} - 10^{-12},$$
*then $\partial K$ is illuminated by 7 nonzero directions and $c(K) \le 7$.*

*Proof* (HighMeanWidthJohn.lean).
1. **$L^\infty$-from-$L^1$ cap bound (`sphere_sup_lt_of_integral_lt`).** Set $F(u) := \sum_{s=1}^r c_s |\langle v_s, u \rangle|$ and $g(u) := F(u) - h_S(u) \ge 0$ on $S^2$. As in `JohnMeanWidth.lean`, $\int_{S^2} F\, d\tilde{\sigma} = \frac{3}{2}$, so $\int_{S^2} g\, d\tilde{\sigma} = \frac{3}{2} - I_S < 10^{-12}$. Every $x \in S$ has $\|x\|^2 = \sum c_s \langle v_s, x \rangle^2 \le 3 < 4$, so $h_S$ is $2$-Lipschitz and $F$ is $3$-Lipschitz, making $g$ $5$-Lipschitz on $S^2$. If $g(u_0) \ge M := \frac{1}{1040}$ at some $u_0 \in S^2$, then on the spherical cap $C := \{u \in S^2 : \|u - u_0\| \le \frac{1}{10400}\}$ (normalized area $\tilde{\sigma}(C) = \frac{1}{4 \cdot 10400^2}$ by `σSphere_cap_eq`) we have $g(u) \ge \frac{1}{2080}$, giving
   $$\int_{S^2} g\, d\tilde{\sigma} \ge \frac{1}{2080} \cdot \frac{1}{4 \cdot 10400^2} = \frac{1}{899{,}891{,}200{,}000} > 10^{-12},$$
   contradiction. Thus $F(u) - h_S(u) \le M \|u\|$ for all $u \in \mathbb{R}^3$.
2. **Linear-in-$M$ contact clustering (`john_near_cube_of_high_mean_width`).** For every contact index $t$, $h_S(v_t) = 1$ and $\sum_i c_i \langle v_i, v_t \rangle^2 = 1$, so
   $$\sum_{i=1}^r c_i |\langle v_i, v_t \rangle| (1 - |\langle v_i, v_t \rangle|) = F(v_t) - 1 \le M.$$
   Splitting into $A(t) := \{i : |\langle v_i, v_t \rangle| \ge \frac{3}{4}\}$ and $B(t) := \{i : |\langle v_i, v_t \rangle| < \frac{3}{4}\}$ yields:
   $$\sum_{i \in B(t)} c_i |\langle v_i, v_t \rangle| \le 4 M,\qquad \sum_{i \in A(t)} c_i \langle v_i, v_t \rangle^2 \ge 1 - 4 M,\qquad \sum_{i \in A(t)} c_i \le 1 + \frac{8}{3} M.$$
   Pick $t_1 := 0$. Since $\sum_{B(t_1)} c_i \ge 2 - \frac{8}{3} M$, averaging picks $t_2 \in B(t_1)$ with $|\langle v_{t_2}, v_{t_1} \rangle| \le 3 M$. Since $\sum_{B(t_1) \cap B(t_2)} c_i \ge 1 - \frac{16}{3} M$, averaging picks $t_3 \in B(t_1) \cap B(t_2)$ with $|\langle v_{t_3}, v_{t_1} \rangle| + |\langle v_{t_3}, v_{t_2} \rangle| \le 9 M$. Because $M = \frac{1}{1040} < \frac{1}{72}$, any $i \in A(t_a) \cap A(t_b)$ ($a \neq b$) would violate Cauchy–Schwarz $\frac{9}{4} \le \|s_a v_{t_a} + s_b v_{t_b}\|^2 \le 2 + 18 M$, so $A(t_1), A(t_2), A(t_3)$ are pairwise disjoint. Moreover, for any $y \in \mathbb{R}^3$, $\|\sum y_k v_{t_k}\|^2 \ge (1 - 18 M)\|y\|^2$, so $A(x) := (\langle v_{t_1}, x \rangle, \langle v_{t_2}, x \rangle, \langle v_{t_3}, x \rangle)$ is an invertible continuous linear map with $A(S) \subseteq Q$.
3. **Corner support lower bound.** For every sign triple $(s_0, s_1, s_2) \in \{-1, +1\}^3$, let $u := s_0 v_{t_1} + s_1 v_{t_2} + s_2 v_{t_3}$. Then $\|u\|^2 \le 3 + 54 M \le 4$, so $\|u\| \le 2$. Using disjointness of $A(t_1), A(t_2), A(t_3)$ and the triangle inequality on each cluster (noting $A(t_a) \cup A(t_b) \subseteq B(t_c)$ for distinct $a, b, c$):
   $$F(u) \ge \sum_{k=1}^3 \sum_{i \in A(t_k)} c_i |\langle v_i, v_{t_k} \rangle| - \sum_{j=1}^3 \sum_{i \in B(t_j)} c_i |\langle v_i, v_{t_j} \rangle| \ge 3(1 - 4 M) - 3(4 M) = 3 - 24 M.$$
   Hence $h_S(u) \ge F(u) - 2 M \ge 3 - 26 M = 3 - \frac{1}{40}$. Picking $x \in S$ attaining $\langle x, u \rangle = h_S(u)$, each term $s_k \langle v_{t_k}, x \rangle \le 1$ is forced to satisfy $s_k \langle v_{t_k}, x \rangle \ge \frac{39}{40}$. By Lemma 1.2, $\frac{39}{40} Q \subseteq A(S) \subseteq Q$, and Theorem II gives $c(K) \le 7$. $\square$

---
