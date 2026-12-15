# Detailed proof of Theorems A and B (every n >= 2)

Supplement to hadwiger-near-cube-explicit.pdf. Statements and prior-work discussion are in the main paper; this file gives the full argument. The construction follows Livshyts and Tikhomirov (arXiv:1710.05070). Notation: eps_n = 1/(8n), r_n = 3/(10n), tau_n = 5/(80n-17), eta = 1/4.

## 2. Preliminaries and Polar Duality

Write $n = m + 1$ with $m \ge 1$. For an affine-normalized body $(1 - \varepsilon_n) Q_n \subseteq K \subseteq Q_n$ (so $0 \in \operatorname{int}(K)$), define the polar body and active dual face at $x \in \partial K$:
$$K^\circ := \{y \in \mathbb{R}^n : \forall z \in K,\ \langle y, z \rangle \le 1\}, \qquad F_x(K) := \{y \in K^\circ : \langle y, x \rangle = 1\}.$$

**Lemma 2.1 (Polar Characterization of Illumination).**
For $x \in \partial K$ and $u \in \mathbb{R}^n \setminus \{0\}$, $u$ illuminates $x$ if and only if $\langle y, u \rangle < 0$ for all $y \in F_x(K)$.

*Proof.* Forward direction: if $x + t u \in \operatorname{int}(K)$ with $t > 0$, choose $\rho > 0$ with $B(x + t u, \rho) \subseteq K$; for any $y \in F_x(K)$ ($y \neq 0$ since $\langle y, x \rangle = 1$), evaluating $y \in K^\circ$ at $z = x + t u + \frac{\rho}{2\|y\|} y \in K$ yields $1 + t \langle y, u \rangle + \frac{\rho}{2}\|y\| \le 1$, so $\langle y, u \rangle < 0$. Converse: if $x + \frac{1}{k+1} u \notin \operatorname{int}(K)$ for all $k \in \mathbb{N}$, Hahn–Banach separation of the open convex set $\operatorname{int}(K)$ from $p_k = x + \frac{1}{k+1} u$ yields $y_k \in K^\circ$ with $\langle y_k, p_k \rangle \ge 1$. Since $0 \in \operatorname{int}(K)$, $K^\circ$ is compact; passing to a convergent subsequence $y_{\varphi(k)} \to y_0 \in K^\circ$ gives $\langle y_0, x \rangle = 1$ (so $y_0 \in F_x(K)$) and $\langle y_0, u \rangle \ge 0$. $\square$

**Lemma 2.2 (Polar $\ell_1$-Bound).**
If $(1 - \varepsilon) Q_n \subseteq K$ and $y \in K^\circ$, then $(1 - \varepsilon)\sum_{i=1}^n |y_i| \le 1$.

*Proof.* Evaluate $\langle y, (1 - \varepsilon) v \rangle \le 1$ at $v \in \{\pm 1\}^n \subset Q_n$ with $v_i = \operatorname{sgn}(y_i)$. $\square$

---

## 3. Step 1: Unified Shrunk Directions $D_{2^n - 2}^{(1/4)}(e)$, Localization, and 1-Parameter Separation

Fix a coordinate axis $d \in \{1, \dots, n\}$ and a sign vector $\sigma \in \{\pm 1\}^{\{1, \dots, n\} \setminus \{d\}}$ indexing the cube edge $e = (d, \sigma)$ of $Q_n$. Identify $\{1, \dots, n\} \setminus \{d\}$ with $\{1, \dots, m\}$ (via `d.succAbove` in Lean).

### 3.1. Unified Direction Family (No $n = 2$ vs. $n \ge 3$ Split)

For every $\tau \in \{\pm 1\}^m \setminus \{-\sigma\}$ and every $\tau_d \in \{\pm 1\}$ (precisely $(2^m - 1)\cdot 2 = 2^n - 2$ pairs), define $u(\tau, \tau_d) \in \mathbb{R}^n$ by
$$u(\tau, \tau_d)_d := \tau_d, \qquad u(\tau, \tau_d)_j := \begin{cases} +\frac{1}{4}\sigma_j & \text{if } \tau_j = \sigma_j, \\ -\sigma_j & \text{if } \tau_j = -\sigma_j \end{cases} \quad (j \neq d).$$
Every coordinate matching $\sigma_j$ is shrunk by $\eta = \frac{1}{4}$, including the two directions with $\tau = \sigma$. This eliminates both the case split between $\tau = \sigma$ and $\tau \neq \sigma$ in Step 1 and the $n = 2$ vs. $n \ge 3$ split in Step 3.

Let $D_{2^n - 2}^{(1/4)}(d, \sigma) := \{u(\tau, \tau_d) : \tau \neq -\sigma,\ \tau_d \in \{\pm 1\}\}$, and define the compact unilluminated residual
$$R(d, \sigma) := \{x \in \partial K : \forall u \in D_{2^n - 2}^{(1/4)}(d, \sigma),\ \neg \mathrm{Illuminates}(K, u, x)\}.$$
Define the explicit 1-parameter $(2^n - 1)$-th direction
$$d_{d, \sigma}(t) := t e_d - \sum_{j \neq d} \sigma_j e_j \qquad (t \in \mathbb{R}).$$
Note $d_{d, \sigma}(t) \neq 0$ because $m \ge 1$.

### 3.2. Step 1A: Dimension-Free Localization

**Lemma 3.1 (Localization).**
If $(1 - \varepsilon_n) Q_n \subseteq K \subseteq Q_n$ ($n \ge 2$), then every $x \in R(d, \sigma)$ satisfies
$$\sigma_j x_j > 1 - r_n \qquad \text{for every } j \neq d.$$

*Proof.* Suppose for contradiction that $\sigma_{j_0} x_{j_0} \le 1 - r_n$ for some $j_0 \neq d$. Define ONE direction $u = u(\tau, \tau_d) \in D_{2^n - 2}^{(1/4)}(d, \sigma)$ depending solely on $x$:
- $\tau_{j_0} := \sigma_{j_0}$ (guaranteeing $\tau \neq -\sigma$),
- for $j \notin \{d, j_0\}$, set $\tau_j := \sigma_j$ if $\sigma_j x_j \le 0$ and $\tau_j := -\sigma_j$ if $\sigma_j x_j > 0$ (so $\tau_j x_j \le 0$ in both cases),
- set $\tau_d := +1$ if $x_d \le 0$ and $\tau_d := -1$ if $x_d > 0$ (so $\tau_d x_d \le 0$).

Take any $y \in F_x(K)$. Set $v_0 := \sigma_{j_0} y_{j_0}$, $p_0 := \max(v_0, 0)$, $m_0 := \max(-v_0, 0)$. For $j \notin \{d, j_0\}$, set $v_j := \tau_j y_j$, $b_j := \max(v_j, 0)$, $g_j := \max(-v_j, 0)$; similarly set $v_d := \tau_d y_d$, $b_d := \max(v_d, 0)$, $g_d := \max(-v_d, 0)$. Define
$$G := m_0 + g_d + \sum_{j \notin \{d, j_0\}} g_j \ge 0, \qquad B := b_d + \sum_{j \notin \{d, j_0\}} b_j \ge 0.$$
Then:
1. $\|y\|_1 = p_0 + G + B$.
2. Since $x \in Q_n$, $\sigma_{j_0} x_{j_0} \in [-1, 1 - r_n]$, and $\tau_j x_j \in [-1, 0]$ for $j \neq j_0$, we have $1 = \langle y, x \rangle \le (1 - r_n) p_0 + G$.
3. Combining (1), (2), and Lemma 2.2 gives $(1 - \varepsilon_n)(p_0 + G + B) \le 1 \le (1 - r_n) p_0 + G$, i.e.
   $$(r_n - \varepsilon_n) p_0 + (1 - \varepsilon_n) B \le \varepsilon_n G.$$
   In particular $G > 0$ (if $G = 0$, then $p_0 = 0$ since $r_n > \varepsilon_n$, contradicting $1 \le (1 - r_n) p_0 + G$).
4. Evaluating $\langle y, u \rangle$ coordinate-by-coordinate (using $u_{j_0} = \frac{1}{4}\sigma_{j_0}$, $u_j = c_j \tau_j$ with $c_j \in \{\frac{1}{4}, 1\}$ for $j \notin \{d, j_0\}$, and $u_d = \tau_d$) gives
   $$\langle y, u \rangle \le \frac{1}{4} p_0 + B - \frac{1}{4} G.$$
5. Because $r_n = \frac{3}{10n} > \frac{2}{8n} = 2\varepsilon_n$ (hence $r_n - \varepsilon_n > \varepsilon_n$) and $\varepsilon_n \le \frac{1}{16} < \frac{1}{5}$ (hence $1 - \varepsilon_n > 4\varepsilon_n$), multiplying $\frac{1}{4} p_0 + B$ by $4\varepsilon_n > 0$ yields
   $$4\varepsilon_n \left(\frac{1}{4} p_0 + B\right) = \varepsilon_n p_0 + 4\varepsilon_n B \le (r_n - \varepsilon_n) p_0 + (1 - \varepsilon_n) B \le \varepsilon_n G,$$
   with strict inequality whenever $(p_0, B) \neq (0, 0)$ (and if $p_0 = B = 0$, $0 < \frac{1}{4} G$ directly). Hence $\langle y, u \rangle \le \frac{1}{4} p_0 + B - \frac{1}{4} G < 0$ for all $y \in F_x(K)$. By Lemma 2.1, $u$ illuminates $x$, contradicting $x \in R(d, \sigma)$. $\square$

### 3.3. Step 1B–1C: Horizontal Lower Bound and 1-Parameter Separation

**Lemma 3.2 (Explicit Horizontal Margin).**
For every $x \in R(d, \sigma)$ and $y \in F_x(K)$,
$$\sum_{j \neq d} \sigma_j y_j \ge \frac{1 - 2\varepsilon_n}{1 - \varepsilon_n} - |y_d|.$$

*Proof.* Set $P := \sum_{j \neq d} \max(\sigma_j y_j, 0)$ and $M := \sum_{j \neq d} \max(-\sigma_j y_j, 0)$, so $\sum_{j \neq d} |y_j| = P + M$ and $\sum_{j \neq d} \sigma_j y_j = P - M$. By Lemma 3.1, $\sigma_j x_j \in (1 - r_n, 1] \subset [0, 1]$, so $1 = \langle y, x \rangle \le |y_d| + P$. Combined with $(1 - \varepsilon_n)(|y_d| + P + M) \le 1$, we get $(1 - \varepsilon_n)(P - M) \ge 2(1 - \varepsilon_n) P + (1 - \varepsilon_n)|y_d| - 1 \ge 2(1 - \varepsilon_n)(1 - |y_d|) + (1 - \varepsilon_n)|y_d| - 1 = 1 - 2\varepsilon_n - (1 - \varepsilon_n)|y_d|$. Dividing by $1 - \varepsilon_n > 0$ gives the result. $\square$

**Lemma 3.3 (Single-Edge 1-Parameter Dichotomy).**
If no $t \in \mathbb{R}$ makes $d_{d, \sigma}(t)$ illuminate all of $R(d, \sigma)$, then there exist $(p^+, y^+)$ and $(p^-, y^-)$ with $p^\pm \in R(d, \sigma)$, $y^\pm \in F_{p^\pm}(K)$, $y^+_d > 0$, $y^-_d < 0$, and
$$\sum_{j \neq d} \sigma_j \left(\frac{y^+_j}{y^+_d} + \frac{y^-_j}{-y^-_d}\right) \le 0.$$

*Proof.* Set $\mathcal{A} := \{(x, y) : x \in R(d, \sigma),\ y \in F_x(K)\}$ (compact as a closed subset of $R(d, \sigma) \times K^\circ$), $h(y) := \sum_{j \neq d} \sigma_j y_j$, and $\delta_0 := \frac{1 - 2\varepsilon_n}{2(1 - \varepsilon_n)} > 0$. By Lemma 3.2, every $(x, y) \in \mathcal{A}$ satisfies $h(y) \ge 2\delta_0 - |y_d|$. In particular, if $y_d = 0$, then $\langle y, d_{d, \sigma}(t) \rangle = -h(y) \le -2\delta_0 < 0$ for all $t \in \mathbb{R}$.

Thus, failing $d_{d, \sigma}(t)$ yields $(x, y) \in \mathcal{A}$ with $y_d \neq 0$ and $h(y) \le t y_d$. Setting $M_0 := \frac{1}{(1 - \varepsilon_n)\delta_0}$, every $(x, y) \in \mathcal{A}$ with $y_d < 0$ has $h(y)/y_d \le M_0$ (for $-\delta_0 \le y_d < 0$, $h(y) \ge \delta_0 > 0 \implies h(y)/y_d \le 0$; for $y_d < -\delta_0$, $|h(y)| \le \|y\|_1 \le \frac{1}{1-\varepsilon_n}$), and symmetrically every $(x, y) \in \mathcal{A}$ with $y_d > 0$ has $h(y)/y_d \ge -M_0$. Evaluating failure at $t = M_0 + 1$ and $t = -M_0 - 1$ yields witnesses $q_0^+ \in \mathcal{A}$ ($y_d > 0$) and $q_0^- \in \mathcal{A}$ ($y_d < 0$).

Set $R_0^+ := h(q_0^+)/q_{0, d}^+$ and $\delta^+ := \min(\delta_0, q_{0, d}^+, \frac{\delta_0}{|R_0^+| + 1}) > 0$. Any $(x, y) \in \mathcal{A}$ with $0 < y_d < \delta^+$ satisfies $h(y) \ge \delta_0$ and hence $h(y)/y_d \ge |R_0^+| + 1 > R_0^+$. Therefore $\inf_{\mathcal{A},\, y_d > 0} h(y)/y_d$ is attained on the nonempty compact set $\mathcal{A} \cap \{y_d \ge \delta^+\}$ at some $(p^+, y^+)$. Symmetrically, $\sup_{\mathcal{A},\, y_d < 0} h(y)/y_d$ is attained on $\mathcal{A} \cap \{y_d \le -\delta^-\}$ at some $(p^-, y^-)$. If $h(y^-)/y^-_d < h(y^+)/y^+_d$, the midpoint $t_{\mathrm{mid}} = \frac{1}{2}(h(y^+)/y^+_d + h(y^-)/y^-_d)$ illuminates every $(x, y) \in \mathcal{A}$, contradiction. Hence $h(y^+)/y^+_d \le h(y^-)/y^-_d$, which rearranges directly to the claimed inequality. $\square$

---

## 4. Step 2: All-Dimension 2-Face $L^1$-Edge-Gradient Coercivity on $Q_m$

Suppose for fixed axis $d$ that no edge $(d, \sigma)$ ($\sigma \in Q_m = \{\pm 1\}^m$) admits an illuminating $d_{d, \sigma}(t)$. Applying Lemma 3.3 to all $2^m$ edges yields localized points $x^\pm(\sigma) \in \mathbb{R}^m$, heights $z^\pm(\sigma) \in \mathbb{R}$ ($z^+ = p^+_d$, $z^- = -p^-_d$), and normalized slopes $a^\pm(\sigma) \in \mathbb{R}^m$ ($a^+_j = y^+_j / y^+_d$, $a^-_j = y^-_j / (-y^-_d)$) such that:
1. $1 - r_n \le \sigma_j x^\pm_j(\sigma) \le 1$ for all $\sigma \in Q_m$ and $j \in \{1, \dots, m\}$.
2. **Cyclic monotonicity:** $\langle a^\pm(\sigma), x^\pm(\sigma) - x^\pm(\tau) \rangle + z^\pm(\sigma) - z^\pm(\tau) \ge 0$ for all $\sigma, \tau \in Q_m$ (obtained by dividing $\langle y^\pm(\sigma), p^\pm(\sigma) - p^\pm(\tau) \rangle \ge 0$ by $|y^\pm_d(\sigma)| > 0$).
3. **Per-edge obstruction:** $\sum_{j=1}^m \sigma_j (a^+_j(\sigma) + a^-_j(\sigma)) \le 0$ for every $\sigma \in Q_m$.

**Theorem 4.1 (Hypercube Cyclic-Monotonicity Coercivity, $m \ge 1$).**
Let $m \ge 1$ and $r \in [0, 1)$ satisfy
$$1 - (3m - 1) r - (m - 2) r^2 > 0 \qquad \text{when } m \ge 2.$$
If $x, a : Q_m \to \mathbb{R}^m$ and $z : Q_m \to \mathbb{R}$ satisfy (1) and (2), then the quadrant sum $S := \sum_{\sigma \in Q_m} \sum_{j=1}^m \sigma_j a_j(\sigma)$ satisfies $S \ge 0$, and $S = 0$ implies that $a(\sigma)$ is constant across all $2^m$ vertices of $Q_m$.

*Proof.* For each vertex $\sigma \in Q_m$ and coordinate $j \in \{1, \dots, m\}$, let $\sigma^{j+}$ and $\sigma^{j-}$ denote $\sigma$ with coordinate $j$ set to $+1$ and $-1$, respectively. Define the double-counted edge sums
$$S_2 := \sum_{\sigma, j} (a_j(\sigma^{j+}) - a_j(\sigma^{j-})) = 2 S, \qquad E_{\mathrm{align}, 2} := \sum_{\sigma, j} |a_j(\sigma^{j+}) - a_j(\sigma^{j-})|,$$
$$E_{\mathrm{trans}, 2} := \sum_{\sigma, j} \sum_{c \neq j} |a_c(\sigma^{j+}) - a_c(\sigma^{j-})|.$$

**Edge inequalities.** For any $(\sigma, j)$, adding the cyclic-monotonicity inequalities for $(\sigma^{j+}, \sigma^{j-})$ and $(\sigma^{j-}, \sigma^{j+})$ cancels $z$ and gives
$$0 \le s_e (x_j(\sigma^{j+}) - x_j(\sigma^{j-})) + \sum_{c \neq j} (a_c(\sigma^{j+}) - a_c(\sigma^{j-}))(x_c(\sigma^{j+}) - x_c(\sigma^{j-})),$$
where $s_e = a_j(\sigma^{j+}) - a_j(\sigma^{j-})$. Since $x_j(\sigma^{j+}) - x_j(\sigma^{j-}) \in [2 - 2r, 2]$ and $|x_c(\sigma^{j+}) - x_c(\sigma^{j-})| \le r$ for $c \neq j$, setting $\mathrm{tr}_e := \sum_{c \neq j} |a_c(\sigma^{j+}) - a_c(\sigma^{j-})|$ gives (for both signs of $s_e$)
$$s_e \ge -\frac{r}{2(1 - r)} \mathrm{tr}_e \qquad \text{and} \qquad |s_e| \le s_e + \frac{r}{1 - r} \mathrm{tr}_e.$$
Summing the second inequality over all $(\sigma, j)$ gives the global edge estimate
$$E_{\mathrm{align}, 2} \le S_2 + \frac{r}{1 - r} E_{\mathrm{trans}, 2}. \tag{E}$$

If $m = 1$, then $E_{\mathrm{trans}, 2} = 0$, so (E) immediately gives $0 \le E_{\mathrm{align}, 2} \le S_2 = 2S$, and $S = 0 \implies E_{\mathrm{align}, 2} = 0 \implies a$ is constant.

**2-face inequalities ($m \ge 2$).** Fix $(\sigma, j, k)$ with $j \neq k$, and let $v_0 = (+,+)$, $v_1 = (+,-)$, $v_2 = (-,-)$, $v_3 = (-,+)$ in $(j, k)$-coordinates (sharing $\sigma_c$ for $c \notin \{j, k\}$). Let
$$e_T = a_j(v_0) - a_j(v_3), \quad e_B = a_j(v_1) - a_j(v_2), \quad e_R = a_k(v_0) - a_k(v_1), \quad e_L = a_k(v_3) - a_k(v_2),$$
$$S_F = e_T + e_B + e_R + e_L, \qquad A_{\mathrm{on}} = |e_T| + |e_B| + |e_R| + |e_L|,$$
$$T_{\mathrm{on}} = |a_k(v_0) - a_k(v_3)| + |a_k(v_1) - a_k(v_2)| + |a_j(v_0) - a_j(v_1)| + |a_j(v_3) - a_j(v_2)|,$$
and for each coordinate $c$, let $\mathrm{perim}(c) := |a_c(v_0) - a_c(v_3)| + |a_c(v_1) - a_c(v_2)| + |a_c(v_0) - a_c(v_1)| + |a_c(v_3) - a_c(v_2)|$ and $L_{\mathrm{off}} := \sum_{c \notin \{j, k\}} \mathrm{perim}(c)$. Note $\mathrm{perim}(j) + \mathrm{perim}(k) = A_{\mathrm{on}} + T_{\mathrm{on}}$.

Define the four ideal diagonal and 4-cycle leading terms:
$$d_1 = (a_j(v_0) - a_j(v_2)) + (a_k(v_0) - a_k(v_2)), \qquad d_2 = (a_j(v_1) - a_j(v_3)) + (a_k(v_3) - a_k(v_1)),$$
$$c_+ = (a_k(v_0) - a_k(v_2)) + (a_j(v_1) - a_j(v_3)), \qquad c_- = (a_j(v_0) - a_j(v_2)) + (a_k(v_3) - a_k(v_1)).$$
- **Diagonals:** From $\langle a(v_0) - a(v_2), x(v_0) - x(v_2) \rangle \ge 0$, using $|a_c(v_0) - a_c(v_2)| \le \frac{1}{2}\mathrm{perim}(c)$, $|2 - (x_j(v_0) - x_j(v_2))| \le 2r$ on $j, k$, and $|x_c(v_0) - x_c(v_2)| \le r$ on $c \notin \{j, k\}$, we obtain $d_1 \ge \mathrm{lb} := -\frac{r}{2}(A_{\mathrm{on}} + T_{\mathrm{on}}) - \frac{r}{4} L_{\mathrm{off}}$, and identically $d_2 \ge \mathrm{lb}$.
- **4-cycles via summation by parts:** Write $w_c(u) := u_c - x_c(u)$, so $|w_c(u)| \le r$ on all coordinates, and on every off-face coordinate $c \notin \{j, k\}$ (where $u_c = \sigma_c$ is constant across $v_0, v_1, v_2, v_3$), shifting by $s_c = \frac{r}{2} \sigma_c$ gives $|w_c(u) - s_c| \le \frac{r}{2}$. Applying summation by parts $\sum_{i=0}^3 u_i (b_i - b_{i+1}) = \sum_{i=0}^3 (u_i - u_{i-1})(b_i - s)$ to the forward 4-cycle $\sum_{i=0}^3 \langle a(v_i), x(v_i) - x(v_{i+1}) \rangle \ge 0$ and the reverse 4-cycle yields $c_+ \ge \mathrm{lb}$ and $c_- \ge \mathrm{lb}$ with the exact same lower bound $\mathrm{lb}$.

All four transverse edge differences satisfy exact signed identities:
$$2(a_k(v_0) - a_k(v_3)) = 2 S_F - (d_2 + c_- + e_T + e_B + 2 e_L), \quad 2(a_k(v_3) - a_k(v_0)) = 2 S_F - (d_1 + c_+ + e_T + e_B + 2 e_R),$$
$$2(a_k(v_1) - a_k(v_2)) = 2 S_F - (d_2 + c_- + e_T + e_B + 2 e_R), \quad 2(a_k(v_2) - a_k(v_1)) = 2 S_F - (d_1 + c_+ + e_T + e_B + 2 e_L),$$
$$2(a_j(v_0) - a_j(v_1)) = 2 S_F - (d_2 + c_+ + e_R + e_L + 2 e_B), \quad 2(a_j(v_1) - a_j(v_0)) = 2 S_F - (d_1 + c_- + e_R + e_L + 2 e_T),$$
$$2(a_j(v_3) - a_j(v_2)) = 2 S_F - (d_2 + c_+ + e_R + e_L + 2 e_T), \quad 2(a_j(v_2) - a_j(v_3)) = 2 S_F - (d_1 + c_- + e_R + e_L + 2 e_B).$$
Bounding each term via $d_1, d_2, c_+, c_- \ge \mathrm{lb}$ and $-e \le \frac{r}{2(1-r)}\mathrm{tr}_e$ (with $\mathrm{tr}_T + \mathrm{tr}_B + \mathrm{tr}_R + \mathrm{tr}_L = T_{\mathrm{on}} + L_{\mathrm{off}}$) gives, for each of the four transverse differences $t_i$, $2|t_i| \le 2 S_F - 2\mathrm{lb} + \frac{r}{1-r}(T_{\mathrm{on}} + L_{\mathrm{off}})$. Summing over $i = 1, 2, 3, 4$ and dividing by $2$ yields
$$T_{\mathrm{on}} \le 4 S_F + 2r A_{\mathrm{on}} + \left(2r + \frac{2r}{1 - r}\right) T_{\mathrm{on}} + \left(r + \frac{2r}{1 - r}\right) L_{\mathrm{off}}.$$

**Global double-counting over all $(\sigma, j, k)$ with $j \neq k$.** Using the pointwise involution identity $g(\sigma^{k+}) + g(\sigma^{k-}) = g(\sigma) + g(\mathrm{flip}(\sigma, k))$, summing over all $\sigma \in Q_m$ and all ordered pairs $(j, k)$ ($j \neq k$) gives exact identities:
$$\sum T_{\mathrm{on}} = 4 E_{\mathrm{trans}, 2}, \qquad \sum S_F = 4(m - 1) S_2, \qquad \sum A_{\mathrm{on}} = 4(m - 1) E_{\mathrm{align}, 2}, \qquad \sum L_{\mathrm{off}} = 4(m - 2) E_{\mathrm{trans}, 2}.$$
Dividing by $4$ and eliminating $E_{\mathrm{align}, 2}$ via (E) gives $(1 - \theta_m) E_{\mathrm{trans}, 2} \le (4 + 2r)(m - 1) S_2$, where
$$(1 - r)(1 - \theta_m) = 1 - (3m - 1) r - (m - 2) r^2 > 0.$$
Therefore $S_2 \ge 0$ (hence $S \ge 0$), and $S = 0 \implies E_{\mathrm{trans}, 2} = 0 \implies E_{\mathrm{align}, 2} = 0 \implies$ every single-coordinate flip preserves $a$, so $a$ is constant on $Q_m$. $\square$

### 4.1. Exact Verification of the Contraction Condition and Parallel Slabs

At $r = r_n = \frac{3}{10(m + 1)}$ with $m \ge 2$ ($n = m + 1 \ge 3$),
$$1 - (3m - 1) r_n - (m - 2) r_n^2 = \frac{10m^2 + 131m + 148}{100(m + 1)^2} = \frac{10n^2 + 111n + 27}{100 n^2} > \frac{1}{10} > 0.$$
Hence Theorem 4.1 applies to both $a^+$ and $a^-$, giving $S^+ \ge 0$, $S^- \ge 0$, and $S^+ + S^- \le 0$, so $S^+ = S^- = 0$ and both $a^+(\sigma) \equiv a^+_c$ and $a^-(\sigma) \equiv a^-_c$ are constant. Evaluating the per-edge obstruction at $\sigma^*_j = \operatorname{sgn}(a^+_{c, j} + a^-_{c, j})$ gives $\sum_{j=1}^m |a^+_{c, j} + a^-_{c, j}| \le 0$, hence $a^-_c = -a^+_c$.

Thus $K$ is trapped inside a single tight parallel slab $c_{\mathrm{lo}} \le \langle n_d, x \rangle \le c_{\mathrm{hi}}$ with normal $n_d = e_d + \sum_{j \neq d} a^+_{c, j} e_j$, attained inside $R(d, \sigma)$ for every $\sigma \in Q_m$ on both sides. Comparing $p^+(\sigma_{\mathrm{opp}}) \in R(d, \sigma_{\mathrm{opp}})$ against $q = (1 - \varepsilon_n)(e_d - \sum_{j \neq d} \sigma_{\mathrm{opp}, j} e_j) \in K$ (where $\sigma_{\mathrm{opp}, j} = +1$ iff $a^+_{c, j} < 0$) yields the uniform slope bound
$$\sum_{j \neq d} |a^+_{c, j}| \le \frac{\varepsilon_n}{2 - \varepsilon_n - r_n} = \frac{5}{80n - 17} = \tau_n \le \frac{5}{143}.$$

---

## 5. Step 3: All-Dimension Neumann $\ell_1$ Missing-Corner Contraction

If no edge $(d, \sigma)$ across all $n$ axes admits an illuminating $d_{d, \sigma}(t)$, Step 2 produces $n$ tight parallel slabs $c_{\mathrm{lo}, i} \le \langle n_i, x \rangle \le c_{\mathrm{hi}, i}$ ($i = 1, \dots, n$) with $n_{i, i} = 1$ and $\sum_{k \neq i} |n_{i, k}| \le \tau_n$.

**Lemma 5.1 (Neumann $\ell_1$ Basis Expansion).**
If $n_1, \dots, n_n \in \mathbb{R}^n$ satisfy $n_{i, i} = 1$ and $\sum_{k \neq i} |n_{i, k}| \le \tau < 1$ for all $i$, then every $y \in \mathbb{R}^n$ has a representation $y = \sum_{i=1}^n \beta_i n_i$ satisfying
$$\sum_{i=1}^n |\beta_i - y_i| \le \frac{\tau}{1 - \tau} \sum_{i=1}^n |y_i|.$$

*Proof.* Define $T : \mathbb{R}^n \to \mathbb{R}^n$ by $(T\beta)_k = \sum_{i=1}^n \beta_i n_{i, k}$. Then $\|T\beta - \beta\|_1 \le \sum_k \sum_{i \neq k} |\beta_i| |n_{i, k}| = \sum_i |\beta_i| \sum_{k \neq i} |n_{i, k}| \le \tau \|\beta\|_1$. If $T\beta = 0$, then $\|\beta\|_1 \le \tau \|\beta\|_1$, so $\beta = 0$; hence $T$ is injective and thus bijective on $\mathbb{R}^n$. Picking $T\beta = y$ gives $\|\beta - y\|_1 = \|T\beta - \beta\|_1 \le \tau \|\beta\|_1 \le \tau(\|y\|_1 + \|\beta - y\|_1)$, i.e., $\|\beta - y\|_1 \le \frac{\tau}{1 - \tau} \|y\|_1$. $\square$

**Proposition 5.2 (Missing-Corner Contraction, All $n \ge 2$).**
Every one of the $2^n$ slab corners $\omega \in \{\pm 1\}^n$ belongs to $K$.

*Proof.* Apply the cube sign-flip $F_\omega(x)_i = \omega_i x_i$ so $\omega \mapsto (+1, \dots, +1)$, replacing $K$ by $K' = F_\omega(K)$, $n_i$ by $n'_i$ ($n'_{i, k} = \omega_i \omega_k n_{i, k}$), and upper bounds by $d_i$. For each axis $i$, Step 2 supplies $q_i \in K' \cap [0, 1]^n$ attaining $\langle n'_i, q_i \rangle = d_i$ (nonnegativity at $k \neq i$ comes from $1 - r_n > 0$; at $k = i$ from $d_i \ge 1 - \varepsilon_n$ and $\sum_{l \neq i} |n'_{i, l}| \le \tau_n \le 1 - \varepsilon_n$).

For every $j \neq i$, the unified shrunk direction $u^{(i, j)} \in D_{2^n - 2}^{(1/4)}(e_i^+)$ with coordinate $+\frac{1}{4}$ at $j$ and $-1$ at all $k \neq j$ (valid for all $n \ge 2$, including $n = 2$) fails to illuminate $q_i$. By Lemma 2.1, there exists $y \in F_{q_i}(K')$ with $\langle y, u^{(i, j)} \rangle \ge 0$, i.e.
$$\frac{1}{4} y_j \ge \sum_{k \neq j} y_k.$$
Writing $P = \sum_k \max(y_k, 0)$ and $N = \sum_k \max(-y_k, 0)$, $q_i \in [0, 1]^n$ gives $1 = \langle y, q_i \rangle \le P$, polar bound gives $N \le \frac{\varepsilon_n}{1 - \varepsilon_n} P$, and the cone bound gives $y_j \ge \frac{4}{5}(P - N) > 0$. Expanding $y = \sum_k \beta_k n'_k$ via Lemma 5.1 gives:
$$\beta_j \ge \left(\frac{4}{5}\!\left(1 - \frac{\varepsilon_n}{1 - \varepsilon_n}\right) - \frac{\tau_n}{1 - \tau_n}\!\left(1 + \frac{\varepsilon_n}{1 - \varepsilon_n}\right)\right) P > 0,$$
$$\sum_{k \neq j} |\beta_k| - \frac{1}{2} \beta_j \le \left(\frac{\tau_n}{1 - \tau_n} - \frac{1}{5} + \left(\frac{11}{5} + \frac{\tau_n}{1 - \tau_n}\right)\frac{\varepsilon_n}{1 - \varepsilon_n}\right) P \le -\frac{76}{5175} P \le 0.$$
Define slacks $s_k(x) := d_k - \langle n'_k, x \rangle \ge 0$ and $M := \max_{i, k} s_k(q_i) \ge 0$. Evaluating $\langle y, q_j - q_i \rangle \le 0$ in the $\{n'_k\}$ basis (with $s_j(q_j) = 0$ and $|s_k(q_j) - s_k(q_i)| \le M$ for $k \neq j$) yields
$$\beta_j s_j(q_i) \le \left(\sum_{k \neq j} |\beta_k|\right) M \le \frac{1}{2} \beta_j M \implies s_j(q_i) \le \frac{1}{2} M.$$
Since this holds for every $(i, j)$, $M \le \frac{1}{2} M \implies M = 0$. Hence $s_k(q_0) = 0$ for all $k$, so $q_0 \in K'$ is the $\omega$-corner of the slab parallelotope. $\square$

### 5.1. Completion of Theorem 1 and Proof of Theorem 2

By strict diagonal dominance ($\tau_n < 1$), the slab map $N(x)_i = \langle n_i, x \rangle$ is invertible; composing with diagonal rescaling $z_i \mapsto \frac{2 z_i - (c_{\mathrm{hi}, i} + c_{\mathrm{lo}, i})}{c_{\mathrm{hi}, i} - c_{\mathrm{lo}, i}}$ gives an affine isomorphism $T(x) + b_0$ mapping $K$ into $Q_n$ and sending the $2^n$ corners of Proposition 5.2 onto $\{\pm 1\}^n$. By $n$-step convex box interpolation (inducting coordinate-by-coordinate from $k = 0$ to $n$ over sign vectors in $\{\pm 1\}^n$), $Q_n \subseteq T(K) + b_0 \subseteq Q_n$, so $K$ is a parallelotope — contradiction. This proves Theorem 1(1); Boltyanski's illumination-to-covering reduction (generalized to $\mathbb{R}^n$ in `Solution/Nd/Basic.lean`) gives Theorem 1(2).

*Proof of Theorem 2 (Difference-Body Cube Stability).* For each coordinate $i \in \{1, \dots, n\}$, let $x_i^{\max}, x_i^{\min} \in K$ attain $\max_{x \in K} x_i$ and $\min_{x \in K} x_i$, and set $t_i := -\frac{1}{2}(x_{i, i}^{\max} + x_{i, i}^{\min})$. Since $\frac{1}{2}(x_i^{\max} - x_i^{\min}) \in S \subseteq Q_n$, we have $x_{i, i}^{\max} - x_{i, i}^{\min} \le 2$, so $K + t \subseteq Q_n$. Conversely, for every sign vector $\sigma \in \{\pm 1\}^n$, $(1 - \alpha)\sigma \in S$, so there exist $a, b \in K + t \subseteq Q_n$ with $\frac{1}{2}(a - b) = (1 - \alpha)\sigma$. Because $|b_i| \le 1$, we get $\sigma_i a_i = 2(1 - \alpha) + \sigma_i b_i \ge 1 - 2\alpha$ for all $i$. By $n$-step convex box interpolation on $K + t$, $(1 - 2\alpha) Q_n \subseteq K + t$. Corollary 3 follows immediately at $\alpha = \frac{1}{16n}$, where $1 - 2\alpha = 1 - \frac{1}{8n}$. $\square$

---
