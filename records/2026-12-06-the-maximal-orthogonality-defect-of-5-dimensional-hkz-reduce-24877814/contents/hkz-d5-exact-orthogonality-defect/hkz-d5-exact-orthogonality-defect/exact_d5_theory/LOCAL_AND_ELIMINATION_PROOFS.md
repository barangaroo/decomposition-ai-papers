# Exact $d_5$-Elimination, Multilinear Secant-Jacobian Local Maximality, and 9D/13D Absorption Proofs for $D_5 = 328125/32768$

This document gives self-contained mathematical proofs for the analytical components used in the exact global proof of the 5-dimensional HKZ orthogonality defect bound $D_5 = 328125/32768$:

1. **Lemma 1** — Exact 13-variable $d_5$-elimination, the $|z_5| \ge 2$ Dominance Lemma, and the unwrapped 13D monotonicity cut.
2. **Lemma 2** — Elementary rational enclosure for $\psi(t) = \log(1+t)/t$.
3. **Theorem 1** — Self-contained 9D local optimality $\Delta(B_4) \le 4375/1024$ around all 4 unimodular copies of $B_4^*$.
4. **Theorem 2** — Wide 14D multilinear Secant-Jacobian local strict maximality $\Delta(B_5) \le 328125/32768$ across all 8 unimodular copies of $B_5^*$ (and mirrored $\mu_{5,3} = +1/2$ patches), simultaneously covering the entire domain $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$, with exact strict-equality uniqueness over all 32 sign corners.
5. **Theorem 3** — Exact 13D-to-14D 3-way Landing Lemma certifying three explicit wide 13D landing boxes (`B13_WideD`, `B13_WideC`, `B13_Isotropic_1_20`).
6. **Theorem 4** — Exact 9D Full-$\boldsymbol{\mu}_5$ Absorption Theorem certifying four explicit 9D boxes $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ around $B_4^*(\eta_3, \eta_4)$ such that every 5D HKZ-reduced basis with $B_4 \in \mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ satisfies $\Delta(B_5) \le 328125/32768$ for **every** $\boldsymbol{\mu}_5 \in [-1/2, 1/2]^3 \times [-1/2, 0]$ and **every** $d_5 > 0$.
7. **Section 5** — Sharper 9D/13D pruning cuts ($\Psi_9^{++}$ coupled 9D+2D bound and the curated 41-vector $z_5 = 1$ cutting-plane pool).

All symbolic polynomial identities, multilinearity checks, corner minimizations, 32 sign-corner refutations, 2D complement covers, and 6 negative tamper tests are machine-verified in pure Python standard-library `fractions.Fraction` (zero floats, zero CAS) by `exact_d5_theory/certify_wide_local_box.py`.

---

## 0. Notation and Normalized Parameterization

Let $B_5 = (\mathbf{b}_1, \dots, \mathbf{b}_5)$ be any 5-dimensional HKZ-reduced lattice basis (Definition 2.1) with Gram–Schmidt squared norms $d_i = \|\mathbf{b}_i^*\|^2 > 0$ and size-reduced coefficients $\mu_{i,j} \in [-1/2, 1/2]$ ($1 \le j < i \le 5$). By scaling we normalize $d_1 = 1$, and by sign-flipping $\mathbf{b}_2, \mathbf{b}_3, \mathbf{b}_4, \mathbf{b}_5$ (which preserves HKZ reduction, all $d_i$, and all $\mu_{i,j}^2$) we assume without loss of generality that the subdiagonal entries satisfy
$$\mu_{2,1},\; \mu_{3,2},\; \mu_{4,3},\; \mu_{5,4} \in \left[-\frac{1}{2},\, 0\right], \qquad \mu_{3,1},\; \mu_{4,1},\; \mu_{4,2},\; \mu_{5,1},\; \mu_{5,2},\; \mu_{5,3} \in \left[-\frac{1}{2},\, \frac{1}{2}\right].$$

Write $B_4 = (d_2, d_3, d_4, \mu_{2,1}, \mu_{3,1}, \mu_{3,2}, \mu_{4,1}, \mu_{4,2}, \mu_{4,3}) \in \mathbb{R}^9$ for the 4D HKZ-reduced prefix and $\boldsymbol{\mu}_5 = (\mu_{5,1}, \mu_{5,2}, \mu_{5,3}, \mu_{5,4}) \in [-1/2,1/2]^3 \times [-1/2,0]$. Define
$$N_i := d_i + \sum_{j=1}^{i-1} \mu_{i,j}^2 d_j \quad (2 \le i \le 5), \qquad N_5^{(0)}(B_4, \boldsymbol{\mu}_5) := \mu_{5,1}^2 + d_2 \mu_{5,2}^2 + d_3 \mu_{5,3}^2 + d_4 \mu_{5,4}^2 = N_5 - d_5.$$
The squared orthogonality defect factors as
$$\Delta(B_5) = \prod_{i=2}^5 \frac{N_i}{d_i} = \Delta(B_4) \left(1 + \frac{N_5^{(0)}(B_4, \boldsymbol{\mu}_5)}{d_5}\right).$$

For each $\eta = (\eta_3, \eta_4, \eta_5) \in \{-1, +1\}^3$, let $p^*(\eta) = (B_4^*(\eta_3, \eta_4), d_5^*, \boldsymbol{\mu}_5^*(\eta_5))$ denote the unimodular shear copy of the exact 5D witness obtained via $\mathbf{b}'_i = \mathbf{b}_i + s_i \mathbf{b}_1$ with $s_i = (\eta_i + 1)/2 \in \{0, 1\}$ ($i \in \{3, 4, 5\}$):
$$d^* = \left(1,\, \frac{4}{5},\, \frac{4}{5},\, \frac{3}{5},\, \frac{8}{15}\right), \qquad \mu_{2,1}^* = \mu_{3,2}^* = \mu_{4,2}^* = \mu_{4,3}^* = \mu_{5,2}^* = \mu_{5,3}^* = -\frac{1}{2},$$
$$\mu_{3,1}^* = \frac{\eta_3}{2}, \quad \mu_{4,1}^* = \frac{\eta_4}{2}, \quad \mu_{5,1}^* = \frac{\eta_5}{2}, \quad \mu_{5,4}^* = -\frac{1}{3}.$$
At every copy $p^*(\eta)$:
$$N_2^* = \frac{21}{20},\quad N_3^* = N_4^* = N_5^* = \frac{5}{4},\quad N_5^{(0)*} = \frac{43}{60},\quad \frac{N_5^{(0)*}}{d_5^*} = \frac{43}{32},$$
$$\Delta(B_4^*(\eta_3, \eta_4)) = \frac{4375}{1024} =: D_4^*, \qquad \Delta(p^*(\eta)) = \frac{4375}{1024} \cdot \frac{75}{32} = \frac{328125}{32768} =: T_5.$$

---

## 1. Exact 13-Variable $d_5$-Elimination and $|z_5| \ge 2$ Dominance

### Lemma 1 (Exact $d_5$-Elimination, $|z_5| \ge 2$ Dominance, and Unwrapped Monotonicity Cut)
Let $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ be any normalized 5D HKZ-reduced basis.

1. **(Exact $d_5$-elimination.)** For fixed $(B_4, \boldsymbol{\mu}_5)$, the objective $\Delta(B_5) = \Delta(B_4)(1 + N_5^{(0)}(B_4, \boldsymbol{\mu}_5)/d_5)$ is non-increasing (strictly decreasing whenever $\boldsymbol{\mu}_5 \neq \mathbf{0}$) in $d_5 > 0$. Meanwhile, every projected-SVP inequality $Q_k(\mathbf{z}) \ge d_k$ ($k \in \{1, 2, 3, 4\}$, $\mathbf{z} = (z_k, \dots, z_5) \in \mathbb{Z}^{6-k}$) with $z_5 \neq 0$ is algebraically equivalent to the lower bound
   $$d_5 \;\ge\; L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;:=\; \frac{d_k - R_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5)}{z_5^2}, \qquad R_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) := \sum_{m=k}^4 d_m \left(z_m + \sum_{i=m+1}^5 z_i \mu_{i,m}\right)^2,$$
   while projected-SVP inequalities with $z_5 = 0$ and size-reduction inequalities do not involve $d_5$ at all. Consequently, HKZ Definition 2.1 imposes **no upper bound** on $d_5$, and the exact supremum of $\Delta(B_5)$ over all feasible $d_5 > 0$ compatible with a 4D-HKZ-feasible $(B_4, \boldsymbol{\mu}_5)$ is attained at
   $$d_5^{\min}(B_4, \boldsymbol{\mu}_5) := \sup_{\substack{k \in \{1,2,3,4\}\\ \mathbf{z} \in \mathbb{Z}^{6-k},\; z_5 \neq 0}} L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;>\; 0.$$
   In particular, any valid lower bound $d_5^{\text{lb}} \le d_5$ (coming from any finite collection of $(k, \mathbf{z})$ with $z_5 \neq 0$ and/or suffix KZ bounds) yields a sound upper bound $\Delta(B_5) \le \Delta(B_4)(1 + N_5^{(0)} / d_5^{\text{lb}})$.

2. **($|z_5| \ge 2$ Dominance.)** For every normalized 5D HKZ-reduced basis $B_5$, every $k \in \{1, 2, 3, 4\}$, and every integer vector $\mathbf{z} \in \mathbb{Z}^{6-k}$ with $|z_5| \ge 2$,
   $$L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;\le\; \frac{d_k}{4} \;<\; \max\!\left(\frac{1}{2} d_2,\; \frac{2}{3} d_3,\; \frac{3}{4} d_4\right) \;\le\; d_5.$$
   Hence **no** projected-SVP vector with $|z_5| \ge 2$ can ever be tight or improve upon the classical Korkine–Zolotarev suffix bound $M_{\text{KZ}}(B_4) := \max(\frac{1}{2} d_2, \frac{2}{3} d_3, \frac{3}{4} d_4)$. Only $z_5 = 1$ (by $\mathbf{z} \mapsto -\mathbf{z}$ symmetry) need ever be considered.

3. **(Unwrapped 13D Monotonicity Cut.)** Let $\mathcal{B}_{13} = \mathcal{B}_9 \times \mathcal{B}_{\mu_5}$ be a 13D box on which $\Delta(B_4) \le \overline{\Delta}_4 < T_5$, and set $T_{\text{eff}} := T_5 / \overline{\Delta}_4 - 1 > 0$. For any fixed $(k, \mathbf{z})$ with $z_5 = 1$, writing $c_m(\boldsymbol{\mu}) := z_m + \sum_{i=m+1}^5 z_i \mu_{i,m}$, the condition
   $$F_{k,\mathbf{z}}(B_4, \boldsymbol{\mu}_5) := N_5^{(0)}(B_4, \boldsymbol{\mu}_5) - T_{\text{eff}} L_{k, \mathbf{z}}(B_4, \boldsymbol{\mu}_5) \;<\; 0$$
   is **linear in $(d_2, d_3, d_4)$**:
   $$F_{k,\mathbf{z}} = \Bigl(\mu_{5,1}^2 + T_{\text{eff}}(c_1^2 - 1)\mathbf{1}_{k=1}\Bigr) + \sum_{m=2}^4 d_m \Bigl(\mu_{5,m}^2 + T_{\text{eff}}\bigl(c_m^2 \mathbf{1}_{m \ge k} - \mathbf{1}_{m = k}\bigr)\Bigr).$$
   If the box upper bound obtained by taking $\overline{\mu_{5,m}^2}$, $\overline{c_m^2}$, using $\overline{d}_m$ whenever the bracketed coefficient is $\ge 0$ and $\underline{d}_m$ whenever the bracketed coefficient (which occurs only at $m = k \in \{2,3,4\}$) is $< 0$, is strictly negative, then simultaneously $L_{k,\mathbf{z}} > 0$ and $\Delta(B_5) < T_5$ on every feasible point of $\mathcal{B}_{13}$.

### Proof
(1) Every term of $Q_k(\mathbf{z}) = R_{k,\mathbf{z}}(B_4, \boldsymbol{\mu}_5) + z_5^2 d_5$ is independent of $d_5$ except $z_5^2 d_5$; rearranging $Q_k(\mathbf{z}) \ge d_k$ gives $d_5 \ge L_{k,\mathbf{z}}$ directly. For $z_5 = 0$, $Q_k(\mathbf{z})$ does not involve $d_5$, and $d_5$ appears nowhere in size reduction $|\mu_{i,j}| \le 1/2$. Positivity $d_5^{\min} > 0$ follows from $d_5 \ge \frac{3}{4} d_4 > 0$ (2D HKZ on $\pi_4(B_5)$).

(2) Since $R_{k,\mathbf{z}} \ge 0$ and $|z_5| \ge 2 \implies z_5^2 \ge 4$, we have $L_{k,\mathbf{z}} \le d_k / 4$. On any 5D HKZ-reduced basis, the 2D, 3D, and 4D projected suffixes satisfy $d_5 \ge \frac{3}{4} d_4$, $d_5 \ge \frac{2}{3} d_3$, and $d_5 \ge \frac{1}{2} d_2$ (as $d_2 \le \frac{4}{3} d_3 \le \frac{4}{3} \cdot \frac{3}{2} d_5 = 2 d_5$). Furthermore, the 3D prefix satisfies $d_3 \ge \frac{2}{3} d_1 = \frac{2}{3}$, whence $\frac{2}{3} d_3 \ge \frac{4}{9} > \frac{1}{4} = \frac{d_1}{4}$. Comparing level by level:
- $k = 1$: $d_1 / 4 = 1/4 < 4/9 \le \frac{2}{3} d_3 \le M_{\text{KZ}}(B_4) \le d_5$;
- $k = 2$: $d_2 / 4 < \frac{1}{2} d_2 \le M_{\text{KZ}}(B_4) \le d_5$;
- $k = 3$: $d_3 / 4 < \frac{2}{3} d_3 \le M_{\text{KZ}}(B_4) \le d_5$;
- $k = 4$: $d_4 / 4 < \frac{3}{4} d_4 \le M_{\text{KZ}}(B_4) \le d_5$.

(3) Since $d_m > 0$ and every coefficient of $d_m$ is upper-bounded by substituting $\overline{\mu_{5,m}^2}$ and $\overline{c_m^2}$ (as $T_{\text{eff}} > 0$), replacing $d_m$ by $\overline{d}_m$ when the upper-bounded coefficient is $\ge 0$ and by $\underline{d}_m$ when it is $< 0$ yields a valid upper bound on $F_{k,\mathbf{z}}$. If $F_{k,\mathbf{z}} < 0$, then $T_{\text{eff}} L_{k,\mathbf{z}} > N_5^{(0)} \ge 0$, which forces $L_{k,\mathbf{z}} > 0$ and hence $d_5 \ge L_{k,\mathbf{z}} > 0$, giving $N_5^{(0)} / d_5 \le N_5^{(0)} / L_{k,\mathbf{z}} < T_{\text{eff}}$ and therefore $\Delta(B_5) \le \overline{\Delta}_4(1 + N_5^{(0)}/d_5) < \overline{\Delta}_4(1 + T_{\text{eff}}) = T_5$. $\square$

---

## 2. Elementary Rational Enclosure for $\psi(t) = \log(1+t)/t$

### Lemma 2
Define $\psi(t) := \frac{\log(1+t)}{t}$ for $t \in (-1, \infty) \setminus \{0\}$ and $\psi(0) := 1$. Then:
1. $\psi$ is strictly decreasing on $(-1, \infty)$;
2. For all $t \ge 0$, $\psi(t) \ge \dfrac{2}{2 + t}$;
3. For all $t \in (-1, 0]$, $\psi(t) \le \dfrac{2 + t}{2(1 + t)}$.

Consequently, for any interval $[-\alpha, \beta]$ with $0 \le \alpha < 1$ and $\beta \ge 0$,
$$\forall\, t \in [-\alpha, \beta]: \qquad \psi(t) \in \left[\frac{2}{2 + \beta},\;\; \frac{2 - \alpha}{2(1 - \alpha)}\right].$$

### Proof
(1) By the fundamental theorem of calculus, $\psi(t) = \int_0^1 \frac{ds}{1 + s t}$ for all $t > -1$; for every $s \in (0, 1]$, $t \mapsto (1 + s t)^{-1}$ is strictly decreasing on $(-1, \infty)$.

(2) Let $h(t) := \log(1 + t) - \frac{2t}{2 + t}$ for $t \ge 0$. Then $h(0) = 0$ and
$$h'(t) = \frac{1}{1 + t} - \frac{4}{(2 + t)^2} = \frac{t^2}{(1 + t)(2 + t)^2} \ge 0 \qquad (t \ge 0).$$
Thus $\log(1 + t) \ge \frac{2t}{2 + t}$, giving $\psi(t) \ge \frac{2}{2 + t}$ for $t > 0$ (and equality at $t = 0$).

(3) Set $u := -t \in [0, 1)$ and let $k(u) := \frac{u(2 - u)}{2(1 - u)} + \log(1 - u)$. Then $k(0) = 0$ and
$$k'(u) = \frac{(2 - 2u)(1 - u) + u(2 - u)}{2(1 - u)^2} - \frac{1}{1 - u} = \frac{u^2}{2(1 - u)^2} \ge 0 \qquad (u \in [0, 1)).$$
Thus $-\log(1 - u) \le \frac{u(2 - u)}{2(1 - u)}$, giving $\psi(-u) = \frac{-\log(1 - u)}{u} \le \frac{2 - u}{2(1 - u)} = \frac{2 + t}{2(1 + t)}$ for $u > 0$ (and equality at $t = 0$). Combining (1)–(3) yields the stated enclosure. $\square$

---

## 3. Exact Multilinear Secant-Jacobian KKT Theorems (4D and 5D)

Fix any copy $(\eta_3, \eta_4) \in \{-1, +1\}^2$ and any $\mu_{5,3}$-patch sign $s_{53} \in \{-1, +1\}$ (where $s_{53} = -1$ is the canonical patch around $\mu_{5,3}^* = -1/2$ and $s_{53} = +1$ is the mirrored patch around $\mu_{5,3} = +1/2$). Set
$$s_3 := \frac{\eta_3 + 1}{2},\qquad s_4 := \frac{\eta_4 + 1}{2},\qquad s_{53}' := \frac{1 - s_{53}}{2} \;\in\; \{0, 1\}.$$
Introduce the displacements $\delta d_i := d_i - d_i^*$ ($2 \le i \le 5$), $\delta\mu_{5,4} := \mu_{5,4} + \frac{1}{3}$, and the **7 nonnegative inward box coordinates**
$$x_{21} := \mu_{2,1} + \frac{1}{2},\quad x_{31} := \frac{1}{2} - \eta_3 \mu_{3,1},\quad x_{32} := \mu_{3,2} + \frac{1}{2},$$
$$x_{41} := \frac{1}{2} - \eta_4 \mu_{4,1},\quad x_{42} := \mu_{4,2} + \frac{1}{2},\quad x_{43} := \mu_{4,3} + \frac{1}{2},\quad x_{53} := \frac{1}{2} - s_{53}\mu_{5,3},$$
all of which satisfy $x_k \ge 0$ on every size-reduced basis, and set $p_i := \psi(\delta d_i / d_i^*)$ ($2 \le i \le 5$).

### Global Elimination of $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$ and Log Upper Bound
Since $\log u \le u - 1$ for all $u > 0$ (with equality iff $u = 1$) and $-\log(d_i / d_i^*) = -p_i \frac{\delta d_i}{d_i^*}$ identically, we have for every $(B_4, d_5, \boldsymbol{\mu}_5)$ with $d_i > 0$:
$$\log \frac{\Delta(B_4)}{D_4^*} = \sum_{i=2}^4 \left(\log\frac{N_i}{N_i^*} - \log\frac{d_i}{d_i^*}\right) \;\le\; \sum_{i=2}^4 \left(\frac{N_i - N_i^*}{N_i^*} - p_i \frac{\delta d_i}{d_i^*}\right) =: \mathcal{U}_4,$$
and similarly, since $\mu_{5,1}^2 \le \frac{1}{4}$ and $d_2 \mu_{5,2}^2 \le \frac{1}{4} d_2$ for **all** $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$, defining $N_{5,\text{cap}} := d_5 + \frac{1}{4} + \frac{1}{4} d_2 + d_3 \mu_{5,3}^2 + d_4 \mu_{5,4}^2 \ge N_5$:
$$\log \frac{\Delta(B_5)}{T_5} \;\le\; \sum_{i=2}^4 \left(\frac{N_i - N_i^*}{N_i^*} - p_i \frac{\delta d_i}{d_i^*}\right) + \frac{N_{5,\text{cap}} - N_5^*}{N_5^*} - p_5 \frac{\delta d_5}{d_5^*} =: \mathcal{U}_5,$$
with equality $\log(\Delta(B_5)/T_5) = \mathcal{U}_5$ only if $N_i = N_i^*$ ($2 \le i \le 5$) and $|\mu_{5,1}| = |\mu_{5,2}| = 1/2$.

### Active Projected-SVP Polynomials (Independent of $\mu_{5,1}, \mu_{5,2}$)
Consider the 5 active projected-SVP polynomials (plus one auxiliary 4D active polynomial $g_{\text{aux}}$ for Theorem 1), none of which depend on $\mu_{5,1}$ or $\mu_{5,2}$:
$$\begin{aligned}
g_0 &:= Q_1(1-s_3, 1, 1, 0, 0) - 1 = (x_{21}-\eta_3 x_{31})^2 + d_2(\tfrac{1}{2}+x_{32})^2 + d_3 - 1 \ge 0,\\
g_1 &:= Q_1(1-s_4, 1, 0, 1, 0) - 1 = (x_{21}-\eta_4 x_{41})^2 + d_2(\tfrac{1}{2}+x_{42})^2 + d_3(-\tfrac{1}{2}+x_{43})^2 + d_4 - 1 \ge 0,\\
g_2 &:= Q_2(1, 1, 1, 0) - d_2 = d_2(x_{32}+x_{42})^2 + d_3(\tfrac{1}{2}+x_{43})^2 + d_4 - d_2 \ge 0,\\
g_3 &:= Q_3(s_{53}', 1, 1) - d_3 = d_3(x_{43}-s_{53}x_{53})^2 + d_4(\tfrac{2}{3}+\delta\mu_{5,4})^2 + d_5 - d_3 \ge 0,\\
g_4 &:= Q_4(0, 1) - d_4 = d_4(-\tfrac{1}{3}+\delta\mu_{5,4})^2 + d_5 - d_4 \ge 0,\\
g_{\text{aux}} &:= Q_3(0, 1) - d_3 = d_3(-\tfrac{1}{2}+x_{43})^2 + d_4 - d_3 \ge 0.
\end{aligned}$$

### Theorem 1 (Self-Contained 9D Multilinear Secant-Jacobian Local Optimality of $B_4^*$)
Fix $w := 3/10 > 0$. Define the 9 rational-coefficient multilinear functions of $(p_2, p_3, p_4, x_{21}, x_{31}, x_{32}, x_{41}, x_{42}, x_{43})$:
$$\begin{aligned}
\ell_0 &:= \tfrac{5}{4} p_3 - \tfrac{5}{12} p_4 - \tfrac{4}{5} + w, &
\ell_1 &:= p_2 - \tfrac{1}{4} p_3 + \tfrac{17}{12} p_4 - \tfrac{164}{105} - w, &
\ell_2 &:= -p_2 + \tfrac{1}{4} p_3 + \tfrac{1}{4} p_4 + \tfrac{16}{21},
\end{aligned}$$
$$\begin{aligned}
\tilde{\gamma}_{21}^{(4)} &:= \tfrac{20}{21}(1 - x_{21}) - (x_{21} - \eta_3 x_{31})\ell_0 - (x_{21} - \eta_4 x_{41})\ell_1, &
\tilde{\gamma}_{31}^{(4)} &:= \tfrac{4}{5}(1 - x_{31}) + \eta_3(x_{21} - \eta_3 x_{31})\ell_0,\\
\tilde{\gamma}_{32}^{(4)} &:= \tfrac{4}{5}(1 - x_{32}) - (1 + x_{32})\ell_0 - (x_{32} + x_{42})\ell_2, &
\tilde{\gamma}_{41}^{(4)} &:= \tfrac{4}{5}(1 - x_{41}) + \eta_4(x_{21} - \eta_4 x_{41})\ell_1,\\
\tilde{\gamma}_{42}^{(4)} &:= \tfrac{4}{5}(1 - x_{42}) - (1 + x_{42})\ell_1 - (x_{32} + x_{42})\ell_2, &
\tilde{\gamma}_{43}^{(4)} &:= \tfrac{4}{5}(1 - x_{43}) + (1 - x_{43})(\ell_1 + w) - (1 + x_{43})\ell_2.
\end{aligned}$$
Then the following **exact polynomial identity** holds in $\mathbb{Q}[\delta d_2, \delta d_3, \delta d_4, x_{21}, \dots, x_{43}, p_2, p_3, p_4]$ for all $(\eta_3, \eta_4) \in \{-1, +1\}^2$:
$$\mathcal{U}_4 + \ell_0 g_0 + \ell_1 g_1 + \ell_2 g_2 + w g_{\text{aux}} + \tilde{\gamma}_{21}^{(4)} x_{21} + \tilde{\gamma}_{31}^{(4)} x_{31} + d_2 \tilde{\gamma}_{32}^{(4)} x_{32} + \tilde{\gamma}_{41}^{(4)} x_{41} + d_2 \tilde{\gamma}_{42}^{(4)} x_{42} + d_3 \tilde{\gamma}_{43}^{(4)} x_{43} \;\equiv\; 0.$$
Consequently, on any 9D box $\mathcal{B}_9$ around $B_4^*(\eta_3, \eta_4)$ with $d_i > 0$ on which the exact multilinear corner minima of all 9 factors $\ell_0, \ell_1, \ell_2, \tilde{\gamma}_k^{(4)}$ (over the enclosed $p_i$-intervals from Lemma 2 and $x_k$-intervals) are strictly positive, every 4D HKZ-reduced basis $B_4 \in \mathcal{B}_9$ satisfies $\Delta(B_4) \le 4375/1024$ (with equality iff $B_4 = B_4^*(\eta_3, \eta_4)$).

### Proof
Writing $d_m c_m^2 - d_m^* c_m^{*2} = c_m^{*2} \delta d_m + d_m (c_m + c_m^*)(c_m - c_m^*)$ isolates the $(\delta d_2, \delta d_3, \delta d_4)$-coefficients of $(g_0, g_1, g_2)$ into the constant invertible $3 \times 3$ matrix
$$A_3^T = \begin{pmatrix} 1/4 & 1/4 & -1 \\ 1 & 1/4 & 1/4 \\ 0 & 1 & 1 \end{pmatrix}, \qquad (A_3^T)^{-1} = \begin{pmatrix} 0 & 1 & -1/4 \\ 4/5 & -1/5 & 17/20 \\ -4/5 & 1/5 & 3/20 \end{pmatrix},$$
whose exact solution against $-\nabla_{d_2,d_3,d_4}(\mathcal{U}_4 + w g_{\text{aux}})$ yields $(\ell_0, \ell_1, \ell_2)$, after which the $x_k$-coefficients uniquely define $\tilde{\gamma}_k^{(4)}$ with $d_2, d_3$ factoring cleanly out of the $(3,2), (4,2), (4,3)$ terms. Every multiplier is affine-linear (degree $\le 1$) in each of its variables, so its exact minimum over a Cartesian box is attained at a vertex. The full 12-variable polynomial identity and strict multilinearity are verified term-by-term over $\mathbb{Q}$ for all 4 copies in `verify_4d_symbolic_identity()`. If all 9 factors are strictly positive, $\log(\Delta(B_4)/D_4^*) \le \mathcal{U}_4 \le 0$. $\square$

---

### Theorem 2 (Wide 14D Multilinear Secant-Jacobian Local Strict Maximality of $B_5^*$)
Define the 12 rational-coefficient multilinear functions of $(p_2, p_3, p_4, p_5, \delta\mu_{5,4}, x_{21}, \dots, x_{53})$:
$$\begin{aligned}
\lambda_3 &:= \tfrac{15}{16}\bigl(\tfrac{2}{3} - \delta\mu_{5,4}\bigr) p_5, &
\lambda_4 &:= \tfrac{15}{16}\bigl(\tfrac{4}{3} + \delta\mu_{5,4}\bigr) p_5 - \tfrac{4}{5},\\
\lambda_0 &:= \tfrac{5}{4} p_3 - \tfrac{5}{12} p_4 + \bigl(\tfrac{5}{12} - \tfrac{5}{4}\delta\mu_{5,4}\bigr) p_5 - \tfrac{4}{5}, &
\lambda_1 &:= p_2 - \tfrac{1}{4} p_3 + \tfrac{17}{12} p_4 + \bigl(\tfrac{7}{12} + \tfrac{5}{4}\delta\mu_{5,4}\bigr) p_5 - \tfrac{248}{105},\\
\lambda_2 &:= -p_2 + \tfrac{1}{4} p_3 + \tfrac{1}{4} p_4 + \tfrac{1}{4} p_5 + \tfrac{16}{21},
\end{aligned}$$
and the 7 reduced ($d_j$-factored) box multipliers
$$\begin{aligned}
\tilde{\gamma}_{21} &:= \tfrac{20}{21}(1 - x_{21}) - (x_{21} - \eta_3 x_{31})\lambda_0 - (x_{21} - \eta_4 x_{41})\lambda_1, &
\tilde{\gamma}_{31} &:= \tfrac{4}{5}(1 - x_{31}) + \eta_3(x_{21} - \eta_3 x_{31})\lambda_0,\\
\tilde{\gamma}_{32} &:= \tfrac{4}{5}(1 - x_{32}) - (1 + x_{32})\lambda_0 - (x_{32} + x_{42})\lambda_2, &
\tilde{\gamma}_{41} &:= \tfrac{4}{5}(1 - x_{41}) + \eta_4(x_{21} - \eta_4 x_{41})\lambda_1,\\
\tilde{\gamma}_{42} &:= \tfrac{4}{5}(1 - x_{42}) - (1 + x_{42})\lambda_1 - (x_{32} + x_{42})\lambda_2, &
\tilde{\gamma}_{53} &:= \tfrac{4}{5}(1 - x_{53}) + s_{53}(x_{43} - s_{53} x_{53})\lambda_3,\\
\tilde{\gamma}_{43} &:= \tfrac{4}{5}(1 - x_{43}) + (1 - x_{43})\lambda_1 - (1 + x_{43})\lambda_2 - (x_{43} - s_{53} x_{53})\lambda_3.
\end{aligned}$$
Then:
1. **(Exact 16-variable polynomial identity.)** For all 8 sign triples $(\eta_3, \eta_4, s_{53}) \in \{-1, +1\}^3$,
   $$\mathcal{U}_5 + \sum_{a=0}^4 \lambda_a g_a + \tilde{\gamma}_{21} x_{21} + \tilde{\gamma}_{31} x_{31} + d_2 \tilde{\gamma}_{32} x_{32} + \tilde{\gamma}_{41} x_{41} + d_2 \tilde{\gamma}_{42} x_{42} + d_3 \tilde{\gamma}_{43} x_{43} + d_3 \tilde{\gamma}_{53} x_{53} \;\equiv\; 0.$$
2. **(Strict local maximality across all $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$.)** Let $\mathcal{N}_{14} = \mathcal{B}_{13} \times [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$ be any 14D box around $(B_4^*(\eta_3, \eta_4), d_5^*, \mu_{5,3}^{\text{ref}}, -1/3)$ with $d_i > 0$ and $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$ unconstrained. If all 12 multilinear factors $\lambda_0, \dots, \lambda_4, \tilde{\gamma}_{21}, \dots, \tilde{\gamma}_{53}$ are strictly positive at every vertex of the corresponding $(p_2, p_3, p_4, p_5, \delta\mu_{5,4}, x_{21}, \dots, x_{53})$ hyper-rectangle, then every 5D HKZ-reduced basis $B_5 \in \mathcal{N}_{14}$ satisfies
   $$\Delta(B_5) \;\le\; \frac{328125}{32768},$$
   with equality **if and only if** $s_{53} = -1$ and $B_5 = p^*(\eta_3, \eta_4, \pm 1)$ (one of the 8 unimodular copies).

### Proof
By the same exact algebraic identity $d_m c_m^2 - d_m^* c_m^{*2} = c_m^{*2}\delta d_m + d_m(c_m + c_m^*)(c_m - c_m^*)$, the $5 \times 5$ secant Jacobian block of $(g_0, \dots, g_4)$ with respect to $(\delta d_2, \delta d_3, \delta d_4, \delta d_5, \delta\mu_{5,4})$ is **identically block lower-triangular** with constant $3 \times 3$ block $A_3$ and $2 \times 2$ lower-right block
$$D_2(\mathbf{y}) = \begin{pmatrix} 1 & d_4(\tfrac{4}{3} + \delta\mu_{5,4}) \\ 1 & d_4(-\tfrac{2}{3} + \delta\mu_{5,4}) \end{pmatrix}, \qquad \det D_2(\mathbf{y}) \equiv -2 d_4.$$
In the transposed $2 \times 2$ system $D_2(\mathbf{y})^T (\lambda_3, \lambda_4)^T = (p_5/d_5^* - 1/N_5^*,\; -d_4(-\frac{2}{3} + \delta\mu_{5,4})/N_5^*)^T$, the factor $d_4 > 0$ cancels identically from the second row and the $1/N_5^*$ terms cancel identically upon eliminating $\lambda_4$, giving the exact closed forms for $\lambda_3$ and $\lambda_4$ above. Back-substituting into $(A_3^T)^{-1}$ gives $\lambda_0, \lambda_1, \lambda_2$ (with $\delta\mu_{5,4} p_5$ cancelling identically out of $\lambda_2$), and matching the $x_k$-coefficients yields the $d_j$-factored box multipliers $\tilde{\gamma}_k$. All 12 factors have degree $\le 1$ in every variable and satisfy the exact 16-variable polynomial identity over $\mathbb{Q}$ (verified term-by-term for all 8 triples $(\eta_3, \eta_4, s_{53})$ in `verify_5d_symbolic_identity()`).

If every factor is strictly positive at all vertices of the hyper-rectangle, then by multilinearity every factor is strictly positive throughout $\mathcal{N}_{14}$, whence $\log(\Delta(B_5)/T_5) \le \mathcal{U}_5 = -\sum_{a=0}^4 \lambda_a g_a - \sum_k d_{j(k)}\tilde{\gamma}_k x_k \le 0$.

For equality $\Delta(B_5) = T_5$: strict positivity of all 12 factors forces $x_k = 0$ for all 7 box coordinates, $|\mu_{5,1}| = |\mu_{5,2}| = 1/2$, and $g_0 = g_1 = g_2 = g_3 = g_4 = 0$. Setting $x_k = 0$ in $g_0 = g_1 = g_2 = 0$ yields $A_3(\delta d_2, \delta d_3, \delta d_4)^T = \mathbf{0}$, whence $\delta d_2 = \delta d_3 = \delta d_4 = 0$ since $\det A_3 = -5/4 \neq 0$. Then $0 = g_3 - g_4 = d_4^*((1+\mu_{5,4})^2 - \mu_{5,4}^2) - (d_3^* - d_4^*) = \frac{6}{5}(\mu_{5,4} + \frac{1}{3})$ forces $\delta\mu_{5,4} = 0$, and $g_4 = \delta d_5 = 0$ forces $\delta d_5 = 0$. Finally, for each $(\eta_3, \eta_4) \in \{-1,+1\}^2$, of the 8 remaining sign corners $(\mu_{5,1}, \mu_{5,2}, \mu_{5,3}) \in \{-1/2, +1/2\}^3$, the 2 corners with $\mu_{5,2} = \mu_{5,3} = -1/2$ are $p^*(\eta_3, \eta_4, \pm 1)$, while each of the 6 non-canonical corners is explicitly HKZ-infeasible with $Q_1(\mathbf{z}) = 4/5 < 1$:
- $(\mu_{5,2}, \mu_{5,3}) = (-1/2, +1/2)$: $\mathbf{z} = (z_1, 0, -1, 0, 1)$ with $z_1 = -(\mu_{5,1} - \mu_{3,1}) \in \mathbb{Z}$;
- $(\mu_{5,2}, \mu_{5,3}) = (+1/2, -1/2)$: $\mathbf{z} = (z_1, 0, -1, 0, -1)$ with $z_1 = \mu_{3,1} + \mu_{5,1} \in \mathbb{Z}$;
- $(\mu_{5,2}, \mu_{5,3}) = (+1/2, +1/2)$: $\mathbf{z} = (z_1, 0, 0, -1, -1)$ with $z_1 = \mu_{4,1} + \mu_{5,1} \in \mathbb{Z}$.

All 24 non-canonical corners are explicitly asserted $Q_1(\mathbf{z}) = 4/5 < 1$ in `verify_all_32_sign_corners()`. $\square$

---

## 4. Exact 13D-to-14D Landing Lemma and 9D Full-$\boldsymbol{\mu}_5$ Absorption Theorem

### Theorem 3 (Exact 13D-to-14D 3-Way Landing Lemma)
Let $\mathcal{B}_{13} = \mathcal{B}_9 \times [-1/2,1/2]^2 \times \mathcal{I}_{53}(s_{53}) \times [-1/3 - \varepsilon_{54}^-, -1/3 + \varepsilon_{54}^+]$ be a 13D box around $(B_4^*(\eta_3, \eta_4), \cdot, \cdot, s_{53}/2, -1/3)$ with $\mathcal{I}_{53}(-1) = [-1/2, -1/2+\varepsilon_{53}]$, $\mathcal{I}_{53}(+1) = [1/2-\varepsilon_{53}, 1/2]$, and $\varepsilon_{d_5}^-, \varepsilon_{d_5}^+ > 0$. Suppose the following four rational gates hold:
- **Gate A (4D local optimality):** Theorem 1 holds on $\mathcal{B}_9$, so $\Delta(B_4) \le 4375/1024$ for every 4D HKZ-reduced $B_4 \in \mathcal{B}_9$.
- **Gate B (14D local optimality):** Theorem 2 holds on $\mathcal{B}_{13} \times [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$.
- **Gate C (Lower $d_5$ cutoff via linear-cancelling convex combination):** With $c_{3,\max} := \varepsilon_{43} + \varepsilon_{53} < 1$ and $\delta_{\max} := \max(\varepsilon_{54}^-, \varepsilon_{54}^+) < 2/3$,
  $$d_5^{\text{lb,cvx}} := \frac{1}{3}\,\underline{d}_3\,(1 - c_{3,\max}^2) + \underline{d}_4\left(\frac{4}{9} - \delta_{\max}^2\right) \;\ge\; d_5^* - \varepsilon_{d_5}^-.$$
- **Gate D (Upper $d_5$ cutoff):** With $\overline{N}_5^{(0)} := \frac{1}{4} + \frac{1}{4}\overline{d}_2 + \frac{1}{4}\overline{d}_3 + (\frac{1}{3} + \varepsilon_{54}^-)^2 \overline{d}_4$,
  $$\frac{\overline{N}_5^{(0)}}{d_5^* + \varepsilon_{d_5}^+} \;<\; \frac{43}{32}.$$

Then **every** 5D HKZ-reduced basis $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ with $(B_4, \boldsymbol{\mu}_5) \in \mathcal{B}_{13}$ (and **arbitrary** $d_5 > 0$) satisfies $\Delta(B_5) \le 328125/32768$, with equality if and only if $s_{53} = -1$ and $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.

### Proof
Split into the three exhaustive cases for $d_5 > 0$:
1. **$d_5 < d_5^* - \varepsilon_{d_5}^-$ (impossible):** Every 5D HKZ-reduced basis satisfies both $g_3 \ge 0$ (i.e. $d_5 \ge d_3(1 - c_3^2) - d_4(1+\mu_{5,4})^2$) and $g_4 \ge 0$ (i.e. $d_5 \ge d_4(1 - \mu_{5,4}^2)$). Taking the convex combination $\frac{1}{3}(g_3) + \frac{2}{3}(g_4)$ cancels the linear $\delta\mu_{5,4}$ term identically:
   $$d_5 \;\ge\; \frac{1}{3} d_3 (1 - c_3^2) + d_4 \left(\frac{1}{3} - \frac{2}{3}\mu_{5,4} - \mu_{5,4}^2\right) = \frac{1}{3} d_3 (1 - c_3^2) + d_4 \left(\frac{4}{9} - (\delta\mu_{5,4})^2\right) \;\ge\; d_5^{\text{lb,cvx}} \;\ge\; d_5^* - \varepsilon_{d_5}^-,$$
   since $|c_3| = |x_{43} - s_{53} x_{53}| \le \varepsilon_{43} + \varepsilon_{53} = c_{3,\max}$ and $|\delta\mu_{5,4}| \le \delta_{\max}$.
2. **$d_5 \in [d_5^* - \varepsilon_{d_5}^-, d_5^* + \varepsilon_{d_5}^+]$:** Immediate from Gate B and Theorem 2.
3. **$d_5 > d_5^* + \varepsilon_{d_5}^+$:** Since $\mu_{5,4} \in [-1/3 - \varepsilon_{54}^-, -1/3 + \varepsilon_{54}^+] \subseteq [-1/2, 0]$, we have $\mu_{5,4}^2 \le (\frac{1}{3} + \varepsilon_{54}^-)^2$, hence $N_5^{(0)} \le \overline{N}_5^{(0)}$. By Gate A ($\Delta(B_4) \le 4375/1024$) and Gate D,
   $$\Delta(B_5) = \Delta(B_4)\left(1 + \frac{N_5^{(0)}}{d_5}\right) \;<\; \frac{4375}{1024}\left(1 + \frac{\overline{N}_5^{(0)}}{d_5^* + \varepsilon_{d_5}^+}\right) \;<\; \frac{4375}{1024}\left(1 + \frac{43}{32}\right) = \frac{328125}{32768}. \quad \square$$

#### Machine-Certified 13D Landing Boxes (All 4 Gates Verified in `certify_wide_local_box.py`)
All three boxes cover all 4 copies $(\eta_3, \eta_4) \in \{-1, +1\}^2$, both ends $s_{53} \in \{-1, +1\}$, and **100% of $(\mu_{5,1}, \mu_{5,2}) \in [-1/2, 1/2]^2$**. Decimal bounds below are outward-rounded (lower bounds floored, upper bounds ceiled):

| Box Name | $d_2, d_3, d_4$ radius | $\mu_{2,1},\mu_{3,1},\mu_{4,1}$ inward | $\mu_{3,2},\mu_{4,2}$ inward | $\mu_{4,3}$ inward | $\mu_{5,3}$ inward (both ends) | $\mu_{5,4}$ radius | $(\varepsilon_{d_5}^-, \varepsilon_{d_5}^+)$ | $\min$ 4D mult | $\min$ 14D mult | Gate C gap ($d_5^{\text{lb}} - \text{cut}$) | Gate D gap ($\frac{43}{32} - \text{ratio}$) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **`B13_WideD`** | $1/24$ | $1/4$ | $1/16$ | $1/8$ | $1/8$ | $1/16$ | $(1/16, 1/16)$ | $\ge 0.219697$ | $\ge 0.033586$ | $\ge 0.012112$ | $\ge 0.049139$ |
| **`B13_WideC`** | $1/32$ | $1/4$ | $1/16$ | $1/8$ | $1/4$ | $1/16$ | $(1/12, 1/20)$ | $\ge 0.230445$ | $\ge 0.032840$ | $\ge 0.020770$ | $\ge 0.033124$ |
| **`B13_Isotropic_1_20`** | $1/20$ | $1/20$ | $1/20$ | $1/20$ | $1/20$ | $1/20$ | $(1/12, 1/8)$ | $\ge 0.209458$ | $\ge 0.057670$ | $\ge 0.040569$ | $\ge 0.173349$ |

Exact rational intervals for **`B13_WideD`**:
- $d_2, d_3 \in [\frac{91}{120}, \frac{101}{120}]$, $d_4 \in [\frac{67}{120}, \frac{77}{120}]$, $\mu_{5,4} \in [-\frac{19}{48}, -\frac{13}{48}]$;
- $\mu_{2,1} \in [-\frac{1}{2}, -\frac{1}{4}]$, $\mu_{3,1}$ within $\frac{1}{4}$ of $\frac{\eta_3}{2}$, $\mu_{4,1}$ within $\frac{1}{4}$ of $\frac{\eta_4}{2}$;
- $\mu_{3,2}, \mu_{4,2} \in [-\frac{1}{2}, -\frac{7}{16}]$, $\mu_{4,3} \in [-\frac{1}{2}, -\frac{3}{8}]$, $\mu_{5,1}, \mu_{5,2} \in [-\frac{1}{2}, \frac{1}{2}]$, $\mu_{5,3} \in [-\frac{1}{2}, -\frac{3}{8}] \cup [\frac{3}{8}, \frac{1}{2}]$.

Compared to the 8-copy isotropic $\varepsilon_0 = 1/2048$ certificate (`theory/prove_5d_lemma44_local.py`), `B13_WideD` amplifies the total certified 13D volume by an exact factor of $649037107316853453566312041152512/27 > 2.4 \times 10^{31}$ across the 4 canonical ($s_{53} = -1$) patches alone, and $1298074214633706907132624082305024/27 > 4.8 \times 10^{31}$ across all 8 patches including mirrored $s_{53} = +1$.

---

### Theorem 4 (Exact 9D Full-$\boldsymbol{\mu}_5$ Absorption Theorem)
For each $(\eta_3, \eta_4) \in \{-1, +1\}^2$, define the 9D box $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ by
$$d_2, d_3 \in \left[\frac{187}{240},\, \frac{197}{240}\right] = \frac{4}{5} \pm \frac{1}{48}, \qquad d_4 \in \left[\frac{139}{240},\, \frac{149}{240}\right] = \frac{3}{5} \pm \frac{1}{48},$$
$$\mu_{2,1} \in \left[-\frac{1}{2},\, -\frac{1}{4}\right], \quad \frac{1}{2} - \eta_3\mu_{3,1} \in \left[0,\, \frac{1}{4}\right], \quad \frac{1}{2} - \eta_4\mu_{4,1} \in \left[0,\, \frac{1}{4}\right], \quad \mu_{3,2}, \mu_{4,2}, \mu_{4,3} \in \left[-\frac{1}{2},\, -\frac{7}{16}\right].$$
Then for **every** 5D HKZ-reduced basis $B_5 = (B_4, d_5, \boldsymbol{\mu}_5)$ whose 4D prefix satisfies $B_4 \in \mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ — with **arbitrary** $\boldsymbol{\mu}_5 \in [-1/2, 1/2]^3 \times [-1/2, 0]$ and **arbitrary** $d_5 > 0$ — we have
$$\Delta(B_5) \;\le\; \frac{328125}{32768},$$
with equality if and only if $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.

### Proof
Partition the $(\mu_{5,3}, \mu_{5,4})$ square $[-1/2, 1/2] \times [-1/2, 0]$ into the local patch
$$\mathcal{P} := \left(\left[-\frac{1}{2}, -\frac{1}{4}\right] \cup \left[\frac{1}{4}, \frac{1}{2}\right]\right) \times \left[-\frac{5}{12}, -\frac{1}{4}\right] \qquad \left(\varepsilon_{53} = \frac{1}{4},\; \varepsilon_{54}^- = \varepsilon_{54}^+ = \frac{1}{12}\right)$$
and its complement $\mathcal{P}^c := ([-1/2, 1/2] \times [-1/2, 0]) \setminus \mathcal{P}$.

1. **On $\mathcal{P}$:** Theorem 3 holds on $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4) \times [-1/2,1/2]^2 \times \mathcal{P}$ with $(\varepsilon_{d_5}^-, \varepsilon_{d_5}^+) = (1/16, 1/16)$:
   - Gate A (4D local optimality): $\min \text{mult} = \frac{215787569}{895175358} \ge 0.241056 > 0$;
   - Gate B (14D local optimality): $\min \text{mult} = \frac{4092152986387}{129478163781120} \ge 0.031604 > 0$;
   - Gate C (lower $d_5$ cutoff): $d_5^{\text{lb,cvx}} = \frac{9989}{20480} \ge 0.487744 > \frac{113}{240} = d_5^* - \frac{1}{16}$ (gap $\frac{1039}{61440} \ge 0.016910 > 0$);
   - Gate D (upper $d_5$ cutoff): $\frac{\overline{N}_5^{(0)}}{d_5^* + 1/16} = \frac{26549}{20592} \le 1.289288 < \frac{43}{32} = 1.34375$ (gap $\frac{2243}{41184} \ge 0.054462 > 0$).
2. **On $\mathcal{P}^c$:** By Gate A, $\Delta(B_4) \le 4375/1024$ throughout $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$. Hence $\Delta(B_5) < 328125/32768$ follows whenever $N_5^{(0)} - \frac{43}{32} L < 0$ for at least one valid HKZ lower bound $L \le d_5$. We decompose $\mathcal{P}^c$ into 5 disjoint initial rectangles and certify $N_5^{(0)} - \frac{43}{32} L < 0$ on every sub-rectangle using the exact unwrapped monotonicity cuts of Lemma 1(3) applied to the 5 suffix bounds `L4_(0,1)`, `L3_(1,1,1)`, `L3_(0,1,1)`, `L3_(0,0,1)`, and the 3D KZ bound $d_5 \ge \frac{2}{3} d_3$. In `certify_2d_mu53_mu54_complement()`, pure-`Fraction` exact dyadic bisection certifies all of $\mathcal{P}^c$ with **0 unresolved** in **97 2D boxes** (maximum depth 13).

Thus every 9D box in the global search that falls inside $\mathcal{B}_9^{\text{abs}}(\eta_3, \eta_4)$ is absorbed directly in 9D without ever lifting into $\boldsymbol{\mu}_5$. $\square$

---

## 5. Sharper Global 9D and 13D Pruning Cuts

### 5.1 Coupled 9D+2D Functional $\Psi_9^{++}(B_4)$
The earlier 9D upper bound $\Psi_9^+(B_4)$ (`theory/prove_d5_upper_psi9plus.py`, ceiling $\approx 10.445$) decoupled $N_5^{(0)} \le \frac{1}{4}(1 + d_2 + d_3 + d_4)$ from the 3D suffix lower bound $M_3(d_3, d_4, |\mu_{4,3}|) \le d_5$, even though $N_5^{(0)}$ is maximized at $|\mu_{5,4}| = 1/2$ whereas $M_3$ is minimized near $|\mu_{5,4}| = 1/3$. Keeping $(\mu_{5,3}, \mu_{5,4})$ coupled yields the strictly sharper 9D functional
$$\Psi_9^{++}(B_4) := \Delta(B_4) \cdot \max_{(\mu_{5,3}, \mu_{5,4}) \in [-1/2,1/2] \times [-1/2,0]} \min\!\Bigl(1 + \frac{\frac{1}{4} + \frac{1}{4} d_2 + d_3 \mu_{5,3}^2 + d_4 \mu_{5,4}^2}{d_{5,\text{suf}}^{\text{lb}}(B_4, \mu_{5,3}, \mu_{5,4})},\; U_2,\; U_3\Bigr),$$
where $d_{5,\text{suf}}^{\text{lb}}$ takes the maximum of $M_{\text{KZ}}(B_4)$ and the 3D/4D suffix lower bounds `L4_(0,1)`, `L3_(1,1,1)`, `L3_(0,1,1)`, `L3_(0,0,1)`, `L3_(1,0,1)`, `L3_(-1,0,1)` (evaluated on any 9D box via unwrapped monotonicity on a tiny adaptive 2D cover of $[-1/2, 1/2] \times [-1/2, 0]$).

Diagnostic evaluation (120 multi-start SLSQP runs across all 8 orthants of $B_4$):
- At Rank #1 ($B_4^*$): $\Psi_9^{++}(B_4^*) = 328125/32768 = 10.013580322\ldots$ (exact!).
- Ranks #2, #3–#4 ($D_5^*$), #5 ($\mathbb{Q}(\sqrt{17})$), #8, #10 are **all strictly below $T_5$ in pure 9D**: $\Psi_9^{++}$ evaluates to $9.8717$, $9.9846$, $9.5892$, $9.5215$, and $8.9828$, respectively.
- The global maximum of $\Psi_9^{++}$ over 4D HKZ-reduced bases is only $\approx 10.031153$ (a single non-5D-realizable golden-ratio phantom near $d = (1, \frac{1+\sqrt{5}}{4}, \frac{5-\sqrt{5}}{4}, \frac{5}{8})$, $\mu_{3,2} = -\frac{3-\sqrt{5}}{2}$), which drops to $\approx 8.3676$ immediately upon 13D lift via the 4 Level-1 vectors `(1,1,1,1,1)`, `(1,0,1,0,1)`, `(0,1,1,1,1)`, `(0,0,1,0,1)`.

### 5.2 Curated 41-Vector Static $z_5 = 1$ Pool (Plus Dynamic Midpoint Babai Oracle)
By Lemma 1(2), no vector with $|z_5| \ge 2$ is ever needed. Taking the union of all tight $z_5 = 1$ projected-SVP vectors across the top 20 5D local maxima, all 8 unimodular copies of $B_5^*$, and the 4 golden-phantom refuters produces the 41-vector static pool stored in `exact_d5_theory/certified_boxes.json`:
- **L4 (2):** `(0,1)`, `(1,1)`
- **L3 (5):** `(1,1,1)`, `(0,1,1)`, `(0,0,1)`, `(1,0,1)`, `(-1,0,1)`
- **L2 (14):** `(1,1,0,1)`, `(-1,0,1,1)`, `(-1,-1,0,1)`, `(1,0,1,1)`, `(0,-1,0,1)`, `(0,0,0,1)`, `(0,0,1,1)`, `(0,1,0,1)`, `(0,1,1,1)`, `(-1,0,0,1)`, `(-1,1,1,1)`, `(1,0,0,1)`, `(1,1,1,1)`, `(2,1,1,1)`
- **L1 (20):** `(1,1,1,1,1)`, `(1,0,1,0,1)`, `(0,1,1,1,1)`, `(0,0,1,0,1)`, `(0,1,0,0,1)`, `(1,1,0,0,1)`, `(1,0,0,1,1)`, `(0,0,0,1,1)`, `(-1,-1,0,0,1)`, `(-1,0,-1,0,1)`, `(-1,1,1,1,1)`, `(0,-1,0,0,1)`, `(1,0,-1,0,1)`, `(2,1,1,1,1)`, `(-2,-1,0,1,1)`, `(-1,-1,0,1,1)`, `(0,-1,1,1,1)`, `(0,0,-1,0,1)`, `(1,0,1,1,1)`, `(2,0,1,1,1)`

For arbitrary orthants in 13D, this static pool is paired with a **dynamic midpoint Babai oracle** that iterates over small suffixes $(z_4, z_5) \in \{0, 1\} \times \{1\}$ and $z_3 \in \{-1, 0, 1\}$, sets $z_m = -\operatorname{round}(\sum_{i>m} z_i \mu_{i,m}^{\text{mid}})$ top-down, and then evaluates the resulting concrete integer vector soundly on the entire 13D box via Lemma 1(3).

---

## 6. Machine Verification and Tamper Audit

Command:
```bash
python3 exact_d5_theory/certify_wide_local_box.py
```

Recorded run (`exact_d5_theory/certify_wide_local_box_log.txt`, Python 3.9.6, arm64 Darwin, elapsed `0.407s`):
- `exact_d5_theory/certify_wide_local_box.py` SHA256: `fb6ae1ac9099204bb8a96655310603797f39b5d4ec69c14933b756ff1f0ad15b`
- `exact_d5_theory/certified_boxes.json` SHA256: `9eea070d23cce67c5ad999074ca97956cca182a2fbed346a1a468f039bf332f8`
- **AST zero-float audit:** PASS (stdlib `fractions.Fraction` only; zero float literals, zero `float()` calls, zero floating-point/CAS imports).
- **Symbolic polynomial identities + multilinearity:** 4/4 copies in 4D (12 indeterminates) + 8/8 patches in 5D (16 indeterminates) PASS.
- **Strict-equality uniqueness across 32 sign corners:** 8/8 canonical copies attain $\Delta = 328125/32768$; 24/24 non-canonical corners explicitly refuted with $Q_1(\mathbf{z}) = 4/5 < 1$.
- **Certified boxes:** `B9_abs` (9D full-$\boldsymbol{\mu}_5$ absorption, 97 2D complement boxes, max depth 13), `B13_WideD`, `B13_WideC`, and `B13_Isotropic_1_20` all PASS.
- **Negative tamper suite (6/6 rejected):**
  1. Isotropic $1/16$ radius rejected by Gate B (`m42 = -4248232837/279870474240 < 0`);
  2. Corrupted $\lambda_0$ formula (`+1/1000`) rejected by symbolic identity check (`2 nonzero residual terms`);
  3. Too-tight lower $d_5$ cutoff ($1/64$) rejected by Gate C (`36185/73728 < 497/960`);
  4. Too-tight upper $d_5$ cutoff ($1/64$) rejected by Gate D (`281837/202368 >= 43/32`);
  5. Tightened target ratio ($43/32 - 1/100$) rejected by 2D complement check;
  6. Perturbed interior coordinate $\mu_{5,4}^* = -1/3 + 1/100$ rejected by symbolic identity check (`4 nonzero residual terms`).
