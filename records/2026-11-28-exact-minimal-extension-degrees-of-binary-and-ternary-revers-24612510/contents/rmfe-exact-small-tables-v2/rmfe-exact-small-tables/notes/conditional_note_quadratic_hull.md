# Analytical Investigation of $m_{\min}(k) \ge 2k + 1$ for Binary RMFEs ($k \ge 6$)

**Campaign:** X-14 (`02_DISCOVERIES/campaigns/x14-binary-rmfe`)  
**Scope:** Rigorous structural analysis of $(k, m)_q$-RMFEs at the $m = 2k - 1$ and $m = 2k$ boundaries, explicit resolution of subfield-stabilized subspaces, evaluation of the Bachoc–Serra–Zémor / Mirandola–Zémor approach, and pinpointing the exact remaining algebraic gap for an unconditional proof of $m_{\min}(k) \ge 2k + 1$ for all $k \ge 6$ over $\mathbb{F}_2$.

---

## 1. Setup and Equivalent Formulations

Let $q$ be a prime power and $L = \mathbb{F}_{q^m}$. A **$(k, m)_q$-RMFE** is a pair of $\mathbb{F}_q$-linear maps $\phi: \mathbb{F}_q^k \to L$ and $\psi: L \to \mathbb{F}_q^k$ such that
$$\psi(\phi(x)\phi(y)) = x * y \qquad \forall x, y \in \mathbb{F}_q^k,$$
where $*$ denotes coordinatewise multiplication.

Let $u_i = \phi(e_i) \in L$ for $i = 1, \dots, k$, and define:
- $U = \phi(\mathbb{F}_q^k) = \mathrm{span}_{\mathbb{F}_q}\{u_1, \dots, u_k\} \subseteq L$. Since $e_i = \psi(u_i^2)$ and $\psi(u_i u_j) = 0$ ($i \ne j$), $\phi$ is injective and $\dim_{\mathbb{F}_q}(U) = k$.
- $U_r = \mathrm{span}_{\mathbb{F}_q}\{u_i : i \ne r\} \subset U$ (hyperplane of dimension $k - 1$).
- $V = \mathrm{span}_{\mathbb{F}_q}\{u_i u_j : 1 \le i < j \le k\} \subseteq L$.
- $U^2 = \mathrm{span}_{\mathbb{F}_q}\{ab : a, b \in U\} = \mathrm{span}_{\mathbb{F}_q}\{u_1^2, \dots, u_k^2\} + V$.
- Using the non-degenerate trace pairing $\mathrm{Tr} = \mathrm{Tr}_{L/\mathbb{F}_q}: L \times L \to \mathbb{F}_q$, there exist unique $w_1, \dots, w_k \in L$ such that $\psi_r(z) = \mathrm{Tr}(w_r z)$ for all $z \in L$. The RMFE condition is equivalent to:
  $$\mathrm{Tr}(w_r u_i u_j) = \begin{cases} 1 & \text{if } r = i = j, \\ 0 & \text{otherwise.} \end{cases}$$
  In particular, $u_1^2, \dots, u_k^2$ are linearly independent modulo $V$, so
  $$\dim_{\mathbb{F}_q}(U^2) = k + \dim_{\mathbb{F}_q}(V).$$
  (Over $\mathbb{F}_2$, $U^{\langle 2 \rangle} = \{u^2 : u \in U\}$ is an $\mathbb{F}_2$-subspace of dimension $k$, and $U^2 = U^{\langle 2 \rangle} \oplus V$.)

For any $\mathbb{F}_q$-subspace $S \subseteq L$, denote its **stabilizer** by
$$H(S) := \{ \alpha \in L : \alpha S \subseteq S \},$$
which is an intermediate subfield $\mathbb{F}_q \subseteq H(S) \subseteq L$.

---

## 2. Unconditional Theorems: Subfield Exclusion and the $m = 2k - 1$ Threshold

### Theorem 1 (Trivial Stabilizer of $U$ and Proper-Subfield Exclusion)
Let $(\phi, \psi)$ be any $(k, m)_q$-RMFE with $k \ge 1$ and $U = \phi(\mathbb{F}_q^k) \subseteq L = \mathbb{F}_{q^m}$. Then:
1. **$H(U) = \mathbb{F}_q$** (no nontrivial intermediate subfield $\mathbb{F}_{q^d} \subseteq L$ with $d \ge 2$ can stabilize $U$).
2. After normalizing $u_1 = 1$ (via $u_i \mapsto u_1^{-1} u_i$, $w_r \mapsto u_1^2 w_r$), the subfield $K_U := \mathbb{F}_q(u_2, \dots, u_k) \subseteq L$ satisfies $[K_U : \mathbb{F}_q] \ge k + 1$ whenever $k \ge 2$.
3. In particular, for **$m = 2k$** ($k \ge 2$), since $[K_U : \mathbb{F}_q] \mid 2k$ and $[K_U : \mathbb{F}_q] \ge k + 1$, we **must** have $K_U = L = \mathbb{F}_{q^{2k}}$. Consequently, the projective point $P_u := [u_1 : \dots : u_k] \in \mathbb{P}^{k-1}(L)$ has full Frobenius orbit of exact size $2k$.

**Proof.**
1. Let $\alpha \in H(U)$. Since $\phi$ is injective onto $U$, there is a unique $\mathbb{F}_q$-linear endomorphism $M_\alpha \in \mathrm{End}_{\mathbb{F}_q}(\mathbb{F}_q^k)$ such that $\phi(M_\alpha x) = \alpha \phi(x)$ for all $x \in \mathbb{F}_q^k$. For all $x, y \in \mathbb{F}_q^k$,
   $$(M_\alpha x) * y = \psi(\phi(M_\alpha x)\phi(y)) = \psi(\alpha \phi(x)\phi(y)) = \psi(\phi(x)\phi(M_\alpha y)) = x * (M_\alpha y).$$
   Evaluating at $x = e_i, y = e_j$ with $i \ne j$ yields $(M_\alpha)_{j, i} e_j = (M_\alpha)_{i, j} e_i$. Since $e_i, e_j$ are linearly independent, $(M_\alpha)_{i, j} = 0$ for all $i \ne j$. Thus $M_\alpha$ is diagonal: $M_\alpha e_i = \lambda_i e_i$ ($\lambda_i \in \mathbb{F}_q$). Hence $\alpha u_i = \lambda_i u_i$; since $u_i \ne 0$, $\alpha = \lambda_i \in \mathbb{F}_q$.
2. With $u_1 = 1$, $U \subseteq K_U$, so $[K_U : \mathbb{F}_q] \ge \dim_{\mathbb{F}_q}(U) = k$. If $[K_U : \mathbb{F}_q] = k$, then $U = K_U$, so $H(U) = K_U \ne \mathbb{F}_q$ for $k \ge 2$, contradicting (1).
3. Immediate from (2) since the only divisor of $2k$ strictly greater than $k$ is $2k$. $\blacksquare$

---

### Theorem 2 (Exact Classification of $\dim(U^2) = 2k - 1$ for Arbitrary $m$)
Let $(\phi, \psi)$ be any $(k, m)_q$-RMFE ($k \ge 2$, $m$ arbitrary). Then:
1. $\dim_{\mathbb{F}_q}(V) \ge k - 1$ and $\dim_{\mathbb{F}_q}(U^2) \ge 2k - 1$.
2. If $\dim_{\mathbb{F}_q}(U^2) = 2k - 1$ (equivalently $\dim_{\mathbb{F}_q}(V) = k - 1$), then **$k \le q + 1$**.

**Proof.**
1. For any $r \in \{1, \dots, k\}$, $u_r \cdot U_r = \mathrm{span}_{\mathbb{F}_q}\{u_r u_i : i \ne r\} \subseteq V$. Since $u_r \ne 0$ and $\dim(U_r) = k - 1$, $\dim(V) \ge \dim(u_r \cdot U_r) = k - 1$, hence $\dim(U^2) = k + \dim(V) \ge 2k - 1$.
2. Suppose $\dim(V) = k - 1$. Then for every $r \in \{1, \dots, k\}$, $u_r \cdot U_r = V$, so $u_r^{-1} V = U_r \subset U$. Define $T := \mathrm{span}_{\mathbb{F}_q}\{u_1^{-1}, \dots, u_k^{-1}\} \subseteq L$. Then
   $$T \cdot V = \sum_{r=1}^k u_r^{-1} V = \sum_{r=1}^k U_r = U$$
   (since $k \ge 2$). Applying the **linear Kneser theorem** (Hou–Leung–Xiang 2002; Bachoc–Serra–Zémor 2018) to $T \cdot V = U$:
   $$\dim_{\mathbb{F}_q}(U) \ge \dim_{\mathbb{F}_q}(T) + \dim_{\mathbb{F}_q}(V) - \dim_{\mathbb{F}_q}(H(U)).$$
   By Theorem 1, $\dim_{\mathbb{F}_q}(H(U)) = 1$. Substituting $\dim(U) = k$ and $\dim(V) = k - 1$ gives:
   $$k \ge \dim_{\mathbb{F}_q}(T) + (k - 1) - 1 \implies \dim_{\mathbb{F}_q}(T) \le 2.$$
   Since $u_1, \dots, u_k$ are linearly independent over $\mathbb{F}_q$, $u_1^{-1}, \dots, u_k^{-1}$ are $k$ pairwise non-proportional nonzero elements of $T$. Hence $\dim_{\mathbb{F}_q}(T) = 2$ and $k \le |\mathbb{P}(T)| = q + 1$. $\blacksquare$

### Corollaries of Theorem 2
- **Corollary 2.1 ($m = 2k - 1$ threshold):** Over $\mathbb{F}_q$, a $(k, 2k-1)_q$-RMFE exists if and only if $k \le q + 1$. In particular, over $\mathbb{F}_2$, $m_{\min}(k) \ge 2k$ for all $k \ge 4$ (explaining `(4,7)_2` and `(5,9)_2` impossibility); over $\mathbb{F}_3$, $m_{\min, 3}(k) \ge 2k$ for all $k \ge 5$ (explaining `(5,9)_3` impossibility).
- **Corollary 2.2 (Strict reduction of $m = 2k$):** For any $(k, 2k)_2$-RMFE with $k \ge 4$, we must have
  $$\dim_{\mathbb{F}_2}(V) = k, \qquad \dim_{\mathbb{F}_2}(U^2) = 2k, \qquad U^2 = L = \mathbb{F}_{2^{2k}}, \qquad V^\perp = W = \mathrm{span}_{\mathbb{F}_2}\{w_1, \dots, w_k\}.$$
  *(Moreover, any intermediate subfield $K = \mathbb{F}_{2^d} \subsetneq L$ stabilizing $U^2$ when $\dim(U^2) \le 2k - 1$ is automatically impossible for $k \ge 4$, because $\dim(U^2) \ge 2k$ unconditionally by Theorem 2!)*

---

## 3. Why Bachoc–Serra–Zémor / Mirandola–Zémor on $\dim(U^2) \le 2\dim(U)$ Alone Cannot Prove $m_{\min}(k) \ge 2k + 1$

By Corollary 2.2, any $(k, 2k)_2$-RMFE ($k \ge 4$) satisfies $U^2 = L = \mathbb{F}_{2^{2k}}$. At this point, purely subspace-product theorems hit a **fundamental structural barrier**:

1. **Linear Kneser becomes trivial:** Because $U^2 = L$, its stabilizer is $H(U^2) = H(L) = L = \mathbb{F}_{2^{2k}}$, so $\dim(U^2) \ge 2\dim(U) - \dim(H(U^2))$ reduces to $2k \ge 2k - 2k = 0$.
2. **Linear Vosper (Bachoc–Serra–Zémor 2017) and Product Singleton Bound (Mirandola–Zémor 2015) do not apply:** Both classify subspaces/codes with $\dim(U^2) = 2\dim(U) - 1$ (and BSZ additionally requires $\dim(U^2) \le [L:F] - 2$). Neither classifies $\dim(U^2) = 2\dim(U)$.
3. **Genericity obstruction:** Almost every $k$-dimensional $\mathbb{F}_2$-subspace $U \subset \mathbb{F}_{2^{2k}}$ satisfies $U^2 = \mathbb{F}_{2^{2k}}$ (i.e., $\dim(U^2) = 2\dim(U)$). Therefore, **no theorem depending only on $\dim(U)$ and $\dim(U^2)$ can rule out $(k, 2k)_2$-RMFEs**. Any proof of $m_{\min}(k) \ge 2k + 1$ for $k \ge 6$ must exploit the **distinguished basis condition** $U^2 = U^{\langle 2 \rangle} \oplus V$ (equivalently, $\ker(\mu) \subseteq \Lambda^2(\mathbb{F}_2^k)$).

---

## 4. The Quadratic Hull Approach: Conditional Theorem & Exact Algebraic Gap

Consider the multiplication map from homogeneous degree-2 polynomials $\mathbb{F}_2[X_1, \dots, X_k]_2$ (dimension $\binom{k+1}{2} = k + \binom{k}{2}$) onto $U^2 = L$:
$$\mu: \mathbb{F}_2[X_1, \dots, X_k]_2 \twoheadrightarrow U^2 = \mathbb{F}_{2^{2k}}, \qquad X_i X_j \mapsto u_i u_j.$$
Because $U^{\langle 2 \rangle} \cap V = \{0\}$, if $\sum_{i=1}^k a_i u_i^2 + \sum_{1 \le i < j \le k} b_{ij} u_i u_j = 0$, then $\sum a_i u_i^2 \in U^{\langle 2 \rangle} \cap V = \{0\}$, so $a_1 = \dots = a_k = 0$. Thus:
$$\ker(\mu) \subseteq \Lambda^2(\mathbb{F}_2^k) := \mathrm{span}_{\mathbb{F}_2}\{X_i X_j : 1 \le i < j \le k\},$$
and by Corollary 2.2 ($\dim V = k$):
$$\dim_{\mathbb{F}_2}(\ker \mu) = \binom{k}{2} - k = \frac{k(k-3)}{2}.$$

Now pass to projective space $\mathbb{P}^{k-1}_{\overline{\mathbb{F}_2}}$ (following Randriambololona's *quadratic hull* framework). Define the $\mathrm{Frob}$-invariant finite point set:
$$\Gamma := \{e_1, \dots, e_k\} \cup \{P_u, \mathrm{Frob}(P_u), \dots, \mathrm{Frob}^{2k-1}(P_u)\} \subset \mathbb{P}^{k-1}(\overline{\mathbb{F}_2}),$$
where $e_i$ are the $k$ coordinate points and $P_u = [u_1 : \dots : u_k]$.
- By Theorem 1(3), the Frobenius orbit of $P_u$ has exact size $2k$ and is disjoint from $\mathbb{P}^{k-1}(\mathbb{F}_2)$, so $|\Gamma| = 3k$.
- Every quadric $Q \in \ker(\mu)$ has no $X_i^2$ terms, hence vanishes on all $e_1, \dots, e_k$. Since $Q$ has $\mathbb{F}_2$-coefficients and $Q(P_u) = 0$, $Q$ vanishes on all of $\Gamma$.
- Therefore, $\ker(\mu) \subseteq I_2(\Gamma)$, so the Hilbert function of $\Gamma$ in degree 2 satisfies
  $$h_\Gamma(2) = \binom{k+1}{2} - \dim I_2(\Gamma) \le \binom{k+1}{2} - \left(\binom{k}{2} - k\right) = 2k.$$
  (In fact $h_\Gamma(2) = 2k$ for $k \ge 4$, since $I_2(\Gamma)$ over $\mathbb{F}_2$ equals $\ker(\mu)$: any quadric vanishing on $e_1, \dots, e_k$ has no $X_i^2$ terms, and vanishing on $P_u$ puts it in $\ker(\mu)$.)

### Theorem 3 (Impossibility of $(k, 2k)_2$-RMFEs in Linear General Position for $k \ge 6$)
Suppose a $(k, 2k)_2$-RMFE ($k \ge 6$) exists such that the $3k$-point configuration $\Gamma \subset \mathbb{P}^{k-1}(\overline{\mathbb{F}_2})$ is in **linear general position (LGP)** (no $k$ points of $\Gamma$ lie on a hyperplane over $\overline{\mathbb{F}_2}$). Then a contradiction arises; hence **no LGP $(k, 2k)_2$-RMFE exists for any $k \ge 6$**.

**Proof.**
Since $k \ge 6$, $|\Gamma| = 3k \ge 18 \ge 2k + 3$, $\Gamma$ is in LGP in $\mathbb{P}^{k-1}$, and $h_\Gamma(2) = 2k$. By the **Castelnuovo–Fano / Eisenbud–Harris theorem** for points with $h_\Gamma(2) = 2k$ (the $p_a = 1$ extension of Castelnuovo's lemma; see Eisenbud–Harris, *3264 and All That*, and Fano 1894 / Petrakiev 2008 / Yan 1994), the quadratic hull $X = V(I_2(\Gamma)) \subset \mathbb{P}^{k-1}$ is a **non-degenerate irreducible curve $C$ of degree $k$ and arithmetic genus $p_a(C) = 1$** (note that for $k \ge 4$, no non-degenerate irreducible variety of dimension $r \ge 2$ can lie in $V(I_2(\Gamma))$ because $\dim I_2(X) \le \binom{k-r}{2} \le \binom{k-2}{2} = \binom{k}{2} - 2k + 3 < \binom{k}{2} - k$).
Because $I_2(\Gamma) = \ker(\mu)$ is defined over $\mathbb{F}_2$, the curve $C$ is defined over $\mathbb{F}_2$, and it contains the $k$ distinct $\mathbb{F}_2$-rational points $e_1, \dots, e_k \in C(\mathbb{F}_2)$.
- If $C$ is smooth, $C$ is an elliptic curve over $\mathbb{F}_2$, so $k \le |C(\mathbb{F}_2)| \le N_2(1) = 5$ (Hasse–Weil bound: $2 + 1 + \lfloor 2\sqrt{2} \rfloor = 5$).
- If $C$ is singular with $p_a(C) = 1$, its normalization is $\mathbb{P}^1$ with a single node or cusp, so $|C(\mathbb{F}_2)| \le |\mathbb{P}^1(\mathbb{F}_2)| + 1 = 4$ (at most 3 smooth points plus 1 singular point; in fact $\le 4$ for a split/non-split node or cusp over $\mathbb{F}_2$).
In both cases $k \le 5$, contradicting $k \ge 6$. $\blacksquare$

**Empirical Consistency Check:** On our verified Gate 0 witnesses `(4, 8)_2` (`u=[1, 2, 19, 228]`) and `(5, 10)_2` (`u=[1, 2, 376, 453, 641]`), exact minor computation over $\mathbb{F}_{2^8}$ and $\mathbb{F}_{2^{10}}$ confirms that $\Gamma$ has **0 degenerate $k$-subsets** (strict LGP in both cases, realizing $[12, 4, 9]$ and $[15, 5, 11]$ MDS configurations on elliptic normal curves in $\mathbb{P}^3$ and $\mathbb{P}^4$).

---

## 5. Exact Algebraic Gap Remaining for an Unconditional Proof ($k \ge 7$)

To upgrade Theorem 3 to an **unconditional** analytical proof of $m_{\min}(k) \ge 2k + 1$ for all $k \ge 6$ over $\mathbb{F}_2$, exactly **one algebraic gap** remains:

> **Open Gap (Non-LGP / Degenerate Configurations of $\Gamma$):**  
> Rule out a $(k, 2k)_2$-RMFE ($k \ge 7$; $k = 6$ is already settled unconditionally by Gate 0's dual-verified exhaustive C++ search) whose $3k$-point set $\Gamma = \{e_1, \dots, e_k\} \cup \mathrm{Orb}_{\mathrm{Frob}}(P_u) \subset \mathbb{P}^{k-1}(\overline{\mathbb{F}_2})$ **fails linear general position** over $\overline{\mathbb{F}_2}$ (i.e., some $k$ points of $\Gamma$ lie in a hyperplane $H \subset \mathbb{P}^{k-1}(\overline{\mathbb{F}_2})$), while still satisfying $h_\Gamma(2) = 2k$ and $\ker(\mu) \subseteq \Lambda^2(\mathbb{F}_2^k)$.

**Why this gap is nontrivial:**
1. When $2k$ is composite, $\mathbb{F}_{2^{2k}}$ has proper subfields $\mathbb{F}_{2^d}$ with $d \ge 3$ where $\dim_{\mathbb{F}_{2^d}}(\mathbb{F}_{2^{2k}}) = 2k/d < k$, so $P_u$ automatically lies in a proper $\mathbb{F}_{2^d}$-linear subspace of $\mathbb{P}^{k-1}$, and subsets of $\mathrm{Orb}_{\mathrm{Frob}}(P_u)$ can exhibit linear dependencies over $\overline{\mathbb{F}_2}$ (even though $u_1, \dots, u_k$ are $\mathbb{F}_2$-linearly independent).
2. In projective geometry, Castelnuovo's lemma and its $h_\Gamma(2) = 2k$ extension admit **reducible / degenerate** exceptions when LGP is dropped (e.g., $\Gamma$ splitting across a union of conjugate subspaces or a reducible curve of degree $k$ whose components are defined over $\mathbb{F}_{2^d}$ rather than $\mathbb{F}_2$, which could evade the $N_2(1) = 5$ point bound if the $e_i$ are distributed across multiple components).
3. **Recommended path to close the gap:** Combine the $\mathrm{Frob}$-transitivity of $\mathrm{Orb}_{\mathrm{Frob}}(P_u)$ (which forces all $2k$ orbit points to have identical incidence multiplicities with the components of the quadratic hull $V(\ker \mu)$) with the **uniform position / Galois-transitivity** theorem for $0$-dimensional schemes, plus the fact that $e_1, \dots, e_k$ are $\mathbb{F}_2$-rational and fixed by $\mathrm{Frob}$ (so any $\mathrm{Frob}$-conjugate pair of components intersecting in $e_i$ forces $e_i$ to be a singular point of $V(\ker \mu)$). For $k = 7$ (`(7, 14)_2`), $m = 14 = 2 \times 7$ has only proper subfields $\mathbb{F}_4$ and $\mathbb{F}_{128}$, making it both the cleanest analytical test case and a direct target for `gpu-searcher`'s exhaustive GPU verification.
