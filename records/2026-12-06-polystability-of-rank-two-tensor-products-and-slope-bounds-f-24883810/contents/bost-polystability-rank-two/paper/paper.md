---
title: "Polystability of Rank-Two Tensor Products and Slope Bounds for Low-Rank Subbundles of Exterior Powers of Hermitian Vector Bundles"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-06 · Preprint, not peer reviewed"
---

# Abstract

Following the proof of Bost's tensor-product semistability conjecture for Hermitian adelic vector bundles by Chen and Yuan (`arXiv:2611.28474v1`, November 2026), two questions posed by André (*Tohoku Math. J.* 63(4), 2011, §3.5; `arXiv:1008.1553v1`) remain open: (1) whether exterior powers of semistable Hermitian vector bundles are semistable in rank $\delta \ge 6$, and (2) whether tensor products of polystable Hermitian vector bundles are polystable.

We establish five exact theorems over an arbitrary number field $K$ using a single contraction and arithmetic-geometric-mean framework built on Chen–Yuan's theorem:

1. **Canonical polystable socle and Galois descent (Theorem 1).** Every semistable Hermitian vector bundle $\overline{M}$ of slope $\mu$ over $\operatorname{Spec}\mathcal{O}_K$ contains only finitely many strictly stable subbundles of slope $\mu$; they are pairwise orthogonal and sum to a unique maximal polystable subbundle $\operatorname{Soc}(\overline{M}) = \bigperp_{i=1}^t \overline{W}_i$. For a polystable bundle, this orthogonal decomposition is unique as a set of subbundles, and polystability satisfies Galois descent and ascent for every finite extension $K'/K$.
2. **Universal rank-squeeze for tensor products (Theorem 2).** If $\overline{E}$ and $\overline{F}$ are strictly stable of ranks $m, n \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$, then every nonzero proper saturated subbundle $\overline{W} \subsetneq \overline{E} \otimes \overline{F}$ of slope $\mu(\overline{E}) + \mu(\overline{F})$ has rank $s$ satisfying $\max(m, n) \le s \le mn - \max(m, n)$.
3. **Polystability and splitting classification for rank-two tensor products (Theorem 3).** If $\overline{E}$ is polystable of rank at most $2$ and $\overline{F}$ is polystable of arbitrary rank $n \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$, then $\overline{E} \otimes \overline{F}$ is polystable. For strictly stable $\overline{E}$ (rank $2$) and $\overline{F}$ (rank $n$): if $n$ is odd, $\overline{E} \otimes \overline{F}$ is strictly stable; if $n = 2k$ is even, $\overline{E} \otimes \overline{F}$ is either strictly stable or an orthogonal sum $\overline{W} \perp \overline{W}^\perp$ of two strictly stable subbundles of rank $n$, and splitting occurs if and only if there exists a quadratic extension $K'/K$, unramified at all finite primes, over which both $\overline{E}_{\mathcal{O}_{K'}}$ and $\overline{F}_{\mathcal{O}_{K'}}$ split orthogonally into two Galois-conjugate subbundles. Over $K = \mathbb{Q}$, the tensor product of a strictly stable rank-$2$ Euclidean lattice with any strictly stable Euclidean lattice is strictly stable. Over $K = \mathbb{Q}(\sqrt{-5})$, continuous families of strictly stable splitting pairs exist for $n = 2$ and $n = 4$ (Proposition 3.1).
4. **All-rank rank-$1$ and corank-$1$ theorem for $\bigwedge^3 \overline{U}$ and $\bigwedge^{\delta-3} \overline{U}$ (Theorem 4).** For any Hermitian vector bundle $\overline{U}$ of arbitrary rank $\delta \ge 3$ over $\operatorname{Spec}\mathcal{O}_K$, every saturated rank-$1$ subbundle of $\bigwedge^3 \overline{U}$ (resp. $\bigwedge^{\delta-3} \overline{U}$) has slope at most $p_{\overline{U}}(3)$ (resp. $p_{\overline{U}}(\delta-3)$). For semistable $\overline{U}$, every non-decomposable rank-$1$ subbundle of $\bigwedge^3 \overline{U}$ satisfies a strict quantitative gap (at least $\frac{1}{2}\ln 2$ in support ranks $5, 6$, via the Hitchin quartic $J_4$, and $\frac{1}{2}\ln(r/6)$ in support rank $r \ge 7$); every rank-$1$ subbundle attaining slope $3\mu(\overline{U})$ is purely decomposable.
5. **All-rank low-rank and low-corank theorem for $\bigwedge^2 \overline{U}$ and $\bigwedge^{\delta-2} \overline{U}$ (Theorem 5).** For any Hermitian vector bundle $\overline{U}$ of arbitrary rank $\delta \ge 2$ over $\operatorname{Spec}\mathcal{O}_K$, every saturated subbundle $\overline{F} \subseteq \bigwedge^2 \overline{U}$ of rank $s \le 3$ satisfies $\mu(\overline{F}) \le p_{\overline{U}}(2)$ (the case $s \le 2$ being self-contained from Chen–Yuan alone, and $s = 3$ combining our contraction bound for support rank $r \ge 6$ with the rank-$4$ Hodge-star argument and Pei's invariant $P_3 = \det \kappa_3$ at $r = 5$). For semistable $\overline{U}$, every saturated subbundle of $\bigwedge^2 \overline{U}$ or $\bigwedge^{\delta-2} \overline{U}$ of rank at most $3$ or corank at most $3$ has slope at most that of the ambient bundle.

All main theorems are proved analytically on paper; all finite algebraic identities, explicit number-field splitting isometries, and the rank-$5$, rank-$3$ determinant and Jacobian certificates are independently dual-verified in exact arithmetic without floating-point computation. This is a preprint and has not been peer reviewed.

---

# 1. Introduction and prior work

Let $K$ be a number field with ring of integers $\mathcal{O}_K$. A Hermitian vector bundle $\overline{E}$ over $\operatorname{Spec}\mathcal{O}_K$ (also called a Hermitian $\mathcal{O}_K$-lattice) consists of a finitely generated projective $\mathcal{O}_K$-module $E$ equipped with Euclidean norms at the real places and Hermitian norms at the complex places of $K$. Harder–Narasimhan slope theory for Euclidean and Hermitian lattices was developed by Stuhler (1976), Grayson (1984), Bost, Gaudron, and Chen; see Bost–Chen (`arXiv:1203.0216v1`, *J. Math. Pures Appl.* 99(4), 2013) and André (`arXiv:1008.1553v1`, *Tohoku Math. J.* 63(4), 2011).

J.-B. Bost conjectured that the tensor product of semistable Hermitian vector bundles over $\operatorname{Spec}\mathcal{O}_K$ is semistable, equivalently that $\mu_{\max}(\overline{E} \otimes \overline{F}) = \mu_{\max}(\overline{E}) + \mu_{\max}(\overline{F})$ for all nonzero $\overline{E}, \overline{F}$. After partial results in low ranks and with additive logarithmic defects by Bost–Chen (`arXiv:1203.0216v1`), Gaudron–Rémond (`arXiv:1109.2812v1`), and de Shalit–Parzanchevski (`arXiv:1211.3454v1`), Bost's conjecture was proved in full generality for all proper adelic curves of characteristic zero by Huayi Chen and Yijun Yuan (`arXiv:2611.28474v1`, Theorem 1.2 and Corollary 7.3, 21 November 2026).

In `arXiv:1008.1553v1`, §3.5, Yves André posed two further questions for Hermitian $\mathcal{O}_K$-lattices:

- **Question 1 (André `arXiv:1008.1553v1`, §3.5(1)).** *Is it true that the exterior and symmetric powers of a semistable Hermitian lattice are semistable?* (The exterior-power half was also raised in Anthropic, *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, November 2026, Remark 25.20, asking whether $\mu_{\max}(\bigwedge^c \overline{U}) = p_{\overline{U}}(c)$ for every Hermitian lattice $\overline{U}$ of rank $\delta$ and $0 \le c \le \delta$.)
- **Question 2 (André `arXiv:1008.1553v1`, §3.5(2)).** *Is it true that the tensor product of polystable Hermitian lattices (= orthogonal sum of stable Hermitian lattices of the same slope) is polystable?*

### Strongest known prior results

- **On Question 2 (polystability of tensor products):** André (`arXiv:1008.1553v1`, §3.5) noted that the geometric analogue for vector bundles on curves holds, and that in the arithmetic case polystability holds for integral unimodular lattices (since any unimodular sublattice of an integral lattice is an orthogonal summand). Beyond integral unimodular lattices, no general polystability theorem for tensor products of Hermitian vector bundles was known.
- **On Question 1 (exterior powers):** Building on Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), Yan Ru Pei posted two unreviewed Zenodo preprints on 30 November 2026:
  - In doi:10.5281/zenodo.24705596, Pei proved (Theorem 1) $\mu_{\max}(\bigwedge^c \overline{U}) \le p_{\overline{U}}(c) + \frac{1}{2}\ln\min(c!, (\delta-c)!)$ (with defect $0$ for $\delta \le 4$, Proposition 11(c)), showed equivalence with semistability of exterior powers of semistable lattices (Corollary 2), and proved (Theorem 4) that every saturated rank-$1$ submodule of $\bigwedge^2 \overline{U}$ or $\bigwedge^{\delta-2} \overline{U}$ has degree at most $p_{\overline{U}}(2)$ (resp. $p_{\overline{U}}(\delta-2)$) in every rank $\delta \ge 2$.
  - In doi:10.5281/zenodo.24708330, Pei proved (Theorem 1 and Corollary 2) that $\bigwedge^c \overline{U}$ is semistable for every semistable Hermitian lattice $\overline{U}$ of rank $\delta \le 5$, and hence $\mu_{\max}(\bigwedge^c \overline{U}) = p_{\overline{U}}(c)$ for $\delta \le 5$. In Section 7 and Remark 21 of doi:10.5281/zenodo.24708330, Pei explicitly recorded that rank $\delta \ge 6$ remained open, including $s = 2$ and $s = 3$ for $(\delta, c) = (6, 2)$, and that for rank $s = 3$ in $\bigwedge^2 \overline{U}$ with $\delta \ge 6$, his invariant $P = \det \kappa_3$ yielded a bound only on the non-vanishing locus $P(A_F) \ne 0$.

### Methods borrowed and credited

- All five theorems rely on Chen–Yuan (arXiv:2611.28474v1, Theorem 1.2) for tensor-product semistability.
- Our proof of Theorem 5(3) in the single base case $(r, s) = (5, 3)$ uses the Koszul invariant $P_3 = \det \kappa_3$ and the dense-orbit reduction of Pei (doi:10.5281/zenodo.24708330, Proposition 4 and Lemmas 15, 16, 18), whose finite certificates (`C1` and `C3(s=3)`) we independently re-verify in exact arithmetic.
- Our explicit splitting examples over $K = \mathbb{Q}(\sqrt{-5})$, $K' = K(\sqrt{-1})$ in Proposition 3.1 build on the unramified quadratic ring $\mathcal{O}_{K'}$ and the $A_2$ inequality over arbitrary number fields from André (arXiv:1008.1553v1, §4.1 and §4.3).
- In Theorem 4(4), the endomorphism $K_\theta$ and quartic invariant $J_4(\theta)$ on $\bigwedge^3 \mathbb{C}^6$ are the classical Hitchin invariant (arXiv:math/0010054v1, not read in full; we give a self-contained definition and proof of all properties used).

### Prior-work search statement

We found no earlier proof of Theorems 1–5 (polystability and splitting classification for rank-$2$ tensor products over number fields, universal rank-squeeze $\max(m, n) \le s \le mn - \max(m, n)$, all-rank rank-$1$/corank-$1$ bounds for $\bigwedge^3 \overline{U}$ and $\bigwedge^{\delta-3} \overline{U}$, or unconditional all-rank rank-$\le 3$ bounds for $\bigwedge^2 \overline{U}$ and $\bigwedge^{\delta-2} \overline{U}$) across arXiv, OpenAlex (including all works citing André 2011 and Bost–Chen 2013), Zenodo, and web searches conducted on 2026-12-06; this is not a claim of priority.

---

# 2. Preliminaries and Main Results

## 2.1 Conventions and the morphism slope lemma

Let $K$ be a number field of degree $N = [K : \mathbb{Q}]$ with ring of integers $\mathcal{O}_K$. Denote by $M_K^0$ the set of maximal ideals $\mathfrak{p}$ of $\mathcal{O}_K$ and by $M_K^\infty$ the set of archimedean places $v$ of $K$, with local degree $\epsilon_v := [K_v : \mathbb{R}] \in \{1, 2\}$, so $\sum_{v \in M_K^\infty} \epsilon_v = N$. For a finite prime $\mathfrak{p} \in M_K^0$, write $\mathcal{O}_{\mathfrak{p}}$ for the localization of $\mathcal{O}_K$ at $\mathfrak{p}$ and $N(\mathfrak{p}) := \#(\mathcal{O}_K / \mathfrak{p})$.

A *Hermitian vector bundle* $\overline{E} = (E, (\|\cdot\|_v)_{v \in M_K^\infty})$ of rank $m \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$ consists of a finitely generated projective $\mathcal{O}_K$-module $E$ of rank $m$ together with a Euclidean norm (for $v$ real) or Hermitian norm (for $v$ complex) $\|\cdot\|_v$ on $E_v := E \otimes_{\mathcal{O}_K} K_v$ for each $v \in M_K^\infty$. We use standard induced metrics on saturated subbundles, quotient metrics on torsion-free quotients, dual metrics on $\overline{E}^\vee$, tensor-product metrics on $\overline{E} \otimes \overline{F}$, and exterior-power metrics on $\bigwedge^c \overline{E}$ (in which $\{e_{i_1} \wedge \dots \wedge e_{i_c} : i_1 < \dots < i_c\}$ is orthonormal whenever $\{e_1, \dots, e_m\}$ is orthonormal). An *orthogonal direct sum* $\overline{E} = \overline{E}_1 \perp \overline{E}_2$ means $E = E_1 \oplus E_2$ as $\mathcal{O}_K$-modules and $E_v = E_{1,v} \perp E_{2,v}$ orthogonally at every $v \in M_K^\infty$.

For a rank-$1$ Hermitian vector bundle $\overline{L}$ and any nonzero global section $s \in L \setminus \{0\}$, the *Arakelov degree* is
$$
\widehat{\deg}(\overline{L}) := \sum_{\mathfrak{p} \in M_K^0} \ln \#(L_{\mathfrak{p}} / \mathcal{O}_{\mathfrak{p}} s) - \sum_{v \in M_K^\infty} \epsilon_v \ln \|s\|_v,
$$
which is independent of $s$ by the product formula. In general, $\widehat{\deg}(\overline{E}) := \widehat{\deg}(\det \overline{E})$, and the *normalized slope* is
$$
\mu(\overline{E}) := \frac{\widehat{\deg}(\overline{E})}{N \operatorname{rk}(E)}.
$$
For a rank-$1$ bundle $\overline{L}$, $\mu(\overline{L}) = \widehat{\deg}(\overline{L})/N$. Normalization by $N = [K : \mathbb{Q}]$ makes $\mu(\overline{E})$ invariant under base change $\overline{E} \mapsto \overline{E}_{\mathcal{O}_{K'}} := \overline{E} \otimes_{\mathcal{O}_K} \mathcal{O}_{K'}$ for every finite extension $K'/K$.

Every nonzero $\overline{E}$ admits a unique Harder–Narasimhan (canonical) filtration $0 = E_0 \subsetneq E_1 \subsetneq \dots \subsetneq E_\ell = E$ by saturated subbundles whose quotients $\overline{\Gamma}_i = \overline{E}_i / \overline{E}_{i-1}$ are semistable with strictly decreasing slopes $\mu(\overline{\Gamma}_1) > \dots > \mu(\overline{\Gamma}_\ell)$ (see e.g. Bost–Chen arXiv:1203.0216v1, §1.2–1.3; Chen–Yuan arXiv:2611.28474v1, Theorem 2.5). Let $\mu_1(\overline{E}) \ge \dots \ge \mu_m(\overline{E})$ be the list of slopes of $\overline{\Gamma}_i$, each repeated $\operatorname{rk}(\Gamma_i)$ times. Write $\mu_{\max}(\overline{E}) = \mu_1(\overline{E})$, $\mu_{\min}(\overline{E}) = \mu_m(\overline{E})$, and for $0 \le c \le m$,
$$
p_{\overline{E}}(c) := \sum_{j=1}^c \mu_j(\overline{E}).
$$
A nonzero bundle $\overline{E}$ is *semistable* if $\mu(\overline{E}') \le \mu(\overline{E})$ for every nonzero saturated subbundle $\overline{E}' \subseteq \overline{E}$; *strictly stable* (or *stable*) if $\mu(\overline{E}') < \mu(\overline{E})$ for every nonzero proper saturated subbundle $0 \subsetneq \overline{E}' \subsetneq \overline{E}$; and *polystable* if $\overline{E} = \bigperp_{i=1}^t \overline{W}_i$ is an orthogonal direct sum of strictly stable subbundles of the same slope.

By Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), for any nonzero Hermitian vector bundles $\overline{A}, \overline{B}$ over $\operatorname{Spec}\mathcal{O}_K$,
$$
\mu_{\max}(\overline{A} \otimes \overline{B}) = \mu_{\max}(\overline{A}) + \mu_{\max}(\overline{B}), \qquad
\mu_{\min}(\overline{A} \otimes \overline{B}) = \mu_{\min}(\overline{A}) + \mu_{\min}(\overline{B})
$$
(the second equality follows from the first by duality $\mu_{\min}(\overline{M}) = -\mu_{\max}(\overline{M}^\vee)$).

**Lemma 2.1 (Morphism slope inequality).** Let $\phi : \overline{A} \to \overline{B}$ be a nonzero $\mathcal{O}_K$-linear morphism of Hermitian vector bundles over $\operatorname{Spec}\mathcal{O}_K$ of generic rank $r = \operatorname{rk}_K(\phi_K) \ge 1$. Let $\overline{C} := \overline{A} / \ker(\phi)$ carry the quotient metric and $\overline{I} := \phi(A)^{\mathrm{sat}} \subseteq \overline{B}$ carry the induced metric. For each $v \in M_K^\infty$, let $\sigma_1(\phi_v) \ge \dots \ge \sigma_r(\phi_v) > 0$ be the positive singular values of $\phi_v : A_v \to B_v$, so that $\|\phi_v\|_{\mathrm{HS}}^2 = \sum_{j=1}^r \sigma_j(\phi_v)^2$. Then:
1. *(Exact degree identity)*
   $$
   \widehat{\deg}(\overline{C}) - \widehat{\deg}(\overline{I}) = \sum_{v \in M_K^\infty} \epsilon_v \sum_{j=1}^r \ln \sigma_j(\phi_v) - \sum_{\mathfrak{p} \in M_K^0} \ln \#\big(I_{\mathfrak{p}} / \phi(A_{\mathfrak{p}})\big).
   $$
2. *(AM-GM slope bound)*
   $$
   \mu_{\min}(\overline{A}) \le \mu(\overline{C}) \le \mu(\overline{I}) + \frac{1}{2N} \sum_{v \in M_K^\infty} \epsilon_v \ln\left(\frac{\|\phi_v\|_{\mathrm{HS}}^2}{r}\right) - \frac{1}{Nr} \sum_{\mathfrak{p} \in M_K^0} \ln \#\big(I_{\mathfrak{p}} / \phi(A_{\mathfrak{p}})\big).
   $$
   Equality holds in the second inequality if and only if $\phi(A_{\mathfrak{p}}) = I_{\mathfrak{p}}$ for every $\mathfrak{p} \in M_K^0$ and $\sigma_1(\phi_v) = \dots = \sigma_r(\phi_v) = \sqrt{\|\phi_v\|_{\mathrm{HS}}^2 / r}$ for every $v \in M_K^\infty$. If $\phi$ is injective, then $\overline{C} = \overline{A}$ and the leftmost term $\mu_{\min}(\overline{A})$ may be replaced by $\mu(\overline{A})$.
3. *(Contraction bound)* If $\|\phi_v\|_{\mathrm{op}} \le 1$ for every $v \in M_K^\infty$, then
   $$
   \mu(\overline{C}) \le \mu(\overline{I}) - \frac{1}{Nr} \sum_{\mathfrak{p} \in M_K^0} \ln \#\big(I_{\mathfrak{p}} / \phi(A_{\mathfrak{p}})\big) \le \mu(\overline{I}),
   $$
   with equality $\mu(\overline{C}) = \mu(\overline{I})$ if and only if $\phi(A_{\mathfrak{p}}) = I_{\mathfrak{p}}$ for every $\mathfrak{p} \in M_K^0$ and the induced map $\overline{\phi}_v : C_v \to I_v$ is an isometry for every $v \in M_K^\infty$.

## 2.2 Main theorems

**Theorem 1 (Canonical polystable socle, unique orthogonal decomposition, and Galois descent).** Let $K$ be a number field and $\overline{M}$ a nonzero semistable Hermitian vector bundle of slope $\mu$ over $\operatorname{Spec}\mathcal{O}_K$.
1. *(Unique factorization of polystable bundles)* If $\overline{N} = \bigperp_{i=1}^t \overline{W}_i$ is an orthogonal direct sum of strictly stable subbundles of slope $\mu$, then every nonzero saturated subbundle $\overline{U} \subseteq \overline{N}$ of slope $\mu$ is equal to $\bigperp_{i \in S} \overline{W}_i$ for a unique nonempty subset $S \subseteq \{1, \dots, t\}$. In particular, the set of strictly stable summands $\{\overline{W}_1, \dots, \overline{W}_t\}$ is uniquely determined by $\overline{N}$.
2. *(Canonical polystable socle)* The bundle $\overline{M}$ contains only finitely many strictly stable subbundles of slope $\mu$ (at most $\operatorname{rk} M$). They are pairwise orthogonal, and their sum is a saturated orthogonal direct sum $\operatorname{Soc}(\overline{M}) = \bigperp_{i=1}^t \overline{W}_i \subseteq \overline{M}$, which is the unique maximal polystable subbundle of $\overline{M}$ of slope $\mu$.
3. *(Galois descent and ascent)* For any finite field extension $K'/K$ (ramified or unramified), $\overline{M}$ is polystable over $\operatorname{Spec}\mathcal{O}_K$ if and only if $\overline{M}_{\mathcal{O}_{K'}}$ is polystable over $\operatorname{Spec}\mathcal{O}_{K'}$.

**Theorem 2 (Universal rank-squeeze for tensor products).** Let $K$ be a number field and let $\overline{E}, \overline{F}$ be strictly stable Hermitian vector bundles of ranks $m, n \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$.
1. Every nonzero proper saturated subbundle $\overline{W} \subsetneq \overline{E} \otimes \overline{F}$ of slope $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$ has rank $s$ satisfying
   $$
   \max(m, n) \le s \le mn - \max(m, n).
   $$
2. More quantitatively, let $\overline{W} \subseteq \overline{E} \otimes \overline{F}$ be a semistable saturated subbundle of rank $s$ whose minimal support in $\overline{F}$ is all of $\overline{F}$ (which holds automatically whenever $\mu(\overline{W}) > \mu(\overline{E}) + \mu_{\max}^{\mathrm{prop}}(\overline{F})$, where $\mu_{\max}^{\mathrm{prop}}(\overline{F}) < \mu(\overline{F})$ is the maximal slope of a nonzero proper saturated subbundle of $\overline{F}$ for $n \ge 2$, and $-\infty$ by convention for $n = 1$). Then
   $$
   \mu(\overline{W}) \le \mu(\overline{E}) + \mu(\overline{F}) + \frac{1}{2}\ln\frac{s}{n}.
   $$
   In particular, for $s < n$ there is a strict slope gap of at least $\frac{1}{2}\ln(n/s)$.
3. At the boundary $s = n$ (with $m \le n$), if $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$, then the evaluation contraction $\Phi_E : \overline{W} \otimes \overline{E}^\vee \to \overline{F}$ is integrally surjective at every $\mathfrak{p} \in M_K^0$ and satisfies $\Phi_{E,v}\Phi_{E,v}^* = I_{F_v}$ at every $v \in M_K^\infty$.

**Theorem 3 (Polystability and splitting classification for rank-two tensor products).** Let $K$ be a number field, let $\overline{E}$ be a polystable Hermitian vector bundle of rank at most $2$, and let $\overline{F}$ be any polystable Hermitian vector bundle of arbitrary rank $n \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$.
1. The tensor product $\overline{E} \otimes \overline{F}$ is polystable.
2. Suppose $\overline{E}$ (rank $2$) and $\overline{F}$ (rank $n \ge 1$) are strictly stable:
   - *(a) Odd rank:* If $n$ is odd, then $\overline{E} \otimes \overline{F}$ is strictly stable.
   - *(b) Even rank:* If $n = 2k$ is even, then either $\overline{E} \otimes \overline{F}$ is strictly stable, or $\overline{E} \otimes \overline{F} = \overline{W} \perp \overline{W}^\perp$ is the orthogonal direct sum of two strictly stable subbundles of rank $n$. The latter splitting occurs if and only if there exists a quadratic extension $K'/K$, unramified at all finite primes of $\mathcal{O}_K$, such that both $\overline{E}_{\mathcal{O}_{K'}} = \overline{E}_1 \perp \overline{E}_2$ and $\overline{F}_{\mathcal{O}_{K'}} = \overline{F}_1 \perp \overline{F}_2$ split orthogonally into two Galois-conjugate subbundles.
3. *(Euclidean lattices over $\mathbb{Z}$)* If $K = \mathbb{Q}$, $\overline{E}$ is strictly stable of rank $2$, and $\overline{F}$ is strictly stable of any rank $n \ge 1$, then $\overline{E} \otimes_{\mathbb{Z}} \overline{F}$ is strictly stable.

**Proposition 3.1 (Sharpness of Theorem 3(2)(b)).** Let $K = \mathbb{Q}(\sqrt{-5})$ and $K' = K(\sqrt{-1})$, an everywhere-unramified quadratic extension of $K$. For every $u > 0$, let $\overline{E}_u$ denote the rank-$2$ $\mathcal{O}_K$-bundle $\mathcal{O}_{K'}$ equipped at the unique archimedean place of $K$ with the Hermitian norm $\|x\|_u^2 := u |w_1(x)|^2 + u^{-1}|w_2(x)|^2$, where $w_1, w_2$ are the two complex embeddings of $K'$ extending $K \hookrightarrow \mathbb{C}$.
1. For every $u > 0$, $\overline{E}_u$ is strictly stable of slope $0$, and for all $u, v > 0$ there is an exact orthogonal decomposition
   $$
   \overline{E}_u \otimes_{\mathcal{O}_K} \overline{E}_v \;\cong\; \overline{E}_{uv} \;\perp\; \overline{E}_{u/v}
   $$
   into two strictly stable rank-$2$ bundles.
2. For any strictly stable rank-$k$ Hermitian vector bundle $\overline{L}$ over $\operatorname{Spec}\mathcal{O}_{K'}$ and any $u_0 > 0$, let $\overline{L}(u_0)$ denote the bundle $L$ with its norms rescaled to $u_0\|\cdot\|_{L_{w_1}}^2$ at $w_1$ and $u_0^{-1}\|\cdot\|_{L_{w_2}}^2$ at $w_2$, and let $\overline{F} := \operatorname{Res}_{\mathcal{O}_{K'}/\mathcal{O}_K}(\overline{L}(u_0))$ carry the summed norm $\|x\|_v^2 := u_0\|w_1(x)\|_{L_{w_1}}^2 + u_0^{-1}\|w_2(x)\|_{L_{w_2}}^2$ at the unique archimedean place $v$ of $K$. Then $\overline{F}$ is strictly stable of rank $2k$ over $\operatorname{Spec}\mathcal{O}_K$, and $\overline{E}_u \otimes_{\mathcal{O}_K} \overline{F}$ splits orthogonally into two strictly stable bundles of rank $2k$. Taking $\overline{L} = A_2 \otimes_{\mathbb{Z}} \mathcal{O}_{K'}$ (strictly stable of rank $2$ over $K'$) yields explicit continuous families of strictly stable splitting pairs in rank $2 \times 4$.

**Theorem 4 (All-rank rank-$1$ and corank-$1$ theorem for $\bigwedge^3 \overline{U}$ and $\bigwedge^{\delta-3} \overline{U}$).** Let $K$ be a number field and $\overline{U}$ an arbitrary Hermitian vector bundle of rank $\delta \ge 3$ over $\operatorname{Spec}\mathcal{O}_K$.
1. Every saturated rank-$1$ subbundle $\overline{\ell} \subseteq \bigwedge^3 \overline{U}$ satisfies $\mu(\overline{\ell}) \le p_{\overline{U}}(3)$.
2. Every saturated rank-$1$ subbundle $\overline{\ell} \subseteq \bigwedge^{\delta-3} \overline{U}$ satisfies $\mu(\overline{\ell}) \le p_{\overline{U}}(\delta - 3)$.
3. If $\overline{U}$ is semistable, every saturated subbundle of $\bigwedge^3 \overline{U}$ (resp. $\bigwedge^{\delta-3} \overline{U}$) of rank $1$ or corank $1$ has slope at most $3\mu(\overline{U})$ (resp. $(\delta - 3)\mu(\overline{U})$).
4. *(Strict gap and decomposability rigidity)* Suppose $\overline{U}$ is semistable and $\overline{\ell} \subseteq \bigwedge^3 \overline{U}$ is a saturated rank-$1$ subbundle with minimal support $\overline{W} \subseteq \overline{U}$ of rank $r$.
   - If $r = 5$, then $\mu(\overline{\ell}) \le 3\mu(\overline{U}) - \frac{1}{2}\ln 2$.
   - If $r = 6$, then $\mu(\overline{\ell}) \le 3\mu(\overline{U}) - \frac{1}{2}\ln 2$ (and $\mu(\overline{\ell}) \le 3\mu(\overline{U}) - \frac{1}{2}\ln 3$ when the Hitchin quartic $J_4$ vanishes on $\ell$).
   - If $r \ge 7$, then $\mu(\overline{\ell}) \le 3\mu(\overline{U}) - \frac{1}{2}\ln(r/6) < 3\mu(\overline{U})$.
   Consequently, $\mu(\overline{\ell}) = 3\mu(\overline{U})$ holds only if $r = 3$, i.e., $\overline{\ell} = \det \overline{W}$ is purely decomposable for a rank-$3$ subbundle $\overline{W} \subseteq \overline{U}$ of slope $\mu(\overline{U})$. In particular, if $\overline{U}$ is strictly stable of rank $\delta \ge 4$, every saturated rank-$1$ or corank-$1$ subbundle of $\bigwedge^3 \overline{U}$ and $\bigwedge^{\delta-3} \overline{U}$ has slope strictly less than that of the ambient bundle.

**Theorem 5 (All-rank low-rank and low-corank theorem for $\bigwedge^2 \overline{U}$ and $\bigwedge^{\delta-2} \overline{U}$).** Let $K$ be a number field and $\overline{U}$ a Hermitian vector bundle of rank $\delta \ge 2$ over $\operatorname{Spec}\mathcal{O}_K$.
1. *(Support-rank contraction bound)* If $\overline{U}$ is semistable and $\overline{F} \subseteq \bigwedge^2 \overline{U}$ is a semistable saturated subbundle of rank $s \ge 1$ with minimal support $\overline{W} \subseteq \overline{U}$ of rank $r$, then
   $$
   \mu(\overline{F}) \le \mu(\overline{W}) + \mu_{\max}(\overline{W}) + \frac{1}{2}\ln\frac{2s}{r} \le 2\mu(\overline{U}) + \frac{1}{2}\ln\frac{2s}{r}.
   $$
   In particular, any saturated subbundle $\overline{F} \subseteq \bigwedge^2 \overline{U}$ whose first Harder–Narasimhan term has rank $s_1$ and minimal support rank $r \ge 2s_1$ satisfies $\mu(\overline{F}) \le 2\mu(\overline{U})$.
2. *(Rank $\le 2$ for arbitrary $\overline{U}$, self-contained from Chen–Yuan)* For an arbitrary (not necessarily semistable) Hermitian vector bundle $\overline{U}$ of any rank $\delta \ge 2$, every saturated subbundle $\overline{F} \subseteq \bigwedge^2 \overline{U}$ of rank $s \le 2$ satisfies $\mu(\overline{F}) \le p_{\overline{U}}(2)$.
3. *(Rank $3$ for arbitrary $\overline{U}$)* For an arbitrary Hermitian vector bundle $\overline{U}$ of any rank $\delta \ge 3$, every saturated subbundle $\overline{F} \subseteq \bigwedge^2 \overline{U}$ of rank $s = 3$ satisfies $\mu(\overline{F}) \le p_{\overline{U}}(2)$.
4. *(Corank $\le 3$ and $\bigwedge^{\delta-2} \overline{U}$)* If $\overline{U}$ is semistable, every saturated subbundle of $\bigwedge^2 \overline{U}$ (resp. $\bigwedge^{\delta-2} \overline{U}$) of rank at most $3$ or corank at most $3$ has slope at most $2\mu(\overline{U})$ (resp. $(\delta - 2)\mu(\overline{U})$).

---

# 3. Proofs

## 3.1 Proof of Lemma 2.1

Let $\overline{\phi} : \overline{C} \hookrightarrow \overline{I}$ be the injective $\mathcal{O}_K$-linear map of rank-$r$ bundles induced by $\phi$. Taking top exterior powers gives a nonzero morphism of rank-$1$ bundles $\det \overline{\phi} : \det \overline{C} \hookrightarrow \det \overline{I}$. Choose any nonzero global section $s \in \det C \setminus \{0\}$ and set $t := (\det \overline{\phi})(s) \in \det I \setminus \{0\}$.

At every finite prime $\mathfrak{p} \in M_K^0$, since $\mathcal{O}_{\mathfrak{p}}$ is a discrete valuation ring, choosing $\mathcal{O}_{\mathfrak{p}}$-bases of $C_{\mathfrak{p}}$ and $I_{\mathfrak{p}}$ in Smith normal form shows that
$$
\#\big((\det I)_{\mathfrak{p}} / \mathcal{O}_{\mathfrak{p}} t\big) = \#\big((\det C)_{\mathfrak{p}} / \mathcal{O}_{\mathfrak{p}} s\big) \cdot \#\big(I_{\mathfrak{p}} / \overline{\phi}(C_{\mathfrak{p}})\big).
$$
Since $\overline{\phi}(C_{\mathfrak{p}}) = \phi(A_{\mathfrak{p}})$, taking logarithms and summing over $\mathfrak{p} \in M_K^0$ yields the finite-place contribution. At every archimedean place $v \in M_K^\infty$, the quotient metric on $C_v$ identifies $C_v$ isometrically with $(\ker \phi_v)^\perp \subseteq A_v$, so the singular values of $\overline{\phi}_v : C_v \to I_v$ are precisely the positive singular values $\sigma_1(\phi_v), \dots, \sigma_r(\phi_v)$ of $\phi_v : A_v \to B_v$. Hence $\|t\|_{\det I_v} = (\prod_{j=1}^r \sigma_j(\phi_v)) \|s\|_{\det C_v}$. Substituting into the definition of $\widehat{\deg}(\det \overline{C}) - \widehat{\deg}(\det \overline{I})$ gives part (1).

For part (2), since $\overline{C}$ is a nonzero quotient of $\overline{A}$, $\mu_{\min}(\overline{A}) \le \mu(\overline{C})$ (and $\overline{C} = \overline{A}$ when $\phi$ is injective). Applying the inequality of arithmetic and geometric means to $\sigma_1(\phi_v)^2, \dots, \sigma_r(\phi_v)^2 > 0$,
$$
\sum_{j=1}^r \ln \sigma_j(\phi_v) = \frac{1}{2} \sum_{j=1}^r \ln(\sigma_j(\phi_v)^2) \le \frac{r}{2} \ln\left(\frac{1}{r}\sum_{j=1}^r \sigma_j(\phi_v)^2\right) = \frac{r}{2} \ln\left(\frac{\|\phi_v\|_{\mathrm{HS}}^2}{r}\right),
$$
with equality if and only if all $\sigma_j(\phi_v)$ are equal. Dividing part (1) by $Nr$ yields part (2) and its equality condition.

For part (3), $\|\phi_v\|_{\mathrm{op}} \le 1$ gives $\sigma_j(\phi_v) \le 1$ for all $j = 1, \dots, r$, so $\sum_{j=1}^r \ln \sigma_j(\phi_v) \le 0$, with equality if and only if $\sigma_1(\phi_v) = \dots = \sigma_r(\phi_v) = 1$, i.e., $\overline{\phi}_v : C_v \to I_v$ is an isometry. $\square$

## 3.2 Proof of Theorem 1

**Part (1).** We proceed by induction on $t \ge 1$. For $t = 1$, $\overline{N} = \overline{W}_1$ is strictly stable, so a saturated subbundle $\overline{U} \subseteq \overline{W}_1$ of slope $\mu$ must be $0$ or $\overline{W}_1$.

For $t \ge 2$, write $\overline{N} = \overline{W}_1 \perp \overline{N}'$ where $\overline{N}' = \bigperp_{i=2}^t \overline{W}_i$, and let $\pi_1 : \overline{N} \to \overline{W}_1$ be the orthogonal projection. Then $\pi_1$ is $\mathcal{O}_K$-linear with $\|\pi_{1,v}\|_{\mathrm{op}} \le 1$ at every $v \in M_K^\infty$. Let $\overline{K}_1 := \ker(\pi_1|_U) = U \cap N'$, a saturated subbundle of both $\overline{U}$ and $\overline{N}'$. If $K_1 = U$, then $U \subseteq N'$ and the induction hypothesis gives $U = \bigperp_{i \in S} W_i$ for some $S \subseteq \{2, \dots, t\}$.

Assume $K_1 \subsetneq U$, so $\overline{Q} := \overline{U}/\overline{K}_1$ is nonzero. Since $\overline{U} \subseteq \overline{N}$ has slope $\mu = \mu_{\max}(\overline{N})$, $\overline{U}$ is semistable of slope $\mu$, hence $\mu(\overline{Q}) \ge \mu$. Applying Lemma 2.1(3) to $\pi_1|_U : \overline{U} \to \overline{W}_1$ with $\overline{I}_1 := \pi_1(U)^{\mathrm{sat}} \subseteq \overline{W}_1$ gives
$$
\mu \le \mu(\overline{Q}) \le \mu(\overline{I}_1) - \frac{1}{N \operatorname{rk} Q} \sum_{\mathfrak{p} \in M_K^0} \ln \#(I_{1,\mathfrak{p}} / \pi_1(U_{\mathfrak{p}})) \le \mu(\overline{I}_1) \le \mu(\overline{W}_1) = \mu.
$$
Thus equality holds throughout:
- $\mu(\overline{I}_1) = \mu(\overline{W}_1)$ forces $I_1 = W_1$ by strict stability of $\overline{W}_1$;
- $\mu(\overline{Q}) = \mu$ forces either $K_1 = 0$ or $\mu(\overline{K}_1) = \mu$, so by induction $K_1 = \bigperp_{i \in S'} W_i$ for some $S' \subseteq \{2, \dots, t\}$;
- by Lemma 2.1(3), for every $v \in M_K^\infty$ the induced map $\overline{\pi}_{1,v} : Q_v \to W_{1,v}$ is an isometry.

Identifying $Q_v$ isometrically with $U_v \cap K_{1,v}^\perp$, every vector $u = (w_1, n') \in U_v \cap K_{1,v}^\perp$ ($w_1 \in W_{1,v}, n' \in N'_v$) satisfies $\|w_1\|_v^2 = \|\pi_{1,v}(u)\|_v^2 = \|u\|_v^2 = \|w_1\|_v^2 + \|n'\|_v^2$, hence $n' = 0$ and $u \in W_{1,v}$. Because $\dim(U_v \cap K_{1,v}^\perp) = \operatorname{rk}(W_1)$, we obtain $U_v \cap K_{1,v}^\perp = W_{1,v}$, so $W_{1,K} \subseteq U_K$. Since $U$ is saturated in $N$, $W_1 \subseteq U$. At every finite prime $\mathfrak{p}$, $U_{\mathfrak{p}} \subseteq W_{1,\mathfrak{p}} \oplus N'_{\mathfrak{p}}$, $W_{1,\mathfrak{p}} \subseteq U_{\mathfrak{p}}$, and $U_{\mathfrak{p}} \cap N'_{\mathfrak{p}} = K_{1,\mathfrak{p}}$, whence $U_{\mathfrak{p}} = W_{1,\mathfrak{p}} \oplus K_{1,\mathfrak{p}}$. Therefore $\overline{U} = \overline{W}_1 \perp \overline{K}_1 = \bigperp_{i \in \{1\} \cup S'} \overline{W}_i$. Uniqueness of $S$ follows because $\overline{W}_j \subseteq \bigperp_{i \in S} \overline{W}_i$ implies $j \in S$ by orthogonality.

**Part (2).** First, if $\overline{S} \subseteq \overline{M}$ is any saturated subbundle of slope $\mu$, then the quotient $\overline{M}/\overline{S}$ is semistable of slope $\mu$: any nonzero saturated subbundle $\overline{Q}' \subseteq \overline{M}/\overline{S}$ is of the form $\overline{M}'/\overline{S}$ for a saturated $\overline{M}' \subseteq \overline{M}$ containing $\overline{S}$, and additivity of $\widehat{\deg}$ gives $\widehat{\deg}(\overline{Q}') = \widehat{\deg}(\overline{M}') - \widehat{\deg}(\overline{S}) \le N\mu(\operatorname{rk} M' - \operatorname{rk} S) = N\mu \operatorname{rk} Q'$.

Now let $\overline{S} = \bigperp_{i=1}^r \overline{W}_i \subseteq \overline{M}$ be any saturated polystable subbundle of slope $\mu$ ($r \ge 0$), and let $\overline{W} \subseteq \overline{M}$ be a strictly stable subbundle of slope $\mu$ distinct from $\overline{W}_1, \dots, \overline{W}_r$. By part (1), the only strictly stable slope-$\mu$ subbundles of $\overline{S}$ are $\overline{W}_1, \dots, \overline{W}_r$, so $W \not\subseteq S$ and thus $\overline{S} \cap \overline{W} \subsetneq \overline{W}$ is a proper saturated subbundle of $\overline{W}$. Consider the quotient projection $q : \overline{W} \to \overline{M}/\overline{S}$, which is $\mathcal{O}_K$-linear with $\|q_v\|_{\mathrm{op}} \le 1$ at every $v \in M_K^\infty$ and kernel $S \cap W$. By Lemma 2.1(3) and semistability of $\overline{M}/\overline{S}$ (slope $\mu$),
$$
\mu(\overline{W} / (\overline{S} \cap \overline{W})) \le \mu(q(W)^{\mathrm{sat}}) - \frac{1}{N\operatorname{rk}(W/(S\cap W))} \sum_{\mathfrak{p} \in M_K^0} \ln \#\big(q(W)_{\mathfrak{p}}^{\mathrm{sat}} / q(W_{\mathfrak{p}})\big) \le \mu.
$$
If $S \cap W \ne 0$, then strict stability of $\overline{W}$ gives $\mu(\overline{S} \cap \overline{W}) < \mu$, which by additivity of $\widehat{\deg}$ forces $\mu(\overline{W}/(\overline{S} \cap \overline{W})) > \mu$, a contradiction. Therefore $S \cap W = 0$, so $q : \overline{W} \hookrightarrow \overline{M}/\overline{S}$ is injective and $\mu(\overline{W}) = \mu$ forces equality throughout Lemma 2.1(3):
- at every finite prime $\mathfrak{p}$, $q(W_{\mathfrak{p}})$ is saturated in $(M/S)_{\mathfrak{p}}$, meaning $S_{\mathfrak{p}} \oplus W_{\mathfrak{p}}$ is saturated in $M_{\mathfrak{p}}$;
- at every archimedean place $v \in M_K^\infty$, $\|q_v(w)\|_{(M/S)_v} = \|w\|_{M_v}$ for all $w \in W_v$, which means $W_v \perp S_v$ inside $M_v$.

Hence $\overline{S} + \overline{W} = \overline{S} \perp \overline{W}$ is a saturated polystable subbundle of $\overline{M}$ of slope $\mu$ and strictly larger rank. Since $\operatorname{rk}(M)$ is finite, starting from $\overline{S} = 0$ and iteratively adjoining any strictly stable slope-$\mu$ subbundle not yet among the summands terminates in $t \le \operatorname{rk}(M)$ steps at a saturated orthogonal direct sum $\operatorname{Soc}(\overline{M}) = \bigperp_{i=1}^t \overline{W}_i$ containing every strictly stable slope-$\mu$ subbundle of $\overline{M}$. Any polystable slope-$\mu$ subbundle of $\overline{M}$ is an orthogonal sum of strictly stable slope-$\mu$ subbundles and therefore lies inside $\operatorname{Soc}(\overline{M})$ (and by part (1) is an orthogonal sub-sum). Note that $\operatorname{Soc}(\overline{M}) \ne 0$ whenever $\overline{M} \ne 0$, since a slope-$\mu$ saturated subbundle of $\overline{M}$ of minimal positive rank is strictly stable.

**Part (3).** Let $K'/K$ be a finite extension, and let $L/K$ be a finite Galois extension containing $K'$. Note that base change preserves semistability and slope (by Galois descent of the Harder–Narasimhan filtration; see André arXiv:1008.1553v1, §3.3, and Bost–Chen arXiv:1203.0216v1, Proposition 1.2).

*Step 1 (Ascent to Galois closure).* Suppose $\overline{M}$ is polystable over $K$. Decomposing $\overline{M}$ into its strictly stable summands, it suffices to show that if $\overline{E}$ is strictly stable of slope $\mu$ over $K$, then $\overline{E}_{\mathcal{O}_L}$ is polystable over $L$. Since $\overline{E}_{\mathcal{O}_L}$ is nonzero and semistable of slope $\mu$, its canonical socle $\widetilde{S} := \operatorname{Soc}(\overline{E}_{\mathcal{O}_L})$ is nonzero and saturated of slope $\mu$. Every $\gamma \in \operatorname{Gal}(L/K)$ acts $\mathcal{O}_L$-semilinearly on $E \otimes_{\mathcal{O}_K} \mathcal{O}_L$ via $\operatorname{id}_E \otimes \gamma$, permuting the finite and archimedean places of $L$ above each place of $K$ (including complex conjugation when a real place of $K$ extends to a complex place of $L$) while preserving all norms; hence $\overline{W} \mapsto \gamma(\overline{W})$ is an isometric bijection on the set of saturated subbundles of $\overline{E}_{\mathcal{O}_L}$ preserving ranks, orthogonality, and slopes. By uniqueness of the socle in part (2), $\widetilde{S}$ is $\operatorname{Gal}(L/K)$-invariant. By Galois descent of vector spaces, $S_K := \widetilde{S}_L^{\operatorname{Gal}(L/K)} \subseteq E_K$ is a nonzero $K$-subspace satisfying $S_K \otimes_K L = \widetilde{S}_L$. Set $S := E \cap S_K$, a nonzero saturated $\mathcal{O}_K$-subbundle of $E$. Because $E/S$ is torsion-free over the Dedekind domain $\mathcal{O}_K$, it is flat, and tensoring $0 \to S \to E \to E/S \to 0$ with the flat $\mathcal{O}_K$-module $\mathcal{O}_L$ shows that $S \otimes_{\mathcal{O}_K} \mathcal{O}_L$ is saturated in $E \otimes_{\mathcal{O}_K} \mathcal{O}_L$ (even at primes ramified in $L/K$). Having the same generic fiber as $\widetilde{S}$, we obtain $S \otimes_{\mathcal{O}_K} \mathcal{O}_L = \widetilde{S}$, so $\mu(\overline{S}) = \mu(\overline{S}_{\mathcal{O}_L}) = \mu(\widetilde{S}) = \mu$. By strict stability of $\overline{E}$, $S = E$, hence $\operatorname{Soc}(\overline{E}_{\mathcal{O}_L}) = \overline{E}_{\mathcal{O}_L}$, i.e., $\overline{E}_{\mathcal{O}_L}$ is polystable.

*Step 2 (Descent from Galois closure).* Suppose $\overline{M}_{\mathcal{O}_L}$ is polystable over $L$, with unique orthogonal decomposition $\overline{M}_{\mathcal{O}_L} = \bigperp_{i=1}^t \overline{W}_i$ into strictly stable summands of slope $\mu$ (part (1)). Since every $\gamma \in \operatorname{Gal}(L/K)$ induces an isometric bijection on saturated subbundles of $\overline{M}_{\mathcal{O}_L}$ as in Step 1, part (1) implies that $\operatorname{Gal}(L/K)$ permutes the set $\{\overline{W}_1, \dots, \overline{W}_t\}$. Partition $\{1, \dots, t\}$ into $\operatorname{Gal}(L/K)$-orbits $O_1, \dots, O_r$, and for each $a = 1, \dots, r$ put $\widetilde{V}_a := \bigperp_{i \in O_a} \overline{W}_i$. Each $\widetilde{V}_a$ is $\operatorname{Gal}(L/K)$-invariant, so by the same saturation-and-flatness argument as in Step 1, $V_a := M \cap (\widetilde{V}_{a,L})^{\operatorname{Gal}(L/K)}$ satisfies $V_a \otimes_{\mathcal{O}_K} \mathcal{O}_L = \widetilde{V}_a$. Thus
$$
\left(\bigoplus_{a=1}^r V_a\right) \otimes_{\mathcal{O}_K} \mathcal{O}_L = \bigoplus_{a=1}^r \widetilde{V}_a = M \otimes_{\mathcal{O}_K} \mathcal{O}_L.
$$
Since $\mathcal{O}_K \to \mathcal{O}_L$ is faithfully flat, $M = \bigoplus_{a=1}^r V_a$ as $\mathcal{O}_K$-modules, and orthogonality at every archimedean place of $L$ gives $M_v = \bigperp_{a=1}^r V_{a,v}$ for every $v \in M_K^\infty$. Each $\overline{V}_a$ has slope $\mu$ and is strictly stable: any nonzero proper saturated slope-$\mu$ subbundle $U \subsetneq V_a$ would yield a nonzero proper $\operatorname{Gal}(L/K)$-invariant slope-$\mu$ subbundle $U_{\mathcal{O}_L} \subsetneq \widetilde{V}_a$, which by part (1) is a proper $\operatorname{Gal}(L/K)$-invariant sub-sum of $\bigperp_{i \in O_a} \overline{W}_i$, contradicting transitivity of $\operatorname{Gal}(L/K)$ on $O_a$. Hence $\overline{M} = \bigperp_{a=1}^r \overline{V}_a$ is polystable.

*Step 3 (Arbitrary finite extension $K'/K$).* If $\overline{M}$ is polystable over $K$, Step 1 gives $\overline{M}_{\mathcal{O}_L}$ polystable over $L$, and Step 2 applied to the Galois extension $L/K'$ gives $\overline{M}_{\mathcal{O}_{K'}}$ polystable over $K'$. Conversely, if $\overline{M}_{\mathcal{O}_{K'}}$ is polystable over $K'$, Step 1 applied to $L/K'$ gives $\overline{M}_{\mathcal{O}_L}$ polystable over $L$, and Step 2 applied to $L/K$ gives $\overline{M}$ polystable over $K$. $\square$

## 3.3 Proof of Theorem 2

Let $\overline{E}, \overline{F}$ be strictly stable of ranks $m, n \ge 1$ over $\operatorname{Spec}\mathcal{O}_K$, and let $\overline{W} \subseteq \overline{E} \otimes \overline{F}$ be a nonzero saturated subbundle of rank $s$. Consider the canonical contraction (evaluation) morphism
$$
\Phi_E : \overline{W} \otimes \overline{E}^\vee \longrightarrow \overline{F}, \qquad w \otimes \alpha \longmapsto (\alpha \otimes \operatorname{id}_F)(w).
$$
Let $\overline{F}' := \Phi_E(W \otimes E^\vee)^{\mathrm{sat}} \subseteq \overline{F}$; this is the minimal saturated subbundle of $\overline{F}$ such that $W \subseteq E \otimes F'$ (indeed, $w \in E_K \otimes F'_K$ if and only if $(\alpha \otimes \operatorname{id}_F)(w) \in F'_K$ for every $\alpha \in E_K^\vee$).

For part (2), suppose $\overline{W}$ is semistable and $F' = F$ (if $\mu(\overline{W}) > \mu(\overline{E}) + \mu_{\max}^{\mathrm{prop}}(\overline{F})$, then $F' \subsetneq F$ is impossible because $W \subseteq E \otimes F'$ and Chen–Yuan arXiv:2611.28474v1, Theorem 1.2 would give $\mu(\overline{W}) \le \mu_{\max}(\overline{E} \otimes \overline{F}') = \mu(\overline{E}) + \mu_{\max}(\overline{F}') \le \mu(\overline{E}) + \mu_{\max}^{\mathrm{prop}}(\overline{F}) < \mu(\overline{W})$; when $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$ this strict inequality holds because $\overline{F}$ is strictly stable). Thus $\Phi_E$ has generic rank $n$.

At each archimedean place $v \in M_K^\infty$, choose orthonormal bases $\{w_1, \dots, w_s\}$ of $W_v$, $\{e_1, \dots, e_m\}$ of $E_v$ (with dual orthonormal basis $\{e_1^*, \dots, e_m^*\}$ of $E_v^\vee$), and $\{f_1, \dots, f_n\}$ of $F_v$. Write $w_a = \sum_{i=1}^m \sum_{j=1}^n c_{a,i,j} e_i \otimes f_j$. Then $\Phi_{E,v}(w_a \otimes e_i^*) = \sum_{j=1}^n c_{a,i,j} f_j$, so
$$
\|\Phi_{E,v}\|_{\mathrm{HS}}^2 = \sum_{a=1}^s \sum_{i=1}^m \|\Phi_{E,v}(w_a \otimes e_i^*)\|_{F_v}^2 = \sum_{a=1}^s \sum_{i=1}^m \sum_{j=1}^n |c_{a,i,j}|^2 = \sum_{a=1}^s \|w_a\|_{E_v \otimes F_v}^2 = s.
$$
By Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), $\overline{W} \otimes \overline{E}^\vee$ is semistable of slope $\mu(\overline{W}) - \mu(\overline{E})$, so $\mu_{\min}(\overline{W} \otimes \overline{E}^\vee) = \mu(\overline{W}) - \mu(\overline{E})$. Applying Lemma 2.1(2) to $\Phi_E$ with $r = n$ gives
$$
\mu(\overline{W}) - \mu(\overline{E}) \le \mu(\overline{F}) + \frac{1}{2}\ln\frac{s}{n} - \frac{1}{Nn} \sum_{\mathfrak{p} \in M_K^0} \ln \#\big(F_{\mathfrak{p}} / \Phi_E(W_{\mathfrak{p}} \otimes E_{\mathfrak{p}}^\vee)\big) \le \mu(\overline{F}) + \frac{1}{2}\ln\frac{s}{n},
$$
which proves part (2).

For part (1), if $\overline{W} \subsetneq \overline{E} \otimes \overline{F}$ is nonzero saturated with $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$, then since $\overline{E} \otimes \overline{F}$ is semistable of slope $\mu(\overline{E}) + \mu(\overline{F})$ (Chen–Yuan, Theorem 1.2), $\overline{W}$ is automatically semistable of slope $\mu(\overline{E}) + \mu(\overline{F})$ and has full support in $\overline{F}$ and $\overline{E}$. Part (2) yields $0 \le \frac{1}{2}\ln(s/n)$, so $s \ge n$. Symmetrically, applying the same argument to $\Phi_F : \overline{W} \otimes \overline{F}^\vee \to \overline{E}$ gives $s \ge m$, hence $s \ge \max(m, n)$. Dualizing the short exact sequence $0 \to \overline{W} \to \overline{E} \otimes \overline{F} \to \overline{Q} \to 0$ yields a nonzero proper saturated subbundle $\overline{Q}^\vee \subsetneq \overline{E}^\vee \otimes \overline{F}^\vee$ of rank $mn - s$ and slope $-\mu(\overline{E}) - \mu(\overline{F}) = \mu(\overline{E}^\vee) + \mu(\overline{F}^\vee)$, with $\overline{E}^\vee, \overline{F}^\vee$ strictly stable; applying the lower bound to $\overline{Q}^\vee$ gives $mn - s \ge \max(m, n)$.

For part (3), setting $s = n$ in the inequality of part (2) with $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$ gives $0 \le -\frac{1}{Nn}\sum_{\mathfrak{p}} \ln \#(F_{\mathfrak{p}} / \Phi_E(W_{\mathfrak{p}} \otimes E_{\mathfrak{p}}^\vee)) \le 0$. By the equality case of Lemma 2.1(2), $\Phi_E(W_{\mathfrak{p}} \otimes E_{\mathfrak{p}}^\vee) = F_{\mathfrak{p}}$ for every $\mathfrak{p} \in M_K^0$ and all $n$ singular values of $\Phi_{E,v}$ equal $\sqrt{n/n} = 1$, i.e., $\Phi_{E,v}\Phi_{E,v}^* = I_{F_v}$, for every $v \in M_K^\infty$. $\square$

## 3.4 Proof of Theorem 3 and Proposition 3.1

**Proof of Theorem 3.** Part (1) follows from part (2): decomposing $\overline{E}$ and $\overline{F}$ into orthogonal sums of strictly stable subbundles reduces to the case where $\overline{E}$ and $\overline{F}$ are strictly stable with $\operatorname{rk}(E) \le 2$; rank $1$ is trivial (tensoring with a rank-$1$ bundle preserves strict stability), and rank $2$ is part (2).

Assume now that $\overline{E}$ (rank $2$) and $\overline{F}$ (rank $n \ge 1$) are strictly stable over $\operatorname{Spec}\mathcal{O}_K$. If $n = 1$, $\overline{E} \otimes \overline{F}$ is strictly stable. Assume $n \ge 2$, and suppose $\overline{E} \otimes \overline{F}$ is not strictly stable. Then there exists a nonzero proper saturated subbundle $\overline{W} \subsetneq \overline{E} \otimes \overline{F}$ with $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$.

*Step 1 (Rank and unitary diagonalization of the pencil).* By Theorem 2(1), $n = \max(2, n) \le \operatorname{rk}(W) \le 2n - \max(2, n) = n$, so $\operatorname{rk}(W) = n$. Moreover, $\overline{W}$ is strictly stable, since any nonzero proper saturated subbundle of $\overline{W}$ of slope $\mu(\overline{E}) + \mu(\overline{F})$ would have rank $< n$, contradicting Theorem 2(1).

By adjunction, the inclusion $W \hookrightarrow E \otimes F$ defines an $\mathcal{O}_K$-linear map $\alpha : E^\vee \to \operatorname{Hom}(W, F)$ via $\alpha(\xi)(w) := \Phi_E(w \otimes \xi)$. Taking the determinant of $\alpha(\xi)$ (a homogeneous polynomial of degree $n$ in $\xi \in E^\vee$) defines a canonical global section
$$
f \in H^0\Big(\operatorname{Spec}\mathcal{O}_K, \; \operatorname{Sym}^n(E) \otimes (\det W)^{-1} \otimes \det F\Big).
$$
Let $v \in M_K^\infty$, and pass to complexifications $E_v^{\mathbb{C}} := E_v \otimes_{K_v} \mathbb{C}$, $F_v^{\mathbb{C}} := F_v \otimes_{K_v} \mathbb{C}$, $W_v^{\mathbb{C}} := W_v \otimes_{K_v} \mathbb{C}$ with the induced Hermitian inner products (which coincide with $E_v, F_v, W_v$ when $v$ is complex). Choose orthonormal bases $\{e_1, e_2\}$ of $E_v$, $\{f_1, \dots, f_n\}$ of $F_v$, and $\{w_1, \dots, w_n\}$ of $W_v$. Write $w_a = e_1 \otimes u_a + e_2 \otimes v_a$, and let $A_1, A_2 \in M_n(\mathbb{C})$ be the matrices with entries $(A_1)_{j,a} = \langle u_a, f_j \rangle$ and $(A_2)_{j,a} = \langle v_a, f_j \rangle$ (so $A_i$ is the matrix of $\alpha(e_i^*) : W_v^{\mathbb{C}} \to F_v^{\mathbb{C}}$).

Orthonormality of $\{w_1, \dots, w_n\}$ in $E_v \otimes F_v$ is equivalent to $A_1^* A_1 + A_2^* A_2 = I_n$. By Theorem 2(3), $\Phi_{E,v}\Phi_{E,v}^* = I_{F_v}$, which in coordinates is $A_1 A_1^* + A_2 A_2^* = I_n$. By singular value decomposition, choose unitary matrices $P, Q \in \mathrm{U}(n)$ such that $P A_1 Q = D := \operatorname{diag}(c_1, \dots, c_n)$ with $c_j \in [0, 1]$, and put $\tilde{A}_2 := P A_2 Q$. Then
$$
\tilde{A}_2 \tilde{A}_2^* = I_n - D^2 = \tilde{A}_2^* \tilde{A}_2.
$$
Thus $\tilde{A}_2$ is normal and satisfies $\tilde{A}_2 (I_n - D^2) = \tilde{A}_2 (\tilde{A}_2^* \tilde{A}_2) = (\tilde{A}_2 \tilde{A}_2^*) \tilde{A}_2 = (I_n - D^2) \tilde{A}_2$, so $\tilde{A}_2$ commutes with $D^2$ and hence with $D$ (as $c_j \ge 0$). Consequently there exists $R \in \mathrm{U}(n)$ commuting with $D$ such that $R \tilde{A}_2 R^* = \operatorname{diag}(\mu_1, \dots, \mu_n)$ with $|\mu_j|^2 = 1 - c_j^2$. Therefore
$$
(R P) (x A_1 + y A_2) (Q R^*) = \operatorname{diag}(c_1 x + \mu_1 y, \; \dots, \; c_n x + \mu_n y), \qquad c_j^2 + |\mu_j|^2 = 1.
$$
In particular, the pencil $x A_1 + y A_2$ is semisimple (simultaneously unitarily diagonalizable), and in the orthonormal bases of $E_v, F_v, W_v$,
$$
f_v(x, y) = \det(x A_1 + y A_2) = e^{i\phi_v} \prod_{j=1}^n \ell_{j,v}(x, y), \qquad \ell_{j,v} := c_j e_1 + \mu_j e_2 \in E_v^{\mathbb{C}}, \quad \|\ell_{j,v}\|_{E_v^{\mathbb{C}}} = 1.
$$

*Step 2 (Unified weighted-discriminant elimination of linear factors and of $d \ge 3$).* By Step 1, at every $v \in M_K^\infty$ each linear factor $\ell_{j,v}$ has norm $1$, so $f_v \not\equiv 0$ and hence $f \ne 0$. Choose a $K$-basis of $E_K$ and factor $f \in K[x, y]_n$ over $K$ into distinct irreducible homogeneous factors, separating linear factors ($d_r = 1$) from nonlinear factors ($d_s \ge 2$):
$$
f(x, y) = \alpha \prod_{r=1}^p \ell_r(x, y)^{m_r} \prod_{s=p+1}^t g_s(x, y)^{m_s},
$$
where $p \ge 0$, $\ell_1, \dots, \ell_p \in E_K$ are pairwise non-proportional linear forms ($d_r = 1$, $m_r \ge 1$), $g_{p+1}, \dots, g_t$ are distinct irreducible binary forms over $K$ of degrees $d_s \ge 2$ ($m_s \ge 1$), and $\sum_{r=1}^p m_r + \sum_{s=p+1}^t d_s m_s = n$. Write $h_i := \ell_i$ for $1 \le i \le p$ and $h_i := g_i$ for $p + 1 \le i \le t$, and let $d := \sum_{i=1}^t d_i$ be the degree of the square-free part $f_{\mathrm{red}} := \prod_{i=1}^t h_i$.

For each $r \in \{1, \dots, p\}$, let $\overline{L}_r := E \cap K \ell_r \subsetneq E$ be the saturated rank-$1$ subbundle of $\overline{E}$ spanned by $\ell_r$; by strict stability of $\overline{E}$, $\mu(\overline{L}_r) < \mu(\overline{E})$. Put $L := \operatorname{lcm}(\{1\} \cup \{d_s - 1 : p + 1 \le s \le t\}) \ge 1$, define the positive integers
$$
a_r := 2 L m_r^2 \quad (1 \le r \le p), \qquad
a_s := \frac{L \, d_s \, m_s^2}{d_s - 1} \quad (p + 1 \le s \le t), \qquad
b_{ij} := 2 L m_i m_j \quad (1 \le i < j \le t),
$$
and form the nonzero element
$$
\mathcal{J}(f) := \alpha^{2 L n} \left(\prod_{r=1}^p \ell_r^{a_r}\right) \left(\prod_{s=p+1}^t \Delta(g_s)^{a_s}\right) \left(\prod_{1 \le i < j \le t} \operatorname{Res}(h_i, h_j)^{b_{ij}}\right),
$$
where $\Delta(g_s)$ is the discriminant of $g_s$ (homogeneous of degree $2(d_s - 1)$ in $g_s$ and $\det(E)$-weight $d_s(d_s - 1)$) and $\operatorname{Res}(h_i, h_j)$ is the Sylvester resultant of $h_i, h_j$ (homogeneous of degree $d_j$ in $h_i$, degree $d_i$ in $h_j$, and $\det(E)$-weight $d_i d_j$; note $\operatorname{Res}(\ell_i, \ell_j) = \ell_i \wedge \ell_j \in \det E$). Since $h_1, \dots, h_t$ are distinct and irreducible over $K$ (characteristic $0$), $\Delta(g_s) \ne 0$ and $\operatorname{Res}(h_i, h_j) \ne 0$, so $\mathcal{J}(f) \ne 0$.

For each linear factor $r \in \{1, \dots, p\}$ ($d_r = 1$), the homogeneity degree of $\mathcal{J}(f)$ in $\ell_r$ is
$$
a_r + \sum_{j \ne r} d_j b_{rj} = 2 L m_r^2 + 2 L m_r \sum_{j \ne r} d_j m_j = 2 L m_r^2 + 2 L m_r (n - m_r) = 2 L n m_r.
$$
For each nonlinear factor $s \in \{p + 1, \dots, t\}$ ($d_s \ge 2$), the homogeneity degree of $\mathcal{J}(f)$ in $g_s$ is
$$
2(d_s - 1) a_s + \sum_{j \ne s} d_j b_{sj} = 2 L d_s m_s^2 + 2 L m_s (n - d_s m_s) = 2 L n m_s.
$$
Both match the degree $2 L n$ of $\alpha^{2 L n}$, so $\mathcal{J}(f)$ is invariant under rescaling $h_i \mapsto \lambda_i h_i$, $\alpha \mapsto \alpha \prod_i \lambda_i^{-m_i}$, and is homogeneous of degree $2 L n$ in $f$. The total $\det(E)$-weight of the discriminant and resultant factors is
$$
\sum_{s=p+1}^t d_s(d_s - 1) a_s + \sum_{1 \le i < j \le t} d_i d_j b_{ij}
= L \left(\sum_{s=p+1}^t (d_s m_s)^2 + 2 \sum_{1 \le i < j \le t} (d_i m_i)(d_j m_j)\right)
= L n^2 - L \sum_{r=1}^p m_r^2.
$$
Together with $\prod_{r=1}^p \ell_r^{a_r} \in \bigotimes_{r=1}^p L_{r,K}^{\otimes 2 L m_r^2}$, this shows that $\mathcal{J}(f)$ defines a nonzero rational section of the Hermitian line bundle
$$
\overline{\mathcal{L}} := \left(\bigotimes_{r=1}^p \overline{L}_r^{\otimes 2 L m_r^2}\right) \otimes (\det \overline{E})^{\otimes \left(L n^2 - L \sum_{r=1}^p m_r^2\right)} \otimes \big((\det \overline{W})^{-1} \otimes \det \overline{F}\big)^{\otimes 2 L n}.
$$
Using $\mu(\overline{W}) = \mu(\overline{E}) + \mu(\overline{F})$, its Arakelov degree is
$$
\widehat{\deg}(\overline{\mathcal{L}}) = N \left[\sum_{r=1}^p 2 L m_r^2 \mu(\overline{L}_r) + 2\left(L n^2 - L \sum_{r=1}^p m_r^2\right)\mu(\overline{E}) + 2 L n \big(-n\mu(\overline{W}) + n\mu(\overline{F})\big)\right]
= 2 N L \sum_{r=1}^p m_r^2 \big(\mu(\overline{L}_r) - \mu(\overline{E})\big).
$$

We verify that $\mathcal{J}(f)$ is an *integral* global section of $\mathcal{L}$, i.e., $\mathcal{J}(f) \in \mathcal{L}_{\mathfrak{p}}$ at every finite prime $\mathfrak{p} \in M_K^0$. Fix $\mathfrak{p}$ and pick $\mathcal{O}_{\mathfrak{p}}$-bases of $E_{\mathfrak{p}}, F_{\mathfrak{p}}, W_{\mathfrak{p}}$. Then $f_{\mathfrak{p}} = \det(x U_{\mathfrak{p}} + y V_{\mathfrak{p}}) \in \mathcal{O}_{\mathfrak{p}}[x, y]_n$. Since $\mathcal{O}_{\mathfrak{p}}$ is a discrete valuation ring and $\mathcal{J}(f)$ is invariant under rescaling the $h_i$:
- for each $r \le p$, rescale $\ell_r$ so that it is an $\mathcal{O}_{\mathfrak{p}}$-basis generator of $L_{r,\mathfrak{p}}$; because $L_{r,\mathfrak{p}} = E_{\mathfrak{p}} \cap K\ell_r$ is saturated in $E_{\mathfrak{p}}$, $\ell_r \in \mathcal{O}_{\mathfrak{p}}[x, y]_1$ is automatically primitive;
- for each $s > p$, rescale $g_s$ so that $g_s \in \mathcal{O}_{\mathfrak{p}}[x, y]_{d_s}$ is primitive.

By Gauss's lemma over the UFD $\mathcal{O}_{\mathfrak{p}}$, $\prod_{i=1}^t h_i^{m_i}$ is primitive, so $f_{\mathfrak{p}} = \alpha \prod_{i=1}^t h_i^{m_i} \in \mathcal{O}_{\mathfrak{p}}[x, y]$ forces $\alpha \in \mathcal{O}_{\mathfrak{p}}$. Because $\ell_r \in L_{r,\mathfrak{p}}$ and discriminants and resultants of forms in $\mathcal{O}_{\mathfrak{p}}[x, y]$ lie in $\mathcal{O}_{\mathfrak{p}}$, we obtain $\mathcal{J}(f) \in H^0(\operatorname{Spec}\mathcal{O}_K, \mathcal{L})$.

Next we bound $\|\mathcal{J}(f)\|_{\mathcal{L}, v}$ at each $v \in M_K^\infty$. By Step 1, in orthonormal bases of $E_v, F_v, W_v$, rescale each $\ell_r$ ($r \le p$) so that $\|\ell_{r,v}\|_{L_{r,v}} = \|\ell_{r,v}\|_{E_v^{\mathbb{C}}} = 1$ (since $\overline{L}_r$ carries the induced metric from $\overline{E}$) and each $g_s$ ($s > p$) so that $g_{s,v} = \prod_{b \in G_s} \ell_{b,v}$ with $\|\ell_{b,v}\|_{E_v^{\mathbb{C}}} = 1$, where $G_1, \dots, G_t$ are the disjoint sets of distinct linear factors of $h_1, \dots, h_t$ over $\mathbb{C}$ ($G_r = \{\ell_{r,v}\}$ for $r \le p$, $|G_s| = d_s$ for $s > p$). Then $|\alpha_v| = 1$, and using $|\Delta(g_{s,v})| = \prod_{\{a,b\} \subset G_s} \|\ell_{a,v} \wedge \ell_{b,v}\|^2$ and $|\operatorname{Res}(h_{i,v}, h_{j,v})| = \prod_{a \in G_i, b \in G_j} \|\ell_{a,v} \wedge \ell_{b,v}\|$, we obtain
$$
\|\mathcal{J}(f)\|_{\mathcal{L}, v} = \left(\prod_{s=p+1}^t \prod_{\{a,b\} \subset G_s} \|\ell_{a,v} \wedge \ell_{b,v}\|^{2 a_s}\right) \left(\prod_{1 \le i < j \le t} \prod_{a \in G_i, b \in G_j} \|\ell_{a,v} \wedge \ell_{b,v}\|^{b_{ij}}\right) \le 1,
$$
since $\|\ell_{a,v} \wedge \ell_{b,v}\| \le \|\ell_{a,v}\| \|\ell_{b,v}\| = 1$ for every pair and every exponent is positive. Applying the Arakelov degree formula to the nonzero global section $\mathcal{J}(f) \in H^0(\operatorname{Spec}\mathcal{O}_K, \mathcal{L})$,
$$
2 N L \sum_{r=1}^p m_r^2 \big(\mu(\overline{L}_r) - \mu(\overline{E})\big)
= \widehat{\deg}(\overline{\mathcal{L}})
= \sum_{\mathfrak{p} \in M_K^0} \ln \#(\mathcal{L}_{\mathfrak{p}} / \mathcal{O}_{\mathfrak{p}} \mathcal{J}(f)) - \sum_{v \in M_K^\infty} \epsilon_v \ln \|\mathcal{J}(f)\|_{\mathcal{L}, v} \ge 0.
$$
- If $p \ge 1$, strict stability of $\overline{E}$ gives $\mu(\overline{L}_r) < \mu(\overline{E})$ for every $r \le p$, making the left-hand side strictly negative, a contradiction. Hence **$p = 0$** (every irreducible factor of $f$ over $K$ has degree $d_s \ge 2$, and $\widehat{\deg}(\overline{\mathcal{L}}) = 0$).
- If $p = 0$ and $d = \sum_{s=1}^t d_s \ge 3$, then $G_1 \cup \dots \cup G_t$ contains at least three pairwise non-proportional unit vectors $\ell_1, \ell_2, \ell_3 \in E_v^{\mathbb{C}} \cong \mathbb{C}^2$. Because $\dim_{\mathbb{C}} \mathbb{C}^2 = 2$, they cannot be pairwise orthogonal, so at least one of $\|\ell_1 \wedge \ell_2\|, \|\ell_2 \wedge \ell_3\|, \|\ell_1 \wedge \ell_3\|$ is strictly less than $1$. Thus $\|\mathcal{J}(f)\|_{\mathcal{L}, v} < 1$ for every $v \in M_K^\infty$, making the right-hand side strictly positive while $\widehat{\deg}(\overline{\mathcal{L}}) = 0$, a contradiction.

*Step 3 (Analysis of $p = 0, d = 2$ and orthogonal splitting).* Therefore $p = 0$ and $d = 2$, which forces $t = 1$, $d_1 = 2$, $n = 2 m_1 =: 2k$ (proving **part (2)(a)** for odd $n$), and $f = \alpha \cdot g_1^k$ for an irreducible quadratic form $g_1 \in K[x, y]_2$. Then $\mathcal{J}_0 := \alpha^2 \Delta(g_1)^k$ is a nonzero integral global section of the degree-$0$ Hermitian line bundle $\overline{\mathcal{L}}_0 := (\det \overline{E})^{\otimes 2k} \otimes ((\det \overline{W})^{-1} \otimes \det \overline{F})^{\otimes 2}$ satisfying $\|\mathcal{J}_0\|_{\mathcal{L}_0, v} = \|\ell_{1,v} \wedge \ell_{2,v}\|^{2k} \le 1$ at every $v \in M_K^\infty$. Since $\widehat{\deg}(\overline{\mathcal{L}}_0) = 0$, equality must hold at every place:
1. At every $v \in M_K^\infty$, $\|\ell_{1,v} \wedge \ell_{2,v}\| = 1$, hence $\ell_{1,v} \perp \ell_{2,v}$ in $E_v^{\mathbb{C}}$.
2. At every $\mathfrak{p} \in M_K^0$, $\mathcal{J}_0$ generates $\mathcal{L}_{0,\mathfrak{p}}$; in the local primitive normalization $f_{\mathfrak{p}} = \alpha_{\mathfrak{p}} g_{1,\mathfrak{p}}^k$, both $\alpha_{\mathfrak{p}} \in \mathcal{O}_{\mathfrak{p}}^\times$ and $\Delta(g_{1,\mathfrak{p}}) \in \mathcal{O}_{\mathfrak{p}}^\times$.

Let $K'/K$ be the quadratic splitting field of $g_1$. Write $g_{1,\mathfrak{p}}(x, y) = A x^2 + B x y + C y^2 \in \mathcal{O}_{\mathfrak{p}}[x, y]$ primitive with $\Delta = B^2 - 4AC \in \mathcal{O}_{\mathfrak{p}}^\times$. If $A, C \in \mathfrak{p}$, then $B \in \mathcal{O}_{\mathfrak{p}}^\times$, so the unimodular change $(x, y) \mapsto (x, x + y)$ replaces $A$ by $A + B + C \in \mathcal{O}_{\mathfrak{p}}^\times$. Thus after a $\mathrm{GL}_2(\mathcal{O}_{\mathfrak{p}})$ basis change we have $A \in \mathcal{O}_{\mathfrak{p}}^\times$, and the monic polynomial $T^2 + (B/A)T + (C/A) \in \mathcal{O}_{\mathfrak{p}}[T]$ has unit discriminant $A^{-2} \Delta \in \mathcal{O}_{\mathfrak{p}}^\times$. Therefore $K'/K$ is unramified (finite étale) at every finite prime $\mathfrak{p} \in M_K^0$ (including primes dividing $2$).

Over $K'$, $g_1$ splits into two distinct $K'$-lines $L_{1,K'}, L_{2,K'} \subset E_{K'}$ swapped by the nontrivial Galois automorphism $\sigma \in \operatorname{Gal}(K'/K)$, which are orthogonal at every archimedean place of $K'$. Define the global saturated $\mathcal{O}_{K'}$-subbundles $E_i := E_{\mathcal{O}_{K'}} \cap L_{i,K'}$ ($i = 1, 2$). At any finite prime $\mathfrak{p} \in M_K^0$, put $\mathcal{O}' := \mathcal{O}_{K'} \otimes_{\mathcal{O}_K} \mathcal{O}_{\mathfrak{p}}$, a semilocal Dedekind domain (hence a semilocal PID) finite étale over $\mathcal{O}_{\mathfrak{p}}$. Since $E_{i,\mathfrak{p}} := E_i \otimes_{\mathcal{O}_{K'}} \mathcal{O}'$ is saturated of rank $1$ in $E_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$, choose $\mathcal{O}'$-basis generators $u_{1,\mathfrak{p}} \in E_{1,\mathfrak{p}}$ and $u_{2,\mathfrak{p}} \in E_{2,\mathfrak{p}}$. Then $g_{1,\mathfrak{p}}$ factors over $\mathcal{O}'$ as a unit multiple of $u_{1,\mathfrak{p}} u_{2,\mathfrak{p}}$, and the condition $\Delta(g_{1,\mathfrak{p}}) \in \mathcal{O}_{\mathfrak{p}}^\times$ implies that $u_{1,\mathfrak{p}} \wedge u_{2,\mathfrak{p}}$ generates $\det(E_{\mathfrak{p}}) \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$. Hence $\{u_{1,\mathfrak{p}}, u_{2,\mathfrak{p}}\}$ is an $\mathcal{O}'$-basis of $E_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$, so $E_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}' = E_{1,\mathfrak{p}} \oplus E_{2,\mathfrak{p}}$ at every $\mathfrak{p}$, and globally $\overline{E}_{\mathcal{O}_{K'}} = \overline{E}_1 \perp \overline{E}_2$.

Let $\{\eta_{1,\mathfrak{p}}, \eta_{2,\mathfrak{p}}\}$ be the dual $\mathcal{O}'$-basis of $E_{\mathfrak{p}}^\vee \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$, and put $P_{\mathfrak{p}} = \alpha(\eta_{1,\mathfrak{p}}), Q_{\mathfrak{p}} = \alpha(\eta_{2,\mathfrak{p}}) : W_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}' \to F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$. Then $\det(X P_{\mathfrak{p}} + Y Q_{\mathfrak{p}}) = \alpha' X^k Y^k$ with $\alpha' \in (\mathcal{O}')^\times$. Globally over $K'$, fixing any nonzero $\eta_i \in (E_{K'})^\vee$ vanishing on $L_{3-i,K'}$ ($i = 1, 2$), the unitary diagonalization of Step 1 shows that the pencil $X \alpha(\eta_1) + Y \alpha(\eta_2)$ is semisimple over $\mathbb{C}$ with eigenvalues $0$ (multiplicity $k$) and $\infty$ (multiplicity $k$) along the orthogonal lines $L_{1,K'} \perp L_{2,K'}$, giving global direct-sum decompositions
$$
F_{K'} = F_{1,K'} \oplus F_{2,K'}, \qquad W_{K'} = (L_{1,K'} \otimes F_{1,K'}) \oplus (L_{2,K'} \otimes F_{2,K'}),
$$
where $F_{1,K'} = \operatorname{Im}(\alpha(\eta_1))$, $F_{2,K'} = \operatorname{Im}(\alpha(\eta_2))$ have dimension $k$, are swapped by $\sigma$, and are orthogonal at every archimedean place of $K'$. Set $F_i := F_{\mathcal{O}_{K'}} \cap F_{i,K'}$ and $W_i := W_{\mathcal{O}_{K'}} \cap (L_{i,K'} \otimes F_{i,K'})$ for $i = 1, 2$.

Locally at $\mathfrak{p}$ over $\mathcal{O}'$, write $F_{i,\mathfrak{p}} := F_i \otimes_{\mathcal{O}_{K'}} \mathcal{O}'$ and $W_{i,\mathfrak{p}} := W_i \otimes_{\mathcal{O}_{K'}} \mathcal{O}'$. Any $w = u_{1,\mathfrak{p}} \otimes p + u_{2,\mathfrak{p}} \otimes q \in W_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}' \subseteq (u_{1,\mathfrak{p}} \otimes (F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}')) \oplus (u_{2,\mathfrak{p}} \otimes (F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'))$ satisfies $p \in F_{1,\mathfrak{p}}$ and $q \in F_{2,\mathfrak{p}}$. Conversely, for any $p \in F_{1,\mathfrak{p}}$, the element $u_{1,\mathfrak{p}} \otimes p$ lies in both $W_{K'}$ and $(E_{\mathfrak{p}} \otimes F_{\mathfrak{p}}) \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$, hence in $W_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$ by saturation of $W_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$. Therefore $W_{1,\mathfrak{p}} = u_{1,\mathfrak{p}} \otimes F_{1,\mathfrak{p}}$, $W_{2,\mathfrak{p}} = u_{2,\mathfrak{p}} \otimes F_{2,\mathfrak{p}}$, and $W_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}' = W_{1,\mathfrak{p}} \oplus W_{2,\mathfrak{p}}$. Computing $\det(X P_{\mathfrak{p}} + Y Q_{\mathfrak{p}})$ in the basis of $W_{1,\mathfrak{p}} \oplus W_{2,\mathfrak{p}}$ and comparing with an $\mathcal{O}'$-basis of $F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$ shows that $\alpha'$ generates the determinant ideal of the inclusion $F_{1,\mathfrak{p}} \oplus F_{2,\mathfrak{p}} \hookrightarrow F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}'$. Because $\alpha' \in (\mathcal{O}')^\times$, we conclude that $F_{\mathfrak{p}} \otimes_{\mathcal{O}_{\mathfrak{p}}} \mathcal{O}' = F_{1,\mathfrak{p}} \oplus F_{2,\mathfrak{p}}$ at every finite prime $\mathfrak{p}$, and hence globally $\overline{F}_{\mathcal{O}_{K'}} = \overline{F}_1 \perp \overline{F}_2$.

Finally, define the $\operatorname{Gal}(K'/K)$-invariant subspace $W^\perp_{K'} := (L_{2,K'} \otimes F_{1,K'}) \oplus (L_{1,K'} \otimes F_{2,K'})$, descend to $W^\perp_K := (W^\perp_{K'})^{\operatorname{Gal}(K'/K)} \subseteq E_K \otimes F_K$, and put $W^\perp := (E \otimes F) \cap W^\perp_K$. By saturation and flatness, $W^\perp \otimes_{\mathcal{O}_K} \mathcal{O}_{K'} = (E_2 \otimes F_1) \perp (E_1 \otimes F_2)$, so $(E \otimes F) \otimes_{\mathcal{O}_K} \mathcal{O}_{K'} = (W \otimes_{\mathcal{O}_K} \mathcal{O}_{K'}) \perp (W^\perp \otimes_{\mathcal{O}_K} \mathcal{O}_{K'})$. Faithful flatness of $\mathcal{O}_K \to \mathcal{O}_{K'}$ yields $\overline{E} \otimes \overline{F} = \overline{W} \perp \overline{W}^\perp$ over $\operatorname{Spec}\mathcal{O}_K$, with both summands strictly stable (as their rank is $n$, the minimum possible rank of a nonzero slope-$(\mu(\overline{E})+\mu(\overline{F}))$ subbundle by Theorem 2(1)).

*Step 4 (Converse of part (2)(b) and part (3)).* Conversely, if $K'/K$ is a quadratic extension with Galois group $\{1, \sigma\}$ over which $\overline{E}_{\mathcal{O}_{K'}} = \overline{E}_1 \perp \overline{E}_2$ and $\overline{F}_{\mathcal{O}_{K'}} = \overline{F}_1 \perp \overline{F}_2$ split into Galois-conjugate subbundles, then $\widetilde{W}_1 := (\overline{E}_1 \otimes \overline{F}_1) \perp (\overline{E}_2 \otimes \overline{F}_2)$ and $\widetilde{W}_2 := (\overline{E}_1 \otimes \overline{F}_2) \perp (\overline{E}_2 \otimes \overline{F}_1)$ are $\sigma$-invariant orthogonal summands of $(\overline{E} \otimes \overline{F})_{\mathcal{O}_{K'}}$, which descend by faithful flatness to a nontrivial orthogonal splitting $\overline{E} \otimes \overline{F} = \overline{W}_1 \perp \overline{W}_2$ over $\operatorname{Spec}\mathcal{O}_K$. (Any such $K'/K$ is automatically unramified at all finite primes: at a ramified prime $\mathfrak{P} \mid \mathfrak{p}$, $\sigma$ acts trivially on $E_{\mathfrak{p}} \otimes k(\mathfrak{p}) = (E_{1,\mathfrak{P}}/\mathfrak{P}) \oplus (E_{2,\mathfrak{P}}/\mathfrak{P})$ and therefore cannot swap the two nonzero summands.)

For part (3), when $K = \mathbb{Q}$, $\Delta(g_1) = B^2 - 4AC \in \mathbb{Z}^\times = \{\pm 1\}$ satisfies $\Delta(g_1) \equiv 0, 1 \pmod 4$, forcing $\Delta(g_1) = +1$, so $g_1$ splits over $\mathbb{Q}$, contradicting $p = 0$ from Step 2. (In terms of part (2)(b), $\mathbb{Q}$ admits no nontrivial quadratic extension unramified at all finite primes.) Hence $\overline{E} \otimes_{\mathbb{Z}} \overline{F}$ is strictly stable. $\square$

**Proof of Proposition 3.1.** Let $K = \mathbb{Q}(\sqrt{-5})$ ($\mathcal{O}_K = \mathbb{Z}[w]$, $w = \sqrt{-5}$) and $K' = K(i) = \mathbb{Q}(\sqrt{5}, i)$. Following André (`arXiv:1008.1553v1`, §4.3), $\mathcal{O}_{K'} = \mathcal{O}_K e_1 \oplus \mathcal{O}_K e_2$ is free of rank $2$ over $\mathcal{O}_K$ with $e_1 = \frac{1+\sqrt{5}}{2}$ and $e_2 = i$ (note $1 = 2 e_1 + w e_2$). The Galois automorphism $\sigma \in \operatorname{Gal}(K'/K)$ sends $\sqrt{5} \mapsto -\sqrt{5}$, $i \mapsto -i$, fixes $w$, and satisfies $\sigma(e_1) = e_1 + w e_2$, $\sigma(e_2) = -e_2$. The relative discriminant of $\{e_1, e_2\}$ is $(e_1 \sigma(e_2) - e_2 \sigma(e_1))^2 = (-i)^2 = -1 \in \mathcal{O}_K^\times$, so $K'/K$ is unramified at all finite primes.

For $u > 0$, the Hermitian Gram matrix of $\{e_1, e_2\}$ for $\|x\|_u^2 = u |w_1(x)|^2 + u^{-1}|w_2(x)|^2$ has determinant $|u^{1/2} w_1(e_1) u^{-1/2} w_2(e_2) - u^{1/2} w_1(e_2) u^{-1/2} w_2(e_1)|^2 = |-i|^2 = 1$, so $\widehat{\deg}(\overline{E}_u) = 0$ and $\mu(\overline{E}_u) = 0$. (At $u = 1$, $H_{E,1} = \begin{pmatrix} 3 & -w \\ w & 2 \end{pmatrix}$.) For any nonzero saturated rank-$1$ $\mathcal{O}_K$-submodule $\overline{M} = \mathfrak{a} x \subseteq \overline{E}_u$ ($\mathfrak{a}$ a fractional ideal of $K$, $x \in K'^\times$ with $\mathfrak{a} x \subseteq \mathcal{O}_{K'}$), we have $\mathfrak{a}^2 \mathrm{N}_{K'/K}(x) \subseteq \mathcal{O}_K$, so $\mathrm{N}_{K/\mathbb{Q}}(\mathfrak{a}) |\mathrm{N}_{K'/K}(x)|_{\mathbb{C}} \ge 1$. By AM-GM,
$$
\|x\|_u^2 = u |w_1(x)|^2 + u^{-1} |w_2(x)|^2 \ge 2 |w_1(x) w_2(x)| = 2 |\mathrm{N}_{K'/K}(x)|_{\mathbb{C}},
$$
whence $\mu(\overline{M}) = -\frac{1}{2}\ln\big(\mathrm{N}_{K/\mathbb{Q}}(\mathfrak{a}) \|x\|_u^2\big) \le -\frac{1}{2}\ln 2 < 0 = \mu(\overline{E}_u)$. Thus $\overline{E}_u$ is strictly stable for every $u > 0$.

Since $K'/K$ is unramified Galois, $\Psi : \mathcal{O}_{K'} \otimes_{\mathcal{O}_K} \mathcal{O}_{K'} \to \mathcal{O}_{K'} \oplus \mathcal{O}_{K'}$, $x \otimes y \mapsto (xy, x\sigma(y))$, is an $\mathcal{O}_K$-module isomorphism ($\det \Psi = -1$ in the ordered basis $\{e_1, e_2\}$), and
$$
\big(u|w_1(x)|^2 + u^{-1}|w_2(x)|^2\big)\big(v|w_1(y)|^2 + v^{-1}|w_2(y)|^2\big) = \|xy\|_{uv}^2 + \|x\sigma(y)\|_{u/v}^2,
$$
proving $\overline{E}_u \otimes_{\mathcal{O}_K} \overline{E}_v \cong \overline{E}_{uv} \perp \overline{E}_{u/v}$.

For part (2), let $\overline{L}$ be any strictly stable rank-$k$ Hermitian vector bundle over $\operatorname{Spec}\mathcal{O}_{K'}$ and $u_0 > 0$. Because the two archimedean places $w_1, w_2$ of $K'$ both have local degree $\epsilon_{w_1} = \epsilon_{w_2} = 2$ and $\ln(u_0) + \ln(u_0^{-1}) = 0$, rescaling the norms of $\overline{L}$ to $u_0\|\cdot\|_{L_{w_1}}^2$ at $w_1$ and $u_0^{-1}\|\cdot\|_{L_{w_2}}^2$ at $w_2$ leaves the Arakelov degree of every $\mathcal{O}_{K'}$-subbundle unchanged, so $\overline{L}(u_0)$ remains strictly stable with the same slope as $\overline{L}$. Since $K'/K$ is unramified Galois, $\overline{F}_{\mathcal{O}_{K'}} \cong \overline{L}(u_0) \perp \sigma^*(\overline{L}(u_0))$ is the orthogonal sum of two strictly stable bundles of equal slope swapped by $\sigma$ (note that $\sigma$ exchanges $w_1$ and $w_2$, sending the weight $u_0$ at $w_1$ to $u_0^{-1}$ at $w_1$ in $\sigma^*(\overline{L}(u_0))$). By Theorem 1(1), the only nonzero proper equal-slope saturated subbundles of $\overline{F}_{\mathcal{O}_{K'}}$ are $\overline{L}(u_0)$ and $\sigma^*(\overline{L}(u_0))$; neither is $\sigma$-invariant, so $\overline{F}$ is strictly stable over $\mathcal{O}_K$ and $\overline{E}_u \otimes_{\mathcal{O}_K} \overline{F}$ splits orthogonally into two strictly stable rank-$2k$ bundles by Theorem 3(2)(b).

Finally, for $\overline{L} = A_2 \otimes_{\mathbb{Z}} \mathcal{O}_{K'}$ (normalized Gram matrix $\frac{1}{\sqrt{3}}\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, slope $0$), let $\overline{M} = \mathfrak{b}^{-1}(x, y) \subseteq \mathcal{O}_{K'}^2$ be any nonzero saturated rank-$1$ submodule with $x, y \in \mathcal{O}_{K'}$ and $\mathfrak{b} = (x, y) \subseteq \mathcal{O}_{K'}$. If $xy = 0$, say $y = 0$, then $\mathfrak{b} = (x)$ and $\mu(\overline{M}) = -\frac{1}{2}\ln(2/\sqrt{3}) < 0$. If $x \ne 0$ and $y \ne 0$, then $xy \in \mathfrak{b}^2$ implies $|\mathrm{N}_{K'/\mathbb{Q}}(xy)|^{1/2} \ge \mathrm{N}_{K'/\mathbb{Q}}(\mathfrak{b})$, and at every archimedean place $w$ of $K'$ the identity of André (`arXiv:1008.1553v1`, §4.1) gives
$$
\|(x, y)\|_w^2 = \frac{2}{\sqrt{3}}\Big((|x|_w - |y|_w)^2 + 2|x_w y_w| + \operatorname{Re}(x_w \bar{y}_w)\Big) \ge \frac{2}{\sqrt{3}} |x_w y_w|.
$$
Taking the product over $w \in M_{K'}^\infty$ with multiplicities $\epsilon_w$ gives $\mu(\overline{M}) \le -\frac{1}{2}\ln(2/\sqrt{3}) < 0$. Thus $A_2 \otimes_{\mathbb{Z}} \mathcal{O}_{K'}$ is strictly stable over $K'$. $\square$

## 3.5 Proof of Theorem 4

We first prove the Hitchin quartic bound needed for $r = 6$ in part (4), and then prove parts (1)–(4).

**Lemma 4.1 (Hitchin endomorphism and quartic invariant on $\bigwedge^3 V$).** Let $V$ be a $6$-dimensional vector space over a field $K$ of characteristic $0$, and let $\theta \in \bigwedge^3 V$. Define the linear map $K_\theta \in \operatorname{End}_K(V) \otimes \det V$ by
$$
\langle \alpha, K_\theta(v) \rangle := (v \wedge \theta) \wedge (\iota_\alpha \theta) \in \bigwedge^6 V = \det V \qquad (v \in V, \; \alpha \in V^\vee).
$$
1. *(Polynomial identities and integrality)* In any basis $\{e_1, \dots, e_6\}$ of $V$, the matrix entries of $K_\theta$ are homogeneous quadratic polynomials in the $20$ Plücker coordinates $c_{ijk}$ of $\theta$ with integer coefficients, $\operatorname{tr}(K_\theta) = 0$ identically, and $K_\theta^2 = J_4(\theta) \cdot I_6$ identically, where $J_4(\theta) \in \mathbb{Z}[c_{ijk}]$ is a primitive integral $\mathrm{SL}(V)$-invariant homogeneous of degree $4$ with $J_4(e_{123} + e_{456}) = 1$.
2. *(Exact complex unit-sphere bound)* For every $\theta \in \bigwedge^3 \mathbb{C}^6$ with the standard Hermitian norm, $|J_4(\theta)| \le \frac{1}{4}\|\theta\|^4$.
3. *(Full-support nullcone structure)* If $\theta \in \bigwedge^3 K^6$ has minimal support of dimension $6$ and $J_4(\theta) = 0$, then $K_\theta^2 = 0$, $\operatorname{rk}(K_\theta) = 3$, the $K$-rational $3$-plane $V_3 := \ker(K_\theta) = \operatorname{Im}(K_\theta) \subset K^6$ satisfies $\theta \in \bigwedge^2 V_3 \wedge K^6$, and the induced contraction $(K^6 / V_3)^\vee \to \bigwedge^2 V_3$ is an isomorphism.

*Proof of Lemma 4.1.* (1) Directly from the definition, for $\theta_0 = e_{123} + e_{456}$, $K_{\theta_0} = \operatorname{diag}(1, 1, 1, -1, -1, -1)$, so $\operatorname{tr}(K_{\theta_0}) = 0$ and $K_{\theta_0}^2 = I_6$. The identities $\operatorname{tr}(K_\theta) = 0$ and $K_\theta^2 = J_4(\theta) I_6$ with $J_4 \in \mathbb{Z}[c_{ijk}]$ primitive ($85$ nonzero terms, $\gcd = 1$) hold identically in $\mathbb{Z}[c_{ijk}]$; this also follows algebraically from Zariski density of the $\mathrm{GL}_6(\mathbb{C})$-orbit of $\theta_0$ (whose stabilizer $\mathrm{SL}_3 \times \mathrm{SL}_3 \rtimes \mathbb{Z}/2\mathbb{Z}$ has dimension $16 = 36 - 20$) and is independently verified symbolically in $\mathbb{Z}[c_0, \dots, c_{19}]$ in Section 4.

(2) First we classify full-support $3$-forms $\theta \in \bigwedge^3 \mathbb{C}^6$ (up to $\mathrm{GL}_6(\mathbb{C})$). Suppose first that $\operatorname{rk}(\iota_\alpha \theta) \le 2$ for every $\alpha \in (\mathbb{C}^6)^\vee$, and $\theta \ne 0$. Pick $\alpha$ with $\iota_\alpha \theta = u_1 \wedge u_2 \ne 0$, let $H = \ker \alpha$, write $\theta = e_0 \wedge (u_1 \wedge u_2) + \eta$ ($\eta \in \bigwedge^3 H$), and decompose $H = \operatorname{span}(u_1, u_2) \oplus W'$ and $\eta = \eta_0 + u_1 \wedge \xi_1 + u_2 \wedge \xi_2 + u_1 \wedge u_2 \wedge v$ with $\eta_0 \in \bigwedge^3 W'$, $\xi_1, \xi_2 \in \bigwedge^2 W'$, $v \in W'$. For any $\beta \in (W')^\vee$, $(\iota_{\alpha + t\beta}\theta)^{\wedge 2} = 0$ for all $t$ yields $(u_1 \wedge u_2) \wedge \iota_\beta \eta_0 = 0$, hence $\eta_0 = 0$; then $\iota_{u_1^*} \theta = -(e_0 + v) \wedge u_2 + \xi_1$ satisfies $(\iota_{u_1^*} \theta)^{\wedge 2} = -2(e_0 + v) \wedge u_2 \wedge \xi_1 = 0$, which forces $\xi_1 = 0$, and symmetrically $\xi_2 = 0$, so $\theta = (e_0 + v) \wedge u_1 \wedge u_2$ is decomposable (support rank $3 < 6$).

Hence any $\theta \in \bigwedge^3 \mathbb{C}^6$ with support rank $6$ admits $\alpha = e_6^*$ such that $\omega := \iota_{e_6^*} \theta \in \bigwedge^2 H$ ($H = \ker e_6^*$) has rank $4$. Choose a basis $e_1, \dots, e_5$ of $H$ with $\omega = e_{12} + e_{34}$ on $V_4 = \operatorname{span}(e_1, e_2, e_3, e_4)$, and write $\theta = e_6 \wedge \omega + e_5 \wedge \beta + \gamma$ with $\beta \in \bigwedge^2 V_4$ and $\gamma \in \bigwedge^3 V_4$. Because $\omega \wedge - : V_4 \xrightarrow{\sim} \bigwedge^3 V_4$ is an isomorphism, writing $\gamma = v \wedge \omega$ ($v \in V_4$) and replacing $e_6$ by $e'_6 := e_6 + v$ eliminates $\gamma$, leaving $\theta = e'_6 \wedge \omega + e_5 \wedge \beta$. Consider the binary quadratic form $q(\lambda, \mu) := \operatorname{Pf}(\lambda \omega + \mu \beta)$:
- If $q$ has two distinct roots, simultaneously bringing $(\omega, \beta)$ to $(e_{12} + e_{34}, a e_{12} + b e_{34})$ with $a \ne b$ puts $\theta$ into the $\mathrm{GL}_6(\mathbb{C})$-orbit of $\theta_0 = e_{123} + e_{456}$ (where $J_4 \ne 0$).
- If $q$ has a double root at $(\lambda_0, \mu_0)$ (note $\mu_0 \ne 0$ since $\operatorname{Pf}(\omega) \ne 0$), setting $c := -\lambda_0/\mu_0$ and replacing $e'_6$ by $e''_6 := e'_6 + c e_5$ replaces $\beta$ by $\beta' := \beta - c \omega$ satisfying $\beta' \wedge \beta' = 0$ and $\omega \wedge \beta' = 0$. Since support rank is $6$, $\beta' \ne 0$, so $\beta' = u_1 \wedge u_2$ is a Lagrangian $2$-plane for $\omega$; extending to a Darboux basis with $\omega = u_1 \wedge u_3 + u_2 \wedge u_4$ gives $\theta = u_1 \wedge u_2 \wedge e_5 + u_1 \wedge u_3 \wedge e''_6 + u_2 \wedge u_4 \wedge e''_6$, which lies in the $\mathrm{GL}_6(\mathbb{C})$-orbit of $\theta_4 := e_{126} + e_{135} + e_{234}$ (where $J_4 = 0$).

To prove $|J_4(\theta)| \le \frac{1}{4}\|\theta\|^4$, we may assume $J_4(\theta) \ne 0$ (and by homogeneity $J_4(\theta) = 1$), so $\theta = g \cdot \theta_0$ for some $g \in \mathrm{SL}_6(\mathbb{C})$. Put $u := g(e_{123})$ and $w := g(e_{456})$, so $\theta = u + w$ and $u \wedge w = \det(g) e_{123456} = e_{123456}$. Let $A, B \subset \mathbb{C}^6$ be the $3$-planes supporting $u, w$, and let $\varphi_1, \varphi_2, \varphi_3 \in (0, \pi/2]$ be the principal angles between $A$ and $B$ (so there exist orthonormal bases $\{a_i\}$ of $A$ and $\{b_i\}$ of $B$ with $\langle a_i, b_j \rangle = \delta_{ij} \cos \varphi_i$). Writing $u = \alpha (a_1 \wedge a_2 \wedge a_3)$ and $w = \beta (b_1 \wedge b_2 \wedge b_3)$, we have $1 = \|u \wedge w\| = |\alpha \beta| \prod_{i=1}^3 \sin \varphi_i$ and $|\langle u, w \rangle| = |\alpha \beta| \prod_{i=1}^3 \cos \varphi_i$. Hence
$$
\|\theta\|^2 = \|u + w\|^2 \ge |\alpha|^2 + |\beta|^2 - 2|\alpha \beta| \prod_{i=1}^3 \cos \varphi_i \ge 2|\alpha \beta|\left(1 - \prod_{i=1}^3 \cos \varphi_i\right) = 2 \frac{1 - \cos\varphi_1 \cos\varphi_2 \cos\varphi_3}{\sin\varphi_1 \sin\varphi_2 \sin\varphi_3}.
$$
By Cauchy–Schwarz and $\sin^2 \varphi_2, \cos^2 \varphi_2 \le 1$,
$$
\sin\varphi_1 \sin\varphi_2 \sin\varphi_3 + \cos\varphi_1 \cos\varphi_2 \cos\varphi_3 \le \sqrt{\sin^2\varphi_1 \sin^2\varphi_2 + \cos^2\varphi_1 \cos^2\varphi_2} \le \sqrt{\sin^2\varphi_1 + \cos^2\varphi_1} = 1.
$$
Thus $1 - \cos\varphi_1 \cos\varphi_2 \cos\varphi_3 \ge \sin\varphi_1 \sin\varphi_2 \sin\varphi_3$, giving $\|\theta\|^2 \ge 2$, i.e., $|J_4(\theta)| = 1 \le \frac{1}{4}\|\theta\|^4$.

(3) If $\theta \in \bigwedge^3 K^6$ has support rank $6$ and $J_4(\theta) = 0$, the orbit classification in (2) shows that over $\overline{K}$, $\theta$ lies in the $\mathrm{GL}_6(\overline{K})$-orbit of $\theta_4 = e_{126} + e_{135} + e_{234}$. Direct computation on $\theta_4$ (verified in Section 4) gives $K_{\theta_4}^2 = 0$, $\operatorname{rk}(K_{\theta_4}) = 3$, $\ker(K_{\theta_4}) = \operatorname{Im}(K_{\theta_4}) = \operatorname{span}(e_1, e_2, e_3)$, $\theta_4 \in \bigwedge^2 V_3 \wedge \overline{K}^6$, and invertibility of the induced map $(\overline{K}^6/V_3)^\vee \to \bigwedge^2 V_3$. Because $K_\theta$ is defined over $K$, $V_3 := \ker(K_\theta)$ is defined over $K$, and all stated linear-algebraic properties descend from $\overline{K}$ to $K$. $\square$

**Proof of Theorem 4.** We first prove parts (1) and (4) when $\overline{U}$ is **semistable** of slope $\mu := \mu(\overline{U})$. Let $\overline{\ell} \subseteq \bigwedge^3 \overline{U}$ be a saturated rank-$1$ subbundle spanned generically by $\theta \in \bigwedge^3 U_K$, and let $\overline{W} \subseteq \overline{U}$ be its minimal support (the saturated subbundle whose $K$-span is the smallest subspace $W_K \subseteq U_K$ with $\theta \in \bigwedge^3 W_K$), of rank $r$. Note $\mu(\overline{W}) \le \mu$ and $\mu_{\max}(\overline{W}) \le \mu$ by semistability of $\overline{U}$.

- *$r = 3$:* Then $\overline{\ell} = \bigwedge^3 \overline{W} = \det \overline{W}$, so $\mu(\overline{\ell}) = 3\mu(\overline{W}) \le 3\mu$.
- *$r = 4$:* Impossible, as every nonzero element of $\bigwedge^3 K^4 \cong (K^4)^\vee \otimes \det K^4$ is decomposable (support rank $3$).
- *$r = 5$:* Under the isometric isomorphism $\bigwedge^3 \overline{W} \cong (\bigwedge^2 \overline{W}^\vee) \otimes \det \overline{W}$, $\overline{\ell}$ corresponds to a rank-$1$ subbundle $\overline{\ell}' := \overline{\ell} \otimes (\det \overline{W})^{-1} \subseteq \bigwedge^2 \overline{W}^\vee$ whose generator $\theta' \in \bigwedge^2 W_K^\vee$ has rank $4$ (if $\operatorname{rk} \theta' = 2$, $\theta$ would be decomposable, contradicting $r = 5$). Let $\overline{P} \subseteq \overline{W}^\vee$ be the support of $\theta'$ (rank $4$). Applying the Pfaffian bound (Pei doi:10.5281/zenodo.24705596, Theorem 4(a); directly: the Pfaffian $\operatorname{Pf}(\theta') = \frac{1}{2}(\theta' \wedge \theta')$ is an integral global section of $\det \overline{P} \otimes (\overline{\ell}')^{-2}$ of archimedean norm at most $\frac{1}{2}$, so $2\mu(\overline{\ell}') \le \frac{\widehat{\deg}(\overline{P})}{N} - \ln 2 \implies \mu(\overline{\ell}') \le 2\mu(\overline{P}) - \frac{1}{2}\ln 2$) gives
  $$
  \mu(\overline{\ell}') \le \frac{1}{2}\frac{\widehat{\deg}(\overline{P})}{N} - \frac{1}{2}\ln 2 \le p_{\overline{W}^\vee}(2) - \frac{1}{2}\ln 2.
  $$
  If $\lambda_1 \ge \dots \ge \lambda_5$ are the Harder–Narasimhan slopes of $\overline{W}$, then $\lambda_1 \le \mu$, the slopes of $\overline{W}^\vee$ are $-\lambda_5 \ge \dots \ge -\lambda_1$, and
  $$
  \mu(\overline{\ell}) = \mu(\overline{\ell}') + \sum_{i=1}^5 \lambda_i \le (-\lambda_5 - \lambda_4) + \sum_{i=1}^5 \lambda_i - \frac{1}{2}\ln 2 = \lambda_1 + \lambda_2 + \lambda_3 - \frac{1}{2}\ln 2 \le 3\mu - \frac{1}{2}\ln 2.
  $$
- *$r \ge 6$ (general contraction bound):* Consider the contraction morphism
  $$
  \Phi : \overline{\ell} \otimes \overline{W}^\vee \longrightarrow \bigwedge^2 \overline{W}, \qquad \theta \otimes \alpha \longmapsto \iota_\alpha \theta.
  $$
  By minimality of the support $W_K$, $\iota_\alpha \theta = 0$ implies $\alpha = 0$, so $\Phi$ is **injective** of rank $r$. At every archimedean place $v \in M_K^\infty$, in an orthonormal basis $\{e_1, \dots, e_r\}$ of $W_v$ and unit generator $\theta_v \in \ell_v$, writing $\theta_v = \sum_{i<j<k} c_{ijk} e_i \wedge e_j \wedge e_k$ with $\sum |c_{ijk}|^2 = 1$, each triple $\{i, j, k\}$ contributes to $\iota_{e_m^*} \theta_v$ for the $3$ indices $m \in \{i, j, k\}$, so $\|\Phi_v\|_{\mathrm{HS}}^2 = 3$. Because $\Phi$ is injective, Lemma 2.1(2) applies directly to $\mu(\overline{\ell} \otimes \overline{W}^\vee) = \mu(\overline{\ell}) - \mu(\overline{W})$:
  $$
  \mu(\overline{\ell}) - \mu(\overline{W}) \le \mu_{\max}\Big(\bigwedge^2 \overline{W}\Big) + \frac{1}{2}\ln\frac{3}{r}.
  $$
  Via the antisymmetrization embedding $\bigwedge^2 \overline{W} \hookrightarrow \overline{W} \otimes \overline{W}$ ($x \wedge y \mapsto x \otimes y - y \otimes x$, which scales every archimedean norm by $\sqrt{2}$) and Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), we have $\mu_{\max}(\bigwedge^2 \overline{W}) \le \mu_{\max}(\overline{W} \otimes \overline{W}) + \frac{1}{2}\ln 2 = 2\mu_{\max}(\overline{W}) + \frac{1}{2}\ln 2 \le 2\mu + \frac{1}{2}\ln 2$. Combining gives
  $$
  \mu(\overline{\ell}) \le \mu(\overline{W}) + 2\mu + \frac{1}{2}\ln\frac{6}{r} \le 3\mu + \frac{1}{2}\ln\frac{6}{r}.
  $$
  For $r = 6$, this already yields $\mu(\overline{\ell}) \le 3\mu$, and for $r \ge 7$ it gives the strict gap $\mu(\overline{\ell}) \le 3\mu - \frac{1}{2}\ln(r/6) < 3\mu$.

- *$r = 6$ (sharp strict gap for part (4)):* Let $J_4(\theta)$ be the Hitchin quartic of Lemma 4.1.
  - *Case $J_4(\theta) \ne 0$:* By Lemma 4.1(1)–(2), $J_4(\theta)$ defines a nonzero integral global section of $(\det \overline{W})^{\otimes 2} \otimes \overline{\ell}^{-4}$ with archimedean norm at most $\frac{1}{4}$ at every $v \in M_K^\infty$. Hence
    $$
    0 \le \sum_{\mathfrak{p}} \ln \#(\cdots) = \widehat{\deg}\big((\det \overline{W})^{\otimes 2} \otimes \overline{\ell}^{-4}\big) + \sum_{v \in M_K^\infty} \epsilon_v \ln \|J_4(\theta)\|_v \le N\big(12\mu(\overline{W}) - 4\mu(\overline{\ell}) - \ln 4\big),
    $$
    giving $\mu(\overline{\ell}) \le 3\mu(\overline{W}) - \frac{1}{2}\ln 2 \le 3\mu - \frac{1}{2}\ln 2$.
  - *Case $J_4(\theta) = 0$:* By Lemma 4.1(3), $V_3 := \ker(K_\theta) \subset W_K$ is a $K$-rational $3$-plane; put $\overline{V} := \overline{W} \cap V_3$ (saturated rank-$3$ subbundle of $\overline{W}$) and $\overline{Q} := \overline{W}/\overline{V}$ (rank-$3$ quotient). Let $\overline{F}_2 := \bigwedge^3 \overline{W} \cap (\bigwedge^2 V_3 \wedge W_K)$ and $\overline{F}_3 := \bigwedge^3 \overline{V} \subset \overline{F}_2$ be the saturated exterior-power filtration steps associated to $\overline{V} \subset \overline{W}$. Because $\theta \in \bigwedge^2 V_3 \wedge W_K$ and $\overline{F}_2$ is saturated, $\overline{\ell} \subseteq \overline{F}_2$. By the exterior-power filtration isomorphism (Pei doi:10.5281/zenodo.24705596, Lemma 9), $\overline{F}_2 / \overline{F}_3 \cong (\bigwedge^2 \overline{V}) \otimes \overline{Q}$ isometrically, so the quotient map $\overline{F}_2 \twoheadrightarrow (\bigwedge^2 \overline{V}) \otimes \overline{Q}$ has archimedean operator norm $\le 1$ and sends $\overline{\ell}$ into $(\bigwedge^2 \overline{V}) \otimes \overline{Q}$, inducing a morphism $\psi : \overline{\ell} \otimes \overline{Q}^\vee \hookrightarrow \bigwedge^2 \overline{V}$ that is an isomorphism over $K$ (rank $3$) by Lemma 4.1(3) and satisfies $\|\psi_v\|_{\mathrm{HS}}^2 \le 1$ at every $v \in M_K^\infty$. By injectivity of $\psi$ and Lemma 2.1(2),
    $$
    \mu(\overline{\ell}) - \mu(\overline{Q}) \le \mu\Big(\bigwedge^2 \overline{V}\Big) + \frac{1}{2}\ln\frac{1}{3} = 2\mu(\overline{V}) - \frac{1}{2}\ln 3.
    $$
    Since $\widehat{\deg}(\overline{Q}) = \widehat{\deg}(\overline{W}) - \widehat{\deg}(\overline{V})$, we have $\mu(\overline{Q}) = 2\mu(\overline{W}) - \mu(\overline{V})$, whence
    $$
    \mu(\overline{\ell}) \le 2\mu(\overline{W}) + \mu(\overline{V}) - \frac{1}{2}\ln 3 \le 3\mu - \frac{1}{2}\ln 3.
    $$

This completes the proof of part (4) and of part (1) when $\overline{U}$ is semistable.

*Proof of part (1) for arbitrary $\overline{U}$:* Let $0 = U_0 \subsetneq U_1 \subsetneq \dots \subsetneq U_k = U$ be the Harder–Narasimhan filtration of $\overline{U}$, with semistable quotients $\overline{\Gamma}_i = \overline{U}_i / \overline{U}_{i-1}$ of ranks $r_i$ and slopes $\mu_1 > \dots > \mu_k$. Filtering $\bigwedge^3 \overline{U}$ by the induced filtration (as in Pei doi:10.5281/zenodo.24705596, Lemma 9), every graded piece is an orthogonal sum of bundles of three types:
1. $\bigwedge^3 \overline{\Gamma}_i$ ($r_i \ge 3$);
2. $(\bigwedge^2 \overline{\Gamma}_i) \otimes \overline{\Gamma}_j$ ($i \ne j$, $r_i \ge 2$, $r_j \ge 1$);
3. $\overline{\Gamma}_i \otimes \overline{\Gamma}_j \otimes \overline{\Gamma}_m$ ($i < j < m$).

Let $\overline{\ell} \subseteq \bigwedge^3 \overline{U}$ be any saturated rank-$1$ subbundle. Projecting $\overline{\ell}$ to the first graded piece on which its image is nonzero gives an $\mathcal{O}_K$-linear morphism $\overline{\ell} \to \overline{G}$ of norm $\le 1$ at every $v \in M_K^\infty$ into one of the three summand types $\overline{G}$; by Lemma 2.1(3), $\mu(\overline{\ell}) \le \mu(\overline{\ell}')$, where $\overline{\ell}' \subseteq \overline{G}$ is the saturation of the image.
- *Type (1):* By the semistable case already proved, $\mu(\overline{\ell}') \le 3\mu_i \le p_{\overline{U}}(3)$ (since $\mu_i$ appears $r_i \ge 3$ times in the slope list of $\overline{U}$).
- *Type (2):* The inclusion $\overline{\ell}' \hookrightarrow (\bigwedge^2 \overline{\Gamma}_i) \otimes \overline{\Gamma}_j$ induces a nonzero contraction $\psi : \overline{\ell}' \otimes \overline{\Gamma}_j^\vee \to \bigwedge^2 \overline{\Gamma}_i$ of rank $t \ge 1$ with $\|\psi_v\|_{\mathrm{HS}}^2 = 1$ at every $v \in M_K^\infty$. By Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), $\overline{\ell}' \otimes \overline{\Gamma}_j^\vee$ is semistable of slope $\mu(\overline{\ell}') - \mu_j$.
  - If $t = 1$, $\operatorname{Im}(\psi)^{\mathrm{sat}}$ is a rank-$1$ subbundle of $\bigwedge^2 \overline{\Gamma}_i$, which has slope at most $2\mu_i$ by the Pfaffian bound (Pei doi:10.5281/zenodo.24705596, Theorem 4(a)), so Lemma 2.1(2) gives $\mu(\overline{\ell}') - \mu_j \le 2\mu_i$.
  - If $t \ge 2$, $\mu_{\max}(\bigwedge^2 \overline{\Gamma}_i) \le 2\mu_i + \frac{1}{2}\ln 2$ (via $\bigwedge^2 \overline{\Gamma}_i \hookrightarrow \overline{\Gamma}_i^{\otimes 2}$ and Chen–Yuan), so Lemma 2.1(2) gives
    $$
    \mu(\overline{\ell}') - \mu_j \le \left(2\mu_i + \frac{1}{2}\ln 2\right) + \frac{1}{2}\ln\frac{1}{t} = 2\mu_i + \frac{1}{2}\ln\frac{2}{t} \le 2\mu_i.
    $$
  In both cases, $\mu(\overline{\ell}) \le \mu(\overline{\ell}') \le 2\mu_i + \mu_j \le p_{\overline{U}}(3)$ (as $\mu_i$ appears $r_i \ge 2$ times and $\mu_j$ appears $r_j \ge 1$ times with $i \ne j$).
- *Type (3):* By Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2), $\overline{\Gamma}_i \otimes \overline{\Gamma}_j \otimes \overline{\Gamma}_m$ is semistable of slope $\mu_i + \mu_j + \mu_m \le p_{\overline{U}}(3)$, so $\mu(\overline{\ell}) \le \mu(\overline{\ell}') \le p_{\overline{U}}(3)$.

This proves part (1).

*Proof of parts (2) and (3):* Under the isometric duality $\bigwedge^{\delta-3} \overline{U} \cong (\bigwedge^3 \overline{U}^\vee) \otimes \det \overline{U}$, any saturated rank-$1$ subbundle $\overline{\ell} \subseteq \bigwedge^{\delta-3} \overline{U}$ corresponds to $\overline{\ell}' := \overline{\ell} \otimes (\det \overline{U})^{-1} \subseteq \bigwedge^3 \overline{U}^\vee$. Applying part (1) to $\overline{U}^\vee$ gives $\mu(\overline{\ell}') \le p_{\overline{U}^\vee}(3)$. Writing the Harder–Narasimhan slopes of $\overline{U}$ as $\lambda_1 \ge \dots \ge \lambda_\delta$, we obtain
$$
\mu(\overline{\ell}) = \mu(\overline{\ell}') + \sum_{i=1}^\delta \lambda_i \le (-\lambda_\delta - \lambda_{\delta-1} - \lambda_{\delta-2}) + \sum_{i=1}^\delta \lambda_i = \sum_{i=1}^{\delta-3} \lambda_i = p_{\overline{U}}(\delta - 3),
$$
proving part (2). For part (3), if $\overline{U}$ is semistable and $\overline{H} \subset \bigwedge^c \overline{U}$ ($c \in \{3, \delta - 3\}$) has corank $1$, then $(\bigwedge^c \overline{U} / \overline{H})^\vee \subseteq \bigwedge^c \overline{U}^\vee$ has rank $1$, so parts (1)–(2) applied to $\overline{U}^\vee$ give $\mu((\bigwedge^c \overline{U}/\overline{H})^\vee) \le -c\mu(\overline{U})$, hence $\mu(\bigwedge^c \overline{U}/\overline{H}) \ge c\mu(\overline{U})$ and $\mu(\overline{H}) \le c\mu(\overline{U})$. The final strict-stability statement in part (4) follows similarly, since $\overline{\ell} = \det \overline{W}$ with $\operatorname{rk}(W) = 3 < \delta$ has $\mu(\overline{\ell}) = 3\mu(\overline{W}) < 3\mu(\overline{U})$. $\square$

## 3.6 Proof of Theorem 5

**Proof of part (1).** Let $\overline{U}$ be semistable of rank $\delta \ge 2$, and let $\overline{F} \subseteq \bigwedge^2 \overline{U}$ be a semistable saturated subbundle of rank $s \ge 1$ with minimal support $\overline{W} \subseteq \overline{U}$ of rank $r$. Consider the contraction morphism
$$
\Phi_1 : \overline{F} \otimes \overline{W}^\vee \longrightarrow \overline{W}, \qquad \omega \otimes \alpha \longmapsto \iota_\alpha \omega.
$$
Let $W'_K := \operatorname{Im}(\Phi_{1,K}) \subseteq W_K$. For every $\omega \in F_K$ and $\alpha \in W_K^\vee$, $\iota_\alpha \omega \in W'_K$, which implies $\omega \in \bigwedge^2 W'_K$ (extending a basis of $W'_K$ to $W_K$, any nonzero $e_i \wedge e_j$ term with $e_j \notin W'_K$ would have $\iota_{e_i^*} \omega \notin W'_K$). By minimality of the support $W_K$, $W'_K = W_K$, so $\Phi_1$ is generically surjective of rank $r$.

At each archimedean place $v \in M_K^\infty$, choose orthonormal bases $\{\omega_1, \dots, \omega_s\}$ of $F_v$ and $\{e_1, \dots, e_r\}$ of $W_v$. Writing $\omega_a = \sum_{1 \le i < j \le r} c_{a,ij} e_i \wedge e_j$ with $\sum_{i<j} |c_{a,ij}|^2 = 1$, each pair $\{i, j\}$ contributes to $\iota_{e_m^*} \omega_a$ for both $m = i$ and $m = j$, so
$$
\|\Phi_{1,v}\|_{\mathrm{HS}}^2 = \sum_{a=1}^s \sum_{m=1}^r \|\iota_{e_m^*} \omega_a\|_{W_v}^2 = \sum_{a=1}^s 2\|\omega_a\|_{\bigwedge^2 W_v}^2 = 2s.
$$
By Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2) and semistability of $\overline{F}$, $\mu_{\min}(\overline{F} \otimes \overline{W}^\vee) = \mu(\overline{F}) + \mu_{\min}(\overline{W}^\vee) = \mu(\overline{F}) - \mu_{\max}(\overline{W})$. Applying Lemma 2.1(2) to $\Phi_1$ with $r = \operatorname{rk}(W)$ gives
$$
\mu(\overline{F}) - \mu_{\max}(\overline{W}) \le \mu(\overline{W}) + \frac{1}{2}\ln\frac{2s}{r},
$$
hence $\mu(\overline{F}) \le \mu(\overline{W}) + \mu_{\max}(\overline{W}) + \frac{1}{2}\ln\frac{2s}{r} \le 2\mu(\overline{U}) + \frac{1}{2}\ln\frac{2s}{r}$ (as $\overline{W} \subseteq \overline{U}$ and $\overline{U}$ is semistable). If an arbitrary saturated $\overline{F} \subseteq \bigwedge^2 \overline{U}$ has first Harder–Narasimhan term $\overline{F}_1$ of rank $s_1$ and support rank $r \ge 2s_1$, then $\mu(\overline{F}) \le \mu(\overline{F}_1) \le 2\mu(\overline{U}) + \frac{1}{2}\ln(2s_1/r) \le 2\mu(\overline{U})$.

**Proof of part (2).** First suppose $\overline{U}$ is semistable and $\overline{F} \subseteq \bigwedge^2 \overline{U}$ has rank $s \le 2$. Replace $\overline{F}$ by its first Harder–Narasimhan term $\overline{F}_1$, which is semistable of rank $s_1 \le s \le 2$ with $\mu(\overline{F}_1) \ge \mu(\overline{F})$, and let $\overline{W} \subseteq \overline{U}$ be the minimal support of $\overline{F}_1$, of rank $r$.
- If $r = 2$: $\bigwedge^2 \overline{W} = \det \overline{W}$ has rank $1$ and slope $2\mu(\overline{W}) \le 2\mu(\overline{U})$.
- If $r = 3$: under $\bigwedge^2 \overline{W} \cong \overline{W}^\vee \otimes \det \overline{W}$, if $\lambda_1 \ge \lambda_2 \ge \lambda_3$ are the Harder–Narasimhan slopes of $\overline{W}$, then $\mu_{\max}(\bigwedge^2 \overline{W}) = (\lambda_1 + \lambda_2 + \lambda_3) - \lambda_3 = \lambda_1 + \lambda_2 \le 2\lambda_1 \le 2\mu(\overline{U})$.
- If $r \ge 4$: then $2s_1 \le 4 \le r$, so part (1) gives $\mu(\overline{F}) \le \mu(\overline{F}_1) \le 2\mu(\overline{U}) + \frac{1}{2}\ln(2s_1/r) \le 2\mu(\overline{U})$.

Now let $\overline{U}$ be **arbitrary** (not necessarily semistable) with Harder–Narasimhan quotients $\overline{\Gamma}_1, \dots, \overline{\Gamma}_k$ of ranks $r_i$ and slopes $\mu_1 > \dots > \mu_k$, and let $\overline{F} \subseteq \bigwedge^2 \overline{U}$ be saturated of rank $s \le 2$. Filtering $\bigwedge^2 \overline{U}$ along the Harder–Narasimhan filtration of $\overline{U}$ induces a filtration on $\overline{F}$ whose nonzero graded pieces $\overline{F}^{(a)}$ have ranks $s^{(a)} \le s \le 2$ and admit norm-$\le 1$ injections into either $\bigwedge^2 \overline{\Gamma}_i$ ($r_i \ge 2$) or $\overline{\Gamma}_i \otimes \overline{\Gamma}_j$ ($i < j$). By the semistable case above (for $\bigwedge^2 \overline{\Gamma}_i$, giving $\mu(\overline{F}^{(a)}) \le 2\mu_i \le p_{\overline{U}}(2)$) and Chen–Yuan (`arXiv:2611.28474v1`, Theorem 1.2) (for $\overline{\Gamma}_i \otimes \overline{\Gamma}_j$, giving $\mu(\overline{F}^{(a)}) \le \mu_i + \mu_j \le p_{\overline{U}}(2)$), every graded piece satisfies $\mu(\overline{F}^{(a)}) \le p_{\overline{U}}(2)$. By additivity of $\widehat{\deg}$, $\mu(\overline{F}) \le p_{\overline{U}}(2)$.

**Proof of part (3).** By the exact same Harder–Narasimhan filtration argument as in part (2), it suffices to prove $\mu(\overline{F}) \le 2\mu(\overline{U})$ when $\overline{U}$ is semistable and $\overline{F} \subseteq \bigwedge^2 \overline{U}$ has rank $s = 3$. Passing to the first Harder–Narasimhan term $\overline{F}_1 \subseteq \overline{F}$ (semistable of rank $s_1 \le 3$ with $\mu(\overline{F}_1) \ge \mu(\overline{F})$):
- If $s_1 \le 2$, part (2) gives $\mu(\overline{F}_1) \le 2\mu(\overline{U})$.
- Assume $s_1 = 3$, and let $\overline{W} \subseteq \overline{U}$ be the minimal support of $\overline{F}_1$, of rank $r \ge 3$ (since $\operatorname{rk} \bigwedge^2 W \ge 3$).
  - If $r = 3$: $\overline{F}_1 = \bigwedge^2 \overline{W}$ has slope $2\mu(\overline{W}) \le 2\mu(\overline{U})$.
  - If $r \ge 6$: $2s_1 / r = 6 / r \le 1$, so part (1) gives $\mu(\overline{F}_1) \le 2\mu(\overline{U})$.
  - If $r = 4$: filter $\overline{W}$ by its Harder–Narasimhan quotients $\overline{\Gamma}_i$ (each semistable of rank $r_i \le 4$ and slope $\le \mu(\overline{U})$). For every semistable bundle $\overline{\Gamma}$ of rank $\le 4$, $\bigwedge^2 \overline{\Gamma}$ is semistable of slope $2\mu(\overline{\Gamma})$ (for rank $4$, see Coulangeon arXiv:2206.00331v1, Corollary 4.3, Anthropic 2026, Remark 25.18, and Pei doi:10.5281/zenodo.24705596, Proposition 11(c): if $\overline{M}_1 \subset \bigwedge^2 \overline{\Gamma}$ is the first Harder–Narasimhan term of slope $> 2\mu(\overline{\Gamma})$, the isometric pairing $\wedge : (\bigwedge^2 \overline{\Gamma}) \times (\bigwedge^2 \overline{\Gamma}) \to \det \overline{\Gamma}$ vanishes on $\overline{M}_1$ by Lemma 2.1(3), so $M_{1,K}$ is totally isotropic and hence of the form $\bigwedge^2 P$, $L \wedge H$, $L \wedge \Gamma$, or $\bigwedge^2 H$ for subspaces of dimensions $1, 2, 3$, all of which have slope $\le 2\mu(\overline{\Gamma})$). Together with Chen–Yuan on $\overline{\Gamma}_i \otimes \overline{\Gamma}_j$, filtering $\bigwedge^2 \overline{W}$ gives $\mu(\overline{F}_1) \le \mu_{\max}(\bigwedge^2 \overline{W}) \le 2\mu(\overline{U})$.
  - If $r = 5$: filter $\overline{W}$ by its Harder–Narasimhan filtration. If $\overline{W}$ is not semistable, every Harder–Narasimhan quotient $\overline{\Gamma}_i$ has rank $r_i \le 4$ and slope $\le \mu(\overline{U})$, so the $r \le 4$ result and Chen–Yuan give $\mu(\overline{F}_1) \le \mu_{\max}(\bigwedge^2 \overline{W}) \le 2\mu(\overline{U})$. If $\overline{W}$ is semistable of rank $5$, we apply the rank-$5$, rank-$3$ case of Pei (doi:10.5281/zenodo.24708330, Proposition 4, Lemmas 13–16, Proposition 17, and Lemma 18):
    - If $\overline{F}_1 \subseteq \bigwedge^2 \overline{W}$ is numerically unstable for $\mathrm{SL}(W_K)$, the first-variation reduction (doi:10.5281/zenodo.24708330, Proposition 4, Case 2, adapting Chen–Yuan arXiv:2611.28474v1, Lemma 7.2) applies directly to the individual subbundle $\overline{F}_1$ using only hypothesis $(H_{<5})$ (semistability of $\bigwedge^2$ in ranks $\le 4$ and tensor products, already established above; it does not require the rank-$5$ cases $s = 4, 5$), yielding $\mu(\overline{F}_1) \le 2\mu(\overline{W}) \le 2\mu(\overline{U})$.
    - If $\overline{F}_1$ is numerically semistable for $\mathrm{SL}(W_K)$, by Hilbert–Mumford–Kempf and invariant theory (doi:10.5281/zenodo.24708330, Lemmas 13–16 and Proposition 17), $P_3(A) := \det \kappa_3(A)$ (where $\kappa_3(A) : \bigwedge^2 K^3 \otimes (K^5)^\vee \to K^3 \otimes K^5$ is the $15 \times 15$ Koszul map, nonzero at $A^{(0)}$ with $\det \kappa_3(A^{(0)}) = -12$, verified in Section 4) is the unique homogeneous $\mathrm{SL}_3 \times \mathrm{SL}_5$-invariant up to powers and scalars (by the dense-orbit Jacobian check of rank $30/30$ at $A^{(0)}$, verified in Section 4), hence $P_3(F_1) \ne 0$. On orthonormal $3$-frames, $\|\kappa_3(A)\|_{\mathrm{HS}}^2 = 12$ identically (verified symbolically in Section 4), so AM-GM gives $|P_3(A)| \le (12/15)^{15/2} = (4/5)^{15/2} < 1$, whence $P_3(F_1)$ as a nonzero integral section of $(\det \overline{F}_1)^{-5} \otimes (\det \overline{W})^{\otimes 6}$ (Lemma 14) gives $5 \cdot 3\mu(\overline{F}_1) \le 6 \cdot 5\mu(\overline{W}) - \frac{15}{2}\ln(5/4)$, i.e., $\mu(\overline{F}_1) \le 2\mu(\overline{W}) - \frac{1}{2}\ln(5/4) < 2\mu(\overline{U})$.

**Proof of part (4).** Let $\overline{U}$ be semistable of rank $\delta$. For any saturated $\overline{F} \subseteq \bigwedge^{\delta-2} \overline{U}$ of rank $s \le 3$, under $\bigwedge^{\delta-2} \overline{U} \cong (\bigwedge^2 \overline{U}^\vee) \otimes \det \overline{U}$ the bundle $\overline{F} \otimes (\det \overline{U})^{-1} \subseteq \bigwedge^2 \overline{U}^\vee$ has rank $s \le 3$, so parts (2)–(3) applied to $\overline{U}^\vee$ give $\mu(\overline{F}) - \delta\mu(\overline{U}) \le -2\mu(\overline{U})$, i.e., $\mu(\overline{F}) \le (\delta - 2)\mu(\overline{U})$. For any saturated subbundle $\overline{H} \subseteq \bigwedge^c \overline{U}$ ($c \in \{2, \delta - 2\}$) of corank $s \le 3$, its dual quotient $(\bigwedge^c \overline{U}/\overline{H})^\vee \subseteq \bigwedge^c \overline{U}^\vee$ has rank $s \le 3$, so applying the rank-$\le 3$ bound to $\overline{U}^\vee$ yields $\mu(\bigwedge^c \overline{U}/\overline{H}) \ge c\mu(\overline{U})$ and hence $\mu(\overline{H}) \le c\mu(\overline{U})$. $\square$

---

# 4. Verification

All finite algebraic identities, explicit number-field splitting isometries, and finite invariant certificates used in the proofs are verified by two independent exact-arithmetic scripts with zero floating-point computation and assertions behind every reported check:

- `verify/verify_sympy.py` (SymPy 1.14.0 exact symbolic/polynomial/number-field engine)
- `verify/verify_pure.py` (pure Python 3.9.6 standard library only: exact multivariate polynomials over $\mathbb{Z}$, exact arithmetic in $\mathbb{Q}(\sqrt{5}, i)$ and Laurent polynomials over $\mathbb{Q}(\sqrt{5}, i)$, exact Bareiss integer determinant, and exact rational Gaussian elimination)

### What the verifiers check

- **Check A (Lemma 4.1, Hitchin $K_\theta$ and $J_4$):** Computes $K_\theta$ symbolically in $\mathbb{Z}[c_0, \dots, c_{19}]$, asserts $\operatorname{tr}(K_\theta) = 0$ identically, asserts $K_\theta^2 = J_4(\theta) I_6$ identically ($85$ nonzero terms, $\gcd$ of coefficients $= 1$), asserts $K_{\theta_0} = \operatorname{diag}(1,1,1,-1,-1,-1)$ and $J_4(\theta_0) = 1$ on $\theta_0 = e_{123} + e_{456}$, and asserts $K_{\theta_4}^2 = 0$, $\operatorname{rk}(K_{\theta_4}) = 3$, $\ker(K_{\theta_4}) = \operatorname{Im}(K_{\theta_4}) = \operatorname{span}(e_1, e_2, e_3)$, $J_4(\theta_4) = 0$, and invertibility ($|\det| = 1$) of the induced contraction $(\mathbb{Q}^6/V_3)^\vee \to \bigwedge^2 V_3$ computed directly from $\theta_4 = e_{126} + e_{135} + e_{234}$.
- **Check B (Proposition 3.1, $\mathbb{Q}(\sqrt{-5})$ splitting families):** Asserts ring closure of $\mathcal{O}_{K'} = \mathcal{O}_K e_1 \oplus \mathcal{O}_K e_2$, relative discriminant $-1 \in \mathcal{O}_K^\times$, symbolic determinant $\det(H_{E,u}) = 1$ identically in $u$, exact $\mathcal{O}_K$-module isomorphisms $\det(\Psi) = -1$ ($n = 2$) and $\det(\Psi_4) = 1$ ($n = 4$), and exact symbolic Hermitian isometries $H_{E,u} \otimes H_{E,v} = \Psi^T \operatorname{diag}(H_{E,uv}, H_{E,u/v}) \overline{\Psi}$ and $H_{E,u} \otimes H_{F,v} = \Psi_4^T \operatorname{diag}(H_{F,uv}, H_{F,u/v}) \overline{\Psi}_4$ identically in $u, v$.
- **Check C (Theorem 5(3) at $(r, s) = (5, 3)$, witness from Pei doi:10.5281/zenodo.24708330, Certificate C1):** Reconstructs the $15 \times 15$ integer matrix $\kappa_3(A^{(0)})$ and asserts $\det \kappa_3(A^{(0)}) = -12 \ne 0$ (sign reflects basis orientation; $|\det| = 12$); reconstructs the $30 \times 34$ integer Jacobian of the $\mathfrak{gl}_5 \oplus \mathfrak{gl}_3$ orbit map at $A^{(0)}$ and asserts exact rank $30/30$; verifies symbolically in $\mathbb{Z}[a_0, \dots, a_{29}]$ that $\|\kappa_3(A)\|_{\mathrm{HS}}^2 = 4 \sum_{k=0}^{29} a_k^2$ (giving $12$ on orthonormal $3$-frames).
- **Check D (Theorem 3, Step 2 unified weighted-discriminant identities):** Verifies positivity, integrality, exact $h_i$-degrees $2 L n m_i$, exact $\det(E)$-weight $L n^2 - L \sum_{r \le p} m_r^2$, and exact Arakelov-degree slope balance across all $606$ distinct unordered factorization profiles with $d_i \ge 1$ and $1 \le n \le 10$ (a sanity cross-check of the general all-$n$ algebraic proof in Section 3.4).

### What the verifiers do not check

The scripts do not formally check the prose proofs of Harder–Narasimhan filtration theory, Lemma 2.1, Theorems 1–5, the principal-angles inequality in Lemma 4.1(2), or Chen–Yuan (arXiv:2611.28474v1, Theorem 1.2).

### Commands, runtime, hardware, and mutation tests

Run on Apple Silicon macOS (single thread; `verify_sympy.py` requires Python with SymPy 1.14.0, while `verify_pure.py` uses Python 3 standard library only):

```bash
python3 verify/verify_sympy.py
python3 verify/verify_sympy.py --mutate
python3 verify/verify_pure.py
python3 verify/verify_pure.py --mutate
```

Observed results:
- `verify_sympy.py`: all four checks passed in `2.73s` (SymPy 1.14.0); `--mutate` caught all $4$ injected corruptions in `0.18s`.
- `verify_pure.py`: all four checks passed in `0.06s` (Python 3.9.6 stdlib only); `--mutate` caught all $4$ injected corruptions in `0.01s`.

---

# 5. Scope and limits

- **Theorem 3 (André's Question 2):** Covers polystability of $\overline{E} \otimes \overline{F}$ whenever $\min(\operatorname{rk} E, \operatorname{rk} F) \le 2$ (arbitrary second rank $n \ge 1$, arbitrary number field $K$). Polystability of $\overline{E} \otimes \overline{F}$ when $\operatorname{rk}(E) \ge 3$ and $\operatorname{rk}(F) \ge 3$ remains open (Theorem 2 constrains any equal-slope proper subbundle to rank $\max(m, n) \le s \le mn - \max(m, n)$).
- **Theorem 4 and Theorem 5 (André's Question 1):** Cover rank-$1$ and corank-$1$ subbundles of $\bigwedge^3 \overline{U}$ and $\bigwedge^{\delta-3} \overline{U}$, and rank-$\le 3$ / corank-$\le 3$ subbundles of $\bigwedge^2 \overline{U}$ and $\bigwedge^{\delta-2} \overline{U}$, in all ranks $\delta$. Full semistability of $\bigwedge^c \overline{U}$ for $\delta \ge 6$ ($2 \le c \le \delta - 2$) remains open (for $(\delta, c) = (6, 2)$, the remaining subbundle ranks are $s \in \{4, 5, 6, 7\}$ and their duals $s \in \{8, 9, 10, 11\}$).
- **Unformalized proofs:** All theorems are proved on paper; no Lean 4 formalization is included here. All proofs should receive independent mathematical refereeing.
- **External citations and unread sources:** Chen–Yuan (arXiv:2611.28474v1) and Pei (doi:10.5281/zenodo.24705596, doi:10.5281/zenodo.24708330) are recent preprints (November 2026) and have not yet been peer reviewed. We read arXiv:2611.28474v1, arXiv:1008.1553v1, arXiv:1203.0216v1, arXiv:2206.00331v1, doi:10.5281/zenodo.24705596, doi:10.5281/zenodo.24708330, and Section 25 of Anthropic (November 2026) directly. Hitchin (arXiv:math/0010054v1) is cited only for attribution of the name "Hitchin quartic" and was not read in full; all properties of $K_\theta$ and $J_4$ used in Theorem 4 are proved in Lemma 4.1 and verified directly. Stuhler (1976) and Grayson (1984) are cited for historical context as referenced in André (arXiv:1008.1553v1) and Bost–Chen (arXiv:1203.0216v1).
- **Provenance:** Both verifier scripts were written for this work; the $3$-tuple witness $A^{(0)}$ in Check C is taken from Pei (doi:10.5281/zenodo.24708330, Appendix A, Certificate C1) and independently re-verified.

---

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# References

1. Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor product*, Tohoku Mathematical Journal **63**(4) (2011), 629–649. doi:10.2748/tmj/1325886284 / arXiv:1008.1553v1.
2. Anthropic, *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, preprint, November 2026, Section 25 (Remark 25.18 and Remark 25.20). Available at https://github.com/anthropics/formal-math/tree/main/lattices.
3. J.-B. Bost and H. Chen, *Concerning the semistability of tensor products in Arakelov geometry*, Journal de Mathématiques Pures et Appliquées **99**(4) (2013), 436–488. doi:10.1016/j.matpur.2012.09.009 / arXiv:1203.0216v1.
4. H. Chen and Y. Yuan, *On the tensor product of semistable Hermitian adelic vector bundles over an adelic curve*, preprint, 21 November 2026. arXiv:2611.28474v1.
5. R. Coulangeon, *On slopes of isodual lattices*, preprint, June 2022. arXiv:2206.00331v1.
6. E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*, preprint, November 2012. arXiv:1211.3454v1.
7. É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle*, preprint, September 2011. arXiv:1109.2812v1.
8. N. Hitchin, *The geometry of three-forms in six and seven dimensions*, preprint, October 2000 (not read in full; cited for terminology). arXiv:math/0010054v1.
9. Y. R. Pei, *Maximal slopes of exterior powers and Weyl modules of Hermitian lattices*, Zenodo preprint (not peer reviewed), 30 November 2026. doi:10.5281/zenodo.24705596.
10. Y. R. Pei, *Exterior powers of semistable Hermitian lattices of rank five*, Zenodo preprint (not peer reviewed), 30 November 2026. doi:10.5281/zenodo.24708330.
