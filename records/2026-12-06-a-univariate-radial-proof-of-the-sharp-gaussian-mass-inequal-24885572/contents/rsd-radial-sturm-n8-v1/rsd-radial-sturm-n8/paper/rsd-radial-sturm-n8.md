# A univariate radial proof of the sharp Gaussian-mass inequality for weakly stable lattices in dimensions $n \le 8$ (computer-assisted)

**Author:** Aditya Reddy Pullagurla  
**Affiliation:** decomposition.ai  
**Date:** 2026-12-06  
**Status:** Preprint, not peer reviewed.

## Abstract

For a full-rank lattice $L \subset \mathbb{R}^n$ and scale parameter $t > 0$, define its Gaussian mass $\Theta_L(t) := \sum_{y \in L} e^{-\pi t \|y\|^2}$. Regev and Stephens-Davidowitz (`arXiv:1611.05979v6`, Theorem 1.6; *Ann. of Math.* 199 (2024), 1–49) proved that if $\det(L') \ge 1$ for every sublattice $L' \subseteq L$, then $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ whenever $t \ge (n+2)/(2\pi)$ or $t \le 2\pi/(n+2)$, which covers all $t > 0$ in dimensions $n \le 4$ but leaves an open window $t \in (2\pi/(n+2), (n+2)/(2\pi))$ for every $n \ge 5$.

We prove unconditionally that for every dimension $n \in \{1, 2, 3, 4, 5, 6, 7, 8\}$, every full-rank lattice $L \subset \mathbb{R}^n$ satisfying $\det(L') \ge 1$ for all sublattices $L' \subseteq L$, and every $t > 0$,
$$\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t),$$
with equality for some $t > 0$ if and only if $L$ is isometric to $\mathbb{Z}^n$. This extends the general (non-integral) sharp reverse Minkowski inequality from $n \le 4$ to $n \le 8$. A companion record by the same author (doi:10.5281/zenodo.24885570; see Section 1) proves the inequality for $n \le 12$ by a different method. The present paper is a lighter, independent route for $n \le 8$ and is not a stronger result.

The proof rules out interior local maxima of $\Theta_{\cdot}(t)$ on the compact moduli space $\mathcal{S}_n$ of unit-covolume stable lattices, and concludes by the boundary-splitting induction of Regev and Stephens-Davidowitz. Our key analytical tool is the rank-1 directional second variation $A_{v_1} = (n e_1 e_1^T - I_n)/\sqrt{n(n-1)}$ aligned with a shortest vector $v_1 \in L$ (and its dual counterpart $A_{w_1}$ for $w_1 \in L^*$). Using the exact identity $A_{v_1}^2 = \frac{1}{n} I_n + \frac{n-2}{\sqrt{n(n-1)}} A_{v_1}$ together with first-order stationarity $g'(0) = 0$, the negative curvature sum collapses to $-\frac{1}{n}\sum_{y \in L} \pi t \|y\|^2 e^{-\pi t \|y\|^2}$, while the axis vectors $\pm v_1$ contribute $+2\frac{n-1}{n}(\pi t \|v_1\|^2)^2 e^{-\pi t \|v_1\|^2}$. Lower-bounding a nonnegative combination of the isotropic $\mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n)$ Laplacian $\Delta_X$ and the primal and dual directional second variations via Poisson summation in the radial Laguerre Fourier eigenbasis reduces all four open dimensions $n \in \{5, 6, 7, 8\}$ to 39 univariate rational polynomials of odd degree $\le 9$ (1 for $n=5$, 2 for $n=6$, 5 for $n=7$, and 31 for $n=8$) over exact rational binary-partition trees covering the compact parameter domains $\Omega_n$.

In addition, we prove by pure $\Delta_X$ Laguerre-Fourier certificates (1 degree-5 polynomial for $n=5$; 12 degree-13 polynomials for $n=6$) that $\Delta_X \Theta_L(t) > 0$ holds unconditionally for all $t > 0$ and all unit-covolume lattices $L \subset \mathbb{R}^n$ with $\lambda_1(L) \ge 1$ and $\lambda_1(L^*) \ge 1$ in dimensions $n \in \{5, 6\}$, without assuming stationarity. Every certificate is checked in exact rational arithmetic over $\mathbb{Q}$ by two standard-library-only Python verifiers written by the same author (one via square-free Sturm sequences and Machin's bound on $\pi$; the second via explicit rational sum-of-squares identities, the Laguerre differential equation, Euler's bound on $\pi$, and alternating Taylor bounds on $e^{-x}$). The two verifiers share the tree logic and the gap formula of Section 4.2; they differ in the positivity test, the Laguerre construction and the bounds on $\pi$ and $e^{-x}$. A third checker (`referee/independent_check.py`, needs NumPy and SciPy) recomputes these ingredients with separate code, but by the same author and from the same statements (Section 5).

---

## 1. Introduction and Prior Work

Let $L \subset \mathbb{R}^n$ be a full-rank Euclidean lattice with dual lattice $L^* := \{w \in \mathbb{R}^n : \langle w, y \rangle \in \mathbb{Z}\ \forall y \in L\}$, shortest nonzero vector length $\lambda_1(L) := \min_{y \in L \smallsetminus \{0\}} \|y\|$, and covolume $\det(L)$. A lattice $L \subset \mathbb{R}^n$ is called **stable** if $\det(L) = 1$ and $\det(L') \ge 1$ for every sublattice $L' \subseteq L$ (where $\det(\{0\}) := 1$); we call $L$ **weakly stable** (no dense sublattices) if $\det(L') \ge 1$ for every sublattice $L' \subseteq L$ without requiring $\det(L) = 1$.

For $t > 0$, the Gaussian mass (theta function at real nome) of $L$ is
$$\Theta_L(t) := \sum_{y \in L} e^{-\pi t \|y\|^2}.$$
In the convention $\rho_s(L) := \sum_{y \in L} e^{-\pi \|y\|^2 / s^2}$ of Regev and Stephens-Davidowitz (`arXiv:1611.05979v6`), $\Theta_L(t) = \rho_{1/\sqrt{t}}(L)$ with $t = 1/s^2$. By the Poisson summation formula, for any unit-covolume lattice $L \subset \mathbb{R}^n$,
$$\Theta_L(t) = t^{-n/2} \Theta_{L^*}(1/t), \qquad \Theta_{\mathbb{Z}^n}(t) = t^{-n/2} \Theta_{\mathbb{Z}^n}(1/t). \tag{1}$$

A central open problem posed in Regev and Stephens-Davidowitz (`arXiv:1611.05979v6`, Section 1.2 and Section 1.5, Eq. (4); see also Eisenberg, Regev, and Stephens-Davidowitz `arXiv:2201.05201v3`, Eq. (1), where it is called the *tight reverse Minkowski inequality*) asks whether
$$\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t) \tag{2}$$
holds for all $n \ge 1$, all $t > 0$, and every weakly stable lattice $L \subset \mathbb{R}^n$, with equality if and only if $L$ is isometric to $\mathbb{Z}^n$ (written $L \cong \mathbb{Z}^n$).

### Strongest prior results and dated literature search

We searched arXiv, OpenAlex, Zenodo, and the web on 2026-12-06 (queries covering `"stable lattice"` / `"reverse Minkowski"` / `"Gaussian mass"` across dimensions 5–8 and Laplacian/Laguerre/Poisson methods). Apart from the companion record named below, we found no earlier proof of (2) for general (non-integral) stable lattices in any dimension $n \ge 5$; this is not a claim of priority.

- **Companion record (same author):** *Sharp reverse Minkowski inequality for the Gaussian mass of weakly stable lattices in dimensions n ≤ 12 (computer-assisted)* (companion record, same author, doi:10.5281/zenodo.24885570) proves (2) for weakly stable lattices of dimension $n \le 12$ by a different method. It therefore contains the statement of Theorem 1 below. The present paper offers a lighter route for $n \le 8$, with univariate certificates only, and is not a stronger result.

- **General (non-integral) weakly stable lattices:** Regev and Stephens-Davidowitz (`arXiv:1611.05979v6`, Theorem 1.6 and Section 7; *Ann. of Math.* 199 (2024), 1–49) proved (2) for all $n \ge 1$ whenever $s \le \sqrt{2\pi/(n+2)}$ or $s \ge \sqrt{(n+2)/(2\pi)}$, i.e., $t \ge (n+2)/(2\pi)$ or $t \le 2\pi/(n+2)$. Because $2\pi > 6$, these two regimes overlap for $n \in \{1, 2, 3, 4\}$, establishing (2) unconditionally for all $t > 0$ in dimensions $n \le 4$. For every $n \ge 5$, the interval $t \in (2\pi/(n+2), (n+2)/(2\pi))$ remained open.
- **Epstein zeta functions:** Eisenberg, Regev, and Stephens-Davidowitz (`arXiv:2201.05201v3`, Theorem 1.3) proved the sharp inequality $\sum_{y \in L \smallsetminus \{0\}} (\|y\|^2 + q)^{-s} \le \sum_{z \in \mathbb{Z}^n \smallsetminus \{0\}} (\|z\|^2 + q)^{-s}$ for all weakly stable $L \subset \mathbb{R}^n$, all $s > n/2$, and $0 \le q \le (2s - n)/(n+2)$.
- **Integral unimodular lattices (restricted subclass):** For integral unimodular lattices, $\mathbb{Z}^n$ is unique for $n \le 7$ and only $\mathbb{Z}^8, E_8$ exist in $n = 8$. In higher ranks, Kominers (`arXiv:2606.01347v1`, Theorem 1.1) proved (2) for all integral unimodular lattices of rank $n \le 32$ and all even unimodular lattices of rank $40$; subsequent Zenodo preprints by Uygun (doi:10.5281/zenodo.24602692, November 2026, unreviewed) claim integral unimodular ranks $33$–$44$. None of these modular-form methods apply to general non-integral stable lattices.
- **Known obstructions at $n = 8$ and $n = 32$:** Two structural barriers occur in dimensions $n \ge 8$:
  1. Direct calculation gives $\Delta_X \Theta_{\mathbb{Z}^8}(1) = \frac{7}{8}(-0.4090345\ldots) = -0.3579052\ldots < 0$ (and interior stable perturbations of $\mathbb{Z}^8$ also satisfy $\Delta_X \Theta_L(1) < 0$), so the isotropic $\mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n)$ Laplacian $\Delta_X$ cannot rule out interior local maxima in dimension $n \ge 8$.
  2. Kominers (`arXiv:2605.26803v1`, Theorem 1.1, Corollaries 1.2–1.3, Corollary 5.1, and Theorem 5.2) proved integral-shell saturation for $n \ge 4$ and showed that no sharp scalar (or orbit-constant graded) Poisson-summation certificate for $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ itself can exist in dimensions $n \ge 8$, owing to the $E_8$ obstruction.
  3. In dimension $n = 32$, Heimendahl, Marafioti, Thiemeyer, Vallentin, and Zimmermann (`arXiv:2105.07868v2`) exhibited rootless even unimodular lattices that are strict interior local maxima of $\Theta_{\cdot}(t)$ at $t = 1$, showing that "no interior local maxima" cannot hold in all dimensions.

Our argument is a proof by contradiction from two facts at an interior local maximum: stationarity ($g'(0) = 0$) and non-positive second derivatives ($g'' \le 0$) in the isotropic and rank-1 directions. It is not a scalar Poisson-summation certificate of $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$, so the no-go theorem of Kominers (`arXiv:2605.26803v1`), which concerns scalar Poisson certificates of that inequality, does not apply to it. We do not claim that any single directional quantity stays positive past the $n = 8$ sign change of $\Delta_X$: most of the 31 leaves for $n = 8$ use $\lambda_{\mathrm{iso}} = 0$ or a small value, and only the nonnegative combination of Proposition 3.4, together with the origin-and-axis gap (10), contradicts $\le 0$. The dimension-8 value $\Delta_X \Theta_{\mathbb{Z}^8}(1) < 0$ above shows why the isotropic term alone cannot work for $n \ge 8$.

---

## 2. Main Results

**Theorem 1 (Sharp Gaussian-mass maximality for $n \le 8$).** *Let $n \in \{1, 2, 3, 4, 5, 6, 7, 8\}$. For every full-rank lattice $L \subset \mathbb{R}^n$ such that $\det(L') \ge 1$ for every sublattice $L' \subseteq L$, and every $t > 0$,*
$$\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t).$$
*Moreover, equality holds for some $t > 0$ if and only if $L \cong \mathbb{Z}^n$.*

**Theorem 2 (Global strict subharmonicity on $\{\lambda_1(L) \ge 1, \lambda_1(L^*) \ge 1\}$ in dimensions $5$ and $6$).** *Let $n \in \{5, 6\}$, and let $L \subset \mathbb{R}^n$ be any lattice with $\det(L) = 1$, $\lambda_1(L) \ge 1$, and $\lambda_1(L^*) \ge 1$. Then for every $t > 0$, the $\mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n)$-Laplacian of $A \mapsto \Theta_{e^{A/2} L}(t)$ at $A = 0$ satisfies*
$$\Delta_X \Theta_L(t) > 0.$$
*In particular, no such lattice can be a local maximum of $\Theta_{\cdot}(t)$ over determinant-one lattices for any $t > 0$, and no stationarity assumption is required.*

**Theorem 3 (Absence of interior local maxima in dimensions $5$–$8$).** *Let $n \in \{5, 6, 7, 8\}$ and $t > 0$. No lattice $L \subset \mathbb{R}^n$ with $\det(L) = 1$, $\lambda_1(L) \ge 1$, and $\lambda_1(L^*) \ge 1$ can be a local maximum of $M \mapsto \Theta_M(t)$ over determinant-one lattices.*

---

## 3. Analytic Framework and Lemmas

Let $X := \{A \in \mathbb{R}^{n \times n} : A^T = A,\ \operatorname{tr}(A) = 0\}$ be the Euclidean space of real symmetric trace-zero $n \times n$ matrices equipped with the Frobenius inner product $\langle A, B \rangle_F := \operatorname{tr}(AB)$. For any lattice $L \subset \mathbb{R}^n$ and $t > 0$, define $f_{L,t}: X \to \mathbb{R}$ by
$$f_{L,t}(A) := \Theta_{e^{A/2} L}(t) = \sum_{y \in L} e^{-\pi t y^T e^A y}.$$
Since $\det(e^{A/2}) = e^{\operatorname{tr}(A)/2} = 1$, $e^{A/2} L$ has the same covolume as $L$.

### Lemma 3.1 (Term-by-term derivatives, isotropic Laplacian, and directional second variation)

*For any full-rank lattice $L \subset \mathbb{R}^n$, any $t > 0$, and any $A \in X$, the function $g_A(s) := f_{L,t}(sA)$ is $C^\infty$ on $\mathbb{R}$, with first and second derivatives at $s = 0$ given by*
$$g_A'(0) = -\pi t \sum_{y \in L} (y^T A y) e^{-\pi t \|y\|^2}, \tag{3}$$
$$g_A''(0) = \sum_{y \in L} \Big((\pi t)^2 (y^T A y)^2 - \pi t (y^T A^2 y)\Big) e^{-\pi t \|y\|^2}. \tag{4}$$
*Summing (4) over any Frobenius-orthonormal basis $\{E_1, \dots, E_d\}$ of $X$ ($d = (n-1)(n+2)/2$) gives the $\mathrm{SL}_n(\mathbb{R})/\mathrm{SO}(n)$-Laplacian (`arXiv:1611.05979v6`, Claim 7.1):*
$$\Delta_X f_{L,t}(0) = \frac{n-1}{n} \sum_{y \in L \smallsetminus \{0\}} (\pi t \|y\|^2)\left(\pi t \|y\|^2 - \frac{n+2}{2}\right) e^{-\pi t \|y\|^2}. \tag{5}$$

*Proof.* For any $R > 0$ and any integer $m \ge 0$, every $|s| \le R$ and every $y \in L$ satisfy $y^T e^{sA} y \ge e^{-R \|A\|_{\mathrm{op}}} \|y\|^2$, and the $m$-th $s$-derivative of $e^{-\pi t y^T e^{sA} y}$ is bounded uniformly on $[-R, R]$ by $C_{A,t,R,m}(1 + \|y\|^{2m}) e^{-\pi t e^{-R\|A\|_{\mathrm{op}}} \|y\|^2}$, which is absolutely summable over the lattice $L$. Hence $g_A \in C^\infty(\mathbb{R})$ and term-by-term differentiation at $s = 0$ is justified by dominated convergence. Since $y^T e^{sA} y = \|y\|^2 + s(y^T A y) + \frac{1}{2}s^2 (y^T A^2 y) + O(s^3)$, differentiating $e^{-\pi t y^T e^{sA} y}$ twice at $s = 0$ gives (3) and (4).

For (5), let $\{E_1, \dots, E_d\}$ be a Frobenius-orthonormal basis of $X$. For any $y \in \mathbb{R}^n$, the orthogonal projection of $y y^T$ onto $X$ is $y y^T - \frac{\|y\|^2}{n} I_n$, so Parseval's identity yields
$$\sum_{k=1}^d (y^T E_k y)^2 = \left\|y y^T - \frac{\|y\|^2}{n} I_n\right\|_F^2 = \|y\|^4 - \frac{\|y\|^4}{n} = \frac{n-1}{n}\|y\|^4.$$
Next, extending $\{E_1, \dots, E_d\}$ by $E_0 := n^{-1/2} I_n$ gives an orthonormal basis of all symmetric $n \times n$ matrices; comparing with the standard orthonormal basis $\{e_i e_i^T\}_{i=1}^n \cup \{2^{-1/2}(e_i e_j^T + e_j e_i^T)\}_{i < j}$ (whose squares sum to $(1 + \frac{n-1}{2}) I_n = \frac{n+1}{2} I_n$) gives
$$\sum_{k=1}^d E_k^2 = \left(\frac{n+1}{2} - \frac{1}{n}\right) I_n = \frac{(n-1)(n+2)}{2n} I_n.$$
Substituting both identities into $\sum_{k=1}^d g_{E_k}''(0)$ and noting that the $y = 0$ summand vanishes yields (5). $\square$

### Lemma 3.2 (Rank-1 shortest-vector directional second variation at a stationary point)

*Let $L \subset \mathbb{R}^n$ ($n \ge 2$) be a lattice with $\det(L) = 1$, and suppose $L$ is a local maximum of $M \mapsto \Theta_M(t)$ over determinant-one lattices. Let $v_1 \in L$ be a shortest nonzero vector ($\|v_1\| = \lambda_1(L) =: a$), put $e_1 := v_1 / a$, and set*
$$A_{v_1} := \frac{1}{\sqrt{n(n-1)}}\left(n e_1 e_1^T - I_n\right) \in X.$$
*Let $U := \pi t a^2$. Then $g_{A_{v_1}}'(0) = 0$, $g_{A_{v_1}}''(0) \le 0$, and*
$$0 \ge n \cdot g_{A_{v_1}}''(0) \ge 2(n-1) U^2 e^{-U} - \sum_{y \in L \smallsetminus \{0\}} (\pi t \|y\|^2) e^{-\pi t \|y\|^2}. \tag{6}$$
*Dually, letting $w_1 \in L^*$ be a shortest nonzero vector of $L^*$ ($\|w_1\| = \lambda_1(L^*) =: b$) and setting $V := \pi b^2 / t$, we have*
$$0 \ge n t^{-n/2} g_{A_{w_1}}^{*\prime\prime}(0) \ge 2(n-1) t^{-n/2} V^2 e^{-V} - t^{-n/2} \sum_{w \in L^* \smallsetminus \{0\}} \left(\frac{\pi \|w\|^2}{t}\right) e^{-\pi \|w\|^2 / t}, \tag{7}$$
*where $g_{A_{w_1}}^*(s) := \Theta_{e^{s A_{w_1}/2} L^*}(1/t)$.*

*Proof.* Since $A_{v_1} \in X$ and $s \mapsto e^{s A_{v_1}/2} L$ is a smooth curve of determinant-one lattices passing through the local maximum $L$ at $s = 0$, we have $g_{A_{v_1}}'(0) = 0$ and $g_{A_{v_1}}''(0) \le 0$. Direct multiplication gives the exact matrix identity
$$A_{v_1}^2 = \frac{1}{n(n-1)}\big(n(n-2) e_1 e_1^T + I_n\big) = \frac{1}{n} I_n + \frac{n-2}{\sqrt{n(n-1)}} A_{v_1}. \tag{8}$$
Multiplying (8) on the left by $y^T$ and on the right by $y$, weighting by $\pi t e^{-\pi t \|y\|^2}$, and summing over $y \in L$, the second term vanishes because $\pi t \sum_{y \in L} (y^T A_{v_1} y) e^{-\pi t \|y\|^2} = -g_{A_{v_1}}'(0) = 0$. Therefore
$$\pi t \sum_{y \in L} (y^T A_{v_1}^2 y) e^{-\pi t \|y\|^2} = \frac{1}{n} \sum_{y \in L \smallsetminus \{0\}} (\pi t \|y\|^2) e^{-\pi t \|y\|^2}.$$
Substituting this into (4) and multiplying by $n$ yields
$$n \cdot g_{A_{v_1}}''(0) = \sum_{y \in L \smallsetminus \{0\}} \left[\frac{(\pi t)^2}{n-1}\big(n \langle y, e_1 \rangle^2 - \|y\|^2\big)^2 - \pi t \|y\|^2\right] e^{-\pi t \|y\|^2}.$$
The quadratic term $\frac{(\pi t)^2}{n-1}(n \langle y, e_1 \rangle^2 - \|y\|^2)^2 e^{-\pi t \|y\|^2}$ is nonnegative for every $y \in L \smallsetminus \{0\}$. Retaining only the two distinct nonzero lattice vectors $y = +v_1$ and $y = -v_1$ (for which $n \langle \pm v_1, e_1 \rangle^2 - \|\pm v_1\|^2 = (n-1) a^2$, so the quadratic term equals $(n-1)(\pi t a^2)^2 e^{-\pi t a^2} = (n-1) U^2 e^{-U}$) gives (6).

For (7), by Poisson summation (1) we have $\Theta_{e^{-sA/2} L^*}(1/t) = t^{n/2} \Theta_{e^{sA/2} L}(t)$ for all $A \in X$ and $s \in \mathbb{R}$ because $(e^{sA/2} L)^* = e^{-sA/2} L^*$. Thus $L^*$ is a local maximum of $M \mapsto \Theta_M(1/t)$ over determinant-one lattices. Applying (6) to $(L^*, 1/t)$ with shortest vector $w_1$ and multiplying by $t^{-n/2} > 0$ gives (7). $\square$

### Lemma 3.3 (Radial Laguerre Fourier eigenfunctions)

*For $n \ge 1$, $t > 0$, and integer $k \ge 0$, let $L_k^{(\alpha)}(z) := \sum_{j=0}^k (-1)^j \binom{k + \alpha}{k - j} \frac{z^j}{j!}$ be the generalized Laguerre polynomial of parameter $\alpha := \frac{n}{2} - 1$, and define the radial Schwartz function*
$$g_k(x) := L_k^{(n/2 - 1)}(2\pi t \|x\|^2) e^{-\pi t \|x\|^2} \qquad (x \in \mathbb{R}^n).$$
*Then its Fourier transform $\widehat{g_k}(\xi) := \int_{\mathbb{R}^n} g_k(x) e^{-2\pi i \langle x, \xi \rangle} \, dx$ is*
$$\widehat{g_k}(\xi) = (-1)^k t^{-n/2} L_k^{(n/2 - 1)}\!\left(\frac{2\pi \|\xi\|^2}{t}\right) e^{-\pi \|\xi\|^2 / t} \qquad (\xi \in \mathbb{R}^n). \tag{9}$$

*Proof.* For $|z| < 1$, the standard generating function of generalized Laguerre polynomials is $\sum_{k=0}^\infty L_k^{(\alpha)}(w) z^k = (1 - z)^{-\alpha - 1} \exp\!\left(-\frac{w z}{1-z}\right)$. Setting $\alpha = \frac{n}{2} - 1$ and $w = 2\pi t \|x\|^2$, and multiplying by $e^{-\pi t \|x\|^2}$, we obtain for real $z \in (-1/2, 1/2)$:
$$G(x; z) := \sum_{k=0}^\infty g_k(x) z^k = (1 - z)^{-n/2} \exp\!\left(-\pi t \frac{1 + z}{1 - z} \|x\|^2\right).$$
For $|z| = 1/2$, we have $|1 - z| \ge 1/2$ and $\operatorname{Re}\!\left(\frac{1+z}{1-z}\right) = \frac{1 - |z|^2}{|1-z|^2} \ge \frac{3/4}{(3/2)^2} = \frac{1}{3}$, so $|G(x; z)| \le 2^{n/2} e^{-\frac{1}{3}\pi t \|x\|^2}$. By Cauchy's coefficient estimate on the circle $|z| = 1/2$, $|g_k(x)| \le 2^{k + n/2} e^{-\frac{1}{3}\pi t \|x\|^2}$, whence $\|g_k\|_{L^1(\mathbb{R}^n)} \le 2^{k + n/2} (3/t)^{n/2}$. Thus for $|z| \le 1/3$, $\sum_{k=0}^\infty \|g_k\|_{L^1(\mathbb{R}^n)} |z|^k \le 2^{n/2}(3/t)^{n/2} \sum_{k=0}^\infty (2/3)^k < \infty$, justifying term-by-term Fourier transformation by dominated convergence. Using $\int_{\mathbb{R}^n} e^{-\pi \gamma \|x\|^2} e^{-2\pi i \langle x, \xi \rangle} \, dx = \gamma^{-n/2} e^{-\pi \|\xi\|^2 / \gamma}$ with $\gamma = t \frac{1+z}{1-z} > 0$, we obtain
$$\sum_{k=0}^\infty \widehat{g_k}(\xi) z^k = (1 - z)^{-n/2} \left(t \frac{1+z}{1-z}\right)^{-n/2} \exp\!\left(-\frac{\pi}{t} \frac{1 - z}{1 + z} \|\xi\|^2\right) = t^{-n/2} (1 + z)^{-n/2} \exp\!\left(-\frac{\pi}{t} \frac{1 - z}{1 + z} \|\xi\|^2\right).$$
The right-hand side equals $t^{-n/2} \sum_{k=0}^\infty L_k^{(n/2 - 1)}\!\left(\frac{2\pi \|\xi\|^2}{t}\right) e^{-\pi \|\xi\|^2 / t} (-z)^k$. Equating coefficients of $z^k$ gives (9). $\square$

### Proposition 3.4 (Master 1D Laguerre-Fourier exclusion criterion)

*Let $n \ge 2$, $t > 0$, and let $L \subset \mathbb{R}^n$ be a unit-covolume lattice with $U := \pi t \lambda_1(L)^2$ and $V := \pi \lambda_1(L^*)^2 / t$. Suppose there exist nonnegative weights $(\lambda_{\mathrm{iso}}, \lambda_p, \lambda_d) \in \mathbb{R}_{\ge 0}^3 \smallsetminus \{(0,0,0)\}$ and real coefficients $c_0, \dots, c_K$ ($K \ge 1$) defining*
$$P(u) := \sum_{k=0}^K c_k L_k^{(n/2 - 1)}(2u), \qquad Q(v) := \sum_{k=0}^K (-1)^k c_k L_k^{(n/2 - 1)}(2v),$$
*such that:*
1. *(Primal polynomial positivity)* $F_p(u) := \lambda_{\mathrm{iso}} u\!\left(u - \frac{n+2}{2}\right) - \lambda_p u - P(u) \ge 0$ for all $u \ge U$;
2. *(Dual polynomial positivity)* $F_d(v) := Q(v) - \lambda_d v \ge 0$ for all $v \ge V$;
3. *(Strict origin-and-axis gap)*
   $$2(n-1) \lambda_p U^2 e^{-U} - P(0) + t^{-n/2} \Big(2(n-1) \lambda_d V^2 e^{-V} + Q(0)\Big) > 0. \tag{10}$$

*Then:*
- *(a) If $\lambda_p = \lambda_d = 0$ and $\lambda_{\mathrm{iso}} > 0$, then $\Delta_X f_{L,t}(0) > 0$ unconditionally (without assuming stationarity).*
- *(b) In general, $L$ cannot be a local maximum of $M \mapsto \Theta_M(t)$ over determinant-one lattices.*

*Proof.* Define the radial Schwartz function $\Phi(x) := P(\pi t \|x\|^2) e^{-\pi t \|x\|^2}$. By Lemma 3.3, $\widehat{\Phi}(\xi) = t^{-n/2} Q(\pi \|\xi\|^2 / t) e^{-\pi \|\xi\|^2 / t}$. Because $\Phi \in \mathcal{S}(\mathbb{R}^n)$ and $\det(L) = 1$, Poisson summation gives
$$\sum_{y \in L \smallsetminus \{0\}} \Phi(y) - \sum_{w \in L^* \smallsetminus \{0\}} \widehat{\Phi}(w) = \widehat{\Phi}(0) - \Phi(0) = t^{-n/2} Q(0) - P(0). \tag{11}$$
For every $y \in L \smallsetminus \{0\}$, we have $u_y := \pi t \|y\|^2 \ge U$, so Condition 1 implies
$$\left[\lambda_{\mathrm{iso}} u_y \left(u_y - \frac{n+2}{2}\right) - \lambda_p u_y\right] e^{-u_y} \ge P(u_y) e^{-u_y} = \Phi(y).$$
For every $w \in L^* \smallsetminus \{0\}$, we have $v_w := \pi \|w\|^2 / t \ge V$, so Condition 2 implies
$$-t^{-n/2} \lambda_d v_w e^{-v_w} \ge -t^{-n/2} Q(v_w) e^{-v_w} = -\widehat{\Phi}(w).$$
In case (a) ($\lambda_p = \lambda_d = 0$, $\lambda_{\mathrm{iso}} > 0$), summing over $y \in L \smallsetminus \{0\}$ and $w \in L^* \smallsetminus \{0\}$ and applying (5) and (11) yields
$$\lambda_{\mathrm{iso}} \frac{n}{n-1} \Delta_X f_{L,t}(0) \ge \sum_{y \in L \smallsetminus \{0\}} \Phi(y) - \sum_{w \in L^* \smallsetminus \{0\}} \widehat{\Phi}(w) = t^{-n/2} Q(0) - P(0) > 0.$$
In case (b), suppose for contradiction that $L$ is a local maximum of $\Theta_{\cdot}(t)$ over determinant-one lattices. Then $\Delta_X f_{L,t}(0) \le 0$ (since every directional second derivative is $\le 0$), and Lemma 3.2 gives (6) and (7). Forming the nonnegative combination $\lambda_{\mathrm{iso}} \frac{n}{n-1} \Delta_X f_{L,t}(0) + \lambda_p n g_{A_{v_1}}''(0) + \lambda_d n t^{-n/2} g_{A_{w_1}}^{*\prime\prime}(0) \le 0$ and applying Conditions 1–2 and (11), we obtain
$$0 \ge 2(n-1) \lambda_p U^2 e^{-U} - P(0) + t^{-n/2} \Big(2(n-1) \lambda_d V^2 e^{-V} + Q(0)\Big),$$
contradicting Condition 3 (Eq. (10)). $\square$

---

## 4. Reduction to Exact Finite Verification and Proofs of Theorems 1–3

### 4.1 Reduction to the compact 2D domain $\Omega_n$

Let $n \in \{5, 6, 7, 8\}$ and let $L \subset \mathbb{R}^n$ be a unit-covolume lattice with $a := \lambda_1(L) \ge 1$ and $b := \lambda_1(L^*) \ge 1$. Because $\Delta_X f_{L,t}(0) = t^{-n/2} \Delta_X f_{L^*, 1/t}(0)$ and $L$ is a local maximum of $\Theta_{\cdot}(t)$ if and only if $L^*$ is a local maximum of $\Theta_{\cdot}(1/t)$, replacing $(L, t)$ by $(L^*, 1/t)$ if necessary we may assume without loss of generality that $t \ge 1$.

Set $U := \pi t a^2$ and $V := \pi b^2 / t$.
- If $U \ge (n+2)/2$, then every $y \in L \smallsetminus \{0\}$ satisfies $\pi t \|y\|^2 \ge U \ge (n+2)/2$ (with strict inequality for all sufficiently long vectors in $L$), so $\Delta_X f_{L,t}(0) > 0$ immediately from (5) (`arXiv:1611.05979v6`, Proposition 7.2).
- Similarly, if $V \ge (n+2)/2$, then $\Delta_X f_{L^*, 1/t}(0) > 0$, so $\Delta_X f_{L,t}(0) = t^{-n/2} \Delta_X f_{L^*, 1/t}(0) > 0$.

Hence we may assume that $U < (n+2)/2$ and $V < (n+2)/2$. Since $t \ge 1$, $a \ge 1$, and $b \ge 1$, we also have $U = \pi t a^2 \ge \pi$ and $UV = \pi^2 a^2 b^2 \ge \pi^2$. Therefore $(U, V)$ lies in the compact region
$$\Omega_n := \left\{(U, V) \in \mathbb{R}^2 : \pi \le U \le \frac{n+2}{2},\quad V \le \frac{n+2}{2},\quad UV \ge \pi^2\right\}. \tag{12}$$
Moreover, because $1 \le t = U/(\pi a^2) \le U/\pi$ and $t = \pi b^2 / V \ge \pi / V$, the factor $s := t^{-n/2}$ satisfies
$$\left(\frac{\pi}{U}\right)^{n/2} \le s \le \min\!\left(1, \left(\frac{V}{\pi}\right)^{n/2}\right). \tag{13}$$

### 4.2 Exact box-level sufficient conditions on $[U_1, U_2] \times [V_1, V_2]$

Let $\pi_{\mathrm{lo}} \in \mathbb{Q}$ be a proved rational lower bound satisfying $314159265 / 10^8 < \pi_{\mathrm{lo}} < \pi$ (computed directly over $\mathbb{Q}$ in both verifiers via Machin's and Euler's alternating series). Suppose a rational rectangle $R = [U_1, U_2] \times [V_1, V_2]$ with $U_1 > 2$ and $V_1 > 0$ intersects $\Omega_n$. For every $(U, V) \in R \cap \Omega_n$:
1. $U \ge U_1$ and $V \ge V_{\min} := \max(V_1, \pi_{\mathrm{lo}}^2 / U_2)$ (since $V \ge \pi^2 / U > \pi_{\mathrm{lo}}^2 / U_2$).
2. Because $\frac{d}{dx}(x^2 e^{-x}) = x(2 - x) e^{-x}$ is strictly positive on $(0, 2)$ and strictly negative on $(2, \infty)$, and $U_1 > 2$, we have
   $$U^2 e^{-U} \ge U_2^2 e^{-U_2}, \qquad V^2 e^{-V} \ge \min\!\big(V_{\min}^2 e^{-V_{\min}},\, V_2^2 e^{-V_2}\big).$$
3. By (13) and $\pi > \pi_{\mathrm{lo}}$, $s = t^{-n/2} \in [s_{\mathrm{lo}}, s_{\mathrm{hi}}]$ for any rational bounds satisfying $0 < s_{\mathrm{lo}} \le (\pi_{\mathrm{lo}}/U_2)^{n/2}$ and $\min(1, (V_2/\pi_{\mathrm{lo}})^{n/2}) \le s_{\mathrm{hi}} \le 1$.
4. Letting $c_U^{\mathrm{lo}} < U_2^2 e^{-U_2}$ and $c_V^{\mathrm{lo}} < \min(V_{\min}^2 e^{-V_{\min}}, V_2^2 e^{-V_2})$ be exact rational lower bounds (obtained via $e^{-x} > 1/E_{\mathrm{hi}}(x)$ in Verifier #1 and via odd partial sums of $\sum_{k \ge 0} (-1)^k x^k / k!$ in Verifier #2) and setting $W_{\mathrm{lo}} := 2(n-1) \lambda_d c_V^{\mathrm{lo}} + Q(0) \in \mathbb{Q}$, since $s > 0$ we have
   $$2(n-1) \lambda_p U^2 e^{-U} - P(0) + s \big(2(n-1)\lambda_d V^2 e^{-V} + Q(0)\big) \ge 2(n-1)\lambda_p c_U^{\mathrm{lo}} - P(0) + \min(s_{\mathrm{lo}} W_{\mathrm{lo}},\, s_{\mathrm{hi}} W_{\mathrm{lo}}).$$

Thus, if $F_p(u) > 0$ on $[U_1, \infty)$, $F_d(v) > 0$ on $[V_{\min}, \infty)$, and the rational right-hand side above is strictly positive, Proposition 3.4 excludes every $(U, V) \in R \cap \Omega_n$.

### 4.3 Explicit single-polynomial certificate for $n = 5$

For $n = 5$ one Laguerre coefficient vector (degree 5, weights $(\lambda_{\mathrm{iso}}, \lambda_p, \lambda_d) = (1, 0, 0)$) serves both Theorem 2 and Theorem 3,
$$(c_0, c_1, c_2, c_3, c_4, c_5) = \left(-\frac{143}{200},\; \frac{23}{200},\; \frac{7}{50},\; -\frac{7}{100},\; \frac{3}{200},\; \frac{1}{100}\right),$$
and, with $H(u) := u(u - \frac{7}{2})$, produces the exact rational polynomials
$$F_p(u) = H(u) - P(u) = \frac{1}{375} u^5 - \frac{4}{75} u^4 + \frac{51}{200} u^3 + \frac{177}{400} u^2 - \frac{15937}{6400} u + \frac{139}{6400},$$
$$F_d(v) = Q(v) = \frac{1}{375} v^5 - \frac{1}{30} v^4 + \frac{7}{200} v^3 + \frac{149}{200} v^2 - \frac{465}{256} v + \frac{1119}{12800}.$$
Here $P(0) = -\frac{139}{6400} < 0 < \frac{1119}{12800} = Q(0)$, so $t^{-5/2} Q(0) - P(0) > \frac{139}{6400} > 0$ for every $t > 0$. Exact Sturm sequences over $\mathbb{Q}$ and explicit 4+4 rational sum-of-squares identities with coprime $B$-terms prove $F_p(u) > 0$ for all $u \ge \frac{157}{50}$ and $F_d(v) > 0$ for all $v \ge \frac{281}{100}$. The same pair is stored twice, and two different reductions use it.

- **Box form (used for Theorem 3; `certificates_n5_n8.json`, one leaf).** The box $[\frac{157}{50}, \frac{7}{2}] \times [\frac{281}{100}, \frac{7}{2}]$ contains $\Omega_5$, since $\pi > 3.14 = \frac{157}{50}$ and $\frac{2\pi^2}{7} > \frac{2(157/50)^2}{7} = \frac{24649}{8750} > 2.81 = \frac{281}{100}$. This form is stated after the reductions of Section 4.1: the case $U \ge (n+2)/2 = \frac{7}{2}$ (and the dual case $V \ge \frac{7}{2}$) is excluded there by (5), which is why the box has $U \le \frac{7}{2}$ and the lower bound on $V$ is available. Proposition 3.4(b) with these weights and Section 4.2 then exclude every $(U, V) \in \Omega_5$.
- **Interval form (used for Theorem 2; `certificates_n5_n6.json`, entry `n5`).** For $t \in [1, \frac{175}{157}]$ and every $y \in L \smallsetminus \{0\}$, $w \in L^* \smallsetminus \{0\}$ with $\lambda_1(L), \lambda_1(L^*) \ge 1$, we have $u_y = \pi t \|y\|^2 \ge \pi > \frac{157}{50}$ and $v_w = \pi \|w\|^2 / t \ge 157\pi/175 > 2.81$. Since $F_p > 0$ on all of $[\frac{157}{50}, \infty)$ the case $U \ge \frac{7}{2}$ needs no separate treatment here. Proposition 3.4(a) gives $\Delta_X f_{L,t}(0) > 0$ on $[1, \frac{175}{157}]$. Because $2\pi \cdot \frac{175}{157} > 7$ (that is, $\frac{175}{157} \ge \frac{7}{2\pi}$), every $t \ge \frac{175}{157}$ is covered by `arXiv:1611.05979v6`, Proposition 7.2. `verify_sturm.py` and `verify_sos.py` check this interval form.

### 4.4 Proof of Theorem 2 ($n = 5, 6$ global subharmonicity)

- For $n = 5$, the interval form of Section 4.3 gives $\Delta_X f_{L,t}(0) > 0$ for $t \in [1, \frac{175}{157}]$, and Proposition 7.2 covers $t \ge \frac{175}{157}$. Hence the claim holds for all $t \ge 1$, and for all $t > 0$ by duality (Section 4.1).
- For $n = 6$, we partition $[1, \frac{5093}{4000}] \supset [1, \frac{4}{\pi}]$ into 12 contiguous exact rational subintervals $[t_i, t_{i+1}]$ stored in `certificates_n5_n6.json`, each carrying an exact degree-13 rational Laguerre polynomial $(P_i, Q_i)$ with $(\lambda_{\mathrm{iso}}, \lambda_p, \lambda_d) = (1, 0, 0)$. On each subinterval, $u = \pi t \|y\|^2 \ge \pi_{\mathrm{lo}} t_i$, $v = \pi \|w\|^2 / t \ge \pi_{\mathrm{lo}} / t_{i+1}$, $Q_i(0) > 0$, and $t_{i+1}^{-3} Q_i(0) - P_i(0) > 0$. Both verifiers (`verify_sturm.py` and `verify_sos.py`) check all 12 subintervals in exact rational arithmetic over $\mathbb{Q}$, proving $\Delta_X f_{L,t}(0) > 0$ for all $t \in [1, 4/\pi]$, hence for all $t \ge 1$ (combined with `arXiv:1611.05979v6`, Proposition 7.2 for $t \ge 4/\pi$), hence for all $t > 0$ by duality. $\square$

### 4.5 Proof of Theorem 3 ($n = 5, 6, 7, 8$ absence of interior local maxima)

For each $n \in \{5, 6, 7, 8\}$, `certificates_n5_n8.json` stores an exact rational binary-partition tree whose root box $[U_0, \frac{n+2}{2}] \times [V_0, \frac{n+2}{2}]$ strictly contains $\Omega_n$ ($U_0 < \pi_{\mathrm{lo}}$, $V_0 < 2\pi_{\mathrm{lo}}^2 / (n+2)$). Every leaf is certified by an odd-degree rational Laguerre polynomial $(P, Q)$ and nonnegative rational weights $(\lambda_{\mathrm{iso}}, \lambda_p, \lambda_d)$:

| Dimension $n$ | Polynomial degree $K$ | Certified leaves | Empty leaves | Min. exact rational gap |
|---:|---:|---:|---:|---:|
| 5 | 5 | 1 | 0 | $+0.088449$ |
| 6 | 5 | 2 | 0 | $+0.326022$ |
| 7 | 9 | 5 | 0 | $+0.058486$ |
| 8 | 9 | 31 | 0 | $+0.030516$ |

Both exact verifiers (two implementations of one checker; see Section 5) (`verify_sturm_n5_n8.py` and `verify_sos_n5_n8.py`) verify tree completeness and every leaf condition in Section 4.2 over $\mathbb{Q}$. By Proposition 3.4(b) and Section 4.1, no unit-covolume lattice with $\lambda_1(L) \ge 1$ and $\lambda_1(L^*) \ge 1$ can be a local maximum of $\Theta_{\cdot}(t)$ over determinant-one lattices for any $t > 0$. $\square$

### 4.6 Proof of Theorem 1 (induction and equality case)

We prove Theorem 1 first for **stable** lattices by induction on $n \in \{1, \dots, 8\}$, and then extend to all weakly stable lattices.

**Step 1 (Stable lattices).** For $n = 1$, the unique stable lattice is $\mathbb{Z}$ (up to isometry), so the claim is trivial. Now fix $n \in \{2, \dots, 8\}$ and $t > 0$, and assume the theorem holds for all stable lattices of rank $d < n$ (note that $n \le 4$ also follows directly from `arXiv:1611.05979v6`, Proposition 7.3 and Corollary 7.4).

By `arXiv:1611.05979v6`, Proposition 2.5(ii), the space $\mathcal{S}_n$ of stable lattices in $\mathrm{SL}_n(\mathbb{R})/\mathrm{SL}_n(\mathbb{Z})$ is compact, and $L \mapsto \Theta_L(t)$ is continuous on $\mathcal{S}_n$. Hence $\Theta_{\cdot}(t)$ attains its global maximum on $\mathcal{S}_n$ at some $L_{\max} \in \mathcal{S}_n$.

Suppose $L_{\max}$ belonged to the interior of $\mathcal{S}_n$ in $\mathrm{SL}_n(\mathbb{R})/\mathrm{SL}_n(\mathbb{Z})$. Then $L_{\max}$ would be a local maximum of $\Theta_{\cdot}(t)$ over determinant-one lattices, and since $L_{\max}$ is stable, $\lambda_1(L_{\max}) \ge 1$ follows from the definition (apply $\det(L') \ge 1$ to rank-one sublattices $L' = \mathbb{Z}v$), while $L_{\max}^*$ is stable by duality (`arXiv:1611.05979v6`, Proposition 2.5(i)), so $\lambda_1(L_{\max}^*) \ge 1$ in the same way. For $n \le 4$, this contradicts `arXiv:1611.05979v6`, Proposition 7.2 (applied to $L_{\max}$ if $t \ge 1$, or to $L_{\max}^*$ at $1/t$ if $t < 1$); for $n \in \{5, 6, 7, 8\}$, this contradicts Theorem 3.

Therefore every global maximizer $L_{\max}$ of $\Theta_{\cdot}(t)$ over $\mathcal{S}_n$ lies on the boundary $\partial \mathcal{S}_n$. By `arXiv:1611.05979v6`, Proposition 2.5(iv), there exists a primitive sublattice $L' \subset L_{\max}$ of rank $d \in \{1, \dots, n-1\}$ such that both $L'$ and the quotient lattice $L_{\max}/L'$ are stable lattices of ranks $d < n$ and $n - d < n$, respectively. By `arXiv:1611.05979v6`, Lemma 2.3,
$$\Theta_{L_{\max}}(t) \le \Theta_{L'}(t) \cdot \Theta_{L_{\max}/L'}(t),$$
with equality if and only if $L_{\max} = L' \oplus (L_{\max}/L')$ (orthogonal direct sum). Applying the induction hypothesis to $L' \in \mathcal{S}_d$ and $L_{\max}/L' \in \mathcal{S}_{n-d}$ yields
$$\Theta_{L_{\max}}(t) \le \Theta_{\mathbb{Z}^d}(t) \cdot \Theta_{\mathbb{Z}^{n-d}}(t) = \Theta_{\mathbb{Z}^n}(t).$$
Since $\mathbb{Z}^n \in \mathcal{S}_n$, this proves $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ for all $L \in \mathcal{S}_n$. Moreover, if $L \in \mathcal{S}_n$ satisfies $\Theta_L(t) = \Theta_{\mathbb{Z}^n}(t)$, then $L$ is itself a global maximizer over $\mathcal{S}_n$, so by the argument above $L \in \partial \mathcal{S}_n$, both inequalities above must be equalities, and hence $L = L' \oplus (L/L')$ with $L' \cong \mathbb{Z}^d$ and $L/L' \cong \mathbb{Z}^{n-d}$, giving $L \cong \mathbb{Z}^n$.

**Step 2 (Weakly stable lattices).** Now let $L \subset \mathbb{R}^n$ ($n \le 8$) be any full-rank lattice with $\det(L') \ge 1$ for every sublattice $L' \subseteq L$. If $\det(L) = 1$, then $L$ is already stable and Step 1 applies directly. Otherwise $\det(L) > 1$: by `arXiv:2201.05201v3`, Proposition 2.2 Item 4 (alternatively, via the canonical filtration in `arXiv:1611.05979v6`, Proof of Theorem 1.6), there exists a contracting linear transformation $A$ ($\|Ax\| \le \|x\|$ for all $x \in \mathbb{R}^n$) such that $AL$ is stable (hence $\det(AL) = 1 > 0$, so $A$ is invertible and $y \mapsto Ay$ is a bijection $L \to AL$) and there exists $y \in L$ with $\|Ay\| < \|y\|$. Since $e^{-\pi t \|y\|^2}$ is strictly decreasing in $\|y\|$,
$$\Theta_L(t) < \Theta_{AL}(t) \le \Theta_{\mathbb{Z}^n}(t).$$
Thus equality holds if and only if $\det(L) = 1$ and $L \cong \mathbb{Z}^n$. $\square$

---

## 5. Exact Verification

All scripts use **only the Python standard library** (`json`, `fractions`, `math`, `os`) and perform exact rational arithmetic over $\mathbb{Q}$. Every verifier contains explicit assertions. `verify_sturm_n5_n8.py` and `verify_sos_n5_n8.py` also run negative self-tests on every run: corrupted tree splits (inconsistent child box, split point outside the parent), perturbed Laguerre coefficients, corrupted leaf weights (negative, zero, inflated $\lambda_{\mathrm{iso}}$) and, in the SOS verifier, corrupted SOS witnesses and a common factor in the $B$-terms must each trigger `AssertionError`. `verify_sturm.py` has only a root-detection test for its Sturm routine, and `verify_sos.py` only a coefficient-perturbation test; the interval certificates of Theorem 2 are otherwise not mutation-tested by the verifiers themselves.

**Limited independence.** Both pairs of verifiers were written by the author and share the tree logic, the leaf gap formula of Section 4.2 and the box-level reductions. They differ in the positivity method (Sturm sequences versus SOS identities), in the Laguerre construction (recurrence versus closed form with ODE check), and in the bounds on $\pi$ and $e^{-x}$. The step from Proposition 3.4 and (10) to the verifiers' gap inequality is checked on paper only, in Sections 3 and 4.2.

### Verification archive files

- `certificates_n5_n8.json` (522,720 bytes): Exact rational binary-partition trees, weights, Laguerre coefficients, and explicit rational SOS decompositions for $n \in \{5, 6, 7, 8\}$ (Theorem 1 and Theorem 3).
- `verify_sturm_n5_n8.py`: Exact verifier #1 (Machin $\pi$ bound, $1/E_{\mathrm{hi}}(x)$ bound for $e^{-x}$, 3-term Laguerre recurrence, exact square-free Sturm's theorem over $\mathbb{Q}$).
- `verify_sos_n5_n8.py`: Exact verifier #2 (Euler $\pi$ bound, direct alternating Taylor bound for $e^{-x}$, closed-form binomial Laguerre + Laguerre ODE verification, pure algebraic exact SOS polynomial equality over $\mathbb{Q}$ with $\gcd(B\text{-terms}) = 1$ certifying strict positivity on $[a, \infty)$).
- `certificates_n5_n6.json` (243,394 bytes), `verify_sturm.py`, `verify_sos.py`: Dedicated pure-$\Delta_X$ certificates and two exact verifiers for Theorem 2 ($n = 5, 6$ global subharmonicity).
- `generate_certificates_n5_n8.py` and `generate_certificates.py`: Certificate-generation scripts (use a NumPy/SciPy LP solver to discover candidate coefficients, then rationalize; not part of the trusted verification base).
- `referee/independent_check.py`: an additional checker that imports nothing from the verifiers above (requires NumPy and SciPy). It uses Störmer's formula for a lower bound on $\pi$, a repeated-squaring Taylor bound for $e^{-x}$, Rodrigues' formula for the Laguerre polynomials, and a Bernstein-basis positivity test in place of Sturm sequences and SOS witnesses; it also checks Lemma 3.3 numerically, the $n = 5$ polynomials of Section 4.3, concrete lattices, and mutations of the four verifiers. It shares with the verifiers the certificate JSON files and the box-level inequalities of Section 4.2.
- `logs/`: recorded output of the commands below.

### Exact verification commands, hardware, and measured output

Tested on **Apple M5 Max**, **Python 3.9.6** (single thread), from the certificate archive directory:

```bash
python3 verify_sturm_n5_n8.py
python3 verify_sos_n5_n8.py
python3 verify_sturm.py
python3 verify_sos.py
python3 referee/independent_check.py   # needs NumPy and SciPy
```

Measured outputs and wall-clock runtimes:

- `verify_sturm_n5_n8.py` (**0.19 s**): `Proved pi > 3.1415926535 (Machin exact bound).` Verified $n=5$ (1 leaf, min gap `+0.088449`), $n=6$ (2 leaves, min gap `+0.326022`), $n=7$ (5 leaves, min gap `+0.058486`), $n=8$ (31 leaves, min gap `+0.030516`). `ALL ASSERTIONS PASSED.`
- `verify_sos_n5_n8.py` (**0.28 s**): `Proved pi > 3.1415926535 (Euler exact bound).` Verified exact SOS polynomial identities with $\gcd(B\text{-terms}) = 1$ over $\mathbb{Q}$ for all 39 leaves across $n=5,6,7,8$. `ALL ASSERTIONS PASSED.`
- `verify_sturm.py` (**0.19 s**) & `verify_sos.py` (**0.14 s**): `Proved pi > 3.1415926535`. Verified pure-$\Delta_X$ certificates for $n=5$ (1 interval covering $[1, 175/157]$) and $n=6$ (12 intervals covering $[1, 5093/4000]$). `ALL ASSERTIONS PASSED.`
- `referee/independent_check.py` (**about 8.5 s**, Python 3.9.6 with NumPy 2.0.2 and SciPy 1.13.1): Lemma 3.3 numerical check, the $n=5$ polynomials of Section 4.3, all 39 + 13 certificates by Bernstein-basis positivity, concrete lattices ($\mathbb{Z}^5,\dots,\mathbb{Z}^8$, $D_5$, $D_8$, $E_8$) and the mutation tests; final line `ALL INDEPENDENT REFEREE CHECKS PASSED.`

### What the verifiers check and what they do not check

- **Checked by the verifiers:** Exact rational lower bounds on $\pi$ and $e^{-x}$; exact rational square-root bounds for odd $n \in \{5, 7\}$; exact binary-tree coverage of $\Omega_n$; exact Laguerre polynomial construction (and ODE identity in Verifier #2); strict positivity of $F_p$ on $[U_1, \infty)$ and $F_d$ on $[V_{\min}, \infty)$ via two exact algebraic methods (square-free Sturm sequences, and explicit rational SOS identities with $\gcd(B\text{-terms}) = 1$ and positive leading coefficient); strict positivity of the exact rational lower bound on (10) for every leaf; and the negative self-tests described above.
- **Not checked by the verifiers (proved on paper in Sections 3–4):** Poisson summation, term-by-term differentiation (Lemma 3.1), the matrix identity (8) and directional second variation (Lemma 3.2), the Laguerre Fourier eigenfunction identity (Lemma 3.3), monotonicity of $x^2 e^{-x}$, and the compactness/boundary-splitting induction (Section 4.6, relying on `arXiv:1611.05979v6` Lemma 2.3 and Proposition 2.5 and `arXiv:2201.05201v3` Proposition 2.2).

---

## 6. Scope and Limits

- **Scope:** Theorem 1 holds unconditionally for all $n \in \{1, \dots, 8\}$, all weakly stable lattices $L \subset \mathbb{R}^n$, and all $t > 0$. Theorem 2 holds unconditionally for $n \in \{5, 6\}$, all unit-covolume lattices with $\lambda_1(L) \ge 1$ and $\lambda_1(L^*) \ge 1$, and all $t > 0$.
- **Relation to the companion record and limits of the univariate method ($n \ge 9$):** The companion record (same author, doi:10.5281/zenodo.24885570) proves the inequality for weakly stable lattices for all $n \le 12$ by a different method, so $n \ge 9$ is not out of reach in general; it is out of reach only for the univariate certificates of this paper. In an exploratory floating-point linear-programming test (not a proof), the univariate combination of $\Delta_X$, $g_{A_{v_1}}''(0)$ and $g_{A_{w_1}}^{*\prime\prime}(0)$ at $n = 9$, after dropping the nonnegative off-axis square, gave a slightly negative optimum ($-0.034$ at $K = 19$ near $t = 1.183$, $a = 1.173$, $b = 1.0$). The present paper is a lighter independent route for $n \le 8$ and is not a stronger result than the companion record.
- **Not formalized in a proof assistant:** The paper proofs in Sections 3–4 have not been machine-checked in Lean 4 or Coq; they rest on the author's derivations and on review by readers.

---

## 7. AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

## References

1. O. Regev and N. Stephens-Davidowitz, *A Reverse Minkowski Theorem*, `arXiv:1611.05979v6` (2022); published in *Annals of Mathematics* 199 (2024), no. 1, 1–49, doi:10.4007/annals.2024.199.1.1.
2. Y. Eisenberg, O. Regev, and N. Stephens-Davidowitz, *A Tight Reverse Minkowski Inequality for the Epstein Zeta Function*, `arXiv:2201.05201v3` (2022); published in *Proc. Amer. Math. Soc.* (2022), doi:10.1090/proc/16306.
3. A. Heimendahl, A. Marafioti, A. Thiemeyer, F. Vallentin, and M. C. Zimmermann, *Critical even unimodular lattices in the Gaussian core model*, `arXiv:2105.07868v2` (2022); published in *Int. Math. Res. Not. IMRN* 2023, no. 6, 5352–5396, doi:10.1093/imrn/rnac164.
4. S. D. Kominers, *Saturation and No-Go Theorems for Scalar Poisson Certificates of Gaussian Mass Maximality*, `arXiv:2605.26803v1` (2026).
5. S. D. Kominers, *A Sharp Reverse Minkowski Inequality for the Gaussian Mass of Integral Unimodular Lattices Through Rank 32*, `arXiv:2606.01347v1` (2026).
6. E. Uygun, *Closing the Rank-(33-44) Boundary for the Gaussian Mass of Integral Unimodular Lattices* (unreviewed preprint compendium), doi:10.5281/zenodo.24602692 (2026).

7. A. R. Pullagurla, *Sharp reverse Minkowski inequality for the Gaussian mass of weakly stable lattices in dimensions n ≤ 12 (computer-assisted)*, companion record, same author, doi:10.5281/zenodo.24885570 (2026).