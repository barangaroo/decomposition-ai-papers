---
title: "Leake–Ryder conjectures on finite free convolutions: Horn triples are necessary exactly up to degree three, multiaffine inclusion exactly up to two variables"
subtitle: "Conjecture 2.4 holds in degrees 1-3 and fails in every degree from 4 on; Conjecture 3.5 for multiaffine polynomials holds in one and two variables and fails from three on (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "29 December 2026 · doi:10.5281/zenodo.25729995 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,mathrsfs,booktabs,graphicx,xurl,etoolbox,microtype,float,fvextra}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \hfuzz=1pt
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
  - \DeclareMathOperator{\Ab}{Ab}
---

## Abstract {-}

We determine the exact degree and dimension regimes in which two conjectures of Leake and Ryder (*On the Further Structure of the Finite Free Convolutions*, `arXiv:1811.06382v1`, 2018) hold. First, for the univariate finite free additive convolution $(p \boxplus^n q)(t) = \frac{1}{n!} \sum_{k=0}^n D^k p(t)\, D^{n-k} q(0)$ on real-rooted polynomials of exact degree $n$, Conjecture 2.4 of Leake and Ryder asserts that if $(I, L, J, K)$ is a valid $4$-tuple—meaning $\sum_{i \in I} \lambda_i(p \boxplus^n q \boxplus^n r) + \sum_{l \in L} \lambda_l(r) \le \sum_{j \in J} \lambda_j(p \boxplus^n r) + \sum_{k \in K} \lambda_k(q \boxplus^n r)$ for all degree-$n$ real-rooted $p, q, r$—then $(I, J, K)$ is a Horn's triple for $n \times n$ Hermitian matrices. We prove that Conjecture 2.4 holds if and only if $n \in \{1, 2, 3\}$ (Theorem 1): for every integer $n \ge 4$, $(I, L, J, K) = (\{n - 1, n\}, \{n - 1, n\}, \{1, 3\}, \{n - 1, n\})$ is a valid $4$-tuple in degree $n$, whereas $(\{n - 1, n\}, \{1, 3\}, \{n - 1, n\})$ fails for $n \times n$ diagonal Hermitian matrices. The validity of this 4-tuple follows in a few lines from the majorization corollary of Leake and Ryder [LR18, Corollary 1.8] (Remark 1 in Section 3.3); we also give a second proof by interlacing root reduction to a quartic operator kernel $q_n(y) = y^2 u_n(y)$ with $u_n(y) = y^2 + \frac{8}{n} y + \frac{12}{n(n-1)}$, whose discriminant $\frac{16(n-4)}{n^2(n-1)}$ turns nonnegative at $n = 4$, combined with an exact factorization of Euler's resolvent cubic at $n = 4$, which shows $-12 Q_3(z_*^2) \ge 0$ on the orthant $u, v, w \ge 0$, and Lidskii's eigenvalue inequality. The new content of Theorem 1 is the observation that this valid 4-tuple is not a Horn triple. Second, for the multivariate additive convolution $\boxplus^\gamma$ on real-stable multiaffine polynomials ($\gamma = (1^n)$) and the convex set $\operatorname{Ab}(p)$ of points above the roots of $p$, we prove that the Minkowski-sum submodularity inclusion $\operatorname{Ab}(p \boxplus^{(1^n)} q \boxplus^{(1^n)} r) + \operatorname{Ab}(r) \supseteq \operatorname{Ab}(p \boxplus^{(1^n)} r) + \operatorname{Ab}(q \boxplus^{(1^n)} r)$ (Conjecture 3.5 of Leake and Ryder restricted to $\gamma = (1^n)$) holds if and only if $n \in \{1, 2\}$ (Theorem 2): for $n = 2$ it follows from exact additivity of the centered hyperbola discriminant under $\boxplus^{(1, 1)}$ and Cauchy–Schwarz, whereas for every $n \ge 3$ (comparing at $n = 3$ with an earlier DataCite metadata record of He [He26a] that used irrational witness points and coordinate-sum gap $> 1/5250$) we construct explicit rational real-stable polynomials of full multi-degree $(1^n)$ and a rational point $a + b$ of the right-hand Minkowski sum that the functional $\langle w, \cdot \rangle$ with $w = (1, 4, 1, 0, \dots, 0)$ separates from the left-hand sum, via exact weighted polynomial certificates (gap $1/10$). Two independent Python verifiers using only exact rational arithmetic (`int` and `fractions.Fraction`) check the polynomial identities and certificates used in the proofs, Sturm root isolations on finite examples, all $4$-tuples for $n \le 3$, and $17$ mutation predicates.

---

## 1. Introduction and Prior Work

Marcus, Spielman, and Srivastava proved the Kadison–Singer conjecture with interlacing families [MSS15] and studied the finite free additive convolution [MSS22] (also studied by Walsh [Wal22]) of univariate polynomials $p, q \in \mathbb{R}^n[t]$ of degree at most $n$:
$$(p \boxplus^n q)(t) \;:=\; \frac{1}{n!} \sum_{k=0}^n D^k p(t)\, D^{n-k} q(0), \qquad D := \frac{d}{dt}. \tag{1}$$
When $p$ and $q$ are real-rooted of exact degree $n$, $p \boxplus^n q$ is real-rooted of degree $n$; writing $\lambda(p) = (\lambda_1(p), \dots, \lambda_n(p))$ for the roots of $p$ in non-increasing order counting multiplicities, Marcus, Spielman, and Srivastava proved that for every $\alpha > 0$ and $U_\alpha := 1 - \alpha D$,
$$\lambda_1\big(U_\alpha(p \boxplus^n q)\big) + n\alpha \;\le\; \lambda_1(U_\alpha p) + \lambda_1(U_\alpha q) \tag{2}$$
([MSS22, Theorem 1.11, pp. 7–8; Theorem 1.12 in the journal version], proved as [MSS22, Theorem 4.3, p. 22] and cited as [LR18, Theorem 1.9]). Viewing $U_\alpha p = p \boxplus^n (t^n - n\alpha t^{n-1})$, Leake and Ryder [LR18, Theorem 1.10] generalized (2) from $t^n - n\alpha t^{n-1}$ to an arbitrary real-rooted degree-$n$ polynomial $r$, establishing submodularity of the largest root:
$$\lambda_1(p \boxplus^n q \boxplus^n r) + \lambda_1(r) \;\le\; \lambda_1(p \boxplus^n r) + \lambda_1(q \boxplus^n r). \tag{3}$$

To investigate interior-root and multivariate analogues of (3), Leake and Ryder [LR18] introduced two frameworks and posed several open conjectures.

### 1.1 Univariate 4-Tuples and Horn's Triples (Conjecture 2.4 of [LR18])

For $n \in \mathbb{N} = \{1, 2, \dots\}$ and index subsets $I, J, K \subseteq [n] := \{1, \dots, n\}$, Leake and Ryder [LR18, Definition 2.1, p. 6] call $(I, J, K)$ a *Horn's triple* if for all $n \times n$ Hermitian matrices $A, B$,
$$\sum_{i \in I} \lambda_i(A + B) \;\le\; \sum_{j \in J} \lambda_j(A) + \sum_{k \in K} \lambda_k(B), \tag{4}$$
where $\lambda_1(X) \ge \cdots \ge \lambda_n(X)$ denote the eigenvalues of $X$. Using the hyperbolicity of $(x, a_1, \dots, a_n, b_1, \dots, b_n) \mapsto \big(\prod_{k=1}^n (x - a_k)\big) \boxplus^n \big(\prod_{k=1}^n (x - b_k)\big)$ with respect to $e = (1, 0, \dots, 0)$ [LR18, Theorem 1.5, Proposition 1.6, and Corollary 1.7, pp. 3–4], every Horn's triple $(I, J, K)$ also satisfies
$$\sum_{i \in I} \lambda_i(p \boxplus^n q) \;\le\; \sum_{j \in J} \lambda_j(p) + \sum_{k \in K} \lambda_k(q) \tag{5}$$
for all real-rooted polynomials $p, q$ of exact degree $n$.

For four subsets $I, L, J, K \subseteq [n]$, Leake and Ryder [LR18, Definition 2.2, p. 6] call $(I, L, J, K)$ a *valid $4$-tuple* (in degree $n$) if for all real-rooted polynomials $p, q, r \in \mathbb{R}[x]$ of degree $n$,
$$\sum_{i \in I} \lambda_i(p \boxplus^n q \boxplus^n r) + \sum_{l \in L} \lambda_l(r) \;\le\; \sum_{j \in J} \lambda_j(p \boxplus^n r) + \sum_{k \in K} \lambda_k(q \boxplus^n r). \tag{6}$$
In Section 2 (pp. 6–7), Leake and Ryder [LR18] state Conjecture 2.3 (that $(I, I, J, K)$ is a valid $4$-tuple whenever $(I, J, K)$ is a Horn's triple) and then ask for the converse restriction on $(I, J, K)$, stating Conjecture 2.4 verbatim as follows:

> *Conjecture 2.4 of [LR18, p. 7].* Let $p, q, r \in \mathbb{R}[x]$ be real-rooted and of degree exactly $n$, and let $(I, L, J, K)$ be a valid $4$-tuple. Then $(I, J, K)$ is a Horn's triple.

Setting $r(x) = x^n$ in (6)—the identity element of $\boxplus^n$, whose roots are all $0$—shows that every valid $4$-tuple $(I, L, J, K)$ satisfies the two-polynomial inequality (5). Consequently, Conjecture 2.4 would follow if the two-polynomial root inequalities (5) valid for $\boxplus^n$ coincided with Horn's inequalities (4) for $n \times n$ Hermitian matrices, and any valid $4$-tuple violating Conjecture 2.4 must in particular exhibit a non-Horn triple $(I, J, K)$ for which (5) holds across all real-rooted degree-$n$ polynomials.

### 1.2 Multivariate Real-Stable Convolutions and Points Above the Roots (Conjecture 3.5 of [LR18])

Let $\mathcal{H}_+ := \{z \in \mathbb{C} : \operatorname{Im}(z) > 0\}$ denote the open upper half-plane. A polynomial $p \in \mathbb{R}[x_1, \dots, x_n]$ is *real stable* if $p(z_1, \dots, z_n) \ne 0$ whenever $(z_1, \dots, z_n) \in \mathcal{H}_+^n$ (by convention, the zero polynomial $p \equiv 0$ is also included in $\operatorname{Ab}$ conventions below; following [LR18, Section 3, p. 7], non-vanishing on $\mathcal{H}_+^n$ defines real-stable nonzero polynomials). For a multi-degree vector $\gamma = (\gamma_1, \dots, \gamma_n) \in \mathbb{Z}_{\ge 0}^n$, let $\mathbb{R}^\gamma[x_1, \dots, x_n]$ denote the space of real polynomials of degree at most $\gamma_i$ in $x_i$ for each $i \in [n]$.

In Section 3 (pp. 7–8), Leake and Ryder [LR18, Definitions 3.1 and 3.3] define the set of *points above the roots* of a real-stable $p \in \mathbb{R}^\gamma[x_1, \dots, x_n]$ by
$$\operatorname{Ab}(p) \;:=\; \big\{a \in \mathbb{R}^n : p(a + y) \ne 0 \text{ for all } y \in \mathbb{R}_{++}^n\big\} \quad (p \not\equiv 0), \qquad \operatorname{Ab}(0) \;:=\; \mathbb{R}^n, \tag{7}$$
where $\mathbb{R}_{++}^n := (0, \infty)^n$, and define the multivariate additive convolution on $\mathbb{R}^\gamma[x_1, \dots, x_n]$ by
$$(p \boxplus^\gamma q)(x) \;:=\; \sum_{0 \le \mu \le \gamma} \partial_x^\mu p(x) \cdot \partial_x^{\gamma - \mu} q(0), \tag{8}$$
where $\mu = (\mu_1, \dots, \mu_n) \in \mathbb{Z}_{\ge 0}^n$, $0 \le \mu \le \gamma$ means $0 \le \mu_i \le \gamma_i$ for all $i$, and $\partial_x^\mu := \partial_{x_1}^{\mu_1} \cdots \partial_{x_n}^{\mu_n}$. By [LR18, Propositions 3.2 and 3.4, pp. 7–8], $\operatorname{Ab}(p)$ is closed and convex, $\boxplus^\gamma$ is symmetric, shift-invariant in the sense $(p(\cdot + a) \boxplus^\gamma q)(x) = (p \boxplus^\gamma q)(x + a)$, and maps real-stable polynomials to real-stable polynomials or to zero, and satisfies the Minkowski-sum triangle inclusion $\operatorname{Ab}(p \boxplus^\gamma q) \supseteq \operatorname{Ab}(p) + \operatorname{Ab}(q)$. Combining (3) with this triangle inclusion, Leake and Ryder state Conjecture 3.5 verbatim as follows:

> *Conjecture 3.5 of [LR18, p. 8].* Let $p, q, r \in \mathbb{R}^\gamma[x_1, \dots, x_n]$ be real stable. Then:
> $$\operatorname{Ab}(p \boxplus^\gamma q \boxplus^\gamma r) + \operatorname{Ab}(r) \;\supseteq\; \operatorname{Ab}(p \boxplus^\gamma r) + \operatorname{Ab}(q \boxplus^\gamma r). \tag{9}$$

In Section 3.1 (pp. 9–10), Leake and Ryder stated a more refined two-polynomial potential conjecture, motivated by optimal paving bounds, in the multiaffine regime $\gamma = (1^n) := (1, \dots, 1)$ [LR18, Conjectures 3.7 and 3.8] and showed that it fails at $n = 3$ [LR18, Counterexample 3.10], while leaving Conjecture 3.5 open. The multiaffine case $\gamma = (1^n)$ is the setting of [LR18, Section 3.1]. The operation $\boxplus^\gamma$ is also associative, which [LR18] use implicitly when writing $p \boxplus^\gamma q \boxplus^\gamma r$: writing $q^*(D) := \sum_{\mu \le \gamma} \partial_x^{\gamma - \mu} q(0)\, D^\mu$, (8) reads $p \boxplus^\gamma q = q^*(\partial_x) p$, and expanding both sides shows $(q \boxplus^\gamma r)^*(\partial_x) = q^*(\partial_x)\, r^*(\partial_x)$ on polynomials of degree at most $\gamma$ (terms $D^\mu$ with $\mu \not\le \gamma$ annihilate them), so $(p \boxplus^\gamma q) \boxplus^\gamma r = p \boxplus^\gamma (q \boxplus^\gamma r)$; the same argument with $\gamma = n$ gives associativity of $\boxplus^n$.

### 1.3 Summary of Prior Work and Comparison

Table 1 places Theorems 1 and 2 alongside the established results in [MSS22], [LR18], and [He26a].

| Source | Setting and hypotheses | Statement or status |
|---|---|---|
| Marcus–Spielman–Srivastava [MSS22, Thm. 1.11] (`arXiv:1504.00350v2`) | Univariate real-rooted $p, q$ of degree $n$, $r(t) = t^n - n\alpha t^{n-1}$ ($\alpha > 0$) | $\lambda_1(p \boxplus^n q \boxplus^n r) + \lambda_1(r) \le \lambda_1(p \boxplus^n r) + \lambda_1(q \boxplus^n r)$ |
| Leake–Ryder [LR18, Thm. 1.5, Prop. 1.6, & Cor. 1.7] (`arXiv:1811.06382v1`) | Univariate real-rooted $p, q$ of degree $n$; any Horn's triple $(I, J, K)$ | $\sum_{i \in I} \lambda_i(p \boxplus^n q) \le \sum_{j \in J} \lambda_j(p) + \sum_{k \in K} \lambda_k(q)$ |
| Leake–Ryder [LR18, Thm. 1.10] (`arXiv:1811.06382v1`) | Univariate real-rooted $p, q, r$ of degree $n$ ($I = L = J = K = \{1\}$) | Valid $4$-tuple $(\{1\}, \{1\}, \{1\}, \{1\})$ holds for all $n \ge 1$ |
| Leake–Ryder [LR18, Prop. 3.4(6)] (`arXiv:1811.06382v1`) | Multivariate real-stable $p, q \in \mathbb{R}^\gamma[x_1, \dots, x_n]$ | $\operatorname{Ab}(p \boxplus^\gamma q) \supseteq \operatorname{Ab}(p) + \operatorname{Ab}(q)$ |
| Leake–Ryder [LR18, Counterexample 3.10] (`arXiv:1811.06382v1`) | Multiaffine real-stable $p = q \in \mathbb{R}^{(1,1,1)}[x_1, x_2, x_3]$ | Refutes the refined two-polynomial potential Conjectures 3.7–3.8 at $n = 3$ |
| He [He26a] (DataCite abstract, 2026-12-05; Zenodo HTTP 410 Gone) | Multiaffine real-stable $p, q, r \in \mathbb{R}^{(1,1,1)}[x_1, x_2, x_3]$ ($n = 3$) | Refutes Conjecture 3.5 at $n = 3$ via $p = z(xy - \frac{1}{2})$, $q = y(xz - \frac{1}{2})$, $r = xyz - x - y - z - 2$, irrational witness $X_*$, and coordinate-sum gap $> 1/5250$ |
| **This paper, Theorem 1** | Univariate real-rooted $p, q, r$ of exact degree $n \ge 1$ (Conjecture 2.4 of [LR18]) | **Holds iff $n \in \{1, 2, 3\}$**; refuted for every $n \ge 4$ by valid non-Horn $4$-tuple $(\{n-1, n\}, \{n-1, n\}, \{1, 3\}, \{n-1, n\})$ |
| **This paper, Theorem 2** | Multiaffine real-stable $p, q, r \in \mathbb{R}^{(1^n)}[x_1, \dots, x_n]$ (Conjecture 3.5 of [LR18] for $\gamma = (1^n)$) | **Holds iff $n \in \{1, 2\}$** (proves $\gamma = (1, 1)$); refuted for every $n \ge 3$ by rational full-degree $(1^n)$ triples and rational weighted-certificate separation (gap $1/10$, vs. $> 1/5250$ at $n = 3$ in [He26a]) |

*Table 1.* Theorems 1 and 2 compared with earlier results on the finite free convolutions.

**Literature search statement.** We found no earlier proof or counterexample for Conjecture 2.4 of Leake and Ryder [LR18] (Theorem 1), and no earlier proof of the bivariate case $\gamma = (1, 1)$ or extension to dimensions $n \ge 4$ for Conjecture 3.5 (searched arXiv, OpenAlex, Semantic Scholar, Crossref, TheoremSearch, zbMATH Open, Zenodo, DataCite, Palomar, Hexagon, and public GitHub repositories/trackers including `PerAlexandersson/RealRooted`, `lefttosolve2/open-math-agents`, and `google-deepmind/formal-conjectures` on 2026-12-29); this is not a claim of priority. For Conjecture 3.5 at $n = 3$ and $\gamma = (1, 1, 1)$, DataCite indexes an earlier metadata record by He [He26a] (registered 2026-12-05, doi:10.5281/zenodo.24859650; the Zenodo landing page returns HTTP 410 Gone, so only the public DataCite abstract is accessible). In that abstract, He combines the determinant polynomial $r(x, y, z) = xyz - x - y - z - 2$ with $p(x, y, z) = z(xy - \frac{1}{2})$ and $q(x, y, z) = y(xz - \frac{1}{2})$, chooses $d = \frac{35}{18}$ and irrational $a = \frac{1}{d} + \sqrt{(1 + \frac{1}{d})^2 + \frac{1}{2}}$, and separates $X_* = (2a, a + d, a + d)$ along $T(x, y, z) = x + y + z$ via positive-semidefinite matrix loadings with margin $> \frac{1}{5250}$. Compared with [He26a], Theorem 2 establishes the positive bivariate theorem for $\gamma = (1, 1)$ across all full-degree and degree-deficient cases (Lemma 4), provides at $n = 3$ purely rational points on the boundaries of $\operatorname{Ab}(p \boxplus r)$ and $\operatorname{Ab}(q \boxplus r)$ $a = (\frac{8}{3}, \frac{19}{12}, \frac{21}{4})$ and $b = (\frac{21}{4}, \frac{19}{12}, \frac{8}{3}) \in \mathbb{Q}^3$ for $p = x_1(x_2 x_3 - 4)$ and $q = x_3(x_1 x_2 - 4)$ whose sum $a + b$ is separated from $\operatorname{Ab}(p \boxplus q \boxplus r) + \operatorname{Ab}(r)$ along $w = (1, 4, 1)$ by explicit rational polynomial weighted certificate identities of gap $\frac{143}{5} - \frac{57}{2} = \frac{1}{10}$ (requiring no square roots or matrix-eigenvalue perturbation), and extends the counterexample to full multi-degree $(1^n)$ for every integer $n \ge 4$ (Lemma 5). In public Lean repositories, `PerAlexandersson/RealRooted` formalizes [LR18, Proposition 1.1, Theorems 1.9–1.10, and Corollary 4.9], and `lefttosolve2/open-math-agents` (`proofs/arxiv-1811.06382.lean`, reviewed in issue `#137725`) formalizes Leake and Ryder's own published Counterexample 3.10 to Conjecture 3.8; neither addresses Conjecture 2.4 or Conjecture 3.5.

![Exact algebraic mechanisms behind the two threshold theorems (generated directly from analytic formulas by `paper/figures/make_figure1.py`). **(a)** Quadratic factor $u_n(y) = y^2 + \frac{8}{n} y + \frac{12}{n(n-1)}$ of the degree-reduced convolution kernel $q_n(y) = y^2 u_n(y)$ in Lemma 3: at $n = 3$ (dotted orange), the discriminant $\Delta_3 = -8/9 < 0$ is negative and $(\{2, 3\}, \{1, 3\}, \{2, 3\})$ fails for $\boxplus^3$; at $n = 4$ (solid blue), $u_4(y) = (y+1)^2$ acquires a double root at $y = -1$; for all $n \ge 4$ ($n = 5$ dashed green, $n = 8$ dash-dotted purple), both roots of $u_n$ are real and lie in $[-1, 0]$, dominating $q_4(y)$ and forcing validity of $(\{n-1, n\}, \{n-1, n\}, \{1, 3\}, \{n-1, n\})$. **(b)** (Region boundaries sampled numerically for display; the separation itself is certified exactly in Lemma 5.) Symmetric slice $x_1 = x_3$ in $(x_1 + x_3, x_2)$-coordinates for Lemma 5 ($n = 3$, $\gamma = (1, 1, 1)$): the rational weighted-certificate lower bound $x_1 + 4 x_2 + x_3 \ge 143/5 = 28.6$ (dashed green) strictly separates $\operatorname{Ab}(p \boxplus q \boxplus r) + \operatorname{Ab}(r)$ (shaded blue) from the rational witness $a + b = (95/12, 19/6, 95/12) \in \operatorname{Ab}(p \boxplus r) + \operatorname{Ab}(q \boxplus r)$ on $x_1 + 4 x_2 + x_3 = 57/2 = 28.5$ (diamond, certified gap $1/10$).](figures/figure1_thresholds.pdf){fig-alt="Figure 1: the convolution kernel factor for several degrees, and the separating line in the three-variable counterexample"}

---

## 2. Main Results

Throughout Section 2 and Section 3, for any real-rooted univariate polynomial $p \in \mathbb{R}[x]$ of exact degree $n \ge 1$, $\lambda_1(p) \ge \lambda_2(p) \ge \cdots \ge \lambda_n(p)$ denote its $n$ real roots counting multiplicities. Because $(c_1 p) \boxplus^n (c_2 q) = c_1 c_2 (p \boxplus^n q)$ and scaling a nonzero polynomial by a nonzero real constant leaves its roots unchanged, a $4$-tuple $(I, L, J, K)$ is valid over all real-rooted degree-$n$ polynomials if and only if it is valid over all monic real-rooted degree-$n$ polynomials.

**Theorem 1.** *Let $n \ge 1$ be an integer. Conjecture 2.4 of Leake and Ryder [LR18, Section 2, p. 7] holds in degree $n$ if and only if $n \in \{1, 2, 3\}$:*

1. *(Degrees $1 \le n \le 3$.) If $n \in \{1, 2, 3\}$ and $(I, L, J, K)$ with $I, L, J, K \subseteq [n]$ is a valid $4$-tuple in degree $n$, then $|I| = |L| = |J| = |K|$ and $(I, J, K)$ is a Horn's triple.*
2. *(Degrees $n \ge 4$.) For every integer $n \ge 4$, the $4$-tuple*
   $$(I_n, L_n, J_n, K_n) \;:=\; \big(\{n - 1, n\},\; \{n - 1, n\},\; \{1, 3\},\; \{n - 1, n\}\big) \tag{10}$$
   *is a valid $4$-tuple in degree $n$, and in particular every pair of real-rooted degree-$n$ polynomials $f, g \in \mathbb{R}[x]$ satisfies*
   $$\lambda_{n - 1}(f \boxplus^n g) + \lambda_n(f \boxplus^n g) \;\le\; \lambda_1(f) + \lambda_3(f) + \lambda_{n - 1}(g) + \lambda_n(g), \tag{11}$$
   *whereas $(I_n, J_n, K_n) = (\{n - 1, n\}, \{1, 3\}, \{n - 1, n\})$ is not a Horn's triple.*

For our second theorem, recall from (7)–(8) that for $\gamma = (1^n) = (1, \dots, 1) \in \mathbb{Z}_{\ge 0}^n$, $\mathbb{R}^{(1^n)}[x_1, \dots, x_n]$ is the space of multiaffine polynomials (degree at most $1$ in each variable $x_i$). We say $p \in \mathbb{R}^{(1^n)}[x_1, \dots, x_n]$ has *full multi-degree $(1^n)$* if its top coefficient $[x_1 \cdots x_n]\, p$ is nonzero.

**Theorem 2.** *Let $n \ge 1$ be an integer and let $\gamma = (1^n) \in \mathbb{Z}_{\ge 0}^n$. The multivariate submodularity inclusion (9) of Leake and Ryder [LR18, Conjecture 3.5, p. 8] holds for all real-stable polynomials $p, q, r \in \mathbb{R}^{(1^n)}[x_1, \dots, x_n]$ if and only if $n \in \{1, 2\}$:*

1. *(Dimensions $n \in \{1, 2\}$.) For $n = 1$ ($\gamma = (1)$) and $n = 2$ ($\gamma = (1, 1)$), inclusion (9) holds for all real-stable $p, q, r \in \mathbb{R}^\gamma[x_1, \dots, x_n]$ (including all degree-deficient cases).*
2. *(Dimensions $n \ge 3$.) For every integer $n \ge 3$, there exist real-stable polynomials $p, q, r \in \mathbb{Q}^{(1^n)}[x_1, \dots, x_n]$ of full multi-degree $(1^n)$ such that*
   $$\operatorname{Ab}(p \boxplus^{(1^n)} q \boxplus^{(1^n)} r) + \operatorname{Ab}(r) \;\not\supseteq\; \operatorname{Ab}(p \boxplus^{(1^n)} r) + \operatorname{Ab}(q \boxplus^{(1^n)} r). \tag{12}$$

### Proof Map

The proofs of Theorems 1 and 2 split into five self-contained lemmas:

| Statement | Role in proof | Verified by |
|---|---|---|
| **Lemma 1** (§3.1) | Proves $|I| = |L| = |J| = |K|$, reduction at $r(x) = x^n$, and explicit rational polynomial refutations of all non-Horn triples for $n \in \{1, 2, 3\} \implies$ **Theorem 1(1)** | Paper + `micro_test.py --base` |
| **Lemma 2** (§3.2) | Proves the quartic root-sum bound $\lambda_1(\tilde{H}_4) + \lambda_2(\tilde{H}_4) \ge \beta_1 + \beta_2 - 1$ via the exact Euler resolvent identity $-12 Q_3(z_*^2) = (u+2v+w)^2(2uv+uw+2v^2+2vw) \ge 0$ | Paper + `micro_test.py` + `verify_independent.py` |
| **Lemma 3** (§3.3) | Lifts Lemma 2 to all degrees $n \ge 4$ via interlacing root-monotonicity and kernel domination $q_n \ge_{\mathrm{roots}} q_4$, then chains with Lidskii's inequality $\implies$ **Theorem 1(2)** | Paper + `micro_test.py` + `verify_independent.py` |
| **Lemma 4** (§4.1) | Proves additivity of centered parameters $(u_f, v_f, D_f)$ under $\boxplus^{(1,1)}$, Cauchy–Schwarz Minkowski sum formula, and all degree-drop cases $\implies$ **Theorem 2(1)** | Paper + `micro_test.py --base` |
| **Lemma 5** (§4.2) | Certifies real-stability, rational points $a, b$, rational weighted-certificate Hahn–Banach separation at $n = 3$ (gap $143/5 - 57/2 = 1/10$), and monomial padding to all $n \ge 3 \implies$ **Theorem 2(2)** | Paper + `micro_test.py` + `verify_independent.py` |

---

## 3. Proof of Theorem 1 (Degree Threshold $n \le 3$ vs. $n \ge 4$ for Conjecture 2.4)

### 3.1 Degrees $1 \le n \le 3$

**Lemma 1.** *Let $n \ge 1$ and suppose $(I, L, J, K)$ with $I, L, J, K \subseteq [n]$ is a valid $4$-tuple in degree $n$. Then $|I| = |L| = |J| = |K|$, and $(I, J, K)$ satisfies the two-polynomial inequality (5) for all monic real-rooted degree-$n$ polynomials $p, q$. Moreover, when $n \in \{1, 2, 3\}$, $(I, J, K)$ is a Horn's triple.*

*Proof.* First, for any $a, b, c \in \mathbb{R}$, test (6) on $p(x) = (x - a)^n$, $q(x) = (x - b)^n$, and $r(x) = (x - c)^n$. For any $u, v \in \mathbb{R}$, direct expansion of (1) gives
$$\begin{aligned}\big((x - u)^n \boxplus^n (x - v)^n\big)(x) \;&=\; \frac{1}{n!} \sum_{k=0}^n \frac{n!}{(n - k)!}(x - u)^{n - k} \frac{n!}{k!}(-v)^k \\ &=\; \sum_{k=0}^n \binom{n}{k} (x - u)^{n - k}(-v)^k \;=\; \big(x - (u + v)\big)^n.\end{aligned}$$
Thus every root of $r$, $p \boxplus^n r$, $q \boxplus^n r$, and $p \boxplus^n q \boxplus^n r$ equals $c$, $a + c$, $b + c$, and $a + b + c$, respectively. Inequality (6) therefore yields
$$(|I| - |J|) a + (|I| - |K|) b + (|I| + |L| - |J| - |K|) c \;\le\; 0$$ for all $a, b, c \in \mathbb{R}$.
Setting $b = c = 0$ and sending $a \to \pm\infty$ forces $|I| = |J|$; setting $a = c = 0$ and sending $b \to \pm\infty$ forces $|I| = |K|$; setting $a = b = 0$ and sending $c \to \pm\infty$ forces $|I| + |L| = |J| + |K| = 2|I|$, hence $|L| = |I|$.

Next, set $r(x) = x^n$ in (6). In (1), $D^{n - k}(x^n)(0) = n! \, \delta_{k, 0}$, so $f \boxplus^n x^n = f$ for every $f \in \mathbb{R}^n[x]$, while $\lambda_l(x^n) = 0$ for all $l \in [n]$. Hence (6) reduces at $r(x) = x^n$ to (5).

Now assume $n \in \{1, 2, 3\}$ and let $m := |I| = |J| = |K| \in \{0, \dots, n\}$.

- If $m = 0$ ($I = J = K = \emptyset$), (4) is $0 \le 0$, so $(I, J, K)$ is a Horn's triple.
- If $m = n$ ($I = J = K = [n]$), $\sum_{i=1}^n \lambda_i(A + B) = \operatorname{Tr}(A + B) = \operatorname{Tr}(A) + \operatorname{Tr}(B) = \sum_{j=1}^n \lambda_j(A) + \sum_{k=1}^n \lambda_k(B)$ holds with equality for all $n \times n$ Hermitian matrices $A, B$, so $([n], [n], [n])$ is a Horn's triple. (This completes $n = 1$.)
- Suppose $m = 1$, writing $I = \{i\}$, $J = \{j\}$, $K = \{k\}$ with $i, j, k \in [n]$.
  - If $i \ge j + k - 1$, let $U \subseteq \mathbb{C}^n$ be the span of eigenvectors of $A$ for $\lambda_j(A), \dots, \lambda_n(A)$ ($\dim U = n - j + 1$) and $V \subseteq \mathbb{C}^n$ be the span of eigenvectors of $B$ for $\lambda_k(B), \dots, \lambda_n(B)$ ($\dim V = n - k + 1$). For any subspace $W$ spanned by eigenvectors of $A + B$ for $\lambda_1(A + B), \dots, \lambda_i(A + B)$ ($\dim W = i$), we have
    $$\dim(U \cap V \cap W) \;\ge\; (n - j + 1) + (n - k + 1) + i - 2n \;=\; i - (j + k - 1) + 1 \;\ge\; 1.$$
    Choosing a unit vector $\psi \in U \cap V \cap W$ gives $\lambda_i(A + B) \le \psi^*(A + B)\psi = \psi^* A \psi + \psi^* B \psi \le \lambda_j(A) + \lambda_k(B)$ (Weyl's inequality), so $(\{i\}, \{j\}, \{k\})$ is a Horn's triple.
  - Conversely, suppose $i < j + k - 1$. We exhibit degree-$n$ real-rooted polynomials $p, q$ violating (5):
    - *Subcase A ($j > i$ or $k > i$):* By commutativity $p \boxplus^n q = q \boxplus^n p$, assume without loss of generality that $j > i$. Set $p(x) = (x - 1)^i x^{n - i}$ (roots $\lambda_1(p) = \cdots = \lambda_i(p) = 1$ and $\lambda_{i+1}(p) = \cdots = \lambda_n(p) = 0$, so $\lambda_j(p) = 0$) and $q(x) = x^n$ ($\lambda_k(q) = 0$). Then $p \boxplus^n q = p$ has $\lambda_i(p \boxplus^n q) = 1 > 0 = \lambda_j(p) + \lambda_k(q)$, violating (5).
    - *Subcase B ($j \le i$, $k \le i$, and $i < j + k - 1$):* For $n = 2$, $j \le i \le 2$ and $k \le i \le 2$ with $j + k \ge i + 2$ forces $(i, j, k) = (2, 2, 2)$. Taking $p(x) = q(x) = x(x - 1) = x^2 - x$ ($\lambda_2(p) = \lambda_2(q) = 0$) gives $(p \boxplus^2 q)(x) = x^2 - 2x + \frac{1}{2}$, whose roots are $1 \pm \frac{1}{\sqrt{2}}$, so $\lambda_2(p \boxplus^2 q) = 1 - \frac{1}{\sqrt{2}} > 0 = \lambda_2(p) + \lambda_2(q)$, violating (5).
      For $n = 3$, $j \le i \le 3$ and $k \le i \le 3$ with $j + k \ge i + 2$ yields four triples: $(2, 2, 2)$, $(3, 2, 3)$, $(3, 3, 2)$, and $(3, 3, 3)$.
      - For $(2, 2, 2)$ in degree $3$, take $p(x) = q(x) = x^2(x - 3) = x^3 - 3x^2$ ($\lambda_2(p) = \lambda_2(q) = 0$). By (1), $(p \boxplus^3 q)(x) = x^3 - 6x^2 + 6x = x(x^2 - 6x + 6)$, whose roots are $3 + \sqrt{3}$, $3 - \sqrt{3}$, and $0$; thus $\lambda_2(p \boxplus^3 q) = 3 - \sqrt{3} > 0 = \lambda_2(p) + \lambda_2(q)$.
      - For $(3, 2, 3)$, $(3, 3, 2)$, and $(3, 3, 3)$ in degree $3$, take $p(x) = x^2(x - 3) = x^3 - 3x^2$ ($\lambda_2(p) = \lambda_3(p) = 0$) and $q(x) = x(x - 3)^2 = x^3 - 6x^2 + 9x$ ($\lambda_3(q) = 0$). By (1),
        $$(p \boxplus^3 q)(x) \;=\; x^3 - 9x^2 + 21x - 9 \;=\; (x - 3)(x^2 - 6x + 3),$$
        whose roots in non-increasing order are $3 + \sqrt{6}$, $3$, and $3 - \sqrt{6} > 0$ (since $9 > 6$). Thus $\lambda_3(p \boxplus^3 q) = 3 - \sqrt{6} > 0 = \lambda_2(p) + \lambda_3(q) = \lambda_3(p) + \lambda_3(q)$, refuting $(3, 2, 3)$ and $(3, 3, 3)$; swapping $p$ and $q$ refutes $(3, 3, 2)$.
- Finally, suppose $n = 3$ and $m = 2$. Let $\{i'\} = [3] \mathbin{\backslash} I$, $\{j'\} = [3] \mathbin{\backslash} J$, and $\{k'\} = [3] \mathbin{\backslash} K$ be the complementary singletons. For any $3 \times 3$ Hermitian matrices $A, B$, subtracting from $\operatorname{Tr}(A + B) = \operatorname{Tr}(A) + \operatorname{Tr}(B)$ and using $\lambda_s(-X) = -\lambda_{4 - s}(X)$ gives
  $$\sum_{i \in I} \lambda_i(A + B) \le \sum_{j \in J} \lambda_j(A) + \sum_{k \in K} \lambda_k(B) \;\Longleftrightarrow\; \lambda_{4 - i'}\big((-A) + (-B)\big) \le \lambda_{4 - j'}(-A) + \lambda_{4 - k'}(-B).$$
  Likewise, for any monic real-rooted cubics $p, q$, the coefficient of $x^2$ in $p \boxplus^3 q$ equals the sum of the $x^2$-coefficients of $p$ and $q$, so $\sum_{s=1}^3 \lambda_s(p \boxplus^3 q) = \sum_{s=1}^3 \lambda_s(p) + \sum_{s=1}^3 \lambda_s(q)$, while $P(x) := -p(-x)$ satisfies $\lambda_s(P) = -\lambda_{4 - s}(p)$ and $-(p \boxplus^3 q)(-x) = P(x) \boxplus^3 Q(x)$ by [LR18, Proposition 1.1(3)]. Hence $(I, J, K)$ satisfies (5) if and only if $(\{4 - i'\}, \{4 - j'\}, \{4 - k'\})$ satisfies (5), which by the $m = 1$ case holds if and only if $(4 - i') \ge (4 - j') + (4 - k') - 1$, i.e., if and only if $(I, J, K)$ is a Horn's triple. $\square$

### 3.2 Quartic Euler-Resolvent Bound

**Lemma 2.** *Let $G_4(y) = \prod_{j=1}^4 (y - \beta_j)$ be a monic real-rooted quartic with $\beta_1 \ge \beta_2 \ge \beta_3 \ge \beta_4$, and set $u := \beta_1 - \beta_2 \ge 0$, $v := \beta_2 - \beta_3 \ge 0$, and $w := \beta_3 - \beta_4 \ge 0$. Then the polynomial*
$$\tilde{H}_4(y) \;:=\; G_4(y) + \frac{1}{2} G'_4(y) + \frac{1}{12} G''_4(y) \;=\; \big((y + 1)^2 y^2 \boxplus^4 G_4\big)(y) \tag{13}$$
*is monic, real-rooted of degree $4$, and its two largest roots $\tilde{\eta}_1 \ge \tilde{\eta}_2$ satisfy*
$$\tilde{\eta}_1 + \tilde{\eta}_2 \;\ge\; \beta_1 + \beta_2 - 1. \tag{14}$$

*Proof.* Set $q_4(y) := (y + 1)^2 y^2 = y^4 + 2 y^3 + y^2$. Since $q_4(0) = q'_4(0) = 0$, $q''_4(0) = 2$, $q^{(3)}_4(0) = 12$, and $q^{(4)}_4(0) = 24$, Definition (1) gives $(q_4 \boxplus^4 G_4)(y) = G_4(y) + \frac{1}{2} G'_4(y) + \frac{1}{12} G''_4(y) = \tilde{H}_4(y)$, which is monic and real-rooted by [LR18, Proposition 1.1(5)].

Because translating $y \mapsto y + \beta_2$ shifts every $\beta_j$ and every root $\tilde{\eta}_j$ of $\tilde{H}_4$ by $-\beta_2$ while leaving both $u, v, w$ and $\tilde{\eta}_1 + \tilde{\eta}_2 - (\beta_1 + \beta_2 - 1)$ invariant, we may assume without loss of generality that $\beta_2 = 0$, so that
$$\beta_1 = u, \qquad \beta_2 = 0, \qquad \beta_3 = -v, \qquad \beta_4 = -(v + w).$$
Write $\tilde{H}_4(y) = y^4 + c_1 y^3 + c_2 y^2 + c_3 y + c_4$ with roots $\tilde{\eta}_1 \ge \tilde{\eta}_2 \ge \tilde{\eta}_3 \ge \tilde{\eta}_4$, and let $\bar{\eta} := \frac{1}{4}(\tilde{\eta}_1 + \tilde{\eta}_2 + \tilde{\eta}_3 + \tilde{\eta}_4) = -\frac{c_1}{4}$ be their mean. Since $G_4(y) = y^4 + (-u + 2v + w) y^3 + \cdots$, we have $c_1 = (-u + 2v + w) + 2$, so
$$2\bar{\eta} \;=\; -\frac{c_1}{2} \;=\; \frac{u - 2v - w - 2}{2}.$$
Define the target deviation from $2\bar{\eta}$:
$$z_* \;:=\; (\beta_1 + \beta_2 - 1) - 2\bar{\eta} \;=\; (u - 1) - \frac{u - 2v - w - 2}{2} \;=\; \frac{u + 2v + w}{2} \;\ge\; 0. \tag{15}$$

Consider the three complementary pairings of the four roots of $\tilde{H}_4$, and define
$$t_1 := \tilde{\eta}_1 + \tilde{\eta}_2 - 2\bar{\eta}, \qquad t_2 := \tilde{\eta}_1 + \tilde{\eta}_3 - 2\bar{\eta}, \qquad t_3 := \tilde{\eta}_1 + \tilde{\eta}_4 - 2\bar{\eta}.$$
Because $2 t_1 = (\tilde{\eta}_1 - \tilde{\eta}_3) + (\tilde{\eta}_2 - \tilde{\eta}_4)$, $2 t_2 = (\tilde{\eta}_1 - \tilde{\eta}_2) + (\tilde{\eta}_3 - \tilde{\eta}_4)$, and $2 t_3 = (\tilde{\eta}_1 - \tilde{\eta}_2) - (\tilde{\eta}_3 - \tilde{\eta}_4)$, the ordering $\tilde{\eta}_1 \ge \tilde{\eta}_2 \ge \tilde{\eta}_3 \ge \tilde{\eta}_4$ gives $t_1 \ge t_2 \ge |t_3| \ge 0$, whence
$$t_1^2 \;\ge\; t_2^2 \;\ge\; t_3^2 \;\ge\; 0. \tag{16}$$

For each $r \in \{1, 2, 3\}$ corresponding to a partition $\{1, 2, 3, 4\} = \{i, j\} \sqcup \{k, l\}$ with $t_r = \tilde{\eta}_i + \tilde{\eta}_j - 2\bar{\eta} = -(\tilde{\eta}_k + \tilde{\eta}_l - 2\bar{\eta})$, set $\pi_1 := \tilde{\eta}_i \tilde{\eta}_j$ and $\pi_2 := \tilde{\eta}_k \tilde{\eta}_l$. Comparing coefficients in $\tilde{H}_4(y) = \big(y^2 - (2\bar{\eta} + t_r) y + \pi_1\big)\big(y^2 - (2\bar{\eta} - t_r) y + \pi_2\big)$ gives
$$\pi_1 + \pi_2 \;=\; c_2 - \frac{c_1^2}{4} + t_r^2, \qquad t_r(\pi_1 - \pi_2) \;=\; c_3 - \frac{c_1}{2}\left(c_2 - \frac{c_1^2}{4} + t_r^2\right), \qquad \pi_1 \pi_2 \;=\; c_4.$$
Substituting these three expressions into the identity $t_r^2 (\pi_1 + \pi_2)^2 - 4 t_r^2 \pi_1 \pi_2 - \big(t_r(\pi_1 - \pi_2)\big)^2 = 0$ shows that $T = t_1^2, t_2^2, t_3^2$ are the three roots of Euler's monic resolvent cubic
$$Q_3(T) \;:=\; T\left(c_2 - \frac{c_1^2}{4} + T\right)^2 - 4 c_4 T - \left(c_3 - \frac{c_1}{2}\left(c_2 - \frac{c_1^2}{4} + T\right)\right)^2 \;=\; (T - t_1^2)(T - t_2^2)(T - t_3^2). \tag{17}$$
(When $t_1^2, t_2^2, t_3^2$ are distinct, they are the three simple roots of the monic cubic $Q_3(T)$; by polynomial continuity of the coefficients and roots in $(\tilde{\eta}_1, \tilde{\eta}_2, \tilde{\eta}_3, \tilde{\eta}_4) \in \mathbb{R}^4$, the polynomial identity $Q_3(T) = (T - t_1^2)(T - t_2^2)(T - t_3^2)$ holds for all $\tilde{\eta}_1, \dots, \tilde{\eta}_4$ with multiplicities.)

Evaluating $Q_3(T)$ at $T = z_*^2 = \frac{1}{4}(u + 2v + w)^2$ in terms of $(u, v, w)$ yields the exact polynomial factorization (verified symbolically over $\mathbb{Q}[u, v, w]$ in `micro_test.py`; `verify_independent.py` checks it at six examples via Newton power sums of the pair-sum polynomial):
$$Q_3(z_*^2) \;=\; -\frac{1}{12} (u + 2v + w)^2 \big(2 u v + u w + 2 v^2 + 2 v w\big). \tag{18}$$
Since $u, v, w \ge 0$, every term inside $(u + 2v + w)^2 (2uv + uw + 2v^2 + 2vw)$ is nonnegative, so $Q_3(z_*^2) \le 0$. By (16) and (17), if $z_*^2 > t_1^2$ held, then all three factors $(z_*^2 - t_r^2)$ would be strictly positive, forcing $Q_3(z_*^2) > 0$, a contradiction. Therefore $z_*^2 \le t_1^2$. Since $z_* \ge 0$ by (15) and $t_1 \ge 0$ by (16), taking square roots yields $t_1 \ge z_*$, that is, $\tilde{\eta}_1 + \tilde{\eta}_2 - 2\bar{\eta} \ge (\beta_1 + \beta_2 - 1) - 2\bar{\eta}$, proving (14). $\square$

### 3.3 Lifting to All Degrees $n \ge 4$ and Lidskii Chaining

Recall from [LR18, Section 4, p. 11] that for monic real-rooted polynomials $p, q$ with $\deg(q) \in \{\deg(p), \deg(p) - 1\}$, $q$ *interlaces* $p$ (written $q \ll p$) if $\cdots \le \lambda_2(q) \le \lambda_2(p) \le \lambda_1(q) \le \lambda_1(p)$. By [LR18, Lemma 4.1, p. 11], if $q, p, r \in \mathbb{R}^n[x]$ are real-rooted with positive leading coefficients and $q \ll p$, then $q \boxplus^n r \ll p \boxplus^n r$ (both convolutions being nonzero); in particular, when $\deg r = n$ and $\deg(q \boxplus^n r) = \deg(p \boxplus^n r) = n$, $\lambda_i(q \boxplus^n r) \le \lambda_i(p \boxplus^n r)$ for every $i \in [n]$. Notice that replacing a single root $\alpha_s$ of a monic real-rooted degree-$n$ polynomial $\prod_{t=1}^n (x - \alpha_t)$ by a smaller value $\alpha'_s \le \alpha_s$ produces a polynomial $q \ll p$ (sharing their common degree-$(n-1)$ factor $\prod_{t \ne s}(x - \alpha_t)$ as an interlacer), and therefore does not increase $\lambda_i(\cdot \boxplus^n r)$ for any $i \in [n]$.

**Lemma 3.** *For every integer $n \ge 4$, $(I_n, J_n, K_n) = (\{n - 1, n\}, \{1, 3\}, \{n - 1, n\})$ is not a Horn's triple, every pair of real-rooted degree-$n$ polynomials $f, g$ satisfies (11), and $(I_n, L_n, J_n, K_n) = (\{n - 1, n\}, \{n - 1, n\}, \{1, 3\}, \{n - 1, n\})$ is a valid $4$-tuple in degree $n$.*

*Proof.* **Step 1 (Non-Horn witness for all $n \ge 4$).** Let $A = \operatorname{diag}(1, 1, 0, \dots, 0)$ and $B = \operatorname{diag}(0, 0, 1, \dots, 1)$ be $n \times n$ diagonal Hermitian matrices, where $A$ has two $1$'s and $(n - 2)$ zeros while $B$ has two zeros and $(n - 2)$ ones. Then $A + B = I_n$ has all $n$ eigenvalues equal to $1$, so $\lambda_{n-1}(A + B) + \lambda_n(A + B) = 2$. Because $n \ge 4 \ge 3$, $\lambda_1(A) = 1$ and $\lambda_3(A) = 0$; because $B$ has two zero eigenvalues, $\lambda_{n-1}(B) = \lambda_n(B) = 0$. Hence
$$\lambda_{n-1}(A + B) + \lambda_n(A + B) \;=\; 2 \;>\; 1 + 0 \;=\; \big(\lambda_1(A) + \lambda_3(A)\big) + \big(\lambda_{n-1}(B) + \lambda_n(B)\big),$$
proving that $(I_n, J_n, K_n)$ is not a Horn's triple.

**Step 2 (Proof of the two-polynomial inequality (11) for all $n \ge 4$).** Let $f, g$ be monic real-rooted of degree $n$, and define $F(x) := (-1)^n f(-x)$ and $G(x) := (-1)^n g(-x)$. Then $F, G$ are monic real-rooted with roots $\alpha_s := \lambda_s(F) = -\lambda_{n + 1 - s}(f)$ and $\beta_s := \lambda_s(G) = -\lambda_{n + 1 - s}(g)$, and by scale-invariance [LR18, Proposition 1.1(3)] $(F \boxplus^n G)(x) = (-1)^n (f \boxplus^n g)(-x)$. Negating (11) transforms it into the equivalent lower bound
$$\lambda_1(F \boxplus^n G) + \lambda_2(F \boxplus^n G) \;\ge\; \alpha_{n - 2} + \alpha_n + \beta_1 + \beta_2. \tag{19}$$

Decrease each of $\alpha_1, \dots, \alpha_{n - 3}$ down to $\alpha_{n - 2}$ and decrease $\alpha_{n - 1}$ down to $\alpha_n$, forming $\tilde{F}(x) := (x - \alpha_{n - 2})^{n - 2}(x - \alpha_n)^2$. By $(n - 2)$ single-root interlacing steps and [LR18, Lemma 4.1], $\lambda_i(F \boxplus^n G) \ge \lambda_i(\tilde{F} \boxplus^n G)$ for all $i \in [n]$, while the right-hand side of (19) depends on $F$ only through $\alpha_{n - 2} + \alpha_n$. If $\alpha_{n - 2} = \alpha_n$, then $\tilde{F}(x) = (x - \alpha_n)^n$, so $(\tilde{F} \boxplus^n G)(x) = G(x - \alpha_n)$ has top two roots $\beta_1 + \alpha_n$ and $\beta_2 + \alpha_n$, giving equality in (19) for $\tilde{F}$ (and hence (19) for $F$, by the monotonicity just used). Otherwise $\alpha_{n - 2} > \alpha_n$; by shift- and positive scale-invariance [LR18, Proposition 1.1(2)–(3)], we reduce to $\alpha_n = 0$ and $\alpha_{n - 2} = 1$, so $\tilde{F}(x) = x^2 (x - 1)^{n - 2}$ and we must show $\lambda_1(\tilde{F} \boxplus^n G) + \lambda_2(\tilde{F} \boxplus^n G) \ge \beta_1 + \beta_2 + 1$.

Now write $G_4(x) := \prod_{j=1}^4 (x - \beta_j)$ and, for every real $M \ge \max(1, -\beta_n)$, define $G_M(x) := G_4(x)\, (x + M)^{n - 4}$. Replacing each of $\beta_5, \dots, \beta_n$ by $-M \le \beta_n$ applies $(n - 4)$ single-root leftward shifts, so [LR18, Lemma 4.1] gives
$$\lambda_1(\tilde{F} \boxplus^n G) + \lambda_2(\tilde{F} \boxplus^n G) \;\ge\; \lambda_1(\tilde{F} \boxplus^n G_M) + \lambda_2(\tilde{F} \boxplus^n G_M). \tag{20}$$
Set $U_n(y) := \tilde{F}(y + 1) = (y + 1)^2 y^{n - 2} = y^n + 2 y^{n - 1} + y^{n - 2}$. By shift-invariance and (1),
$$(\tilde{F} \boxplus^n G_M)(y + 1) \;=\; (U_n \boxplus^n G_M)(y) \;=\; G_M(y) + \frac{2}{n} G'_M(y) + \frac{1}{n(n - 1)} G''_M(y). \tag{21}$$
Notice that $M^{-(n - 4)} G_M(y) = G_4(y)(1 + y/M)^{n - 4} \to G_4(y)$ coefficientwise as $M \to +\infty$, and differentiating term-by-term shows that
$$M^{-(n - 4)} (\tilde{F} \boxplus^n G_M)(y + 1) \;\xrightarrow{M \to +\infty}\; \tilde{H}_n(y) \;:=\; G_4(y) + \frac{2}{n} G'_4(y) + \frac{1}{n(n - 1)} G''_4(y). \tag{22}$$
On the other hand, expanding $(y + M)^{n - 4}$ in (21) shows that $(\tilde{F} \boxplus^n G_M)(y + 1)$ has $(n - 4)$ roots tending to $-\infty$ (specifically, $(y + M)^{n - 6}$ divides $(\tilde{F} \boxplus^n G_M)(y + 1)$ when $n \ge 6$, contributing $(n - 6)$ exact roots at $-M$, and rescaling by $y = M w$ shows the remaining two large roots converge to $w = -1$; for every $n \ge 5$, including $n = 5$, $M^{-n}(\tilde{F} \boxplus^n G_M)(M w + 1) \to w^4 (w + 1)^{n - 4}$ coefficientwise, so exactly $n - 4$ roots are of size $\asymp M$ and four stay bounded), while its four finite-limit roots—necessarily its four largest roots $\tilde{\eta}_{1, M} \ge \tilde{\eta}_{2, M} \ge \tilde{\eta}_{3, M} \ge \tilde{\eta}_{4, M}$ for large $M$—converge by Hurwitz/root continuity to the four roots $\tilde{\eta}_{1, n} \ge \tilde{\eta}_{2, n} \ge \tilde{\eta}_{3, n} \ge \tilde{\eta}_{4, n}$ of the monic quartic $\tilde{H}_n(y)$. Passing to the limit $M \to +\infty$ in (20) (remembering $x = y + 1$) yields
$$\lambda_1(\tilde{F} \boxplus^n G) + \lambda_2(\tilde{F} \boxplus^n G) \;\ge\; (\tilde{\eta}_{1, n} + 1) + (\tilde{\eta}_{2, n} + 1) \;=\; \tilde{\eta}_{1, n} + \tilde{\eta}_{2, n} + 2. \tag{23}$$

Next, recognize $\tilde{H}_n(y)$ in (22) as a *degree-$4$* finite free additive convolution:
$$\tilde{H}_n(y) \;=\; (q_n \boxplus^4 G_4)(y), \qquad q_n(y) \;:=\; y^4 + \frac{8}{n} y^3 + \frac{12}{n(n - 1)} y^2 \;=\; y^2 u_n(y), \tag{24}$$
where $u_n(y) := y^2 + \frac{8}{n} y + \frac{12}{n(n - 1)}$ (since $q_n(0) = q'_n(0) = 0$, $\frac{1}{24} q''_n(0) = \frac{1}{n(n-1)}$, $\frac{1}{24} q^{(3)}_n(0) = \frac{2}{n}$, and $\frac{1}{24} q^{(4)}_n(0) = 1$). For every integer $n \ge 4$:

- The discriminant of $u_n(y)$ is
  $$\Delta_n \;=\; \frac{64}{n^2} - \frac{48}{n(n - 1)} \;=\; \frac{16(n - 4)}{n^2(n - 1)} \;\ge\; 0, \tag{25}$$
  so $u_n(y)$ has two real roots $r_-(n) \le r_+(n)$, which are strictly negative because the coefficients $\frac{8}{n}$ and $\frac{12}{n(n-1)}$ are positive.

- At $n = 4$, $r_-(4) = r_+(4) = -1$. At $n = 5$, $u_5(y) = y^2 + \frac{8}{5} y + \frac{3}{5} = (y + 1)(y + \frac{3}{5})$, so $r_-(5) = -1$ and $r_+(5) = -\frac{3}{5} > -1$. For every integer $n \ge 6$, $0 < \frac{n - 4}{n - 1} < 1$ implies
  $$r_-(n) \;=\; \frac{-4 - 2\sqrt{\frac{n - 4}{n - 1}}}{n} \;>\; \frac{-4 - 2}{n} \;=\; -\frac{6}{n} \;\ge\; -1.$$
  Hence $-1 \le r_-(n) \le r_+(n) < 0$ for every integer $n \ge 4$ (Figure 1(a)).

Comparing the roots $(0, 0, r_+(n), r_-(n))$ of $q_n(y)$ with the roots $(0, 0, -1, -1)$ of $q_4(y) = y^2(y + 1)^2$, two single-root interlacing steps $q_4(y) \ll y^2(y + 1)(y - r_+(n)) \ll q_n(y)$ and [LR18, Lemma 4.1] yield $\tilde{\eta}_{i, n} = \lambda_i(q_n \boxplus^4 G_4) \ge \lambda_i(q_4 \boxplus^4 G_4) = \lambda_i(\tilde{H}_4)$ for each $i \in \{1, 2, 3, 4\}$. Applying Lemma 2 together with (23) gives
$$\lambda_1(\tilde{F} \boxplus^n G) + \lambda_2(\tilde{F} \boxplus^n G) \;\ge\; \lambda_1(\tilde{H}_4) + \lambda_2(\tilde{H}_4) + 2 \;\ge\; (\beta_1 + \beta_2 - 1) + 2 \;=\; \beta_1 + \beta_2 + 1,$$
establishing (19) and hence (11).

**Step 3 (Chaining (11) to the 3-polynomial $4$-tuple via Lidskii's inequality).** Let $p, q, r$ be real-rooted of exact degree $n \ge 4$. Applying (11) with $f = p$ and $g = q \boxplus^n r$ gives
$$\lambda_{n - 1}(p \boxplus^n q \boxplus^n r) + \lambda_n(p \boxplus^n q \boxplus^n r) \;\le\; \lambda_1(p) + \lambda_3(p) + \lambda_{n - 1}(q \boxplus^n r) + \lambda_n(q \boxplus^n r). \tag{26}$$
On the other hand, for any $n \times n$ Hermitian matrices $A, B$, Lidskii's eigenvalue inequality (the variational inequality $\sum_{s \in S} \lambda_s(A + B) \le \sum_{s \in S} \lambda_s(A) + \sum_{t = 1}^{|S|} \lambda_t(B)$ for $S = \{n - 2, n\}$; specifically, by Ky Fan's maximum principle $\lambda_1(B) + \lambda_2(B) = \max_{\dim W = 2} \operatorname{Tr}(P_W B)$, and by Weyl's inequalities on subspaces there exists a $2$-dimensional subspace $W$ on which $\operatorname{Tr}(P_W(A + B)) \ge \lambda_{n-2}(A+B) + \lambda_n(A+B)$ while $\operatorname{Tr}(P_W A) \le \lambda_{n-2}(A) + \lambda_n(A)$, or directly from the $2$-element Horn triple $(\{n - 2, n\}, \{n - 2, n\}, \{1, 2\})$) shows that $(\{n - 2, n\}, \{n - 2, n\}, \{1, 2\})$ is a Horn's triple. Let us verify $(\{n - 2, n\}, \{n - 2, n\}, \{1, 2\})$ directly for all $n \times n$ Hermitian $A, B$ in four lines so no unproved matrix theorem is needed:
Let $e_1, \dots, e_n$ be an orthonormal eigenbasis of $A + B$ with eigenvalues $\lambda_1(A+B) \ge \cdots \ge \lambda_n(A+B)$, and $u_1, \dots, u_n$ an orthonormal eigenbasis of $A$ with eigenvalues $\lambda_1(A) \ge \cdots \ge \lambda_n(A)$. Set $E_{n-2} := \operatorname{span}(e_1, \dots, e_{n-2})$ and $W_3 := \operatorname{span}(u_{n-2}, u_{n-1}, u_n)$ ($\dim W_3 = 3$). Because $\dim(E_{n-2} \cap W_3) \ge (n - 2) + 3 - n = 1$, we may choose a unit vector $v_1 \in E_{n-2} \cap W_3$. Inside $W_3$, consider the $2$-dimensional subspace $W_2 := \operatorname{span}(u_{n-2}, u_{n-1}) \subseteq W_3$: if $v_1 \in W_2$, choose a unit vector $v_3 \in W_2 \cap v_1^\perp$ and set $v_2 := u_n$; if $v_1 \notin W_2$, then $\dim(W_2 \cap v_1^\perp) \ge \dim W_2 + \dim(W_3 \cap v_1^\perp) - \dim W_3 = 2 + 2 - 3 = 1$, so choose a unit vector $v_3 \in W_2 \cap v_1^\perp$ and choose a unit vector $v_2 \in W_3 \cap \operatorname{span}(v_1, v_3)^\perp$. In either case, $\{v_1, v_2, v_3\}$ is an orthonormal basis of $W_3$ with $v_1 \in E_{n-2}$ and $v_3 \in W_2$:

1. $v_1 \in \operatorname{span}(e_1, \dots, e_{n-2})$ gives $v_1^*(A + B) v_1 \ge \lambda_{n-2}(A + B)$, while $v_2^*(A + B) v_2 \ge \lambda_n(A + B)$, so $v_1^*(A + B) v_1 + v_2^*(A + B) v_2 \ge \lambda_{n-2}(A + B) + \lambda_n(A + B)$.
2. Because $v_3 \in \operatorname{span}(u_{n-2}, u_{n-1})$, we have $v_3^* A v_3 \ge \lambda_{n-1}(A)$, whence
   $$\begin{aligned}v_1^* A v_1 + v_2^* A v_2 \;&=\; \operatorname{Tr}(A|_{W_3}) - v_3^* A v_3 \\ &=\; \big(\lambda_{n-2}(A) + \lambda_{n-1}(A) + \lambda_n(A)\big) - v_3^* A v_3 \;\le\; \lambda_{n-2}(A) + \lambda_n(A).\end{aligned}$$

3. Finally, for any two orthonormal vectors $v_1, v_2$, Ky Fan's inequality gives $v_1^* B v_1 + v_2^* B v_2 \le \lambda_1(B) + \lambda_2(B)$ (writing $B = \sum_{s=1}^n \lambda_s(B) w_s w_s^*$, the weights $\theta_s := |w_s^* v_1|^2 + |w_s^* v_2|^2$ satisfy $0 \le \theta_s \le 1$ and $\sum_{s=1}^n \theta_s = 2$, so $\sum_s \theta_s \lambda_s(B) \le \lambda_1(B) + \lambda_2(B)$).
Combining (1)–(3) gives $$\lambda_{n-2}(A + B) + \lambda_n(A + B) \le \lambda_{n-2}(A) + \lambda_n(A) + \lambda_1(B) + \lambda_2(B)$$ for all $n \times n$ Hermitian matrices $A, B$.

By [LR18, Theorem 1.5, Proposition 1.6, and Corollary 1.7, pp. 3–4], every Horn's triple holds for $\boxplus^n$; applying $(\{n - 2, n\}, \{n - 2, n\}, \{1, 2\})$ to $P(x) = (-1)^n p(-x)$ and $R(x) = (-1)^n r(-x)$ gives
$$\lambda_{n - 2}(P \boxplus^n R) + \lambda_n(P \boxplus^n R) \;\le\; \lambda_{n - 2}(P) + \lambda_n(P) + \lambda_1(R) + \lambda_2(R),$$
which under negation $\lambda_s(F) = -\lambda_{n + 1 - s}(f)$ becomes
$$\lambda_1(p) + \lambda_3(p) + \lambda_{n - 1}(r) + \lambda_n(r) \;\le\; \lambda_1(p \boxplus^n r) + \lambda_3(p \boxplus^n r). \tag{27}$$
Adding (26) and (27) and cancelling $\lambda_1(p) + \lambda_3(p)$ from both sides yields
$$\lambda_{n - 1}(p \boxplus^n q \boxplus^n r) + \lambda_n(p \boxplus^n q \boxplus^n r) + \lambda_{n - 1}(r) + \lambda_n(r) \;\le\; \lambda_1(p \boxplus^n r) + \lambda_3(p \boxplus^n r) + \lambda_{n - 1}(q \boxplus^n r) + \lambda_n(q \boxplus^n r),$$
proving that $(I_n, L_n, J_n, K_n)$ is a valid $4$-tuple in degree $n$. $\square$

**Remark 1 (a shorter proof of the validity in Lemma 3).** The validity of $(I_n, L_n, J_n, K_n)$ also follows directly from the majorization corollary of Leake and Ryder [LR18, Corollary 1.8, p. 4]: if $\lambda(p) \prec \lambda(q)$ then $\lambda(p \boxplus^n r) \prec \lambda(q \boxplus^n r)$. Write $B(f) := \lambda_{n-1}(f) + \lambda_n(f)$ and $m(f)$ for the mean of the roots of $f$. Since $\lambda\big((x - m(p))^n\big) \prec \lambda(p)$ and $(x - m(p))^n \boxplus^n g = g(x - m(p))$, applying the corollary with $g = q \boxplus^n r$ gives $\lambda(q \boxplus^n r) + m(p) \prec \lambda(p \boxplus^n q \boxplus^n r)$, so the sum of the two smallest entries satisfies $B(p \boxplus^n q \boxplus^n r) \le B(q \boxplus^n r) + 2 m(p)$. With $B(r) \le 2 m(r)$ and $m(p \boxplus^n r) = m(p) + m(r)$ this yields $B(p \boxplus^n q \boxplus^n r) + B(r) \le B(q \boxplus^n r) + 2 m(p \boxplus^n r)$. Finally, for any real-rooted $f$ of degree $n \ge 4$, $\sum_i \lambda_i(f) \le 2 \lambda_1(f) + (n - 2) \lambda_3(f)$ gives $2 m(f) \le \lambda_1(f) + \lambda_3(f) - \frac{n - 4}{n}\big(\lambda_1(f) - \lambda_3(f)\big) \le \lambda_1(f) + \lambda_3(f)$, which applied to $f = p \boxplus^n r$ proves (10). This argument was pointed out during review; [LR18, Corollary 1.8] gives (11) with $2 m(f)$ in place of $\lambda_1(f) + \lambda_3(f)$, which by the last inequality already implies (11); Lemmas 2 and 3 give a second, independent proof of (11).

*Proof of Theorem 1.* Part (1) is Lemma 1, and Part (2) is Lemma 3. $\square$

---

## 4. Proof of Theorem 2 (multiaffine Conjecture 3.5: $n \le 2$ versus $n \ge 3$)

### 4.1 Dimensions $n = 1$ and $n = 2$ ($\gamma = (1)$ and $\gamma = (1, 1)$)

For $n = 1$ and $\gamma = (1)$, every real-stable $f \in \mathbb{R}^{(1)}[x_1]$ has the form $f(x_1) = f_1 x_1 + f_0$. Under (8), $(f \boxplus^{(1)} g)(x_1) = (f_1 x_1 + f_0) g_1 + f_1 g_0 = f_1 g_1 x_1 + (f_1 g_0 + f_0 g_1)$. If any of $p_1, q_1, r_1$ is zero, then $(p \boxplus^{(1)} q \boxplus^{(1)} r)(x_1) \equiv p_1 q_1 r_0 + p_1 q_0 r_1 + p_0 q_1 r_1$ is constant (possibly $0$), so $\operatorname{Ab}(p \boxplus^{(1)} q \boxplus^{(1)} r) = \mathbb{R}$, while $\operatorname{Ab}(r) \ne \emptyset$, giving $\operatorname{Ab}(p \boxplus^{(1)} q \boxplus^{(1)} r) + \operatorname{Ab}(r) = \mathbb{R} \supseteq \operatorname{Ab}(p \boxplus^{(1)} r) + \operatorname{Ab}(q \boxplus^{(1)} r)$. If $p_1, q_1, r_1$ are all nonzero, scaling each to be monic $f(x_1) = x_1 - u_f$ gives $\operatorname{Ab}(f) = [u_f, \infty)$ and $(f \boxplus^{(1)} g)(x_1) = x_1 - (u_f + u_g)$, so both sides of (9) equal $[u_p + u_q + 2 u_r, \infty)$.

We now prove the $n = 2$, $\gamma = (1, 1)$ case across all full-degree and degree-deficient real-stable polynomials.

**Lemma 4.** *For every triple of real-stable polynomials $p, q, r \in \mathbb{R}^{(1, 1)}[x_1, x_2]$, the Minkowski-sum inclusion*
$$\operatorname{Ab}(p \boxplus^{(1, 1)} q \boxplus^{(1, 1)} r) + \operatorname{Ab}(r) \;\supseteq\; \operatorname{Ab}(p \boxplus^{(1, 1)} r) + \operatorname{Ab}(q \boxplus^{(1, 1)} r) \tag{28}$$
*holds pointwise.*

*Proof.* Write any $f \in \mathbb{R}^{(1, 1)}[x_1, x_2]$ as $f(x_1, x_2) = f_{11} x_1 x_2 + f_{10} x_1 + f_{01} x_2 + f_{00}$. Notice that $\operatorname{Ab}(f) \ne \emptyset$ for every real-stable $f \in \mathbb{R}^{(1, 1)}[x_1, x_2]$ (for $f \equiv 0$, $\operatorname{Ab}(0) = \mathbb{R}^2$; for nonzero $f$, [LR18, Proposition 3.9] or [Brä07, Example 5.7] gives $\Delta_{12}(f) = f_{10} f_{01} - f_{11} f_{00} \ge 0$, and normalizing the highest nonzero coefficient of $f$ to be positive ensures $f(M, M) > 0$ and all partial derivatives at $(M, M)$ are nonnegative for sufficiently large $M > 0$, so $(M, M) \in \operatorname{Ab}(f)$). Also $\operatorname{Ab}(c f) = \operatorname{Ab}(f)$ and $(c f) \boxplus^{(1,1)} g = c(f \boxplus^{(1,1)} g)$ for every $c \in \mathbb{R} \mathbin{\backslash} \{0\}$.

Directly expanding Definition (8) for $\gamma = (1, 1)$ gives, for all $f, g \in \mathbb{R}^{(1, 1)}[x_1, x_2]$,
$$\begin{aligned}(f \boxplus^{(1, 1)} g)(x_1, x_2) \;=\;& f_{11} g_{11} x_1 x_2 + (f_{11} g_{10} + f_{10} g_{11}) x_1 + (f_{11} g_{01} + f_{01} g_{11}) x_2 \\ &+ (f_{11} g_{00} + f_{10} g_{01} + f_{01} g_{10} + f_{00} g_{11}).\end{aligned} \tag{29}$$
If any of $p, q, r$ is identically zero, or is a nonzero constant ($f_{11} = f_{10} = f_{01} = 0$), then (29) shows $p \boxplus^{(1, 1)} q \boxplus^{(1, 1)} r$ is constant (possibly $0$), so $\operatorname{Ab}(p \boxplus^{(1, 1)} q \boxplus^{(1, 1)} r) = \mathbb{R}^2$ and the left-hand side of (28) equals $\mathbb{R}^2 + \operatorname{Ab}(r) = \mathbb{R}^2$. Likewise, if *at least two* of $p_{11}, q_{11}, r_{11}$ vanish, then (29) shows that convolving those two polynomials produces the constant $f_{10} g_{01} + f_{01} g_{10}$, and convolving that constant with the third polynomial again yields a constant, making the left-hand side of (28) equal to $\mathbb{R}^2$.

It therefore suffices to examine two cases (assuming none of $p, q, r$ is constant):

**Case 1 ($p_{11}, q_{11}, r_{11}$ are all nonzero).** Scale each polynomial so that $p_{11} = q_{11} = r_{11} = 1$. Every real-stable polynomial $f(x_1, x_2) = x_1 x_2 + f_{10} x_1 + f_{01} x_2 + f_{00}$ can be written uniquely in centered form
$$\begin{aligned}&f(x_1, x_2) \;=\; (x_1 - u_f)(x_2 - v_f) - D_f, \\ &u_f := -f_{01}, \quad v_f := -f_{10}, \quad D_f := u_f v_f - f_{00} = \Delta_{12}(f) \ge 0.\end{aligned} \tag{30}$$
Here $D_f \ge 0$ holds directly from the definition of real stability: if $D_f = -c^2 < 0$ ($c > 0$), setting $z_1 = u_f + i c \in \mathcal{H}_+$ and $z_2 = v_f + i c \in \mathcal{H}_+$ would give $f(z_1, z_2) = (i c)(i c) + c^2 = 0$, contradicting real stability. Substituting (30) for $f$ and $g$ into (29) gives the exact additive law (verified symbolically in `micro_test.py --base`):
$$\begin{aligned}(f \boxplus^{(1, 1)} g)(x_1, x_2) \;=\;& \big(x_1 - (u_f + u_g)\big)\big(x_2 - (v_f + v_g)\big) \\ &- (D_f + D_g).\end{aligned} \tag{31}$$
Next, for any $f(x_1, x_2) = (x_1 - u_f)(x_2 - v_f) - D_f$ with $D_f \ge 0$, we compute $\operatorname{Ab}(f) = (u_f, v_f) + H(D_f)$, where
$$H(0) \;:=\; [0, \infty)^2, \qquad H(D) \;:=\; \big\{(z_1, z_2) \in (0, \infty)^2 : z_1 z_2 \ge D\big\} \quad (D > 0). \tag{32}$$
Indeed, setting $z = (x_1 - u_f, x_2 - v_f)$:

- For $D = 0$, $(z_1 + y_1)(z_2 + y_2) \ne 0$ for all $y_1, y_2 > 0$ holds if and only if $z_1 \ge 0$ and $z_2 \ge 0$ (if $z_1 < 0$, take $y_1 = -z_1 > 0$).
- For $D > 0$: if $z_1 > 0, z_2 > 0$ and $z_1 z_2 \ge D$, then $(z_1 + y_1)(z_2 + y_2) - D > z_1 z_2 - D \ge 0$ for all $y_1, y_2 > 0$. Conversely, if $z_1 \le 0$, choosing $\varepsilon > 0$ small enough that $D/\varepsilon > z_2$ and setting $y_1 = -z_1 + \varepsilon > 0$ and $y_2 = D/\varepsilon - z_2 > 0$ gives $(z_1 + y_1)(z_2 + y_2) - D = \varepsilon (D/\varepsilon) - D = 0$; symmetrically if $z_2 \le 0$. Finally, if $z_1 > 0, z_2 > 0$ with $z_1 z_2 < D$, the continuous function $t \mapsto (z_1 + t)(z_2 + t) - D$ is negative at $t = 0$ and tends to $+\infty$ as $t \to +\infty$, so it vanishes at some $t > 0$. Thus $\operatorname{Ab}(f) = (u_f, v_f) + H(D_f)$ holds for all $D_f \ge 0$.

By (31), the translation vectors on both sides of (28) equal $(u_p + u_q + 2 u_r,\; v_p + v_q + 2 v_r)$ and cancel, reducing (28) to
$$H(D_p + D_q + D_r) + H(D_r) \;\supseteq\; H(D_p + D_r) + H(D_q + D_r). \tag{33}$$
If $D_p = 0$ or $D_q = 0$, the two sides of (33) are identical sets. Suppose $D_p > 0$ and $D_q > 0$, and let $a = (a_1, a_2) \in H(D_p + D_r)$ and $b = (b_1, b_2) \in H(D_q + D_r)$. Since $D_p + D_r > 0$ and $D_q + D_r > 0$, we have $a_1, a_2, b_1, b_2 > 0$, $a_1 a_2 \ge D_p + D_r$, and $b_1 b_2 \ge D_q + D_r$. Let $s = (s_1, s_2) := (a_1 + b_1, a_2 + b_2) \in (0, \infty)^2$. By Cauchy–Schwarz,
$$s_1 s_2 \;=\; (a_1 + b_1)(a_2 + b_2) \;\ge\; \big(\sqrt{a_1 a_2} + \sqrt{b_1 b_2}\big)^2 \;\ge\; \big(\sqrt{D_p + D_r} + \sqrt{D_q + D_r}\big)^2.$$
Now compare $\big(\sqrt{D_p + D_r} + \sqrt{D_q + D_r}\big)^2 = D_p + D_q + 2 D_r + 2\sqrt{(D_p + D_r)(D_q + D_r)}$ with $\big(\sqrt{D_p + D_q + D_r} + \sqrt{D_r}\big)^2 = D_p + D_q + 2 D_r + 2\sqrt{D_r(D_p + D_q + D_r)}$: because
$$(D_p + D_r)(D_q + D_r) - D_r(D_p + D_q + D_r) \;=\; D_p D_q \;>\; 0 \tag{34}$$
(verified symbolically in `micro_test.py --base`), we obtain $s_1 s_2 > \big(\sqrt{D_p + D_q + D_r} + \sqrt{D_r}\big)^2$. Setting $\theta := \frac{\sqrt{D_r}}{\sqrt{D_p + D_q + D_r} + \sqrt{D_r}} \in [0, 1)$, decompose $s = c + d$ with $c := (1 - \theta) s$ and $d := \theta s$:

- Since $1 - \theta = \frac{\sqrt{D_p + D_q + D_r}}{\sqrt{D_p + D_q + D_r} + \sqrt{D_r}} > 0$, we have $c \in (0, \infty)^2$ and $c_1 c_2 = (1 - \theta)^2 s_1 s_2 > D_p + D_q + D_r$, so $c \in H(D_p + D_q + D_r)$.
- If $D_r = 0$, then $\theta = 0$ gives $d = (0, 0) \in [0, \infty)^2 = H(0)$; if $D_r > 0$, then $\theta > 0$ gives $d \in (0, \infty)^2$ with $d_1 d_2 = \theta^2 s_1 s_2 > D_r$, so $d \in H(D_r)$.
Hence $a + b = c + d \in H(D_p + D_q + D_r) + H(D_r)$, proving (33).

**Case 2 (Exactly one of $p_{11}, q_{11}, r_{11}$ vanishes, and none is constant).** Any non-constant real-stable linear polynomial $L(x_1, x_2) = \alpha_1 x_1 + \alpha_2 x_2 + \alpha_0$ has $\alpha_1 \alpha_2 \ge 0$ (if $\alpha_1 \alpha_2 < 0$, taking $z_1 = i |\alpha_2| \in \mathcal{H}_+$ and $z_2 = -\frac{\alpha_0}{\alpha_2} + i |\alpha_1| \in \mathcal{H}_+$ gives $\alpha_1 z_1 + \alpha_2 z_2 + \alpha_0 = 0$), so after scaling by $\pm 1$ we have $\alpha_1 \ge 0, \alpha_2 \ge 0$ with $\alpha_1 + \alpha_2 > 0$, and $\operatorname{Ab}(L)$ is the closed half-plane $\{x \in \mathbb{R}^2 : \alpha_1 x_1 + \alpha_2 x_2 + \alpha_0 \ge 0\}$. Moreover, for any $g(x_1, x_2) = (x_1 - u_g)(x_2 - v_g) - D_g$ ($g_{11} = 1$), formula (29) gives $(L \boxplus^{(1, 1)} g)(x_1, x_2) = \alpha_1(x_1 - u_g) + \alpha_2(x_2 - v_g) + \alpha_0 = L(x_1 - u_g, x_2 - v_g)$, so $\operatorname{Ab}(L \boxplus^{(1, 1)} g) = (u_g, v_g) + \operatorname{Ab}(L)$.

- *Subcase 2a ($p_{11} = 0$, $q_{11} = r_{11} = 1$; symmetrically $q_{11} = 0$):* Then $\operatorname{Ab}(p \boxplus r) = (u_r, v_r) + \operatorname{Ab}(p)$ and $\operatorname{Ab}(p \boxplus q \boxplus r) = (u_q + u_r, v_q + v_r) + \operatorname{Ab}(p)$. Cancelling $(u_q + 2 u_r, v_q + 2 v_r)$ reduces (28) to $\operatorname{Ab}(p) + H(D_r) \supseteq \operatorname{Ab}(p) + H(D_q + D_r)$, which holds because $D_q \ge 0 \implies H(D_q + D_r) \subseteq H(D_r)$ by (32).
- *Subcase 2b ($r_{11} = 0$, $p_{11} = q_{11} = 1$):* Then $\operatorname{Ab}(p \boxplus r) = (u_p, v_p) + \operatorname{Ab}(r)$, $\operatorname{Ab}(q \boxplus r) = (u_q, v_q) + \operatorname{Ab}(r)$, and $\operatorname{Ab}(p \boxplus q \boxplus r) = (u_p + u_q, v_p + v_q) + \operatorname{Ab}(r)$, so both sides of (28) are equal to $(u_p + u_q, v_p + v_q) + \operatorname{Ab}(r) + \operatorname{Ab}(r)$. $\square$

### 4.2 Dimensions $n \ge 3$ ($\gamma = (1^n)$): Hahn–Banach Separation and Monomial Padding

**Lemma 5.** *Define the three multiaffine polynomials in $\mathbb{Q}^{(1, 1, 1)}[x_1, x_2, x_3]$ of full multi-degree $(1, 1, 1)$:*
$$p(x_1, x_2, x_3) \;:=\; x_1(x_2 x_3 - 4), \qquad q(x_1, x_2, x_3) \;:=\; x_3(x_1 x_2 - 4),$$
$$r(x_1, x_2, x_3) \;:=\; \det\begin{pmatrix} x_1 & 1 & 1 \\ 1 & x_2 & -1 \\ 1 & -1 & x_3 \end{pmatrix} \;=\; x_1 x_2 x_3 - x_1 - x_2 - x_3 - 2. \tag{35}$$
*Then:*

1. *Each of $p, q, r$ is real stable, and their convolutions under $\boxplus^{(1, 1, 1)}$ are*
   $$(p \boxplus^{(1,1,1)} r)(x) \;=\; x_1 x_2 x_3 - 5 x_1 - x_2 - x_3 - 2,$$
   $$(q \boxplus^{(1,1,1)} r)(x) \;=\; x_1 x_2 x_3 - x_1 - x_2 - 5 x_3 - 2, \tag{36}$$
   $$(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r)(x) \;=\; x_1 x_2 x_3 - 5 x_1 - x_2 - 5 x_3 - 2.$$

2. *The rational points $a := \left(\frac{8}{3},\; \frac{19}{12},\; \frac{21}{4}\right)$ and $b := \left(\frac{21}{4},\; \frac{19}{12},\; \frac{8}{3}\right)$ satisfy $a \in \operatorname{Ab}(p \boxplus^{(1,1,1)} r)$ and $b \in \operatorname{Ab}(q \boxplus^{(1,1,1)} r)$, and for $w := (1, 4, 1)$,*
   $$\langle w, a + b \rangle \;=\; \frac{57}{2} \;=\; 28.5.$$

3. *Every $d \in \operatorname{Ab}(r)$ satisfies $\langle w, d \rangle \ge 10$, and every $c \in \operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r)$ satisfies $\langle w, c \rangle > \frac{93}{5} = 18.6$, whence $\langle w, c + d \rangle > \frac{143}{5} = 28.6 > \frac{57}{2} = \langle w, a + b \rangle$ and $a + b \notin \operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r) + \operatorname{Ab}(r)$.*
4. *For every integer $n \ge 4$, setting $P(x_1, \dots, x_n) := p(x_1, x_2, x_3) \prod_{m=4}^n x_m$, $Q(x_1, \dots, x_n) := q(x_1, x_2, x_3) \prod_{m=4}^n x_m$, and $R(x_1, \dots, x_n) := r(x_1, x_2, x_3) \prod_{m=4}^n x_m$ yields real-stable polynomials in $\mathbb{Q}^{(1^n)}[x_1, \dots, x_n]$ of full multi-degree $(1^n)$ violating (9).*

*Proof.* **Part (1) (Real stability and convolution formulas).** We give both a direct elementary proof from the definition of real stability on $\mathcal{H}_+^3$ and the Rayleigh square identities:

- For $(z_1, z_2, z_3) \in \mathcal{H}_+^3$, $\operatorname{Im}(z_1) > 0$ implies $z_1 \ne 0$, and writing $z_2 = \rho_2 e^{i\theta_2}, z_3 = \rho_3 e^{i\theta_3}$ with $\theta_2, \theta_3 \in (0, \pi)$ gives $\theta_2 + \theta_3 \in (0, 2\pi)$, so $z_2 z_3 \notin (0, \infty)$ and $z_2 z_3 - 4 \ne 0$. Hence $p(z) = z_1(z_2 z_3 - 4) \ne 0$, and symmetrically $q(z) = z_3(z_1 z_2 - 4) \ne 0$.
- For $r(z) = \det(\operatorname{diag}(z_1, z_2, z_3) + A)$ where $A = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & -1 \\ 1 & -1 & 0 \end{pmatrix}$ is real symmetric: if $(\operatorname{diag}(z) + A)\psi = 0$ for some nonzero $\psi \in \mathbb{C}^3$, then $\psi^* A \psi \in \mathbb{R}$ implies $0 = \operatorname{Im}\big(\psi^*(\operatorname{diag}(z) + A)\psi\big) = \sum_{j=1}^3 \operatorname{Im}(z_j) |\psi_j|^2 > 0$, a contradiction. Thus $r(z) \ne 0$ on $\mathcal{H}_+^3$. (Equivalently, by Brändén's Rayleigh criterion [Brä07, Theorem 5.6], [LR18, Proposition 3.9], $\Delta_{ij}(f) := \partial_i f \cdot \partial_j f - f \cdot \partial_{ij} f$ satisfies $\Delta_{12}(p) = \Delta_{13}(p) = 0, \Delta_{23}(p) = 4 x_1^2 \ge 0$; $\Delta_{12}(q) = 4 x_3^2 \ge 0, \Delta_{13}(q) = \Delta_{23}(q) = 0$; and $\Delta_{12}(r) = (x_3 + 1)^2 \ge 0$, $\Delta_{13}(r) = (x_2 + 1)^2 \ge 0$, $\Delta_{23}(r) = (x_1 + 1)^2 \ge 0$.)

To verify (36), note that for $p(x) = x_1 x_2 x_3 - 4 x_1$, the only nonzero partial derivatives of $p$ at $0$ are $\partial_x^{(1,1,1)} p(0) = 1$ and $\partial_x^{(1,0,0)} p(0) = -4$. Hence Definition (8) gives, for any $g \in \mathbb{R}^{(1,1,1)}[x_1, x_2, x_3]$ with $g_{111} = 1$,
$$(g \boxplus^{(1,1,1)} p)(x) \;=\; \partial_x^{(0,0,0)} g(x) \cdot 1 + \partial_x^{(0,1,1)} g(x) \cdot (-4) \;=\; g(x) - 4\, \partial_{x_2} \partial_{x_3} g(x).$$
Symmetrically, $(g \boxplus^{(1,1,1)} q)(x) = g(x) - 4\, \partial_{x_1} \partial_{x_2} g(x)$. For $g = r(x) = x_1 x_2 x_3 - x_1 - x_2 - x_3 - 2$ these are $r - 4 x_1$ and $r - 4 x_3$, and applying the first operator to $r - 4 x_3$ (whose $\partial_{x_2}\partial_{x_3}$-derivative is again $x_1$) yields all three formulas in (36).

**Part (2) (Rational membership in $\operatorname{Ab}(p \boxplus r)$ and $\operatorname{Ab}(q \boxplus r)$).** Evaluate all eight partial derivatives of $F := p \boxplus^{(1,1,1)} r$ at $a = \left(\frac{8}{3}, \frac{19}{12}, \frac{21}{4}\right)$:
$$\partial^{(1,1,1)} F(a) = 1, \qquad \partial^{(0,1,1)} F(a) = \frac{8}{3}, \qquad \partial^{(1,0,1)} F(a) = \frac{19}{12}, \qquad \partial^{(1,1,0)} F(a) = \frac{21}{4},$$
$$\partial^{(1,0,0)} F(a) = a_2 a_3 - 5 = \frac{19}{12} \cdot \frac{21}{4} - 5 = \frac{53}{16}, \qquad \partial^{(0,1,0)} F(a) = a_1 a_3 - 1 = 14 - 1 = 13,$$
$$\partial^{(0,0,1)} F(a) = a_1 a_2 - 1 = \frac{8}{3} \cdot \frac{19}{12} - 1 = \frac{29}{9}, \qquad F(a) = 13 \cdot \frac{19}{12} - \left(\frac{40}{3} + \frac{21}{4} + 2\right) = \frac{247}{12} - \frac{247}{12} = 0.$$
Because $F$ is multiaffine, its Taylor expansion at $a$ is exact: for every $y = (y_1, y_2, y_3) \in \mathbb{R}_{++}^3$,
$$F(a + y) \;=\; \sum_{0 \le \mu \le (1,1,1)} \partial_x^\mu F(a)\, y^\mu \;\ge\; y_1 y_2 y_3 \;>\; 0.$$
Therefore $F(a + y) \ne 0$ for all $y \in \mathbb{R}_{++}^3$, so $a \in \operatorname{Ab}(p \boxplus^{(1,1,1)} r)$. Because $(q \boxplus^{(1,1,1)} r)(x_1, x_2, x_3) = F(x_3, x_2, x_1)$, exchanging the first and third coordinates gives $b = \left(\frac{21}{4}, \frac{19}{12}, \frac{8}{3}\right) \in \operatorname{Ab}(q \boxplus^{(1,1,1)} r)$. Moreover,
$$\langle w, a \rangle \;=\; \frac{8}{3} + 4 \cdot \frac{19}{12} + \frac{21}{4} \;=\; 9 + \frac{21}{4} \;=\; \frac{57}{4}, \qquad \langle w, a + b \rangle \;=\; 2 \cdot \frac{57}{4} \;=\; \frac{57}{2}.$$

**Part (3) (Exact rational weighted-certificate separation).** Let $f(x_1, x_2, x_3) := x_1 x_2 x_3 - \kappa(x_1 + x_3) - x_2 - 2$, where $\kappa = 1$ for $f = r$ and $\kappa = 5$ for $f = p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r$, and suppose $x = (x_1, x_2, x_3) \in \operatorname{Ab}(f)$. We first establish the partial-derivative inequalities $f(x) \ge 0$, $\partial_2 f(x) \ge 0$, $\partial_{23} f(x) \ge 0$, and $\partial_{12} f(x) \ge 0$ directly from Definition (7):

- As $t \to +\infty$, $f(x + (t, t, t)) = t^3 + O(t^2) > 0$. Since $t \mapsto f(x + (t, t, t))$ never vanishes on $(0, \infty)$, intermediate-value continuity gives $f(x + y) > 0$ for every $y \in \mathbb{R}_{++}^3$; sending $y \to 0^+$ yields $f(x) \ge 0$.
- Fix any $y \in \mathbb{R}_{++}^3$ and $i \in \{1, 2, 3\}$. Because $f$ is affine-linear in $x_i$, for every $T > 0$ we have $0 < f(x + y + T e_i) = f(x + y) + T \, \partial_i f(x + y)$; dividing by $T$ and sending $T \to +\infty$ yields $\partial_i f(x + y) \ge 0$, and sending $y \to 0^+$ gives $\partial_i f(x) \ge 0$.
- Applying the same $T e_j \to +\infty$ limit to $\partial_i f(x + y) \ge 0$ ($j \ne i$) gives $\partial_{ij} f(x + y) \ge 0$, hence $\partial_{ij} f(x) \ge 0$.

For $f(x) = (x_1 x_3 - 1) x_2 - \big(\kappa(x_1 + x_3) + 2\big)$, these inequalities read
$$\begin{aligned}&x_1 = \partial_{23} f(x) \ge 0, \qquad x_3 = \partial_{12} f(x) \ge 0, \qquad x_1 x_3 - 1 = \partial_2 f(x) \ge 0, \\ &(x_1 x_3 - 1) x_2 \ge \kappa(x_1 + x_3) + 2.\end{aligned} \tag{37}$$
Since $\kappa \ge 1$ and $x_1, x_3 \ge 0$, the right-hand side $\kappa(x_1 + x_3) + 2 \ge 2 > 0$ is strictly positive, so $x_1 x_3 - 1$ cannot vanish; thus $P := x_1 x_3 > 1$, $x_1 > 0$, $x_3 > 0$, and $S := x_1 + x_3$ satisfies $S^2 - 4 = (x_1 - x_3)^2 + 4(P - 1) > 0$, whence $S > 2$.

For any real constant $L$, multiplying $\langle w, x \rangle - L = x_1 + 4 x_2 + x_3 - L$ by $P - 1 = x_1 x_3 - 1 > 0$ and inserting (37) gives
$$\begin{aligned}(P - 1)\big(x_1 + 4 x_2 + x_3 - L\big) \;\ge\;& (P - 1)(S - L) + 4(\kappa S + 2) \\ =:\;& P_{\kappa, L}(x_1, x_3).\end{aligned} \tag{38}$$

- *Bound on $\operatorname{Ab}(r)$ ($\kappa = 1$, $L = 10$):* Here $P_{1, 10}(x_1, x_3) = (P + 3) S - (10 P - 18)$. Define the multiplier $M_r(x_1, x_3) := (P + 3) S + (10 P - 18) = (P - 1) S + 4(S - 2) + 10(P - 1) > 0$ (strictly positive since $P > 1$ and $S > 2$). Direct polynomial expansion over $\mathbb{Q}[x_1, x_3]$ (checked in `micro_test.py`) gives the identity
  $$\begin{aligned}M_r(x_1, x_3)\, P_{1, 10}(x_1, x_3) \;=\;& (x_1 x_3 + 3)^2 (x_1 - x_3)^2 + 4(x_1 x_3 - 1)(x_1 x_3 - 9)^2 \\ \ge\;& 0 \quad (x_1 x_3 > 1).\end{aligned} \tag{39}$$
  Dividing by $(P - 1) M_r(x_1, x_3) > 0$ in (38)–(39) proves $\langle w, d \rangle \ge 10$ for every $d \in \operatorname{Ab}(r)$ (with equality at $d = (3, 1, 3)$).

- *Bound on $\operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r)$ ($\kappa = 5$, $L = \frac{93}{5}$):* Here $P_{5, 93/5}(x_1, x_3) = (P + 19) S - \big(\frac{93}{5} P - \frac{133}{5}\big)$. Define the multiplier $M_{pqr}(x_1, x_3) := (P + 19) S + \big(\frac{93}{5} P - \frac{133}{5}\big) = (P + 19)(S - 2) + \frac{103}{5}(P - 1) + 32 > 0$. Direct polynomial expansion over $\mathbb{Q}[x_1, x_3]$ (checked in `micro_test.py`) gives the exact identity
  $$\begin{aligned}M_{pqr}(x_1, x_3)\, P_{5, 93/5}(x_1, x_3) \;=\;& (x_1 x_3 + 19)^2 (x_1 - x_3)^2 + 4(x_1 x_3 - 1)(x_1 x_3 - 24)^2 \\ &+ \frac{51}{25}\left(x_1 x_3 - \frac{781}{51}\right)^2 + \frac{57020}{51} \;>\; 0 \quad (x_1 x_3 > 1).\end{aligned} \tag{40}$$
  Dividing by $(P - 1) M_{pqr}(x_1, x_3) > 0$ in (38) and (40) proves $\langle w, c \rangle > \frac{93}{5}$ for every $c \in \operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r)$.

Therefore, for every $c \in \operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r)$ and every $d \in \operatorname{Ab}(r)$,
$$\begin{aligned}\langle w, c + d \rangle \;=\;& \langle w, c \rangle + \langle w, d \rangle \;>\; \frac{93}{5} + 10 \;=\; \frac{143}{5} \;=\; 28.6 \\ >\;& 28.5 \;=\; \frac{57}{2} \;=\; \langle w, a + b \rangle,\end{aligned}$$
proving that $a + b \notin \operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r) + \operatorname{Ab}(r)$ (Figure 1(b)).

**Part (4) (Extension to all dimensions $n \ge 4$).** Let $n \ge 4$ and write $x' := (x_1, x_2, x_3)$ and $\Pi(x_4, \dots, x_n) := \prod_{m=4}^n x_m$. Each of $P = p(x') \Pi$, $Q = q(x') \Pi$, and $R = r(x') \Pi$ is a product of real-stable polynomials (since $\operatorname{Im}(z_m) > 0 \implies z_m \ne 0$ for each $m \ge 4$), hence is real stable in $\mathbb{Q}^{(1^n)}[x_1, \dots, x_n]$ with $[x_1 \cdots x_n]\, P = [x_1 \cdots x_n]\, Q = [x_1 \cdots x_n]\, R = 1$.

For any $F(x) = f(x') \Pi(x_4, \dots, x_n)$ and $G(x) = g(x') \Pi(x_4, \dots, x_n)$, consider Definition (8) for $\gamma = (1^n)$: for each $m \in \{4, \dots, n\}$, $\left.\partial_{x_m}^{1 - \mu_m}(x_m)\right|_{x_m = 0}$ equals $1$ when $\mu_m = 0$ and equals $0$ when $\mu_m = 1$. Hence only terms with $\mu_4 = \cdots = \mu_n = 0$ survive in (8), yielding
$$(F \boxplus^{(1^n)} G)(x_1, \dots, x_n) \;=\; (f \boxplus^{(1,1,1)} g)(x_1, x_2, x_3) \prod_{m=4}^n x_m. \tag{41}$$
Furthermore, for any nonzero real-stable $f \in \mathbb{R}^{(1,1,1)}[x_1, x_2, x_3]$, we have $\operatorname{Ab}(f(x') \Pi) = \operatorname{Ab}(f) \times [0, \infty)^{n - 3}$:

- If $z' \in \operatorname{Ab}(f)$ and $z_m \ge 0$ for $m \ge 4$, then for all $y \in \mathbb{R}_{++}^n$, $f(z' + y') \ne 0$ and $\prod_{m=4}^n (z_m + y_m) > 0$, so $z \in \operatorname{Ab}(f \Pi)$.
- Conversely, if $z \in \operatorname{Ab}(f \Pi)$, then $f(z' + y') \prod_{m=4}^n (z_m + y_m) \ne 0$ for all $y \in \mathbb{R}_{++}^n$; fixing $y_m = 1$ ($m \ge 4$) shows $z' \in \operatorname{Ab}(f)$, and fixing any $y' \in \mathbb{R}_{++}^3$ (for which $f(z' + y') \ne 0$ since $z' \in \operatorname{Ab}(f)$) shows $\prod_{m=4}^n (z_m + y_m) \ne 0$ for all $y_4, \dots, y_n > 0$, forcing $z_m \ge 0$ for all $m \ge 4$.

Consequently, $\tilde{a} := (a_1, a_2, a_3, 0, \dots, 0) \in \operatorname{Ab}(P \boxplus^{(1^n)} R)$ and $\tilde{b} := (b_1, b_2, b_3, 0, \dots, 0) \in \operatorname{Ab}(Q \boxplus^{(1^n)} R)$, whereas $\tilde{a} + \tilde{b} = (a_1 + b_1, a_2 + b_2, a_3 + b_3, 0, \dots, 0)$ cannot belong to
$$\operatorname{Ab}(P \boxplus^{(1^n)} Q \boxplus^{(1^n)} R) + \operatorname{Ab}(R) \;=\; \Big(\operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r) + \operatorname{Ab}(r)\Big) \times [0, \infty)^{n - 3}$$
because its first three coordinates $a + b$ do not belong to $\operatorname{Ab}(p \boxplus^{(1,1,1)} q \boxplus^{(1,1,1)} r) + \operatorname{Ab}(r)$. $\square$

*Proof of Theorem 2.* Part (1) follows from the $n = 1$ calculation at the start of §4.1 and Lemma 4, and Part (2) follows from Lemma 5. $\square$

---

## 5. Verification

Two independently written Python 3 scripts (`micro_test.py` and `verify_independent.py`) check the polynomial identities and certificates used in Theorems 1 and 2 and finite instances of the inequalities. Both scripts use only Python 3 standard-library exact arithmetic (`int` and `fractions.Fraction`), contain zero floating-point literals or calls (verified by scanning their Python abstract syntax trees), set `sys.dont_write_bytecode = True`, and refuse execution under `python3 -O`.

### 5.1 Commands, Runtime, and Expected Output

Run in the archive's `verify/` folder (Apple Silicon, macOS, single thread, Python 3); Figure 1 is redrawn from the archive root by `python3 -B paper/figures/make_figure1.py` (needs NumPy and matplotlib):

```bash
# 1. Base-case control (n in {1,2,3} for Conjecture 2.4; gamma in {(1),(1,1)} for Conjecture 3.5; < 0.1 s)
python3 micro_test.py --base

# 2. Primary symbolic & rational certificate verifier (< 1 s)
python3 micro_test.py

# 3. Independent verifier & 17-mutation adversarial stress suite (< 2 s)
python3 verify_independent.py

# 4. Negative controls (each must fail with exit status 1)
python3 micro_test.py --mutate
python3 -O micro_test.py
python3 -O verify_independent.py
```

Expected stdout lines (matching archived logs in `logs/`):

- `micro_test.py --base`:
  `BASE_CASE_OK: Conjecture 2.4 holds for n in {1, 2, 3} and Conjecture 3.5 holds for gamma in {(1), (1, 1)} in exact Q.`

- `micro_test.py`:
  `CANDIDATE_OK: Certified Conjecture 2.4 counterexample for all n >= 4 (Euler resolvent -12*Q_3(z_*^2) nonnegative on the orthant) and Conjecture 3.5 counterexample for all n >= 3 in gamma=(1^n) (Hahn-Banach gap 143/5 - 57/2 = 1/10 > 0) with zero floating-point arithmetic.`

- `verify_independent.py`:
  `[UNIVARIATE] Cross-checked symmetric vs diff-op convolutions (n=2..7), Newton R_6(S), and 3-poly Sturm 4-tuples (n=4..7).`
  `[MULTIVARIATE] Verified 2^n bitmask convolutions, Sturm ray real-stability, and padding across n = 3, 4, 5, 6.`
  `[MUTATIONS] All 17/17 adversarial mutations killed in exact rational arithmetic.`
  `INDEPENDENT_VERIFICATION_COMPLETE: All univariate, multivariate, Sturm, bitmask, and 17/17 mutation checks passed.`

### 5.2 What the Code Checks and What It Does Not Check

- **What `micro_test.py` checks:** Exhaustive base-case refutation (`--base`) of all non-Horn subset $4$-tuples among the $16 + 256 + 4096 = 4368$ $4$-tuples $(I, L, J, K) \in \mathcal{P}([n])^4$ for $n \in \{1, 2, 3\}$ via certified rational root intervals alongside symbolic additivity for $\gamma \in \{(1), (1, 1)\}$; and symbolic expansion over custom exact multivariate polynomial rings over $\mathbb{Q}$ of (i) Euler's resolvent cubic $Q_3(z_*^2)$ for $\tilde{H}_4(y)$ and its exact factorization (18); (ii) the symbolic discriminant, $y = -1$ boundary, and vertex $-\frac{4}{n} \ge -1$ identities in $m = n - 4 \ge 0$ for the kernel $q_n(y)$ in (24)–(25), plus diagonal matrix non-Horn checks for $n = 4, \dots, 14$; (iii) symbolic bivariate additivity (31), discriminant slack (34), and degree-drop shift formulas in $\mathbb{R}^{(1, 1)}[x_1, x_2]$; and (iv) all nine Rayleigh polynomials $\Delta_{ij}(p), \Delta_{ij}(q), \Delta_{ij}(r)$, the multivariate convolutions (36), all eight Taylor partial derivatives at $a$ and $b$, and the two polynomial weighted certificate identities (39) and (40) certifying the gap $\frac{143}{5} - \frac{57}{2} = \frac{1}{10}$.
- **What `verify_independent.py` checks:** Completely independent implementations of (i) univariate $\boxplus^n$ via the symmetric coefficient formula $(p \boxplus^n q)_{n-m} = \sum_{j+k=m} \frac{(n-j)!(n-k)!}{n!(n-m)!} p_{n-j} q_{n-k}$, cross-checked against differential-operator expansion for $n = 2, \dots, 7$; (ii) on six shifted examples, Newton power-sum construction of the degree-$6$ pairwise-sum polynomial $R_6(s) = \prod_{1 \le i < j \le 4}(s - \tilde{\eta}_i - \tilde{\eta}_j)$ without using Euler's resolvent factorization; (iii) Euclidean Sturm-chain real-root isolation over $\mathbb{Q}[x]$ directly checking the $3$-polynomial $4$-tuple (10) across concrete rational test triples in degrees $n = 4, 5, 6, 7$; (iv) $2^n$ subset-bitmask multiaffine convolution and subset dynamic-programming Taylor shifts across dimensions $n = 3, 4, 5, 6$, plus Sturm real-rootedness checks along positive rational rays (in dimension three only; the dimension splits are sampled); and (v) $17$ adversarial mutation tests, all $17$ rejected.
- **What the code does not check:** The scripts verify the algebraic polynomial identities, rational witness memberships, finite-degree Sturm instances, and weighted certificate identities in exact rational arithmetic; they do not formally check the prose logical deductions (such as the interlacing and root-continuity reduction for arbitrary $n \ge 4$ in Lemma 3) inside an interactive theorem prover such as Lean 4.

---

## 6. Scope and Limits

1. **Other conjectures in [LR18]:** Theorem 1 determines the truth of Conjecture 2.4 of [LR18] for all degrees $n \ge 1$, and does not treat Conjecture 2.3 (whether $(I, I, J, K)$ is a valid $4$-tuple for *every* Horn's triple $(I, J, K)$). For Conjecture 2.5 (the singleton index sharpenings $(i, \max(j, k), j, k)$ and $(i, n + 1 - \max(j, k), j, k)$ for $i \ge j + k - 1$), a DataCite metadata record of He [He26b] (registered 2026-12-10, doi:10.5281/zenodo.25038303; Zenodo landing page HTTP 410 Gone) refutes the $l = \max(j, k)$ branch at $n = 11$, $(i, l, j, k) = (3, 2, 2, 2)$ using $p(x) = q(x) = x^7(x + 20)^4$ and $r(x) = x^9(x - 1)^2$; the $l = n + 1 - \max(j, k)$ branch is not treated here.
2. **Higher multi-degrees in Conjecture 3.5:** Theorem 2 determines the truth of Conjecture 3.5 of [LR18] across the multiaffine spaces $\mathbb{R}^{(1^n)}[x_1, \dots, x_n]$ for every dimension $n \ge 1$ ($n \in \{1, 2\}$ true; $n \ge 3$ false). Because the operator $\boxplus^\gamma$ in (8) depends explicitly on $\gamma$ through the evaluation factors $\partial_x^{\gamma - \mu} q(0)$, non-multiaffine multi-degrees with $\max_i \gamma_i \ge 2$—in particular bivariate spaces $\mathbb{R}^{(\gamma_1, \gamma_2)}[x_1, x_2]$ with $\max(\gamma_1, \gamma_2) \ge 2$, such as $\gamma = (2, 1)$ or $\gamma = (2, 2)$—are not treated by Theorem 2.
3. **Source accessibility, peer-review, and formalization status:** All four primary articles and preprints used in proofs ([LR18], [MSS15], [MSS22], [Brä07]) were read directly in their full LaTeX sources. `[Wal22]` was not read directly and is mentioned in §1 only for historical context as cited in [LR18, Introduction, p. 1] and [MSS22, Section 1.1, p. 3]. For `[He26a]` and `[He26b]`, the Zenodo landing pages return HTTP 410 Gone, so only their public DataCite metadata abstracts could be read and no archived files or scripts were accessible. The mathematical proofs in §§3–4 are prose proofs backed by exact rational verification scripts (checked by AI referees, not peer reviewed) and have not yet been formalized in Lean 4.

---

## 7. AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

## 8. References

- **[Brä07]** Petter Brändén, *Polynomials with the half-plane property and matroid theory*, Advances in Mathematics **216** (2007), no. 1, 302–320, doi:10.1016/j.aim.2007.05.011, arXiv:math/0605678v4.
- **[He26a]** Zixuan He, *A three-variable counterexample to Leake–Ryder Conjecture 3.5 on finite free convolution*, Zenodo / DataCite metadata record (2026-12-05), doi:10.5281/zenodo.24859650 (Zenodo landing page HTTP 410 Gone; cited from the public DataCite abstract).
- **[He26b]** Zixuan He, *A degree-eleven counterexample to singleton finite-free root submodularity*, Zenodo / DataCite metadata record (2026-12-10), doi:10.5281/zenodo.25038303 (Zenodo landing page HTTP 410 Gone; cited from the public DataCite abstract).
- **[LR18]** Jonathan Leake and Nick Ryder, *On the Further Structure of the Finite Free Convolutions*, preprint (2018), arXiv:1811.06382v1.
- **[MSS15]** Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Interlacing families II: Mixed characteristic polynomials and the Kadison–Singer problem*, Annals of Mathematics **182** (2015), no. 1, 327–350, doi:10.4007/annals.2015.182.1.8, arXiv:1306.3969v4.
- **[MSS22]** Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of polynomials*, Probability Theory and Related Fields **182** (2022), 807–848, doi:10.1007/s00440-021-01105-w, arXiv:1504.00350v2.
- **[Wal22]** Joseph L. Walsh, *On the location of the roots of certain types of polynomials*, Transactions of the American Mathematical Society **24** (1922), no. 3, 163–180, doi:10.1090/S0002-9947-1922-1501220-0 (as cited in [LR18, Introduction, p. 1] and [MSS22, Section 1.1, p. 3]).
