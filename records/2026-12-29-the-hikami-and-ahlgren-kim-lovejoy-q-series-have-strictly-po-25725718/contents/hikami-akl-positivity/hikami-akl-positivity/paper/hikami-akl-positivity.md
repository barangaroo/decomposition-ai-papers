---
title: 'The Hikami and Ahlgren–Kim–Lovejoy $q$-series have strictly positive integer coefficients under the substitutions $1-q$, $1/(1+q)$ and $(1-q)/(1+q)$'
subtitle: 'A proof of parts (2) and (3) of Conjecture 4.1 of Goswami, Jha, Kim and Osburn (for the Ahlgren–Kim–Lovejoy definition of the series in part (3)); together with Theorem 2.4 of Chicharro Gordo, all three parts of that conjecture hold'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "29 December 2026 · doi:10.5281/zenodo.25725718 · Preprint, not peer reviewed"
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
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

We prove parts (2) and (3) of Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (*Math. Z.* **304** (2023), Paper No. 57; arXiv:2204.02628v2, p. 15), showing that all three rational substitutions $q \mapsto 1 - q$, $q \mapsto \frac{1}{1 + q}$, and $q \mapsto \frac{1 - q}{1 + q}$ yield power series with strictly positive integer coefficients across both families (whereas some other rational substitutions with $R(0) = 1$ and $R'(0) = -1$ fail, such as $[q^2] F\!\left(\frac{1 + q}{1 + 2q}\right) = 0$ and $[q^2] F\!\left(\frac{1 + 2q}{1 + 3q}\right) = -1$). Specifically, for every integer $m \ge 1$ and every integer $0 \le \ell \le m - 1$, all coefficients in $\mathbb{Z}[[q]]$ of Hikami's Andrews-Gordon Habiro series $X_m^{(\ell)}(1 - q)$, $X_m^{(\ell)}\!\left(\frac{1}{1 + q}\right)$, and $X_m^{(\ell)}\!\left(\frac{1 - q}{1 + q}\right)$ are strictly positive integers (Theorem 1). For every integer $k \ge 1$, all coefficients in $\mathbb{Z}[[q]]$ of the Ahlgren-Kim-Lovejoy $q$-series $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ and $\mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$ generalizing Entry 9.5.2 of Ramanujan's lost notebook are strictly positive integers (Theorem 2), joining Corollary 3.6 of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, p. 12) for $\mathscr{G}_k(1 - q)$ (which our moment bound also recovers). Combined with Theorem 2.4 of Chicharro Gordo (arXiv:2612.41011v1, 24 December 2026, p. 4), which established part (1) for the torus-knot family $\mathscr{F}_t$ ($t \ge 1$) and, combined with Hikami's expansion at $q = 1$, also gives the boundary slice $\ell = 0$ of part (2), Corollary 1 establishes all three parts of Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (with $\mathscr{G}_k$ as defined by Ahlgren, Kim, and Lovejoy, the series to which Corollary 3.6 and Table 8 of Goswami, Jha, Kim, and Osburn refer; the variant with the exponent printed in their Eq. (3.18) is a different series, which we do not treat). Our proof adapts the falling-factorial moment criterion of Chicharro Gordo (arXiv:2612.41011v1, Section 5, Lemma 5.1, pp. 9-10) and supplies two Euler-product mechanisms needed beyond torus knots: for $X_m^{(\ell)}$, we prove that $(1 - z) K_{2m+1, \ell+1}(y)$ has all nonnegative Taylor coefficients if and only if $3(\ell + 1) \le 2m + 1$, whereas pairing only the first numerator zero with the first denominator pole yields a universal attenuated ratio bound with attenuation factor $1 - \frac{(\ell+1)^2}{(2m+1)^2} > \frac{3}{4}$ across the entire triangle $0 \le \ell \le m - 1$; for $\mathscr{G}_k$, every zero of $\cos(y / 2)$ cancels an odd-multiple pole of $\sec((2k + 1) y / 2)$, rendering $(1 - w) K_{\mathscr{G}_k}(y)$ log-positive for all $k \ge 1$ (Proposition 1). Two independent zero-float Python verifiers confirm the exact rational moment inequalities across $120$ Hikami pairs and $25$ Ahlgren-Kim-Lovejoy series and cross-check $729$ power-series coefficients directly from the defining $q$-hypergeometric multisums against Bernoulli-Hurwitz $L$-values; the general parameter proofs are written on paper and are not peer reviewed.

# 1. Introduction and prior work

Let $(x; q)_n := \prod_{r=1}^n (1 - x q^{r-1})$ and $\begin{bmatrix} n \\ c \end{bmatrix}_q := \frac{(q; q)_n}{(q; q)_c (q; q)_{n-c}}$ for $0 \le c \le n$ (and $0$ otherwise). The Kontsevich-Zagier series
$$F(q) := \sum_{n=0}^\infty (q; q)_n$$
terminates at every root of unity and defines an element of the Habiro ring $\widehat{\mathbb{Z}[q]} = \varprojlim_N \mathbb{Z}[q] / ((q; q)_N)$ (Habiro 2004, doi:10.2977/prims/1145475444; Zagier 2001, doi:10.1016/S0040-9383(00)00005-7, as cited in Goswami, Jha, Kim, and Osburn 2023, Section 1). Its formal expansion around $q = 1$ under the three rational substitutions $q \mapsto 1 - X$, $q \mapsto \frac{1}{1 + X}$, and $q \mapsto \frac{1 - X}{1 + X}$ produces three positive integer sequences of combinatorial interest: the Fishburn numbers $F(1 - X) = 1 + X + 2X^2 + 5X^3 + 15X^4 + \cdots$, the primitive Fishburn matrix counts $F\!\left(\frac{1}{1 + X}\right) = 1 + X + X^2 + 2X^3 + 5X^4 + \cdots$ (Hwang and Jin 2021, doi:10.1016/j.jcta.2021.105413, as cited in Chicharro Gordo 2026, arXiv:2612.41011v1, Section 2, p. 4), and the expansion $F\!\left(\frac{1 - X}{1 + X}\right) = 1 + 2X + 6X^2 + 26X^3 + 142X^4 + \cdots$ (Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Sections 1 and 4, pp. 1-3, 13-15). Positivity under these three substitutions is delicate: general rational Möbius substitutions $q = R(X)$ satisfying $R(0) = 1$ and $R'(0) = -1$ need not preserve positivity, since $F\!\left(\frac{1 + X}{1 + 2X}\right) = 1 + X + 0 X^2 + X^3 + X^4 + O(X^5)$ and $F\!\left(\frac{1 + 2X}{1 + 3X}\right) = 1 + X - X^2 + 2X^3 - 3X^4 + 8X^5 - 11X^6 + O(X^7)$.

Goswami, Jha, Kim, and Osburn (2023, doi:10.1007/s00209-023-03307-5; arXiv:2204.02628v2) derived asymptotic formulas as $n \to \infty$ for the $(1 - q)$-expansion coefficients of general $q$-series admitting strange identities, and applied their asymptotic method to three infinite families:

1. The $T(3, 2^t)$ torus-knot family $\mathscr{F}_t(q)$ ($t \ge 1$) of Bijaoui, Boden, Myers, Osburn, Rushworth, Tronsgard, and Zhou (2021, doi:10.1016/j.jcta.2020.105355, as cited in Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Section 3.1, p. 7, and Eq. (3.5)-(3.6), p. 8).
2. Hikami's $m$-fold $q$-hypergeometric multisum family associated with half-derivatives of the Andrews-Gordon identities (Hikami 2006, doi:10.1007/s11139-006-6506-1; arXiv:math/0303250v2, Eq. (11), p. 3; Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Section 3.2, p. 9), defined for integers $m \ge 1$ and $0 \le \ell \le m - 1$ by
   $$X_m^{(\ell)}(q) := \sum_{k_1, k_2, \dots, k_m \ge 0} (q; q)_{k_m} q^{k_1^2 + \cdots + k_{m-1}^2 + k_{\ell+1} + \cdots + k_{m-1}} \prod_{i=1}^{m-1} \begin{bmatrix} k_{i+1} + \delta_{i,\ell} \\ k_i \end{bmatrix}_q,$$
   where $\delta_{i,\ell}$ denotes the Kronecker delta ($\delta_{i,\ell} = 1$ if $i = \ell$ and $0$ otherwise). For $\ell = 0$, $\delta_{i,0} = 0$ for every $1 \le i \le m - 1$; for $m = 1$ and $\ell = 0$, the empty product over $1 \le i \le 0$ and empty inner exponent sum yield $X_1^{(0)}(q) = \sum_{k_1 \ge 0} (q; q)_{k_1} = F(q)$.
3. The Ahlgren-Kim-Lovejoy $q$-series family generalizing Entry 9.5.2 of Ramanujan's lost notebook (Ahlgren, Kim, and Lovejoy 2019, doi:10.1007/s00026-019-00447-6; arXiv:1812.02922v1, Section 1, p. 4, and Section 5.2, p. 12; Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Section 3.3, p. 11), defined for integers $k \ge 1$ by
   $$\mathscr{G}_k(q) := \sum_{n_k \ge n_{k-1} \ge \cdots \ge n_1 \ge 0} q^{n_k + 2n_{k-1}^2 + 2n_{k-1} + \cdots + 2n_1^2 + 2n_1} (q; q^2)_{n_k} \begin{bmatrix} n_k \\ n_{k-1} \end{bmatrix}_{q^2} \cdots \begin{bmatrix} n_2 \\ n_1 \end{bmatrix}_{q^2}.$$
   (In Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Eq. (3.18), p. 11, the exponent is printed with $+ n_{k-1}$ in place of $+ 2n_{k-1}$; Corollary 3.6 and Eq. (3.19)-(3.21) on p. 12 and the numerical values in Table 8 on p. 15 of that paper correspond to the definition above from Ahlgren, Kim, and Lovejoy 2019, arXiv:1812.02922v1, Section 5.2, p. 12.)

Using explicit asymptotic error bounds and finite degree checks, Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2) established full-degree positivity of the substitution $1 - q$ for $\mathscr{F}_t$ when $1 \le t \le 500$ (Remark 3.2, p. 9), for $X_m^{(\ell)}$ when $1 \le m \le 500$ (Remark 3.4, p. 11) as well as along infinitely many rational slopes $\frac{1}{2} \le c \le 1$ with $\ell = c m + d$ satisfying their $N_{m,\ell} = 0$ criterion (Remark 3.5 and Eq. (3.16)-(3.17), p. 11, explicitly working out $\ell = m - 1$ for all $m \ge 1$ and $\ell = \frac{m - 1}{2}$ for all odd $m \ge 1$), and for $\mathscr{G}_k(1 - q)$ across all $k \ge 1$ and all degrees $n \ge 0$ (Corollary 3.6, p. 12). For the substitutions $\frac{1}{1 + q}$ and $\frac{1 - q}{1 + q}$, they proved eventual positivity in high degree for each fixed series (Section 4, pp. 13-15). Accordingly, in Conjecture 4.1 (Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, p. 15), they conjectured full-degree coefficient positivity of: (1) $\mathscr{F}_t(1 - q)$, $\mathscr{F}_t\!\left(\frac{1}{1 + q}\right)$, and $\mathscr{F}_t\!\left(\frac{1 - q}{1 + q}\right)$ for all $t \ge 1$; (2) $X_m^{(\ell)}(1 - q)$, $X_m^{(\ell)}\!\left(\frac{1}{1 + q}\right)$, and $X_m^{(\ell)}\!\left(\frac{1 - q}{1 + q}\right)$ for all $m \ge 1$ and $0 \le \ell \le m - 1$; and (3) $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ and $\mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$ for all $k \ge 1$.

On 24 December 2026, Chicharro Gordo (arXiv:2612.41011v1, Theorem 2.4, p. 4) proved that for every positive torus knot $T(s, t)$ ($\gcd(s, t) = 1$, $s, t \ge 2$), the normalized Habiro element $P_{s,t}(q) = q^{-g} H_{T(s,t)}(q)$ has strictly positive integer coefficients under all three substitutions. Since the expansion of $P_{3, 2^t}$ at $q = 1$ agrees with that of $\mathscr{F}_t$ (Chicharro Gordo, p. 4), this proves Conjecture 4.1(1) for $\mathscr{F}_t$ ($t \ge 1$). Chicharro Gordo does not discuss Hikami's family; but comparing his expansion of $P_{2, 2m+1}$ at $q = 1$ (his Section 5.2) with Hikami's Theorem 2 for $\ell = 0$ shows that the two expansions agree, so his theorem also gives the $\ell = 0$ boundary slice $X_m^{(0)}$ of Conjecture 4.1(2); this identification is ours (Theorem 1 below covers $\ell = 0$ independently). For $1 - q$, Goswami, Jha, Kim, and Osburn stated Conjecture 4.1(2) as proved for $1 \le m \le 500$ (Remark 3.4) and along the slopes of Remark 3.5 (but see the paragraph beginning “Two further cases” below, which covers all $m$). Conjecture 4.1(2) under $\frac{1}{1 + q}$ and $\frac{1 - q}{1 + q}$ for $m \ge 2$ and $1 \le \ell \le m - 1$, outside the slices $(\ell + 1) \mid (2m + 1)$ discussed in that paragraph, and all of Conjecture 4.1(3) for $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ and $\mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$ ($k \ge 1$), remained open.

Our moment reduction follows the falling-factorial framework of Chicharro Gordo (arXiv:2612.41011v1, Section 5, Subsection 5.1, Eq. (5.1) and Lemma 5.1, pp. 9-10). Extending that framework to $X_m^{(\ell)}$ ($1 \le \ell \le m - 1$) and $\mathscr{G}_k$ ($k \ge 1$) requires overcoming a structural obstruction visible in Figure 1(a). For torus knots $T(s, t)$, Chicharro Gordo bounds moment ratios $D_j / D_{j-1}$ via the unattenuated first-pole inequality $\tilde{c}_j \ge \tilde{c}_{j-1}$, equivalently nonnegativity of all Taylor coefficients $\beta_n$ of $(1 - z) K(y)$. For Hikami's trigonometric kernel $K_{2m+1, \ell+1}(y) = \frac{\sin(2(\ell+1)y)}{2(\ell+1)y \cos((2m+1)y)}$ in the normalized variable $z = \left(\frac{2(2m+1)y}{\pi}\right)^2$, we prove in Proposition 1(a) that $(1 - z) K_{2m+1, \ell+1}(y)$ has nonnegative Taylor coefficients if and only if the root-spacing parameter $\rho_{m,\ell} := \frac{\ell + 1}{2m + 1}$ satisfies $\rho_{m,\ell} \le \frac{1}{3}$. Whenever $\frac{1}{3} < \rho_{m,\ell} < \frac{1}{2}$ (which occurs for every $m \ge 2$ and $\lfloor (2m + 1)/3 \rfloor \le \ell \le m - 1$), $(1 - z) K_{2m+1, \ell+1}(y)$ has a real zero at $z_1 = \rho_{m,\ell}^{-2} \in (4, 9)$ strictly inside its disk of holomorphy $|z| < 9$, forcing negative Taylor coefficients (for example $\beta_1 < 0$ at $(m, \ell) = (2, 1)$, and $\beta_1 > 0$ followed by $\beta_2 < 0$ at $(m, \ell) = (5, 3)$). In Lemma 2(b) we show that pairing the single intrusive zero $z_1$ directly with the first pole $z = 1$, while injecting all higher zeros (located at $\sqrt{z} = h \rho_{m,\ell}^{-1} > 4$, $h \ge 2$) into the higher odd poles (at $\sqrt{z} \in \{3, 5, 7, \dots\}$, that is, $z \in \{9, 25, 49, \dots\}$), yields a universal attenuated ratio bound $\tilde{c}_j > (1 - \rho_{m,\ell}^2) \tilde{c}_{j-1} > \frac{3}{4} \tilde{c}_{j-1}$ across the entire triangle $0 \le \ell \le m - 1$. Because $m \ge 2$ supplies $2m + 1 \ge 5$, the factor $\frac{3}{4}(2m + 1) \ge \frac{15}{4} > 3$ more than compensates for the $\frac{3}{4}$ attenuation in Lemma 3(b). For $\mathscr{G}_k$, Proposition 1(b) shows that the weight-zero kernel $K_{\mathscr{G}_k}(y) = \frac{\cos(y/2)}{\cos((2k+1)y/2)}$ exhibits exact odd-divisor cancellation of every numerator zero against a denominator pole, making $(1 - w) K_{\mathscr{G}_k}(y)$ log-positive for every $k \ge 1$.

Two further cases of Theorem 1 follow from known results. First, for the substitution $1 - q$, Corollary 3.3 of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, p. 10) gives $X_m^{(\ell)}(1 - q) > 0$ coefficientwise whenever $(-1)^n\bigl[B_{2n+2}(a) - B_{2n+2}(b)\bigr] \ge 0$ for $0 \le n < N_{m,\ell}$, where $a = \frac{2m - 2\ell - 1}{8m + 4}$ and $b = \frac{2m + 2\ell + 3}{8m + 4}$. Since $0 < a < b < \frac{1}{2}$ and $\frac{d}{dx}(-1)^n B_{2n+2}(x) = -(2n + 2)(-1)^{n+1} B_{2n+1}(x) < 0$ on $(0, \frac{1}{2})$ (for $n \ge 2$ by DLMF Eq. 24.9.4; for $n = 0, 1$ directly from $B_1(x) = x - \frac{1}{2}$ and $B_3(x) = x(x - \frac{1}{2})(x - 1)$), this condition holds for every $n$, so the $1 - q$ case of Theorem 1 already follows from their Corollary 3.3, although they state it only for $1 \le m \le 500$ (Remark 3.4) and along the slopes of Remark 3.5. Second, if $L = \ell + 1$ divides $M = 2m + 1$, write $M = L M'$; then $K_{M, L}(y) = K_{M', 1}(L y)$, $\lambda_{m,\ell} = L \lambda_{(M'-1)/2, 0}$ and $D_j(m, \ell) = L^j D_j(\frac{M' - 1}{2}, 0)$ in Lemma 3(b), so $X_m^{(\ell)}(e^{-u}) = L\, X_{(M'-1)/2}^{(0)}(e^{-L u})$ as formal series; for each substitution $q = R(X)$ with $R \in \{1 - X, \frac{1}{1 + X}, \frac{1 - X}{1 + X}\}$ we have $R(X)^L = \frac{1}{1 + Y}$ with $Y = R(X)^{-L} - 1$, a series with nonnegative coefficients and positive linear term, so positivity of $X_{(M'-1)/2}^{(0)}\bigl(\frac{1}{1 + Y}\bigr)$ in $Y$ gives positivity of $X_m^{(\ell)}(R(X))$ in $X$; these slices therefore follow from the slice $\ell = 0$ (for example $X_4^{(2)}(q) = 3F(q^3)$ at $q = 1$). Theorems 1 and 2 cover all of these cases by a single argument.

We found no earlier proof of Theorem 1 for the substitutions $\frac{1}{1 + q}$ and $\frac{1 - q}{1 + q}$ when $m \ge 2$, $1 \le \ell \le m - 1$ and $(\ell + 1) \nmid (2m + 1)$, Theorem 2, Corollary 1, or Proposition 1 (searched arXiv, OpenAlex including works citing Goswami, Jha, Kim, and Osburn 2023 and Chicharro Gordo 2026, zbMATH, TheoremSearch, Zenodo, DataCite, Figshare, Hexagon, and GitHub repositories, issues, and pull requests on 2026-12-28); this is not a claim of priority.

![Exact rational mechanism underlying Lemma 2, Proposition 1, and Lemma 3, generated by `paper/figures/make_figure1.py` from exact rational Taylor coefficients. Panel (a) plots the minimum pole-normalized ratio $\min_{1 \le j \le 11} \tilde{c}_j / \tilde{c}_{j-1}$ against $\rho_{m,\ell} = (\ell + 1)/(2m + 1)$ across all $78$ Hikami pairs with $1 \le m \le 12$: the $52$ pairs with $\rho_{m,\ell} \le 1/3$ satisfy the unattenuated bound $\tilde{c}_j / \tilde{c}_{j-1} \ge 1$, whereas all $26$ pairs with $1/3 < \rho_{m,\ell} < 1/2$ break the unattenuated bound (including $X_5^{(3)}$ where $\beta_1 > 0$ and $\beta_2 < 0$) while remaining strictly above the Lemma 2(b) attenuation curve $1 - \rho_{m,\ell}^2 > 3/4$. Panel (b) plots the exact rational moment-ratio surplus $D_j / D_{j-1} - S_j \ge 0$ for $1 \le j \le 7$ across five representative series, showing equality $D_1 - S_1 = 0$ at $X_1^{(0)}$ and $\mathscr{G}_1$ and strict positivity elsewhere.](figures/figure1_euler_attenuation.pdf){fig-alt="Figure 1: minimum normalized kernel coefficient ratios against the root-spacing parameter, and moment-ratio surpluses"}

| Source | Series and parameter scope | Substitutions covered | Statement established |
| :--- | :--- | :--- | :--- |
| Zagier (2001, doi:10.1016/S0040-9383(00)00005-7, as cited in Goswami et al. 2023, §1) | $F(q) = X_1^{(0)}(q)$ | $1 - q$ | Asymptotic formula for the Fishburn numbers $\xi(n)$ |
| Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, Remarks 3.2, 3.4, 3.5; Corollary 3.6; §4) | $\mathscr{F}_t$ ($1 \le t \le 500$); $X_m^{(\ell)}$ ($1 \le m \le 500$, plus slopes $1/2 \le c \le 1$ with $N_{m,\ell}=0$ such as $\ell=m-1$ and odd-$m$ $\ell=(m-1)/2$); $\mathscr{G}_k$ (all $k \ge 1$) | $1 - q$ (all degrees on stated ranges, including all $k \ge 1$ for $\mathscr{G}_k$); $\frac{1}{1+q}$, $\frac{1-q}{1+q}$ (eventual in $n$) | Full-degree positivity of $\mathscr{G}_k(1 - q)$ for all $k \ge 1$ and of $\mathscr{F}_t(1-q)$, $X_m^{(\ell)}(1-q)$ on stated ranges; eventual positivity for each fixed series; poses Conjecture 4.1(1)-(3) |
| Chicharro Gordo (2026, arXiv:2612.41011v1, Theorem 2.4, p. 4) | $P_{s,t}(q)$ for all coprime $s, t \ge 2$ (expansions at $q = 1$ agree with those of $\mathscr{F}_r$ for $(s,t) = (3, 2^r)$, and, by our comparison with Hikami's Theorem 2, of $X_m^{(0)}$ for $(s,t) = (2, 2m+1)$) | $1 - q$, $\frac{1}{1+q}$, $\frac{1-q}{1+q}$ | Strict integer positivity in all degrees for all torus-knot Habiro series; proves Conjecture 4.1(1); with our comparison, also the $\ell = 0$ slice of 4.1(2) |
| This paper (Theorem 1, Theorem 2, Corollary 1, Proposition 1) | $X_m^{(\ell)}$ for all $m \ge 1$, $0 \le \ell \le m - 1$; $\mathscr{G}_k$ for all $k \ge 1$ | $1 - q$, $\frac{1}{1+q}$, $\frac{1-q}{1+q}$ for $X_m^{(\ell)}$; $\frac{1}{1+q}$, $\frac{1-q}{1+q}$ for $\mathscr{G}_k$ as defined by Ahlgren, Kim, and Lovejoy (recovering $1 - q$) | Strict integer positivity in all degrees for all $X_m^{(\ell)}$ (Conjecture 4.1(2)) and for $\mathscr{G}_k(1/(1+q))$, $\mathscr{G}_k((1-q)/(1+q))$ (Conjecture 4.1(3), completing Conjecture 4.1), plus the exact $\rho_{m,\ell} \le 1/3$ dichotomy and log-positivity of $(1 - w)K_{\mathscr{G}_k}$ for all $k$; the $1 - q$ case of Conjecture 4.1(2) also follows from Corollary 3.3 of Goswami, Jha, Kim, and Osburn (Section 1) |

*Table 1.* Comparison of Theorem 1, Theorem 2, Corollary 1, and Proposition 1 against prior results on Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (2023).

# 2. Results

Throughout this section, for a formal power series $U(q) \in \mathbb{Z}[[1 - q]]$, the expressions $U(1 - q)$, $U\!\left(\frac{1}{1 + q}\right)$, and $U\!\left(\frac{1 - q}{1 + q}\right)$ denote the formal power series in $\mathbb{Z}[[q]]$ obtained by substituting $1 - q \mapsto q$, $1 - q \mapsto \frac{q}{1 + q} = \sum_{r=1}^\infty (-1)^{r-1} q^r$, and $1 - q \mapsto \frac{2q}{1 + q} = 2 \sum_{r=1}^\infty (-1)^{r-1} q^r$, respectively. Theorem 1 establishes strict integer coefficient positivity under all three substitutions for $X_m^{(\ell)}$, and Theorem 2 establishes strict integer coefficient positivity under $\frac{1}{1 + q}$ and $\frac{1 - q}{1 + q}$ for $\mathscr{G}_k$ (joining Corollary 3.6 of Goswami, Jha, Kim, and Osburn 2023 for $\mathscr{G}_k(1 - q)$, which our proof also recovers).

**Theorem 1.** For every integer $m \ge 1$ and every integer $0 \le \ell \le m - 1$, all coefficients in $\mathbb{Z}[[q]]$ of the three formal power series
$$X_m^{(\ell)}(1 - q), \qquad X_m^{(\ell)}\!\left(\frac{1}{1 + q}\right), \qquad X_m^{(\ell)}\!\left(\frac{1 - q}{1 + q}\right)$$
are strictly positive integers.

**Theorem 2.** For every integer $k \ge 1$, all coefficients in $\mathbb{Z}[[q]]$ of the two formal power series
$$\mathscr{G}_k\!\left(\frac{1}{1 + q}\right), \qquad \mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$$
are strictly positive integers. (Our proof via Lemma 1 and Lemma 3(c) also gives strict integer positivity of $\mathscr{G}_k(1 - q)$ for every $k \ge 1$, recovering Corollary 3.6 of Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, p. 12.)

**Corollary 1.** Combining Theorem 2.4 of Chicharro Gordo (arXiv:2612.41011v1, p. 4) for $\mathscr{F}_t$ ($t \ge 1$) with Theorem 1 for $X_m^{(\ell)}$ ($m \ge 1$, $0 \le \ell \le m - 1$) and Theorem 2 for $\mathscr{G}_k$ ($k \ge 1$), all three parts (1), (2), and (3) of Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (*Math. Z.* **304** (2023), Paper No. 57; arXiv:2204.02628v2, p. 15) hold in every degree and for all parameter values (with $\mathscr{G}_k$ as defined by Ahlgren, Kim, and Lovejoy, the series to which Corollary 3.6 and Table 8 of Goswami, Jha, Kim, and Osburn refer; the variant with the exponent printed in their Eq. (3.18) is a different series, which we do not treat).

The structural contrast between the trigonometric moment kernels of $X_m^{(\ell)}$ and $\mathscr{G}_k$ is captured by the following proposition.

**Proposition 1.**
**(a)** For integers $m \ge 1$ and $0 \le \ell \le m - 1$, define
$$K_{2m+1, \ell+1}(y) := \frac{\sin(2(\ell + 1) y)}{2(\ell + 1) y \cos((2m + 1) y)} \qquad \left(|y| < \frac{\pi}{2(2m + 1)}\right),$$
and set $z = \left(\frac{2(2m + 1) y}{\pi}\right)^2$. The function $(1 - z) K_{2m+1, \ell+1}(y) = \sum_{n=0}^\infty \beta_n(m, \ell) z^n$ is holomorphic on the disk $|z| < 9$, and satisfies $\beta_n(m, \ell) \ge 0$ for all $n \ge 0$ if and only if $3(\ell + 1) \le 2m + 1$. Whenever $3(\ell + 1) > 2m + 1$, there exists at least one index $n \ge 1$ with $\beta_n(m, \ell) < 0$.

**(b)** For every integer $k \ge 1$, define
$$K_{\mathscr{G}_k}(y) := \frac{\cos(y / 2)}{\cos((2k + 1) y / 2)} \qquad \left(|y| < \frac{\pi}{2k + 1}\right),$$
and set $w = \left(\frac{(2k + 1) y}{\pi}\right)^2$. On the disk $|w| < 9$, $(1 - w) K_{\mathscr{G}_k}(y)$ admits the Euler product and log-positive expansion
$$(1 - w) K_{\mathscr{G}_k}(y) = \prod_{\substack{r \ge 1 \\ (2k + 1) \nmid (2r + 1)}} \left(1 - \frac{w}{(2r + 1)^2}\right)^{-1} = \exp\!\left(\sum_{n=1}^\infty \frac{\gamma_n(k)}{n} w^n\right),$$
where $\gamma_n(k) := \sum_{r \ge 1,\, (2k+1) \nmid (2r+1)} (2r + 1)^{-2n} > 0$ for all $n \ge 1$. Consequently, in $K_{\mathscr{G}_k}(y) = \sum_{j=0}^\infty c_j(\mathscr{G}_k) y^{2j}$, every Taylor coefficient ratio satisfies $c_j(\mathscr{G}_k) > \frac{(2k + 1)^2}{\pi^2} c_{j-1}(\mathscr{G}_k) > 0$ for all $j \ge 1$.

The proofs of Theorem 1 and Theorem 2 rest on the following three lemmas.

**Lemma 1.** (Falling-factorial moment criterion; adapted from Chicharro Gordo, arXiv:2612.41011v1, Section 5, Lemma 5.1, pp. 9-10.) Let $U(q) \in \mathbb{Z}[[1 - q]]$ be a formal power series whose formal composition under $1 - q = 1 - e^{-u} \in u \mathbb{Q}[[u]]$ takes the form
$$U(e^{-u}) = C e^{\lambda u} \sum_{j=0}^\infty D_j \frac{u^j}{j!}$$
with real constants $C > 0$, $\lambda \ge 0$, $D_0 = 1$, and $D_j > 0$ for all $j \ge 1$. Set $\delta := \lambda - \lfloor \lambda \rfloor \in [0, 1)$ and define
$$S_j := \frac{j(j + 1)}{2} - j \delta \qquad (j \ge 1).$$
If $D_j \ge S_j D_{j-1}$ for every integer $j \ge 1$, then all coefficients in $\mathbb{Z}[[X]]$ of $U(1 - X)$, $U\!\left(\frac{1}{1 + X}\right)$, and $U\!\left(\frac{1 - X}{1 + X}\right)$ are strictly positive integers.

**Lemma 2.** Let $M \ge 3$ be an odd integer and let $L \ge 1$ be an integer satisfying $2L < M$. Write
$$K_{M, L}(y) := \frac{\sin(2L y)}{2L y \cos(M y)} = \sum_{j=0}^\infty c_j(M, L) y^{2j} \qquad \left(|y| < \frac{\pi}{2M}\right).$$
**(a)** If $3L \le M$, then $c_0(M, L) = 1$ and $c_j(M, L) \ge \frac{4M^2}{\pi^2} c_{j-1}(M, L) > 0$ for all $j \ge 1$.

**(b)** For all $(M, L)$ with $2L < M$, set $\alpha_{M, L} := 1 - \frac{L^2}{M^2} > \frac{3}{4}$. Then $c_0(M, L) = 1$ and for all $j \ge 1$,
$$c_j(M, L) > \frac{4M^2}{\pi^2} \alpha_{M, L} c_{j-1}(M, L) > \frac{3M^2}{\pi^2} c_{j-1}(M, L) > 0.$$

**Lemma 3.**
**(a)** The constant $\pi$ satisfies $\pi < \frac{22}{7}$ and $\pi^2 < \frac{484}{49} < 10$.

**(b)** For every integer $m \ge 1$ and every integer $0 \le \ell \le m - 1$, Hikami's formal expansion $X_m^{(\ell)}(e^{-u}) = (\ell + 1) e^{\lambda_{m,\ell} u} \sum_{j=0}^\infty D_j(m, \ell) \frac{u^j}{j!}$ with $\lambda_{m,\ell} = \frac{(2m - 2\ell - 1)^2}{8(2m + 1)}$ and $\delta_{m,\ell} = \lambda_{m,\ell} - \lfloor \lambda_{m,\ell} \rfloor$ satisfies $D_0(m, \ell) = 1$, $D_1(1, 0) = S_1$, $D_1(m, \ell) > S_1$ for all $m \ge 2$, and $D_j(m, \ell) > S_j D_{j-1}(m, \ell)$ for all $j \ge 2$, where $S_j = \frac{j(j+1)}{2} - j \delta_{m,\ell}$.

**(c)** For every integer $k \ge 1$, the formal expansion $\mathscr{G}_k(e^{-u}) = e^{\lambda_k u} \sum_{j=0}^\infty D_j(\mathscr{G}_k) \frac{u^j}{j!}$ with $\lambda_k = \frac{k^2}{2k + 1}$ and $\delta_k = \lambda_k - \lfloor \lambda_k \rfloor$ satisfies $D_0(\mathscr{G}_k) = 1$, $D_1(\mathscr{G}_k) - S_1 = \lfloor k / 2 \rfloor \ge 0$, and $D_j(\mathscr{G}_k) > S_j D_{j-1}(\mathscr{G}_k)$ for all $j \ge 2$, where $S_j = \frac{j(j+1)}{2} - j \delta_k$.

# 3. Proofs

### 3.1 Proof dependency map

Table 2 records how the lemmas and proposition feed Theorem 1, Theorem 2, and Corollary 1.

| Statement | Depends on | Proved in | Computational check |
| :--- | :--- | :--- | :--- |
| Lemma 1 | Self-contained elementary symmetric polynomial argument | Section 3.2 | `verify_independent.py` (positive control and Mutations 1-2, on real moment sequences) |
| Lemma 2 | Classical Euler sine and cosine infinite products | Section 3.3 | `micro_test.py` (`LEMMA2_PROP1_VERIFIED`) |
| Proposition 1 | Lemma 2(a), Euler products, holomorphic root inside $|z| < 9$ | Section 3.4 | `micro_test.py` (`LEMMA2_PROP1_VERIFIED`; part (b): `LEMMA3_VERIFIED`) |
| Lemma 3 | Dalzell integral, Lemma 2, Proposition 1(b), Bernoulli generating function, Hikami (2006) Thm. 2, Ahlgren-Kim-Lovejoy (2019) §3 & §5.2 | Section 3.5 | `micro_test.py` (`LEMMA3_VERIFIED`) |
| Theorem 1 | Lemma 1 and Lemma 3(b) | Section 3.6 | `micro_test.py` (`THEOREM1_VERIFIED`), `verify_independent.py` |
| Theorem 2 | Lemma 1 and Lemma 3(c) | Section 3.7 | `micro_test.py` (`THEOREM2_VERIFIED`), `verify_independent.py` |
| Corollary 1 | Theorem 1, Theorem 2, and Chicharro Gordo (2026) Thm. 2.4 | Section 3.8 | Combined from above |

*Table 2.* Dependency map of the seven statements in Section 2.

### 3.2 Proof of Lemma 1

Write $U(q) = \sum_{m=0}^\infty a_m (1 - q)^m \in \mathbb{Z}[[1 - q]]$. Under each of the three substitutions $q = 1 - X$, $q = \frac{1}{1 + X}$, and $q = \frac{1 - X}{1 + X}$, the image of $1 - q$ lies in $X \mathbb{Z}[[X]]$ (equal respectively to $X$, $\sum_{r=1}^\infty (-1)^{r-1} X^r$, and $2 \sum_{r=1}^\infty (-1)^{r-1} X^r$). Thus all three composed series are well-defined elements of $\mathbb{Z}[[X]]$.

Let $R(Y) := U\!\left(\frac{1}{1 + Y}\right) = \sum_{n=0}^\infty r_n Y^n \in \mathbb{Z}[[Y]]$. Substituting $Y = \frac{X}{1 - X} = \sum_{s=1}^\infty X^s \in X \mathbb{Z}_{\ge 1}[[X]]$ yields $\frac{1}{1 + Y} = 1 - X$, so $[X^0] U(1 - X) = r_0$ and
$$[X^m] U(1 - X) = \sum_{n=1}^m \binom{m - 1}{n - 1} r_n \qquad (m \ge 1).$$
Similarly, substituting $Y = \frac{2X}{1 - X} = 2 \sum_{s=1}^\infty X^s \in X \mathbb{Z}_{\ge 1}[[X]]$ yields $\frac{1}{1 + Y} = \frac{1 - X}{1 + X}$, so $[X^0] U\!\left(\frac{1 - X}{1 + X}\right) = r_0$ and
$$[X^m] U\!\left(\frac{1 - X}{1 + X}\right) = \sum_{n=1}^m 2^n \binom{m - 1}{n - 1} r_n \qquad (m \ge 1).$$
Consequently, if $r_n \ge 1$ for every $n \ge 0$, then every coefficient of $U(1 - X)$ and $U\!\left(\frac{1 - X}{1 + X}\right)$ is also an integer $\ge 1$. Since $r_n \in \mathbb{Z}$, it suffices to prove $r_n > 0$ as a real number for every $n \ge 0$.

For $q = \frac{1}{1 + X} = e^{-u}$, we have $u = \log(1 + X) \in X \mathbb{Q}[[X]]$. Writing $r_0' := \lfloor \lambda \rfloor \in \mathbb{Z}_{\ge 0}$ so that $\lambda = r_0' + \delta$ with $\delta \in [0, 1)$, we factor
$$R(X) = C (1 + X)^{r_0'} V(X), \qquad V(X) := (1 + X)^\delta \sum_{j=0}^\infty D_j \frac{(\log(1 + X))^j}{j!} = \sum_{n=0}^\infty v_n X^n.$$
Since $C > 0$ and $(1 + X)^{r_0'} = \sum_{i=0}^{r_0'} \binom{r_0'}{i} X^i$ has $\binom{r_0'}{0} = 1$ and $\binom{r_0'}{i} \ge 0$ for all $i$, proving $v_n > 0$ for all $n \ge 0$ immediately implies $r_n \ge C v_n > 0$ for all $n \ge 0$.

To evaluate $v_n$, consider the polynomial identity in $t$:
$$(1 + X)^\delta \sum_{j=0}^\infty \frac{t^j}{j!} (\log(1 + X))^j = (1 + X)^{t + \delta} = \sum_{n=0}^\infty \binom{t + \delta}{n} X^n.$$
Define the $\mathbb{R}$-linear functional $\mathcal{L} : \mathbb{R}[t] \to \mathbb{R}$ on the monomial basis by $\mathcal{L}(t^j) := D_j$ for $j \ge 0$. Comparing coefficients of $X^n$ gives
$$n! \, v_n = \mathcal{L}\bigl(Q_n(t)\bigr), \qquad Q_n(t) := n! \binom{t + \delta}{n} = \prod_{r=0}^{n-1} (t + \delta - r).$$
At $n = 0$, $v_0 = \mathcal{L}(1) = D_0 = 1 > 0$. At $n = 1$, $v_1 = \mathcal{L}(t + \delta) = D_1 + \delta D_0 \ge (1 - \delta) + \delta = 1 > 0$. Notice also that because $D_0 = 1$, $1 - \delta > 0$, and $S_j = \frac{j(j+1)}{2} - j \delta > 0$ for all $j \ge 1$, the hypothesis $D_j \ge S_j D_{j-1}$ implies $D_j > 0$ for all $j \ge 0$.

Now fix $n \ge 2$ and set $N := n - 1 \ge 1$. For $1 \le r \le N$, the quantities $b_r := r - \delta$ are strictly positive: $0 < b_1 < b_2 < \cdots < b_N$. Factor $Q_n(t) = (t + \delta) P_N(t)$, where
$$P_N(t) := \prod_{r=1}^N (t - b_r) = \sum_{k=0}^N (-1)^{N - k} e_{N - k}(b_1, \dots, b_N) t^k,$$
and $e_m(b_1, \dots, b_N) > 0$ ($0 \le m \le N$) denotes the $m$-th elementary symmetric polynomial ($e_0 = 1$). We first check the standard log-concavity inequality $e_{m+1}(B) e_{m-1}(B) \le e_m(B)^2$ for any tuple $B = (b_1, \dots, b_M)$ of positive reals and $1 \le m \le M$ (with the convention $e_s(B) = 0$ for $s < 0$ or $s > M$), by induction on $M \ge 1$. For $M = 1$ and $m = 1$, $e_2(b_1) e_0(b_1) = 0 \le b_1^2 = e_1(b_1)^2$. For the step $M - 1 \to M$, let $B' = (b_1, \dots, b_{M-1})$, $e_s = e_s(B')$, and $x = b_M > 0$; using $e_s(B) = e_s + x e_{s-1}$ gives
$$e_m(B)^2 - e_{m+1}(B) e_{m-1}(B) = (e_m^2 - e_{m+1} e_{m-1}) + x(e_m e_{m-1} - e_{m+1} e_{m-2}) + x^2(e_{m-1}^2 - e_m e_{m-2}).$$
The first and third terms are nonnegative by the induction hypothesis on $B'$. For the middle term, if $m = M$ then $e_M = e_{M+1} = 0$, whereas if $1 \le m \le M - 1$ then $e_m > 0$ and $e_{m-1} > 0$, so multiplying $e_{m+1} e_{m-1} \le e_m^2$ by $e_m e_{m-2} \le e_{m-1}^2$ and dividing by $e_m e_{m-1} > 0$ gives $e_{m+1} e_{m-2} \le e_m e_{m-1}$. Thus $e_{m+1}(B) e_{m-1}(B) \le e_m(B)^2$ holds for all $M \ge 1$ and $1 \le m \le M$.

We deduce that for every fixed $k \ge 1$ and every $M \ge k$,
$$\frac{e_{M - k + 1}(b_1, \dots, b_M)}{e_{M - k}(b_1, \dots, b_M)} \le S_k.$$
Indeed, at $M = k$ the left-hand side equals $\frac{e_1(b_1, \dots, b_k)}{1} = \sum_{r=1}^k (r - \delta) = \frac{k(k + 1)}{2} - k \delta = S_k$. For $M \ge k + 1$, let $m = M - k \ge 1$ and $B' = (b_1, \dots, b_{M-1})$; log-concavity $e_{m+1}(B') e_{m-1}(B') \le e_m(B')^2$ rearranges to
$$\frac{e_{m+1}(B') + b_M e_m(B')}{e_m(B') + b_M e_{m-1}(B')} \le \frac{e_m(B')}{e_{m-1}(B')},$$
so $M \mapsto \frac{e_{M - k + 1}(b_1, \dots, b_M)}{e_{M - k}(b_1, \dots, b_M)}$ is nonincreasing for $M \ge k$ and bounded above by its initial value $S_k$.

Now evaluate $\mathcal{L}\bigl(P_N(t)\bigr)$ and $\mathcal{L}\bigl(t P_N(t)\bigr)$ by pairing consecutive terms from the top index $k = N$ downward, taking pairs $(k, k - 1)$ with $N - k$ even ($1 \le k \le N$):

1. In $\mathcal{L}\bigl(P_N(t)\bigr) = \sum_{k=0}^N (-1)^{N - k} e_{N - k} D_k$, each paired block is
   $$e_{N - k} D_k - e_{N - k + 1} D_{k-1} = e_{N - k} \left(D_k - \frac{e_{N - k + 1}}{e_{N - k}} D_{k-1}\right) \ge e_{N - k} (D_k - S_k D_{k-1}) \ge 0.$$
   If $N$ is odd, these blocks partition $\{0, 1, \dots, N\}$; if $N$ is even, one unpaired term $+ e_N D_0 > 0$ remains. Hence $\mathcal{L}\bigl(P_N(t)\bigr) \ge 0$ in both parities.
2. In $\mathcal{L}\bigl(t P_N(t)\bigr) = \sum_{k=0}^N (-1)^{N - k} e_{N - k} D_{k+1}$, each paired block $(k, k - 1)$ ($1 \le k \le N$, $N - k$ even) satisfies
   $$e_{N - k} D_{k+1} - e_{N - k + 1} D_k \ge e_{N - k} (D_{k+1} - S_k D_k) \ge e_{N - k} (S_{k+1} - S_k) D_k = e_{N - k} (k + 1 - \delta) D_k > 0,$$
   since $k + 1 - \delta > 1 > 0$, $e_{N - k} > 0$, and $D_k > 0$; if $N$ is even, the extra unpaired term $+ e_N D_1$ is also strictly positive. Since $N \ge 1$, there is at least one paired block $(N, N - 1)$, so $\mathcal{L}\bigl(t P_N(t)\bigr) > 0$.

Because $\delta \ge 0$, we conclude that $n! \, v_n = \mathcal{L}\bigl(t P_N(t)\bigr) + \delta \mathcal{L}\bigl(P_N(t)\bigr) > 0$ for every $n \ge 2$, completing the proof of Lemma 1. $\square$

### 3.3 Proof of Lemma 2

Set $z = \left(\frac{2M y}{\pi}\right)^2$, so that $M y = \frac{\pi \sqrt{z}}{2}$ and $2L y = \frac{\pi L \sqrt{z}}{M}$. Writing $K_{M, L}(y) = \sum_{j=0}^\infty \tilde{c}_j z^j$ for $|z| < 1$, we have $\tilde{c}_j = \left(\frac{\pi}{2M}\right)^{2j} c_j(M, L)$ and $\tilde{c}_0 = c_0(M, L) = 1$. By the classical Euler infinite product representations for $\frac{\sin(\pi w)}{\pi w}$ and $\cos\!\left(\frac{\pi w}{2}\right)$, which converge locally uniformly on $\mathbb{C}$,
$$\frac{\sin(2L y)}{2L y} = \prod_{h=1}^\infty \left(1 - \frac{z}{x_h^2}\right), \qquad \cos(M y) = \prod_{r=0}^\infty \left(1 - \frac{z}{(2r + 1)^2}\right),$$
where $x_h := \frac{M h}{L} = h x_1$ and $x_1 = \frac{M}{L} > 2$ (by $2L < M$). Multiplying by $1 - z$ cancels the $r = 0$ factor of $\cos(M y)$, and since $\prod_{r=1}^\infty \left(1 - \frac{z}{(2r + 1)^2}\right)$ vanishes only at $z = 9, 25, 49, \dots$, the product $(1 - z) K_{M, L}(y)$ extends to a holomorphic function on the disk $|z| < 9$.

For every integer $h \ge 2$, $x_h = h x_1 \ge 2 x_1 > 4 > 3$. Let $q_h \in \{3, 5, 7, \dots\}$ denote the largest odd integer satisfying $q_h \le x_h$. By definition of $q_h$, $3 \le q_h \le x_h < q_h + 2$. Because $x_1 > 2$, we have
$$x_{h+1} = x_h + x_1 > q_h + 2$$
for every $h \ge 2$; since $q_h + 2$ is an odd integer strictly less than $x_{h+1}$, we obtain $q_{h+1} \ge q_h + 2 > q_h$. Thus $h \mapsto q_h$ is a strictly increasing injection from $\{2, 3, 4, \dots\}$ into $\{3, 5, 7, \dots\}$ satisfying $3 \le q_h \le x_h$.

**(a)** Assume $3L \le M$, so that $x_1 = \frac{M}{L} \ge 3$. Defining $q_1 \ge 3$ as the largest odd integer $\le x_1$, the same inequality $x_2 = x_1 + x_1 > q_1 + 2$ implies $q_2 \ge q_1 + 2 > q_1$, extending $h \mapsto q_h$ to a strictly increasing injection $\{1, 2, 3, \dots\} \to \{3, 5, 7, \dots\}$ with $3 \le q_h \le x_h$ for all $h \ge 1$. Let $\mathcal{U}_1 := \{3, 5, 7, \dots\} \mathbin{\backslash} \{q_h : h \ge 1\}$. For each integer $R \ge 1$, form the finite partial product
$$G_R(z) := \left(\prod_{\substack{h \ge 1 \\ q_h \le 2R + 1}} \frac{1 - z / x_h^2}{1 - z / q_h^2}\right) \left(\prod_{\substack{q \in \mathcal{U}_1 \\ q \le 2R + 1}} \frac{1}{1 - z / q^2}\right).$$
On $|z| < 9$, each paired factor expands as
$$\frac{1 - z / x_h^2}{1 - z / q_h^2} = 1 + \left(\frac{1}{q_h^2} - \frac{1}{x_h^2}\right) \sum_{n=1}^\infty \frac{z^n}{q_h^{2(n-1)}},$$
which has constant term $1$ and nonnegative coefficients because $q_h \le x_h$. Each unpaired factor $(1 - z / q^2)^{-1} = \sum_{n=0}^\infty z^n / q^{2n}$ also has constant term $1$ and positive coefficients. Hence $[z^0] G_R(z) = 1$ and $[z^n] G_R(z) \ge 0$ for all $n \ge 1$. Because $\sum_{h \ge 1} x_h^{-2} < \infty$ and $\sum_{r \ge 1} (2r + 1)^{-2} < \infty$, $G_R(z)$ converges uniformly on the closed disk $|z| \le 4 < 9$ to $(1 - z) K_{M, L}(y) = \sum_{n=0}^\infty \beta_n z^n$. By Cauchy's integral formula on $|z| = 4$, $\beta_n = \lim_{R \to \infty} [z^n] G_R(z) \ge 0$ for all $n \ge 0$, with $\beta_0 = 1$. Multiplying by $(1 - z)^{-1} = \sum_{s=0}^\infty z^s$ on $|z| < 1$ gives $\tilde{c}_j = \sum_{n=0}^j \beta_n \ge \tilde{c}_{j-1} \ge \beta_0 = 1$, which rescales to $c_j(M, L) \ge \frac{4M^2}{\pi^2} c_{j-1}(M, L) > 0$ for all $j \ge 1$.

**(b)** Now assume only $2L < M$, so $x_1 > 2$ and $\alpha_{M, L} = 1 - \frac{1}{x_1^2} = 1 - \frac{L^2}{M^2} \in \left(\frac{3}{4}, 1\right)$. Using the injection $h \mapsto q_h$ only for $h \ge 2$ and setting $\mathcal{U}_2 := \{3, 5, 7, \dots\} \mathbin{\backslash} \{q_h : h \ge 2\}$, we factor on $|z| < 9$:
$$(1 - z) K_{M, L}(y) = \bigl(1 - (1 - \alpha_{M, L}) z\bigr) H(z), \qquad H(z) := \left(\prod_{h=2}^\infty \frac{1 - z / x_h^2}{1 - z / q_h^2}\right) \left(\prod_{q \in \mathcal{U}_2} \frac{1}{1 - z / q^2}\right).$$
By the same uniform convergence argument on $|z| \le 4$ applied to the finite truncations of $H(z)$, its Taylor expansion $H(z) = \sum_{r=0}^\infty \eta_r z^r$ satisfies $\eta_0 = 1$ and $\eta_r \ge 0$ for all $r \ge 1$. Furthermore, $\eta_1 > 0$ strictly: either $q_2 = 3$, in which case $x_2 = 2x_1 > 4$ contributes $\frac{1}{3^2} - \frac{1}{x_2^2} > \frac{1}{9} - \frac{1}{16} = \frac{7}{144} > 0$ to $\eta_1$, or $q_2 \ge 5$, in which case $3 \in \mathcal{U}_2$ contributes $\frac{1}{9} > \frac{7}{144} > 0$ to $\eta_1$.

On $|z| < 1$, we have $\frac{1 - (1 - \alpha_{M, L}) z}{1 - z} = 1 + \alpha_{M, L} \sum_{s=1}^\infty z^s$. Multiplying by $H(z)$ gives $\tilde{c}_0 = \eta_0 = 1$ and
$$\tilde{c}_j = \eta_j + \alpha_{M, L} \sum_{r=0}^{j-1} \eta_r \qquad (j \ge 1).$$
For $j = 1$, $\tilde{c}_1 - \alpha_{M, L} \tilde{c}_0 = (\eta_1 + \alpha_{M, L} \eta_0) - \alpha_{M, L} \eta_0 = \eta_1 > \frac{7}{144} > 0$. For $j \ge 2$, subtracting $\alpha_{M, L} \tilde{c}_{j-1}$ yields
$$\begin{aligned}\tilde{c}_j - \alpha_{M, L} \tilde{c}_{j-1} &= \left(\eta_j + \alpha_{M, L} \sum_{r=0}^{j-1} \eta_r\right) - \alpha_{M, L}\left(\eta_{j-1} + \alpha_{M, L} \sum_{r=0}^{j-2} \eta_r\right) \\ &= \eta_j + \alpha_{M, L}(1 - \alpha_{M, L}) \sum_{r=0}^{j-2} \eta_r.\end{aligned}$$
Since $\eta_j \ge 0$, $\eta_r \ge 0$, $\eta_0 = 1$, and $\alpha_{M, L} \in \left(\frac{3}{4}, 1\right)$ implies $\alpha_{M, L}(1 - \alpha_{M, L}) > 0$, we obtain $\tilde{c}_j - \alpha_{M, L} \tilde{c}_{j-1} \ge \alpha_{M, L}(1 - \alpha_{M, L}) > 0$ for every $j \ge 2$ as well. Because $\alpha_{M, L} > \frac{3}{4}$, it follows by induction on $j$ that $\tilde{c}_j > \alpha_{M, L} \tilde{c}_{j-1} > \frac{3}{4} \tilde{c}_{j-1} > 0$ for all $j \ge 1$. Rescaling back to $c_j(M, L) = \left(\frac{2M}{\pi}\right)^{2j} \tilde{c}_j$ gives Lemma 2(b). $\square$

### 3.4 Proof of Proposition 1

**(a)** Set $M = 2m + 1 \ge 3$ and $L = \ell + 1 \in \{1, \dots, m\}$, so $2L \le 2m < M$. As shown in Section 3.3, $(1 - z) K_{2m+1, \ell+1}(y) = \sum_{n=0}^\infty \beta_n(m, \ell) z^n$ is holomorphic on $|z| < 9$ with $\beta_0(m, \ell) = 1$. If $3(\ell + 1) \le 2m + 1$, the proof of Lemma 2(a) showed that $\beta_n(m, \ell) \ge 0$ for every $n \ge 0$. Conversely, suppose $3(\ell + 1) > 2m + 1$. Since $2(\ell + 1) < 2m + 1$, the quantity $x_1 = \frac{2m + 1}{\ell + 1}$ satisfies $2 < x_1 < 3$, so $z_1 := x_1^2 \in (4, 9)$ lies strictly inside the disk of holomorphy $|z| < 9$. Consequently, the power series $\sum_{n=0}^\infty \beta_n(m, \ell) z^n$ converges absolutely at $z = z_1$. At $y_1 = \frac{\pi}{2(\ell + 1)} > 0$ (which maps to $z = z_1$), we have $\sin(2(\ell + 1) y_1) = \sin(\pi) = 0$, whereas $\prod_{r=1}^\infty \left(1 - \frac{z_1}{(2r + 1)^2}\right) \ne 0$ because $z_1 < 9 \le (2r + 1)^2$ for all $r \ge 1$. Thus
$$1 + \sum_{n=1}^\infty \beta_n(m, \ell) z_1^n = \bigl[(1 - z) K_{2m+1, \ell+1}(y)\bigr]_{z = z_1} = 0.$$
Because $z_1^n > 0$ for every $n \ge 1$, not all coefficients $\beta_n(m, \ell)$ ($n \ge 1$) can be nonnegative; at least one $\beta_n(m, \ell)$ is strictly negative.

**(b)** Fix $k \ge 1$ and set $w = \left(\frac{(2k + 1) y}{\pi}\right)^2$, so $\frac{y}{2} = \frac{\pi \sqrt{w}}{2(2k + 1)}$ and $\frac{(2k + 1) y}{2} = \frac{\pi \sqrt{w}}{2}$. Applying the Euler cosine product to the numerator and denominator of $K_{\mathscr{G}_k}(y) = \frac{\cos(y / 2)}{\cos((2k + 1) y / 2)}$ gives
$$\cos\!\left(\frac{y}{2}\right) = \prod_{h=0}^\infty \left(1 - \frac{w}{\bigl((2k + 1)(2h + 1)\bigr)^2}\right), \qquad \cos\!\left(\frac{(2k + 1) y}{2}\right) = \prod_{r=0}^\infty \left(1 - \frac{w}{(2r + 1)^2}\right).$$
Because $2k + 1 \ge 3$ is odd, as $h$ runs over $\mathbb{Z}_{\ge 0}$ the integers $(2k + 1)(2h + 1)$ exhaust all positive odd multiples of $2k + 1$ without repetition, and each has $r \ge 1$. Cancelling these factors identically on $|w| < 9$ and multiplying by $1 - w$ (which cancels $r = 0$) leaves
$$(1 - w) K_{\mathscr{G}_k}(y) = \prod_{\substack{r \ge 1 \\ (2k + 1) \nmid (2r + 1)}} \left(1 - \frac{w}{(2r + 1)^2}\right)^{-1}.$$
The index set $\{r \ge 1 : (2k + 1) \nmid (2r + 1)\}$ is nonempty for every $k \ge 1$ (it contains $r = 1$ for $k \ge 2$ and $r = 2$ for $k = 1$). On $|w| < 9$, every term satisfies $\left|\frac{w}{(2r + 1)^2}\right| < 1$ and $\sum_{r \ge 1} \frac{|w|}{(2r + 1)^2} < \infty$, so taking logarithms and interchanging the absolutely convergent double sum gives
$$\log\bigl((1 - w) K_{\mathscr{G}_k}(y)\bigr) = \sum_{\substack{r \ge 1 \\ (2k + 1) \nmid (2r + 1)}} \sum_{n=1}^\infty \frac{w^n}{n (2r + 1)^{2n}} = \sum_{n=1}^\infty \frac{\gamma_n(k)}{n} w^n,$$
with $\gamma_n(k) = \sum_{r \ge 1,\, (2k+1) \nmid (2r+1)} (2r + 1)^{-2n} > 0$ for every $n \ge 1$. Exponentiating this series shows that $(1 - w) K_{\mathscr{G}_k}(y) = 1 + \sum_{n=1}^\infty \beta_n(\mathscr{G}_k) w^n$ has $\beta_n(\mathscr{G}_k) \ge \frac{\gamma_1(k)^n}{n!} > 0$ for all $n \ge 1$. Writing $K_{\mathscr{G}_k}(y) = \sum_{j=0}^\infty \tilde{c}_j(\mathscr{G}_k) w^j$ on $|w| < 1$, multiplication by $(1 - w)^{-1}$ gives $\tilde{c}_j(\mathscr{G}_k) = \tilde{c}_{j-1}(\mathscr{G}_k) + \beta_j(\mathscr{G}_k) > \tilde{c}_{j-1}(\mathscr{G}_k) > 0$, which rescales via $c_j(\mathscr{G}_k) = \left(\frac{2k + 1}{\pi}\right)^{2j} \tilde{c}_j(\mathscr{G}_k)$ to $c_j(\mathscr{G}_k) > \frac{(2k + 1)^2}{\pi^2} c_{j-1}(\mathscr{G}_k)$ for all $j \ge 1$. $\square$

### 3.5 Proof of Lemma 3

**(a)** Polynomial expansion in $\mathbb{Q}[t]$ verifies Dalzell's identity
$$t^4(1 - t)^4 = (t^6 - 4t^5 + 5t^4 - 4t^2 + 4)(1 + t^2) - 4.$$
Dividing by $1 + t^2 > 0$ and integrating over $t \in [0, 1]$ yields
$$0 < \int_0^1 \frac{t^4(1 - t)^4}{1 + t^2} \, dt = \left[\frac{t^7}{7} - \frac{4t^6}{6} + \frac{5t^5}{5} - \frac{4t^3}{3} + 4t\right]_0^1 - 4 \arctan(1) = \frac{22}{7} - \pi.$$
Hence $\pi < \frac{22}{7}$ and $\pi^2 < \frac{484}{49} < \frac{490}{49} = 10$.

**(b)** Let $m \ge 1$ and $0 \le \ell \le m - 1$. In the definition of $X_m^{(\ell)}(q)$, each $q$-binomial coefficient and monomial $q^E$ lies in $\mathbb{Z}[q] = \mathbb{Z}[1 - q]$, and the factor $(q; q)_{k_m}$ is divisible by $(1 - q)^{k_m}$ while restricting the inner indices to $0 \le k_i \le k_{i+1} + \delta_{i,\ell}$ leaves finitely many summands for each $k_m$. Thus $X_m^{(\ell)}(q)$ converges $(1 - q)$-adically to an element of $\mathbb{Z}[[1 - q]]$. By Theorem 2 of Hikami (2006, doi:10.1007/s11139-006-6506-1; arXiv:math/0303250v2, Theorem 2 and Eq. (12)-(15), p. 4, derived in Section 3, pp. 9-16, Eq. (70) on p. 16, via analytic $|q| < 1$ $q$-difference equations and Mellin asymptotic expansion as $t \searrow 0^+$ at $q = e^{-t}$), its formal expansion under $q = e^{-u}$ is
$$X_m^{(\ell)}(e^{-u}) = e^{\lambda_{m,\ell} u} \sum_{j=0}^\infty \frac{T_m^{(\ell)}(j)}{j!} \left(\frac{u}{8(2m + 1)}\right)^j, \qquad \lambda_{m,\ell} = \frac{(2m - 2\ell - 1)^2}{8(2m + 1)} > 0,$$
where the rational integers $T_m^{(\ell)}(j)$ satisfy the exponential generating function
$$\frac{\sinh(2(\ell + 1) x)}{\cosh((2m + 1) x)} = 2 \sum_{j=0}^\infty (-1)^j \frac{T_m^{(\ell)}(j)}{(2j + 1)!} x^{2j+1}.$$
Substituting $x = i y$ ($\sinh(i \theta) = i \sin \theta$, $\cosh(i \theta) = \cos \theta$, $(i y)^{2j+1} = i (-1)^j y^{2j+1}$) and dividing both sides by $2 i (\ell + 1) y$ gives
$$K_{2m+1, \ell+1}(y) = \frac{\sin(2(\ell + 1) y)}{2(\ell + 1) y \cos((2m + 1) y)} = \frac{1}{\ell + 1} \sum_{j=0}^\infty \frac{T_m^{(\ell)}(j)}{(2j + 1)!} y^{2j}.$$
Comparing coefficients of $y^{2j}$ with $K_{2m+1, \ell+1}(y) = \sum_{j=0}^\infty c_j(2m + 1, \ell + 1) y^{2j}$ yields $T_m^{(\ell)}(0) = \ell + 1$ and $T_m^{(\ell)}(j) = (\ell + 1) (2j + 1)! \, c_j(2m + 1, \ell + 1)$. Factoring $C = \ell + 1 > 0$ out of $X_m^{(\ell)}(e^{-u})$ puts the series into the exact form of Lemma 1 with $D_0(m, \ell) = 1$ and
$$D_j(m, \ell) = \frac{(2j + 1)!}{\bigl(8(2m + 1)\bigr)^j} c_j(2m + 1, \ell + 1) \qquad (j \ge 0).$$

At $j = 1$, expanding $\frac{\sin(2(\ell+1)y)}{2(\ell+1)y} = 1 - \frac{4(\ell+1)^2}{6} y^2 + O(y^4)$ and $\frac{1}{\cos((2m+1)y)} = 1 + \frac{(2m+1)^2}{2} y^2 + O(y^4)$ gives $c_1(2m + 1, \ell + 1) = \frac{3(2m + 1)^2 - 4(\ell + 1)^2}{6}$ and hence
$$D_1(m, \ell) = \frac{3(2m + 1)^2 - 4(\ell + 1)^2}{8(2m + 1)}.$$
Notice the algebraic identity $D_1(m, \ell) + \lambda_{m,\ell} = m - \frac{\ell}{2}$. For $m = 1$ and $\ell = 0$, $\lambda_{1,0} = \frac{1}{24} = \delta_{1,0}$ and $D_1(1, 0) = \frac{23}{24} = 1 - \delta_{1,0} = S_1$. For $m \ge 2$ and $0 \le \ell \le m - 1$, using $\ell + 1 \le m$ gives
$$\begin{aligned}D_1(m, \ell) - 1 &= \frac{3(2m + 1)^2 - 4(\ell + 1)^2 - 8(2m + 1)}{8(2m + 1)} \\ &\ge \frac{3(2m + 1)^2 - 4m^2 - 8(2m + 1)}{8(2m + 1)} = \frac{8m^2 - 4m - 5}{8(2m + 1)}.\end{aligned}$$
Since $8m^2 - 4m - 5 = 8(m - 2)^2 + 28(m - 2) + 19 \ge 19 > 0$ for all $m \ge 2$, and $S_1 = 1 - \delta_{m,\ell} \le 1$, we obtain $D_1(m, \ell) > 1 \ge S_1$.

Now let $j \ge 2$. Since $j \ge 2$ implies $3(2j + 1) - 5(j + 1) = j - 2 \ge 0$, we have $2j + 1 \ge \frac{5}{3}(j + 1)$, and since $\delta_{m,\ell} \ge 0$ we have $S_j = \frac{j(j + 1)}{2} - j \delta_{m,\ell} \le \frac{j(j + 1)}{2}$. The consecutive moment ratio is
$$\frac{D_j(m, \ell)}{D_{j-1}(m, \ell)} = \frac{2j(2j + 1)}{8(2m + 1)} \frac{c_j(2m + 1, \ell + 1)}{c_{j-1}(2m + 1, \ell + 1)}.$$
We check $m = 1$ and $m \ge 2$ separately:

1. For $m = 1$, $\ell = 0$: here $M = 3$, $L = 1$, so $3L = M$. Applying Lemma 2(a), $2j + 1 \ge \frac{5}{3}(j + 1)$, and part (a) ($\pi^2 < 10$) gives
   $$\begin{aligned}\frac{D_j(1, 0)}{D_{j-1}(1, 0)} &\ge \frac{2j(2j + 1)}{24} \cdot \frac{36}{\pi^2} = \frac{3 j(2j + 1)}{\pi^2} \ge \frac{5 j(j + 1)}{\pi^2} \\ &= \frac{10}{\pi^2} \cdot \frac{j(j + 1)}{2} > \frac{j(j + 1)}{2} \ge S_j.\end{aligned}$$
2. For $m \ge 2$ and any $0 \le \ell \le m - 1$: here $M = 2m + 1 \ge 5$ and $2L \le 2m < M$. Applying Lemma 2(b) and part (a) ($\pi^2 < 10 < \frac{25}{2}$) gives
   $$\begin{aligned}\frac{D_j(m, \ell)}{D_{j-1}(m, \ell)} &> \frac{2j(2j + 1)}{8(2m + 1)} \cdot \frac{3(2m + 1)^2}{\pi^2} = \frac{3(2m + 1)}{4 \pi^2} j(2j + 1) \ge \frac{15}{4 \pi^2} \cdot \frac{5}{3} j(j + 1) \\ &= \frac{25}{2 \pi^2} \cdot \frac{j(j + 1)}{2} > \frac{j(j + 1)}{2} \ge S_j.\end{aligned}$$

In all cases $D_j(m, \ell) > 0$ and $D_j(m, \ell) \ge S_j D_{j-1}(m, \ell)$ for every $j \ge 1$.

**(c)** Fix $k \ge 1$. Each factor $1 - q^{2r - 1} = (1 - q)(1 + q + \cdots + q^{2r-2})$ of $(q; q^2)_{n_k}$ is divisible by $1 - q$ in $\mathbb{Z}[q]$, so $(q; q^2)_{n_k} \in (1 - q)^{n_k} \mathbb{Z}[1 - q]$ and only finitely many tuples $0 \le n_1 \le \cdots \le n_k < N$ contribute modulo $(1 - q)^N$. Thus $\mathscr{G}_k(q)$ defines a formal power series in $\mathbb{Z}[[1 - q]]$, while for $|q| < 1$ it converges analytically and satisfies the exact $q$-series identity
$$\mathscr{G}_k(q) = \sum_{n=0}^\infty \chi_{4k+2}(n) q^{\frac{n^2 - k^2}{2k + 1}} \qquad (|q| < 1)$$
proved via Andrews' generalization of the Watson-Whipple transformation in Ahlgren, Kim, and Lovejoy (2019, doi:10.1007/s00026-019-00447-6; arXiv:1812.02922v1, Section 5.2, Eq. (5.4), p. 12; see also Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Section 3.3, Eq. (3.20)-(3.21), p. 12), where $\chi_{4k+2}$ has period $P := 4k + 2$ with $\chi_{4k+2}(n) = +1$ for $n \equiv k, k + 1 \pmod{P}$, $\chi_{4k+2}(n) = -1$ for $n \equiv 3k + 1, 3k + 2 \pmod{P}$, and $\chi_{4k+2}(n) = 0$ otherwise. By Ahlgren, Kim, and Lovejoy (2019, arXiv:1812.02922v1, Section 2, Lemma 2.1 and Eq. (2.3)-(2.4), pp. 5-6; Section 3, Proposition 3.1, pp. 6-7; Section 5.2, p. 12; see also Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Section 2, Eq. (2.1)-(2.3), pp. 3-4, and Corollary 3.6, p. 12), this yields the formal power-series expansion under $q = e^{-u}$:
$$\mathscr{G}_k(e^{-u}) = e^{\lambda_k u} \sum_{j=0}^\infty \frac{(-1)^j L(-2j, \chi_{4k+2})}{j! (2k + 1)^j} u^j, \qquad \lambda_k = \frac{k^2}{2k + 1} > 0.$$

To identify the exponential generating function of $L(-r, \chi_{4k+2})$, note that $\chi_{4k+2}$ has period $P = 4k + 2$ and mean value $\sum_{a=1}^{P} \chi_{4k+2}(a) = 1 + 1 - 1 - 1 = 0$. By Lemma 3.2 of Ahlgren, Kim, and Lovejoy (2019, arXiv:1812.02922v1, Section 3, p. 7), for every integer $r \ge 0$,
$$L(-r, \chi_{4k+2}) = -\frac{P^r}{r + 1} \sum_{a=1}^{P} \chi_{4k+2}(a) B_{r+1}\!\left(\frac{a}{P}\right),$$
where the Bernoulli polynomials $B_m(u)$ are defined by $\frac{z e^{u z}}{e^z - 1} = \sum_{m=0}^\infty B_m(u) \frac{z^m}{m!}$ for $|z| < 2\pi$. For $0 < x < \frac{\pi}{2k + 1} = \frac{2\pi}{P}$, setting $z = -P x \in (-2\pi, 0)$ and $u = \frac{a}{P}$ gives
$$\frac{e^{-a x}}{1 - e^{-P x}} = \frac{1}{P x} \cdot \frac{(-P x) e^{(a / P)(-P x)}}{e^{-P x} - 1} = \frac{1}{P x} \sum_{m=0}^\infty B_m\!\left(\frac{a}{P}\right) \frac{(-P x)^m}{m!}.$$
Multiplying by $\chi_{4k+2}(a)$ and summing over $a = 1, \dots, P$, the $m = 0$ term vanishes because $B_0(u) = 1$ and $\sum_{a=1}^{P} \chi_{4k+2}(a) = 0$, while indexing $m = r + 1$ ($r \ge 0$) gives
$$\begin{aligned}\sum_{n=1}^\infty \chi_{4k+2}(n) e^{-n x} &= \sum_{a=1}^{P} \chi_{4k+2}(a) \frac{e^{-a x}}{1 - e^{-P x}} = \sum_{r=0}^\infty \left(\frac{(-1)^{r+1} P^r}{r + 1} \sum_{a=1}^{P} \chi_{4k+2}(a) B_{r+1}\!\left(\frac{a}{P}\right)\right) \frac{x^r}{r!} \\ &= \sum_{r=0}^\infty (-1)^r L(-r, \chi_{4k+2}) \frac{x^r}{r!}.\end{aligned}$$
On the other hand, evaluating the left-hand sum over the four nonzero residue classes modulo $4k + 2$ and multiplying numerator and denominator by $e^{(2k+1) x}$ simplifies it identically:
$$\begin{aligned}\frac{e^{-k x} + e^{-(k+1) x} - e^{-(3k+1) x} - e^{-(3k+2) x}}{1 - e^{-(4k+2) x}} &= \frac{\sinh((k + 1) x) + \sinh(k x)}{\sinh((2k + 1) x)} \\ &= \frac{2 \sinh\!\left(\frac{2k + 1}{2} x\right) \cosh\!\left(\frac{x}{2}\right)}{2 \sinh\!\left(\frac{2k + 1}{2} x\right) \cosh\!\left(\frac{2k + 1}{2} x\right)} = \frac{\cosh(x / 2)}{\cosh((2k + 1) x / 2)}.\end{aligned}$$
Because this function is even, $L(-(2j + 1), \chi_{4k+2}) = 0$, and substituting $x = i y$ yields
$$K_{\mathscr{G}_k}(y) = \frac{\cos(y / 2)}{\cos((2k + 1) y / 2)} = \sum_{j=0}^\infty (-1)^j L(-2j, \chi_{4k+2}) \frac{y^{2j}}{(2j)!} = \sum_{j=0}^\infty c_j(\mathscr{G}_k) y^{2j}.$$
Thus $(-1)^j L(-2j, \chi_{4k+2}) = (2j)! \, c_j(\mathscr{G}_k)$, giving $C = c_0(\mathscr{G}_k) = 1$, $D_0(\mathscr{G}_k) = 1$, and
$$D_j(\mathscr{G}_k) = \frac{(2j)!}{(2k + 1)^j} c_j(\mathscr{G}_k) \qquad (j \ge 0).$$

At $j = 1$, expanding $\cos(y / 2) = 1 - \frac{y^2}{8} + O(y^4)$ and $\frac{1}{\cos((2k+1)y/2)} = 1 + \frac{(2k+1)^2}{8} y^2 + O(y^4)$ gives $c_1(\mathscr{G}_k) = \frac{(2k + 1)^2 - 1}{8} = \frac{k(k + 1)}{2}$, so
$$D_1(\mathscr{G}_k) = \frac{2!}{2k + 1} \cdot \frac{k(k + 1)}{2} = \frac{k(k + 1)}{2k + 1}.$$
Adding $\lambda_k = \frac{k^2}{2k + 1}$ gives $D_1(\mathscr{G}_k) + \lambda_k = \frac{2k^2 + k}{2k + 1} = k$. Furthermore, $\lfloor \lambda_k \rfloor = \left\lfloor \frac{k^2}{2k + 1} \right\rfloor = \left\lfloor \frac{k}{2} - \frac{k}{2(2k + 1)} \right\rfloor$: if $k = 2q$ is even ($q \ge 1$), $\lambda_k = q - \frac{q}{4q + 1} \in (q - 1, q)$ so $\lfloor \lambda_k \rfloor = q - 1$; if $k = 2q + 1$ is odd ($q \ge 0$), $\lambda_k = q + \frac{q + 1}{4q + 3} \in (q, q + 1)$ so $\lfloor \lambda_k \rfloor = q$. In both parities, $k - 1 - \lfloor \lambda_k \rfloor = \lfloor k / 2 \rfloor$, and hence
$$D_1(\mathscr{G}_k) - S_1 = D_1(\mathscr{G}_k) - (1 - \lambda_k + \lfloor \lambda_k \rfloor) = k - 1 - \lfloor \lambda_k \rfloor = \lfloor k / 2 \rfloor \ge 0,$$
with equality at $k = 1$ and strict inequality for all $k \ge 2$.

For $j \ge 2$, Proposition 1(b) gives $\frac{c_j(\mathscr{G}_k)}{c_{j-1}(\mathscr{G}_k)} > \frac{(2k + 1)^2}{\pi^2}$. Since $k \ge 1$ implies $2k + 1 \ge 3$ and $j \ge 2$ implies $(2j - 1) - (j + 1) = j - 2 \ge 0$, we have $2j - 1 \ge j + 1$ for every $j \ge 2$. Together with part (a) ($\pi^2 < 10 < 12$), this yields for all $k \ge 1$ and all $j \ge 2$:
$$\begin{aligned}\frac{D_j(\mathscr{G}_k)}{D_{j-1}(\mathscr{G}_k)} &= \frac{2j(2j - 1)}{2k + 1} \frac{c_j(\mathscr{G}_k)}{c_{j-1}(\mathscr{G}_k)} > \frac{2j(2j - 1)(2k + 1)}{\pi^2} \ge \frac{6 j(j + 1)}{\pi^2} \\ &= \frac{12}{\pi^2} \cdot \frac{j(j + 1)}{2} > \frac{j(j + 1)}{2} \ge S_j.\end{aligned}$$
Thus $D_j(\mathscr{G}_k) > 0$ and $D_j(\mathscr{G}_k) \ge S_j D_{j-1}(\mathscr{G}_k)$ for every $j \ge 1$, completing the proof of Lemma 3. $\square$

*(Remark on numerical tables in Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, p. 15.)* Evaluating $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ directly from the $q$-multisum gives, at $k = 1$, $\mathscr{G}_1\!\left(\frac{1}{1 + q}\right) = 1 + q + q^2 + 3q^3 + 12q^4 + 64q^5 + 420q^6 + \cdots$, whose composition under $q \mapsto \frac{2q}{1 - q}$ reproduces Table 8 of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, p. 15: $1 + 2q + 6q^2 + 34q^3 + 278q^4 + \cdots$). The entries printed in Table 7 of that paper ($1 + q + 3q^2 + 11q^3 + 50q^4 + \cdots$ at $k = 1$) correspond instead to the unsigned binomial transform $1 + \sum_{n \ge 1} q^n \sum_{\ell=0}^{n-1} \binom{n - 1}{\ell} \xi_{\mathscr{G}_k}(n - \ell)$ (omitting the sign $(-1)^\ell$ from the formula on p. 13 of that paper). Theorem 2 proves strict positivity of the actual power series $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$, from which positivity of the unsigned transform also follows via $\mathscr{G}_k(1 - q)$.

### 3.6 Proof of Theorem 1

Let $m \ge 1$ and $0 \le \ell \le m - 1$. By Lemma 3(b), $X_m^{(\ell)}(q) \in \mathbb{Z}[[1 - q]]$ satisfies all hypotheses of Lemma 1 with $C = \ell + 1 > 0$, $\lambda = \frac{(2m - 2\ell - 1)^2}{8(2m + 1)} > 0$, $D_0(m, \ell) = 1$, and $D_j(m, \ell) \ge S_j D_{j-1}(m, \ell) > 0$ for all $j \ge 1$. Applying Lemma 1 shows that all coefficients of $X_m^{(\ell)}(1 - q)$, $X_m^{(\ell)}\!\left(\frac{1}{1 + q}\right)$, and $X_m^{(\ell)}\!\left(\frac{1 - q}{1 + q}\right)$ in $\mathbb{Z}[[q]]$ are strictly positive integers. $\square$

### 3.7 Proof of Theorem 2

Let $k \ge 1$. By Lemma 3(c), $\mathscr{G}_k(q) \in \mathbb{Z}[[1 - q]]$ satisfies all hypotheses of Lemma 1 with $C = 1 > 0$, $\lambda = \frac{k^2}{2k + 1} > 0$, $D_0(\mathscr{G}_k) = 1$, and $D_j(\mathscr{G}_k) \ge S_j D_{j-1}(\mathscr{G}_k) > 0$ for all $j \ge 1$. Applying Lemma 1 shows that all coefficients of $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ and $\mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$ in $\mathbb{Z}[[q]]$ are strictly positive integers (and simultaneously recovers the positivity of $\mathscr{G}_k(1 - q)$ established in Goswami, Jha, Kim, and Osburn 2023, arXiv:2204.02628v2, Corollary 3.6, p. 12). $\square$

### 3.8 Proof of Corollary 1

Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, p. 15) consists of three parts: part (1) for $\mathscr{F}_t(1 - q)$, $\mathscr{F}_t\!\left(\frac{1}{1 + q}\right)$, and $\mathscr{F}_t\!\left(\frac{1 - q}{1 + q}\right)$ ($t \ge 1$); part (2) for $X_m^{(\ell)}(1 - q)$, $X_m^{(\ell)}\!\left(\frac{1}{1 + q}\right)$, and $X_m^{(\ell)}\!\left(\frac{1 - q}{1 + q}\right)$ ($m \ge 1$, $0 \le \ell \le m - 1$); and part (3) for $\mathscr{G}_k\!\left(\frac{1}{1 + q}\right)$ and $\mathscr{G}_k\!\left(\frac{1 - q}{1 + q}\right)$ ($k \ge 1$). Part (1) is proved by Chicharro Gordo (arXiv:2612.41011v1, Theorem 2.4, p. 4, taking $(s, t) = (3, 2^r)$ for $\mathscr{F}_r$, $r \ge 1$), part (2) is Theorem 1 above, and part (3) is Theorem 2 above, for $\mathscr{G}_k$ as defined in Section 1 (Ahlgren, Kim, and Lovejoy 2019, Section 5.2). $\square$

# 4. Verification

Two independent Python 3 standard-library verifiers (`micro_test.py` and `verify_independent.py`) accompany this paper. Both scripts use exact arbitrary-precision `int` and `fractions.Fraction` arithmetic with zero floating-point literals or calls, and both raise a `RuntimeError` if executed under Python optimization (`python3 -O`). No precomputed witness tables are loaded from disk; all rational intervals, Taylor quotients, Bernoulli numbers, Hurwitz $L$-values, and $q$-hypergeometric multisum expansions are recomputed from scratch at verification time.

### 4.1 How to run and expected outputs

Run in the archive's `verify/` folder on a single CPU thread (timings below measured on an Apple M5 Max running macOS, Python 3.15.3, single thread):

1. Base-case control (`0.022 s`):
   ```bash
   python3 -B micro_test.py --base
   ```
   Expected output:
   ```text
   BASE_CASE_VERIFIED: X_1^(0) matches A022493/A138265/A289312 and G_1(1-q) (Ramanujan Entry 9.5.2) matches its direct q-multisum through degree 8
   ```

2. Trigonometric moment, dichotomy, and certified rational $\pi$-interval verifier (`0.055 s`):
   ```bash
   python3 -B micro_test.py
   ```
   Expected output:
   ```text
   BASE_CASE_VERIFIED: X_1^(0) matches A022493/A138265/A289312 and G_1(1-q) (Ramanujan Entry 9.5.2) matches its direct q-multisum through degree 8
   LEMMA2_PROP1_VERIFIED: 120 Hikami pairs: attenuated bound for j <= 10; beta_n > 0 for n <= 10 in the 80 pairs with 3(ell+1) <= 2m+1; a negative beta_n by n = 3 in each of the other 40
   LEMMA3_VERIFIED: certified rational Dalzell pi interval width < 10^-33, pi^2 < 484/49 < 10, 1200 Hikami and 250 AKL moment inequalities and the Proposition 1(b) ratio bounds (k <= 25, j <= 10) hold
   THEOREM1_VERIFIED: 567 exact Hikami coefficients (1 <= m <= 6, degrees 0..8, 3 substitutions) strictly positive; the 80 entries of Tables 5-6 (m = 5) agree
   THEOREM2_VERIFIED: 162 exact AKL G_k coefficients (1 <= k <= 6, degrees 0..8, 3 substitutions) strictly positive; the 41 entries of Table 8 (k <= 5) agree
   ```

3. Independent pure-integer $q$-hypergeometric multisum and Bernoulli-Hurwitz stress verifier (`0.188 s`):
   ```bash
   python3 -B verify_independent.py
   ```
   Expected output:
   ```text
   INDEPENDENT_MULTISUM_VERIFIED: 567 Hikami and 162 AKL integer multisum coefficients match Bernoulli-Hurwitz L-values; 14/14 mutations rejected
   ```

4. Negative controls (each required to exit non-zero):
   - `python3 -O micro_test.py` (0.033 s) exits with status 1, raising a RuntimeError that asks for assertions to be enabled.
   - `python3 -O verify_independent.py` (0.033 s) exits with status 1 in the same way.
   - `python3 -B micro_test.py --mutate` (0.034 s) exits with status 1: the mutated statement, the unattenuated first-pole bound at $(m, \ell) = (2, 1)$, fails its assertion.

5. Vector figure regeneration (from the archive root; needs matplotlib, tested with 3.11.2):
   ```bash
   python3 -B paper/figures/make_figure1.py
   ```
   Writes `paper/figures/figure1_euler_attenuation.pdf`.

The archive's `logs/` folder holds the output of commands 1–4, run from a fresh copy of the archive.

### 4.2 What the verifiers check and what they do not check

- `micro_test.py` constructs a certified rational enclosure $(\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}})$ of width $< 10^{-33}$ (with $\pi_{\mathrm{hi}} < \frac{22}{7}$) by exact polynomial division of $t^{44}(1 - t)^{44}$ by $1 + t^2$ in $\mathbb{Q}[t]$. Using outward-directed rational comparisons ($\pi_{\mathrm{lo}}^2 < \pi^2$ with $c_j > 0$ to certify strict lower bounds of the form $c_j \pi^2 > C c_{j-1}$ in Lemma 2(a)-(b) and Proposition 1(b), and $\pi_{\mathrm{hi}}^2 > \pi^2$ to certify strict upper bounds $c_j \pi^2 < 4M^2 c_{j-1}$ when exhibiting negative coefficients $\beta_n < 0$ for $3(\ell + 1) > 2m + 1$), it verifies Lemma 2(b) and the Proposition 1(a) $\frac{1}{3}$ dichotomy across all $120$ Hikami pairs with $1 \le m \le 15$ ($80$ unattenuated, $40$ attenuated, including $\beta_1(5, 3) > 0$ and $\beta_2(5, 3) < 0$), verifies $1200$ Hikami moment inequalities ($1 \le m \le 15$, $1 \le j \le 10$) and $250$ Ahlgren-Kim-Lovejoy moment inequalities ($1 \le k \le 25$, $1 \le j \le 10$), and checks that $567$ Hikami and $162$ Ahlgren-Kim-Lovejoy power-series coefficients are positive integers, comparing the $80$ of them listed in Tables 5 and 6 ($m = 5$; p. 14 and p. 15) and the $41$ listed in Table 8 ($k \le 5$; p. 15) of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2) with those tables.
- `verify_independent.py` computes the coefficients without trigonometric series or $\pi$ (among the mutations, 4-6 and 13 use rational bounds for $\pi$): it evaluates the defining $q$-hypergeometric multisums of $X_m^{(\ell)}(q(X))$ ($1 \le m \le 6$, $0 \le \ell \le m - 1$) and $\mathscr{G}_k(q(X))$ ($1 \le k \le 6$) directly in the truncated integer polynomial ring $\mathbb{Z}[X] / (X^9)$ via Gaussian $q$-binomial dynamic programming, and asserts coefficient-by-coefficient equality of all $567 + 162 = 729$ values against an independent Bernoulli-polynomial evaluator for Hurwitz $L$-values $L(-r, \chi)$. It also runs $14$ adversarial mutation and boundary-failure checks (weakening $D_1 < S_1$ or $D_2 < S_2 D_1$ in Lemma 1, checking that the multisum routine refuses the excluded input $\ell = m$ (Mutations 1 and 2 feed real, non-integral moment sequences, each violating one inequality $D_j \ge S_j D_{j-1}$ of Lemma 1, through an exact expansion routine and obtain a negative coefficient; as a positive control, the routine gives positive real coefficients when every inequality holds with equality), asserting false unattenuated bounds at $(2, 1)$, $(3, 2)$, and $(5, 3)$, perturbing degree-$5$ and degree-$6$ witnesses by $\pm 1$, testing $+ n_{k-1}$ versus $+ 2n_{k-1}$ in $\mathscr{G}_2$, testing the unsigned Table 7 transform against $\mathscr{G}_1(1/(1+q))$, falsely raising the attenuation floor $\frac{3}{4}$ to $\frac{7}{8}$ at $(4, 3)$, negating $L(0, \chi_6)$ for $\mathscr{G}_1$, testing outward $\pi_{\mathrm{lo}}^2$ versus inward $\pi_{\mathrm{hi}}^2$ interval rounding, and evaluating the excluded Möbius substitutions $F((1+X)/(1+2X))$ and $F((1+2X)/(1+3X))$ where $[X^2] = 0$ and $[X^2] = -1$), rejecting $14/14$ mutations.
- All ratio and moment checks stop at $j \le 10$. Neither script checks the infinite-parameter proofs for $m > 15$, $k > 25$, or $j > 10$, nor the logarithmic Euler-product expansion of Proposition 1(b) itself (only its consequence $c_j \pi^2 > (2k+1)^2 c_{j-1}$ for $j \le 10$); those rest on the written proofs in Section 3.

# 5. Scope and limits

- **Formal expansions at $q = 1$ from cited literature.** Theorem 1 relies on Hikami's formal expansion Theorem 2 (Hikami 2006, doi:10.1007/s11139-006-6506-1; arXiv:math/0303250v2, Theorem 2 and Eq. (12)-(15), p. 4), and Theorem 2 relies on the $|q| < 1$ identity and formal Taylor expansion of $\mathscr{G}_k$ at $q = 1$ from Ahlgren, Kim, and Lovejoy (2019, doi:10.1007/s00026-019-00447-6; arXiv:1812.02922v1, Section 2, Lemma 2.1 and Eq. (2.3)-(2.4), pp. 5-6; Section 3, Proposition 3.1, pp. 6-7; and Section 5.2, Eq. (5.4), p. 12) and Goswami, Jha, Kim, and Osburn (2023, doi:10.1007/s00209-023-03307-5; arXiv:2204.02628v2, Section 2, Eq. (2.1)-(2.3), pp. 3-4, and Section 3.3, Corollary 3.6 and Eq. (3.20)-(3.21), p. 12). Both upstream expansions were read directly in their primary sources and cross-checked computationally through degree $8$ against the defining $q$-multisums in `verify_independent.py`, without re-proving those upstream identities from scratch here.
- **Unread historical sources.** Zagier (2001, doi:10.1016/S0040-9383(00)00005-7), Habiro (2004, doi:10.2977/prims/1145475444), and Bijaoui, Boden, Myers, Osburn, Rushworth, Tronsgard, and Zhou (2021, doi:10.1016/j.jcta.2020.105355) are cited solely for background context in Section 1 and Table 1 as cited in Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, Sections 1 and 3.1); Hwang and Jin (2021, doi:10.1016/j.jcta.2021.105413) is likewise cited solely for the primitive Fishburn matrix interpretation of $F(1/(1+X))$ as cited in Chicharro Gordo (2026, arXiv:2612.41011v1, Section 2, p. 4). None of these four historical sources enters any proof step in Section 3.
- **Other substitutions and roots of unity $\zeta \ne 1$ not treated.** All results in this paper concern expansions around $\zeta = 1$ under the three substitutions $1 - q$, $\frac{1}{1 + q}$, and $\frac{1 - q}{1 + q}$ of Conjecture 4.1 of Goswami, Jha, Kim, and Osburn (2023, arXiv:2204.02628v2, p. 15). General rational substitutions (which can fail already at degree $2$, as shown for $\frac{1+X}{1+2X}$ and $\frac{1+2X}{1+3X}$ in Section 1) and sign patterns around nontrivial roots of unity $\zeta \ne 1$ are not addressed here.
- **Verification status.** The general proofs of Lemmas 1-3, Proposition 1, Theorems 1-2, and Corollary 1 are written on paper (with finite cases ($m \le 15$, $k \le 25$, $j \le 10$, degrees $\le 8$) checked by exact rational scripts, and checked by AI review, not peer reviewed, and not formalized in Lean 4). All code in `verify/micro_test.py`, `verify/verify_independent.py`, and `paper/figures/make_figure1.py` was written for this work and incorporates no third-party source files.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References {-}

1. S. Ahlgren, B. Kim, and J. Lovejoy, *Dissections of strange $q$-series*, Annals of Combinatorics **23** (2019), no. 3-4, 427-442, doi:10.1007/s00026-019-00447-6, arXiv:1812.02922v1.
2. C. Bijaoui, H. U. Boden, B. Myers, R. Osburn, W. Rushworth, A. Tronsgard, and S. Zhou, *Generalized Fishburn numbers and torus knots*, Journal of Combinatorial Theory, Series A **178** (2021), 105355, doi:10.1016/j.jcta.2020.105355 (cited as in Goswami, Jha, Kim, and Osburn 2023, Section 3.1).
3. D. Chicharro Gordo, *Strange identities for torus knots*, preprint (24 December 2026), arXiv:2612.41011v1.
4. A. Goswami, A. K. Jha, B. Kim, and R. Osburn, *Asymptotics and sign patterns for coefficients in expansions of Habiro elements*, Mathematische Zeitschrift **304** (2023), no. 4, Paper No. 57, doi:10.1007/s00209-023-03307-5, arXiv:2204.02628v2.
5. K. Habiro, *Cyclotomic completions of polynomial rings*, Publications of the Research Institute for Mathematical Sciences **40** (2004), no. 4, 1127-1146, doi:10.2977/prims/1145475444 (cited as in Goswami, Jha, Kim, and Osburn 2023, Section 1).
6. K. Hikami, *$q$-series and $L$-functions related to half-derivatives of the Andrews-Gordon identity*, The Ramanujan Journal **11** (2006), no. 2, 175-197, doi:10.1007/s11139-006-6506-1, arXiv:math/0303250v2.
7. H.-K. Hwang and E. Y. Jin, *Asymptotics and statistics on Fishburn matrices and their generalizations*, Journal of Combinatorial Theory, Series A **180** (2021), 105413, doi:10.1016/j.jcta.2021.105413 (cited as in Chicharro Gordo 2026, arXiv:2612.41011v1, Section 2, p. 4).
8. D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*, Topology **40** (2001), no. 5, 945-960, doi:10.1016/S0040-9383(00)00005-7 (cited as in Goswami, Jha, Kim, and Osburn 2023, Section 1).
