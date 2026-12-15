---
title: 'No coprime positive solutions to $x^2 + y^j = z^k$ (any arrangement) for $j, k \ge 6$ or even $j \ge 6$, $k \ge 5$, or to $x^2 \pm y^3 = z^k$ with $y^3 \le z^k$ for $k \ge 13$, assuming two OpenAI preprints (computer-assisted)'
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '16 December 2026 · doi:10.5281/zenodo.25246359 · Preprint, not peer reviewed'
geometry: margin=2.3cm
fontsize: 10pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \usepackage{tikz}
  - \setlength{\emergencystretch}{6em}
  - \sloppy
---

# Abstract

Assuming Hypothesis (H) of Section 1.2 (Theorems 2.1, 3.1, 3.3 and Lemmas 2.2, 2.4 of OpenAI, *Absolute spectral height inequalities on the projective line*, and eleven local and archimedean lemmas of OpenAI, *Beal's conjecture and primes of order three*, both unrefereed preprints of December 14, 2026) and, for one parity descent in Theorem A, Corollary 7.3 of the second preprint, we establish explicit single-exponential height bounds and exact classifications of primitive positive integer solutions for three infinite families of hyperbolic generalized Fermat (Fermat–Catalan) equations with exponent $2$:

1. **Theorem A ($\{2, 2r, k\}$ for all $r \ge 3, k \ge 5$, all orientations):** There are no pairwise coprime positive integers $x, y, z$ satisfying $x^2 + y^{2r} = z^k$, $x^2 + z^k = y^{2r}$, or $y^{2r} + z^k = x^2$ for any integers $r \ge 3$ and $k \ge 5$.
2. **Theorem B ($\{2, j, k\}$ for all $j, k \ge 6$, all orientations):** There are no pairwise coprime positive integers $x, y, z$ satisfying $x^2 + y^j = z^k$, $x^2 + z^k = y^j$, or $y^j + z^k = x^2$ for any integers $j, k \ge 6$. More generally, every primitive sum $A = B + C$ of one $2$-full and two $6$-full nonzero rational integers satisfies $\max(|A|, |B|, |C|) < 2^{98}$ (and $< 2^{95}$ if $B, C$ are $7$-full).
3. **Theorem C ($x^2 \pm y^3 = z^k$ for all $k \ge 13$ with $|y^3| \le z^k$, and explicit cutoffs for $k \ge 8$):** Using the genus-$0$ degree-$24$ modular cover $X(\Gamma(2) \cap \Gamma_0(3)) \to X(1)$, every primitive positive integer solution to $x^2 + y^3 = z^k$ with $k \ge 8$ satisfies an explicit single-exponential bound $z^k < 2^{H_{\mathrm{pos}}(\min(k, 19))}$ (in particular $z^{11} < 2^{138.413} < 2^{139}$, whence $z \le 6135$, and $z^{13} < 2^{112}$), and every primitive positive integer solution to $x^2 - y^3 = z^k$ with $y^3 \le z^k$ satisfies $z^k < 2^{H_{\mathrm{sgn}}(\min(k, 19))}$ (whence $x^2 < 2^{H_{\mathrm{sgn}}(\min(k, 19)) + 1}$). Combining these bounds with exact $128$-bit integer enumerations proves that for every integer $k \ge 13$, there are no pairwise coprime positive integers $x, y, z$ satisfying $x^2 + y^3 = z^k$, and no pairwise coprime positive integers $x, y, z$ satisfying $x^2 - y^3 = z^k$ with $y^3 \le z^k$.

All cover identities, local $p = 2, 3$ bounds, archimedean Rouché enclosures, and height cutoffs are certified in $35$-digit interval arithmetic (`mpmath.iv`), exact rational arithmetic (`fractions.Fraction`), and symbolic algebra (`SymPy`), and all finite ranges are exhausted by exact $128$-bit C++17 enumerators, with independent Python re-implementations of the key bounds and of small enumerations. Before this work, the strongest unconditional results covered only isolated exponents in these families (for example $\{2, 6, k\}$ [BC12], $x^2 + y^{2r} = z^k$ for $r = 3$ and some $k$ [BCDY15, MJ22], and $x^2 + y^3 = z^k$ for $k$ divisible by $6, 7, 8, 9, 10$ or $15$ [PSS07, BCDY15]); see Table 1. The results are conditional on two unrefereed preprints, and this paper has not been peer reviewed.

---

# 1. Introduction, Main Theorems, and Prior Work

## 1.1 Setting and sign conventions

A **primitive sum** in $\mathbb{Z}$ (or $\mathbb{Z}[i]$) is a relation $T_1 + T_2 + T_3 = 0$ (or $A = B + C$) in nonzero pairwise coprime elements of the ring. For a positive integer $m$, a nonzero integer $T$ is **$m$-full** if $v_p(T) \ge m$ for every rational prime $p \mid T$ (in particular $1$ is $m$-full for every $m \ge 1$, and every $m$-th power is $m$-full). Write $M = \max(|A|, |B|, |C|)$ and $H = \log M$ (natural logarithm throughout).

For pairwise coprime positive integers $x, y, z$ and integers $i, j, k \ge 2$, the generalized Fermat equation
$$x^i + y^j = z^k, \qquad \gcd(x, y, z) = 1,$$
is **hyperbolic** when $1/i + 1/j + 1/k < 1$. Assuming Beal's conjecture ($i, j, k \ge 3$; OpenAI [P1, Theorem 1.1]), every remaining hyperbolic signature has exactly one exponent equal to $2$, i.e. an unordered signature $\{2, j, k\}$ with $1/j + 1/k < 1/2$. As in Poonen–Schaefer–Stoll [PSS07, Table 1] and Bennett–Chen–Dahmen–Yazdani [BCDY15, Tables 1–2], we distinguish **ordered** equations $(p, q, r)$ (meaning $x^p + y^q = z^r$) from **unordered** signatures $\{p, q, r\}$ (meaning all three positive-integer permutations $x^p + y^q = z^r$, $x^p + z^r = y^q$, $y^q + z^r = x^p$):

- When $j, k$ are both odd, negating bases identifies all three orientations with $x^2 + y^j = z^k$ over $x, y, z \in \mathbb{Z} \mathbin{\backslash} \{0\}$.
- When $j = 2r$ is even and $k$ is odd, there are two distinct equations over $\mathbb{Z}$: same-side $x^2 + y^{2r} = z^k$ and opposite-sign $|x^2 - y^{2r}| = z^k$ (covering both $y^{2r} + z^k = x^2$ and $x^2 + z^k = y^{2r}$).
- When $j = 2r$ and $k = 2s$ are both even, all three positive-integer equations $x^2 + y^{2r} = z^{2s}$, $x^2 + z^{2s} = y^{2r}$, and $y^{2r} + z^{2s} = x^2$ are distinct.

## 1.2 Conditional dependencies (OpenAI, December 14, 2026)

Every theorem in this manuscript is proved **conditionally** on explicitly listed results from two unrefereed OpenAI preprints dated December 14, 2026 (links to the PDFs at a fixed commit of the `openai/math` repository are in the references):

- **[P4]** OpenAI, *Absolute spectral height inequalities on the projective line* (December 14, 2026, 207 pp.):
  - **Theorem 2.1** (`thm:E`, p. 9), **Lemma 2.2** (`lem:E1pivots`, p. 10), **Lemma 2.4** (`lem:E1layers`, p. 12), **Theorem 3.1** (`thm:W-metric`, p. 15), and **Theorem 3.3** (`thm:W-stability`, p. 18).

- **[P1]** OpenAI, *Beal's conjecture and primes of order three* (December 14, 2026, 45 pp.):
  - **Elementary local and archimedean lemmas** (self-contained in [P1] given [P4]): Lemma 3.1 (`lem:irr`, p. 9), Lemma 3.2 (`lem:F3height`, p. 11), Lemma 3.3 (`lem:F3mono`, p. 12), Lemma 4.1 (`lem:Fcoefficient`, p. 17), Lemma 4.2 (`lem:Fpair`, p. 18), Lemma 5.1 (`lem:F4inc`, p. 22), Lemma 5.2 (`lem:F4off`, p. 23), Lemma 5.3 (`lem:F4good`, p. 23), Lemma 6.3 (`lem:F4cube`, p. 29), Lemma 6.5 (`lem:Xthree`, p. 30), and Lemma 7.2 (`lem:arch`, p. 33).
  - **Corollary 7.3** (`cor:witness`, p. 35): *In every primitive sum of $3$-full nonzero rational integers, at least two terms each have a prime divisor $p \ge 5$ of order exactly $3$.* Used **only** in Theorem A, Lemma 3.1(1), to exclude $2 \mid z$ and $2 \mid y$ in $|x^2 - y^{2r}| = z^k$. **Theorems B and C do not use Corollary 7.3.**

**Hypothesis (H).** The results of [P4] and [P1] listed above other than [P1, Corollary 7.3]: [P4, Theorems 2.1, 3.1, 3.3, Lemmas 2.2, 2.4] and [P1, Lemmas 3.1, 3.2, 3.3, 4.1, 4.2, 5.1, 5.2, 5.3, 6.3, 6.5, 7.2]. All three theorems below assume (H) in full. The [P1] lemmas are proved in [P1] from [P4]; we use them on covers of our own (for example [P1, Lemma 6.3] on cover $C_6$ and [P1, Lemma 5.3] on cover $D$ over $\mathbb{Z}[i]$), and these transfers are the steps of our proofs that most need expert checking.

Every algebraic descent, Belyi cover construction, nonrationality argument, local $p = 2, 3$ estimate, archimedean height enclosure, interval-arithmetic certification, and $128$-bit finite enumeration below is proved unconditionally here (given the black-box inputs above). We use **only** order profiles $a(u) \in \{1, 2\}$ and rational target flags over $\mathbb{Q}$ ([P4, Theorem 3.3]); no order-$3$ layers ($a(u) \ge 3$) and no algebraic-flag theorems from Section 10 of [P4] are used.

## 1.3 Main Theorems

**Theorem A (Exact determination of $\{2, 2r, k\}$ for all $r \ge 3, k \ge 5$).** *Assume Hypothesis (H) and [P1, Corollary 7.3]. For every pair of integers $r \ge 3$ and $k \ge 5$, there are no pairwise coprime positive integers $x, y, z$ satisfying any of the three equations*
$$x^2 + y^{2r} = z^k, \qquad x^2 + z^k = y^{2r}, \qquad y^{2r} + z^k = x^2.$$

**Theorem B (Exact determination of $\{2, j, k\}$ for all $j, k \ge 6$, and uniform height bound for $2$-full/$6$-full sums).** *Assume Hypothesis (H).*

1. *(Uniform height bound for full sums.)* *Every primitive sum $A = B + C$ in nonzero rational integers such that $A$ is $2$-full and both $B, C$ are $6$-full satisfies*
   $$\max(|A|, |B|, |C|) < 2^{97.312} < 2^{98}.$$
   *If both $B$ and $C$ are $7$-full, then $\max(|A|, |B|, |C|) < 2^{94.940} < 2^{95}$.*
2. *(Exact determination for powers.)* *For every pair of integers $j, k \ge 6$, there are no pairwise coprime positive integers $x, y, z$ satisfying any of the three equations*
   $$x^2 + y^j = z^k, \qquad x^2 + z^k = y^j, \qquad y^j + z^k = x^2.$$

**Theorem C (Explicit cutoffs for $k \ge 8$ and exact determination of $x^2 \pm y^3 = z^k$ with $|y^3| \le z^k$ for all $k \ge 13$).** *Assume Hypothesis (H).*

1. *(Explicit single-exponential height bounds for $k \ge 8$.)* *Let $x, y, z$ be pairwise coprime positive integers and $k \ge 8$ an integer.*
   - *If $x^2 + y^3 = z^k$, then $z^k < 2^{H_{\mathrm{pos}}(\min(k, 19))}$, where the certified upper bounds $H_{\mathrm{pos}}(m)$ are listed in Table 2 (in particular $z^{11} < 2^{138.413} < 2^{139}$, whence $z \le 6135$, and $z^{13} < 2^{111.940} < 2^{112}$).*
   - *If $x^2 - y^3 = z^k$ (i.e. $y^3 + z^k = x^2$) with $y^3 \le z^k$, then $z^k < 2^{H_{\mathrm{sgn}}(\min(k, 19))}$ (Table 2; in particular $z^{11} < 2^{140.546} < 2^{141}$ and $z^{13} < 2^{113.664} < 2^{114}$), and consequently $\max(x^2, y^3, z^k) = x^2 < 2 z^k < 2^{H_{\mathrm{sgn}}(\min(k, 19)) + 1}$.*
   - *Both bounds hold more generally for any primitive sum $A + B = C$ (resp. $A - B = C$ with $0 < B \le C$) of positive integers in which $A$ is $2$-full, $B$ is $3$-full, and $C$ is $k$-full ($k \ge 8$).*
2. *(Exact determination for $x^2 + y^3 = z^k$, all $k \ge 13$.)* *For every integer $k \ge 13$, there are no pairwise coprime positive integers $x, y, z$ satisfying $x^2 + y^3 = z^k$.*
3. *(Exact determination for $x^2 - y^3 = z^k$ with $y^3 \le z^k$, all $k \ge 13$.)* *For every integer $k \ge 13$, there are no pairwise coprime positive integers $x, y, z$ satisfying $x^2 - y^3 = z^k$ with $y^3 \le z^k$.*

*(Remark on $1^k + 2^3 = 3^2$: The Catalan solution $3^2 - 2^3 = 1^k$ satisfies $y^3 = 8 > 1 = z^k$, so it lies outside both $x^2 + y^3 = z^k$ ($x, y, z > 0$) and $x^2 - y^3 = z^k$ with $y^3 \le z^k$. It is the sole primitive solution found in the unconstrained finite superset $\max(x^2, y^3, z^k) < 2^H$ across all three orientations for $k \ge 13$ in Section 6.)*

## 1.4 Comparison with prior work (literature search dated 2026-12-15)

**Table 1** compares Theorems A–C with the strongest results we found. We searched arXiv, OpenAlex, Zenodo (DataCite and the Zenodo search API), the Palomar Registry, GitHub (including `google-deepmind/formal-conjectures`), primary published PDFs, and the OpenAI `openai/math` repository on 2026-12-15 (log in `PRIOR_WORK_SWEEP_2026-12-15.md` in the archive; several OpenAlex queries were rate-limited and were replaced by direct searches). Full copies of the paywalled articles Beukers [Beu98], Chen [Che08], [Che10], and Poonen [Poo98] could not be obtained; their scope is cited via secondary surveys [BCDY15, Tables 1–3] and [Dah11] and marked `[not read]` below.

**Table 1.** Theorems A–C against the known results (sources verified 2026-12-15).

```{=latex}
\begingroup\scriptsize
```

| Family / Problem | Setting & Orientations | Strongest Prior Result (verified 2026-12-15) | This Work (conditional on [P4] / [P1]) |
|---|---|---|---|
| All hyperbolic $(i, j, k)$ | Finiteness only (`FermatCatalanSet.Finite`) | OpenAI [abc26, Thm A]: $M \le \operatorname{tow}_6(43 \cdot 10^{15})$; Lean finiteness in Prizmic [Pri26] and Chiba [Chi26a] ($\operatorname{tow}_4(134{,}400{,}002)$); conditional `abc => finiteness` in Hrovat [Hro26]. No solution list. | Single-exponential bounds $M < 2^H$ and exact solution lists for the infinite families below. |
| $\{i, j, k\}$, $i, j, k \ge 3$ | All orientations | OpenAI [P1, Thm 1.1] (unrefereed): no primitive solutions. | Not re-proved (context only; [P1, Cor 7.3] used in Thm A). |
| $\{2, 4, n\}$, $n \ge 5$; $\{2, 6, n\}$, $n \ge 4$; $\{2, n, n\}$, $n \ge 4$ | All orientations | **Unconditionally complete:** Bennett–Ellenberg–Ng [BEN10, Thm 1], Bennett–Skinner [BS04, Thms 1.1–1.2], Bruin [Bru99], [Bru03, Thms 1.1–1.2], Bennett–Chen [BC12, Thm 1], [BCDY15, Thm 1], Darmon–Merel [DM97, Main Thm Pt. 2], Poonen [Poo98, not read]; also [P1, Cor 9.4]. | Not claimed as new; Theorem A overlaps $\{2, 6, k\}$ ($k \ge 5$) and $\{2, 2r, 2r\}$ ($r \ge 3$), and Theorem B overlaps $\{2, 6, k\}$ ($k \ge 6$) and $\{2, k, k\}$ ($k \ge 6$). |
| **$\{2, 2r, k\}$, $r \ge 3, k \ge 5$** | **All 3 orientations** | Same-side $x^2 + y^{2r} = z^k$ closed unconditionally only for $r = 3$, $k = 2r$, $k \in \{6, 9, 10, 15, 21\}$ ([BCDY15, Thm 1]; [MJ22, Thm 1]) and partially for $k = 5$ (Chen [Che10, not read; scope via BCDY15 Table 3]: prime $r \ge 17, r \equiv 1 \pmod 4$). Opposite-sign $|x^2 - y^{2r}| = z^k$ open for all prime $r \ge 7, k \ge 5$ ($k \ne 2r, 6$, excluding $(r,k) \in \{(7,9),(7,15),(7,21)\}$). | **Theorem A:** Complete exact determination (zero primitive solutions) for **all** $r \ge 3, k \ge 5$ in **all three orientations**. |
| **$\{2, j, k\}$, $j, k \ge 6$** | **All 3 orientations** | Open for every infinite $2$-parameter family with $j \ne k$ and $6 \notin \{j, k\}$; computational searches only up to $M < 2^{71}$ (Sikora [Sik24, §2]) or $z^r \le 2^{100}$ (Ratcliffe–Grechuk [RG25, Prop. 1.3]); further large searches in Chiba [Chi26b]. Assuming Mochizuki's inter-universal Teichmüller theory, Zhou [Zho26] obtains $\min\{j, k\} \le 15$ for signature $(2, j, k)$. | **Theorem B:** Uniform height bound $M < 2^{98}$ for $2$-full/$6$-full sums ($M < 2^{95}$ for $7$-full) and exact determination (zero solutions) for **all** $j, k \ge 6$ in **all three orientations**. |
| **$x^2 \pm y^3 = z^k$, $k \ge 7$** | $x^2 + y^3 = z^k$, and $x^2 - y^3 = z^k$ with $y^3 \le z^k$ | Unconditionally complete only for multiples of $6, 7, 8, 9, 10, 15$ ([PSS07, Thm 1.1]; [Bru99]; [Bru03, Thm 1.3]; [Bru05, Thm 1.1]; [Bro12, Thm 1.1]; [Sik13, Thm 1]; [Dah11, Thm 1]; [SS14, Thm 1.1]; [BCDY15, Prop. 6]); $k = 11$ under GRH ([FNS20, Thm 1.4]); $k = 25$ reduced only ([FS25, Thm 1.1]); [BCDY14, Thm 1.1] for $k = 3p$, $p \equiv 1 \pmod 8$. Unrefereed 2026 preprints: [Jas26] claims $k = 11, 17, 19$ unconditionally, $k = 25$ using a reduction of Freitas–Stoll available as a preprint, and $k = 13, 23, 26, 29$ under GRH; [PM26] treats $(2, 3, 93)$. Assuming Mochizuki's inter-universal Teichmüller theory, Zhou [Zho26] obtains $k \le 87$ for signature $(2, 3, k)$. All primes $p \ge 13$ open in peer-reviewed literature. | **Theorem C:** Explicit single-exponential height bounds for **all** $k \ge 8$ (e.g. $z^{11} < 2^{139}$, $z^{13} < 2^{112}$), and exact determination (zero primitive solutions) for **every integer $k \ge 13$** to both $x^2 + y^3 = z^k$ and $x^2 - y^3 = z^k$ ($y^3 \le z^k$). |

```{=latex}
\endgroup
```

We found no earlier proof of Theorems A, B, or C (arXiv, OpenAlex, Zenodo, Palomar Registry, GitHub including `formal-conjectures`, and `openai/math`, searched 2026-12-15); this is not a claim of priority. Several groups are deriving consequences of the same December 14 preprints, so priority is provisional. Under a different hypothesis (Mochizuki's inter-universal Teichmüller theory), Zhou [Zho26] bounds the same signatures: $k \le 87$ for $(2,3,k)$ and $\min\{j,k\} \le 15$ for $(2,j,k)$. His bounds exclude only $k > 87$ and $\min\{j, k\} > 15$, a smaller set of exponents than Theorems B and C, but they cover every orientation, including the case $y^3 > z^k$ that Theorem C leaves open.

## 1.5 Proof dependency map

```{=latex}
\begingroup\scriptsize
```

| Component | Depends on | Feeds into |
|---|---|---|
| Section 2 (Spectral framework, Lemmas 2.1–2.2) | [P4, Thms 2.1, 3.1, 3.3, Lemmas 2.2, 2.4]; [P1, Lemmas 4.1, 4.2, 5.1, 5.2] | Sections 3, 4, 5 |
| Lemma 3.1 (Algebraic descents for $\{2, 2r, k\}$) | Elementary UFD in $\mathbb{Z}, \mathbb{Z}[i]$; [P1, Cor 7.3] (for $2 \mid z$ and $2 \mid y$ in Case A1) | Lemmas 3.2, 3.3, Theorem A |
| Lemma 3.2 (Cover $D$ over $\mathbb{Z}[i]$) | Section 2; Lemma 3.1(2) | Theorem A (same-side) |
| Lemma 3.3 (Covers $D$ and $X$ for $b^k \pm a^k = 2y^r$) | Section 2; Lemma 3.1(1); [P1, Lemmas 3.1, 3.3, 6.3, 6.5, 7.2] | Theorem A (opposite-sign) |
| Lemma 4.1 (Cover $D_2$, deg 4) & Lemma 4.2 (Cover $C_6$, deg 12) | Section 2; [P1, Lemma 6.3] | Theorem B |
| Lemmas 5.1–5.3 & Prop. 5.4 (Modular cover $\Gamma(2) \cap \Gamma_0(3)$, deg 24) | Section 2; interval Rouché certifier (`covers/certify_all_cutoffs.py`) | Theorem C |
| Lemma 5.5 (Descent for $|x^2 - z^{2r}| = y^3$) | Elementary factorization in $\mathbb{Z}$ | Theorem C ($k = 14, 16, 18$) |
| Section 6 (Exact $128$-bit C++17 enumerations) | `finite/` binaries + `finite/logs/` | Theorems A, B, C |

```{=latex}
\endgroup
```

---

**Figure 1.** For each finite case used in the proofs, the dark bar is the certified upper bound on $\log_2$ of the largest term (Sections 3–5, exact interval certification) and the light bar is the height up to which the exact enumeration of Section 6 was run. Every light bar extends past its dark bar, so each enumeration covers the whole range left by the height bound. Values are exact outputs, not samples.

```{=latex}
\begin{center}
\begin{tikzpicture}[font=\small]
\node[anchor=east] at (-0.1,-0.00) {A, same side ($|\alpha|^k$)};
\fill[gray!25] (0,-0.22) rectangle (4.400,0.22);
\fill[black!70] (0,-0.10) rectangle (0.757,0.10);
\node[anchor=west,font=\scriptsize] at (4.450,-0.00) {46.883 / 80};
\node[anchor=east] at (-0.1,-0.62) {A, opposite sign ($M'$)};
\fill[gray!25] (0,-0.84) rectangle (5.500,-0.40);
\fill[black!70] (0,-0.72) rectangle (3.139,-0.52);
\node[anchor=west,font=\scriptsize] at (5.550,-0.62) {68.534 / 90};
\node[anchor=east] at (-0.1,-1.24) {B, $j,k\ge 6$};
\fill[gray!25] (0,-1.46) rectangle (6.600,-1.02);
\fill[black!70] (0,-1.34) rectangle (6.304,-1.14);
\node[anchor=west,font=\scriptsize] at (6.650,-1.24) {97.312 / 100};
\node[anchor=east] at (-0.1,-1.86) {C, $k\ge 19$};
\fill[gray!25] (0,-2.08) rectangle (5.720,-1.64);
\fill[black!70] (0,-1.96) rectangle (5.672,-1.76);
\node[anchor=west,font=\scriptsize] at (5.770,-1.86) {91.568 / 92};
\node[anchor=east] at (-0.1,-2.48) {C, $k=17$};
\fill[gray!25] (0,-2.70) rectangle (6.160,-2.26);
\fill[black!70] (0,-2.58) rectangle (6.149,-2.38);
\node[anchor=west,font=\scriptsize] at (6.210,-2.48) {95.902 / 96};
\node[anchor=east] at (-0.1,-3.10) {C, $k=15$};
\fill[gray!25] (0,-3.32) rectangle (6.930,-2.88);
\fill[black!70] (0,-3.20) rectangle (6.893,-3.00);
\node[anchor=west,font=\scriptsize] at (6.980,-3.10) {102.664 / 103};
\node[anchor=east] at (-0.1,-3.72) {C, $k\in\{14,16,18\}$};
\fill[gray!25] (0,-3.94) rectangle (7.480,-3.50);
\fill[black!70] (0,-3.82) rectangle (7.446,-3.62);
\node[anchor=west,font=\scriptsize] at (7.530,-3.72) {107.690 / 108};
\node[anchor=east] at (-0.1,-4.34) {C, $k=13$};
\fill[gray!25] (0,-4.56) rectangle (8.250,-4.12);
\fill[black!70] (0,-4.44) rectangle (8.213,-4.24);
\node[anchor=west,font=\scriptsize] at (8.300,-4.34) {114.664 / 115};
\draw (0,-4.79) -- (8.800,-4.79);
\draw (0.000,-4.79) -- (0.000,-4.87) node[below,font=\scriptsize] {40};
\draw (2.200,-4.79) -- (2.200,-4.87) node[below,font=\scriptsize] {60};
\draw (4.400,-4.79) -- (4.400,-4.87) node[below,font=\scriptsize] {80};
\draw (6.600,-4.79) -- (6.600,-4.87) node[below,font=\scriptsize] {100};
\draw (8.800,-4.79) -- (8.800,-4.87) node[below,font=\scriptsize] {120};
\node at (4.400,-5.54) {$\log_2$ of the largest term (bits)};
\end{tikzpicture}
\end{center}
```

# 2. Spectral Height Framework and Common Local Lemmas

We use the exact normalizations of [P4, §§2–3] and [P1, §§3–5].

## 2.1 Measures, heights, and the constant-mark comparison

Let $E/\mathbb{Q}$ be finite Galois of degree $e$. At each finite place $v \mid p$, put $n_v = [E_v : \mathbb{Q}_p]/e$ (so $\sum_{v \mid p} n_v = 1$), $\nu_v = -\log |\cdot|_v$ ($\nu_v(p) = \log p$), and $\mathrm{v} = \nu_v / \log p$ ($\mathrm{v}(p) = 1$). Fix a real determinant-one metric $L \in \mathrm{SL}_2(\mathbb{R})$ with Gram matrix $G = L L^{\mathsf{T}}$. For a nonzero row $x \in E^2$, the projective height is
$$h_L([x]) = \frac{1}{e} \sum_{\tau : E \hookrightarrow \mathbb{C}} \log \|\tau(x) L\|_2 - \sum_v n_v \min_{i=1,2} \nu_v(x_i).$$
For a primitive integral row $\alpha \in \mathbb{Z}^2$, $h_L([\alpha]) = \frac{1}{2}\log(\alpha G \alpha^{\mathsf{T}})$.

Let $a : (0, \infty) \to \{0, 1, 2\}$ be a compactly supported step function on finitely many disjoint intervals $I_r = [u_{r,0}, u_{r,1})$ with constant order $a_r \in \{1, 2\}$. Put $dR(u) = du/u^2$, $dB(u) = du/u$, $R(a) = \int a\,dR$, and $B(a) = \int a\,dB$. For a single constant **nonrational** mark $P \in \mathbb{P}^1(E) \mathbin{\backslash} \mathbb{P}^1(\mathbb{Q})$, any finitely supported assignment of rational flag bases $(\alpha_v, \beta_v) \in \mathrm{GL}_2(\mathbb{Z})$ and nonnegative weights $w_v = w \log p$ ($w \ge 0$), put $S_v = \max\{h_L([\alpha_v]), -B(a)/2\}$. In every cover used in this manuscript, all flag heights satisfy $h_L([\alpha_v]) \ge 0 > -B(a)/2$, so $S_v = h_L([\alpha_v])$.

Writing $g_v \le (D_v^0/\log p - S_v w)/R(a)$ for any finitely supported local gain lower bound in normalized units $\mathrm{v}(p) = 1$, [P4, Theorem 3.3, Eq. (3.8)] yields (as in [P1, Eq. (4.3)]):
$$\sum_p \sum_{v \mid p} n_v g_v \log p \le h_L(P) + \Phi(a), \qquad \Phi(a) = \frac{C_P(a) + D_+(a) + \sum_p C_p^0(a)}{2 R(a)}, \tag{2.1}$$
where in reciprocal frequency $[l_r, h_r] = [1/u_{r,1}, 1/u_{r,0}]$ (ordered $l_1 < h_1 \le l_2 < h_2 \le \dots$), with $F(t) = t \log t$ ($F(0) = 0$) and $\Gamma_0 = \gamma + \log(2\pi) \in (2.41509272, 2.41509275)$:
$$\begin{aligned}C_P(a) = {}&\frac{1}{2}\sum_r a_r^2\bigl(F(h_r) - F(l_r) - F(h_r - l_r) - (h_r - l_r)\Gamma_0\bigr)\\ &- \frac{1}{2}\sum_{r < s} a_r a_s\bigl(F(h_s - l_r) - F(l_s - l_r) - F(h_s - h_r) + F(l_s - h_r)\bigr),\end{aligned}$$
$$D_+(a) = \frac{1}{4}\sum_{r, s} a_r a_s\bigl(F(h_r + h_s) - F(h_r + l_s) - F(l_r + h_s) + F(l_r + l_s)\bigr),$$
$$C_p^0(a) = (\log p)\sum_{k \ge 1} \int_0^\infty a(z) a(z/p^k)\,dR(z).$$
Averaging (2.1) over a $d$-point fibre of nonrational marks above a primitive sum $A = B + C$ with mean height $\overline{h_L(P)} = \frac{H_0}{d} + R_{\mathrm{arch}} - \sum_p \langle \overline{\delta_v} \rangle_p \log p$ and target local contribution $\gamma_v$ yields the master comparison (cf. [P1, Eq. (4.6)]):
$$\sum_p \sum_{v \mid p} n_v \gamma_v \log p \le \frac{H_0}{d} + R_{\mathrm{arch}} + \Phi(a) + \sum_p \sum_{v \mid p} n_v \lambda_v \log p, \qquad \lambda_v = \gamma_v - \overline{g_v + \delta_v}. \tag{2.2}$$

## 2.2 Isolated gains, homogeneity, and multi-slot zero-weight Frobenius pairing

At $v \mid p$ with $P = [\alpha_v + s \beta_v]$, $\mathrm{v}(s) \ge c \ge 0$, $\mathrm{v}(\partial s) \ge d$, $d \le c$, and weight $w \ge 0$, [P4, Lemma 2.4] and [P4, Eq. (2.7)] permit the isolated local gain lower bound
$$g_a^{\mathrm{iso}}(c, d; S, w) = \frac{1}{R(a)}\left(\int_0^\infty I_{a(z)}(w z)\,dR(z) - S w\right), \tag{2.3}$$
where $I_1(x) = \min\{x/2, c - x/2\}$ and $I_2(x) = \min\{x, d, 2c - x\}$.

**Lemma 2.1 (Superadditivity and asymptotic homogeneity).** *Fix a profile $a(z) \in \{0, 1, 2\}$ and flag height $S \ge 0$. Set $g^*(c, d; S) = \sup_{w \ge 0} g_a^{\mathrm{iso}}(c, d; S, w)$, and write $T(S) = g^*(1, 1; S)$.*

1. *For all $c_1, c_2 \ge 0$ and $d_i \le c_i$, $g^*(c_1 + c_2, d_1 + d_2; S) \ge g^*(c_1, d_1; S) + g^*(c_2, d_2; S)$.*
2. *For all $\lambda > 0$, $g^*(\lambda c, \lambda d; S) = \lambda\,g^*(c, d; S)$.*
3. *For every fixed $e_0 > 0$ and $m \ge m_0 > e_0$, the per-order rate $m^{-1} g^*(m/e_0, m/e_0 - 1; S)$ is nondecreasing in $m$, with $\lim_{m \to \infty} m^{-1} g^*(m/e_0, m/e_0 - 1; S) = T(S)/e_0$.*
4. *For any $c \ge d \ge 0$, $g^*(c, d; S) \ge g^*(d, d; S) = d\,T(S)$.*

*Proof.* (1) and (2) hold because $I_1(x)$ and $I_2(x)$ are positively homogeneous, concave minima of linear forms in $(c, d, w)$ and $-S w$ is linear in $w$ (cf. [P1, Lemma 5.1]). For (3), let $m \ge m_0 > e_0$ and put $\lambda = m/m_0 \ge 1$. Since $m/e_0 - 1 \ge \lambda(m_0/e_0 - 1)$ and $g^*$ is nondecreasing in $d$, (2) gives $g^*(m/e_0, m/e_0 - 1; S) \ge g^*(\lambda m_0/e_0, \lambda(m_0/e_0 - 1); S) = \lambda\,g^*(m_0/e_0, m_0/e_0 - 1; S)$. Dividing by $m$ gives monotonicity; the limit follows from $g^*(m/e_0 - 1, m/e_0 - 1; S) \le g^*(m/e_0, m/e_0 - 1; S) \le g^*(m/e_0, m/e_0; S)$. Part (4) follows from monotonicity in $c$ and (2). $\square$

**Lemma 2.2 (Multi-slot zero-weight Frobenius pairing).** *Let $v \mid p$, $1 \le u < p$, and suppose $P = [\alpha_v + s \beta_v]$ with $\mathrm{v}(s) \ge 0$ and $\mathrm{v}(\partial s) \ge -\ell$ ($\ell \ge 0$) at weight $w = 0$. Let $K \subset \mathbb{Z}_{\ge 1}$ be a finite set of integers such that $a(u) = 2$ and $a(p^k u) = 1$ for every $k \in K$. Then the weighted sum of pivots over the slots $\{0\} \cup K$ at base frequency $u$ satisfies*
$$m_{0,0}(u) + m_{0,1}(u) + \sum_{k \in K} p^{-k} m_{k,0}(u) \ge \min\!\left\{0,\; -\ell + \sum_{k \in K} p^{-k}\right\}.$$
*If instead $a(u) = a(pu) = 2$, then by [P1, Lemma 4.2(ii), Eq. (4.11)],*
$$m_{0,0}(u) + m_{0,1}(u) + p^{-1}(m_{1,0}(u) + m_{1,1}(u)) \ge \min\!\left\{0,\; \frac{2 - (p + 1)\ell}{p}\right\}.$$

*Proof.* Fix a bracket $\langle s \rangle$ and write $\delta = \mathrm{v}(\partial s) \ge -\ell$. Read the two layers at slot $0$ first. By [P1, Lemma 4.2(i)], their sum is $L = \min(0, \delta)$. For each $k \in K$, dropping all conditions from other upper slots $k' \in K \mathbin{\backslash} \{k\}$ only enlarges the kernel for slot $k$ ([P4, Eq. (2.7)]), so [P1, Lemma 4.2(i)] with $x = c = 0$ and $q = p^k$ yields
$$p^{-k} m_{k,0}(u) \ge J_{p^k}(0; 0, \delta) - L = \min(0, \delta + p^{-k}) - \min(0, \delta) = \begin{cases} 0 & \delta \ge 0, \\ \min(-\delta, p^{-k}) & \delta < 0. \end{cases}$$
Hence the total over $\{0\} \cup K$ is at least $f(\delta) := \min(0, \delta) + \sum_{k \in K} \mathbf{1}_{\delta < 0}\min(-\delta, p^{-k})$. If $\delta \ge 0$, then $f(\delta) = 0$. For $\delta < 0$, write $t = -\delta \in (0, \ell]$ and $K = \{k_1 < k_2 < \dots < k_r\}$; then $g(t) := f(-t) = -t + \sum_{j=1}^r \min(t, p^{-k_j})$ is continuous, piecewise linear, and concave on $[0, \infty)$ with $g(0) = 0$. Therefore its minimum on $[0, \ell]$ is attained at an endpoint: $\min_{t \in [0, \ell]} g(t) = \min(g(0), g(\ell)) = \min(0, -\ell + \sum_{k \in K} \min(\ell, p^{-k}))$. If $\ell \ge p^{-k_1}$ (the largest $p^{-k}$), then $\min(\ell, p^{-k}) = p^{-k}$ for every $k \in K$, giving $\min(0, -\ell + \sum_{k \in K} p^{-k})$. If $\ell < p^{-k_1}$, then $\sum_{k \in K} \min(\ell, p^{-k}) \ge \min(\ell, p^{-k_1}) = \ell$, so $g(\ell) \ge 0 = \min(0, -\ell + \sum_{k \in K} p^{-k})$ holds in this case as well. $\square$

We denote by $\mathcal{O}_{a, p}(\ell) \le 0$ the resulting zero-weight gain lower bound obtained by integrating Lemma 2.2 (and [P1, Lemma 4.2(ii)] for $(2, 2)$ pairs, with isolated $-\ell/p^k$ on any remaining unpaired order-$2$ slots) over $u \in [1, p)$ against $dR(u)$ and dividing by $R(a)$. At positive weights $w > 0$ on a $(2, 1)$ pair $(u, pu)$ with $wu \le c$, we likewise use [P1, Lemma 4.2(i), Eq. (4.10)]:
$$J_p(wu; c, d) = \min\!\left\{\frac{wu}{2} + \frac{c}{p},\; \frac{wu}{2} + d + \frac{1}{p},\; \frac{3wu}{2} + \frac{2}{p},\; d - \frac{wu}{2} + \frac{c + 1}{p}\right\},$$
and isolated $I_a(p^k w u)/p^k$ on all remaining slots.

---

# 3. Proof of Theorem A: Complete Determination of $\{2, 2r, k\}$ ($r \ge 3, k \ge 5$)

## 3.1 Algebraic descents (eliminating all odd-prime order-$2$ valuations)

**Lemma 3.1 (Descents for $\{2, 2r, k\}$, $r \ge 3, k \ge 5$).** *Assume [P1, Corollary 7.3]. Let $x, y, z \in \mathbb{Z}_{>0}$ be pairwise coprime and let $r \ge 3$, $k \ge 5$.*

1. *(Opposite-sign $|x^2 - y^{2r}| = z^k$, covering both $y^{2r} + z^k = x^2$ and $x^2 + z^k = y^{2r}$.)* *Necessarily $z$ and $y$ are both odd, and there exist pairwise coprime odd positive integers $a, b, y$ with $1 \le a < b$, $ab = z$, $b \ge 3$, and $y \ge 3$ such that*
   $$b^k + a^k = 2 y^r \quad (\text{if } y^{2r} - x^2 = z^k) \qquad \text{or} \qquad b^k - a^k = 2 y^r \quad (\text{if } x^2 - y^{2r} = z^k).$$
2. *(Same-side $x^2 + y^{2r} = z^k$.)* *Necessarily $z \ge 5$ is odd, $x$ and $y$ have opposite parity, and there exist a unit $u \in \{\pm 1, \pm i\}$ and $\alpha = a_0 + b_0 i \in \mathbb{Z}[i]$ with $\gcd(a_0, b_0) = 1$, $a_0 \not\equiv b_0 \pmod 2$, and $|\alpha|^2 = a_0^2 + b_0^2 = z$ such that $x + i y^r = u \alpha^k$. Setting*
   $$B = u \alpha^k = x + i y^r, \qquad C = -\bar{u}\bar{\alpha}^k = -x + i y^r, \qquad A = B + C = 2 i y^r,$$
   *gives a primitive sum $A = B + C$ in $\mathbb{Z}[i]$ with $|B| = |C| = |\alpha|^k = z^{k/2}$, $|A| = 2 y^r < 2 z^{k/2}$, $B$ and $C$ both $k$-full ($k \ge 5$) in $\mathbb{Z}[i]$ and coprime to $(3)$, and $A$ $r$-full ($r \ge 3$) at every Gaussian prime $\mathfrak{p} \ne (1 + i)$.*

*Proof.*
**(1) Opposite-sign $|x^2 - y^{2r}| = z^k$:** Factor $|x^2 - y^{2r}| = |x - y^r|(x + y^r) = z^k$.

- *Subcase $2 \mid z$:* Since $\gcd(x, y) = 1$, both $x$ and $y$ are odd, so $|x - y^r|$ and $x + y^r$ are even with $\gcd(|x - y^r|, x + y^r) = 2$ and sum $2\max(x, y^r) \equiv 2 \pmod 4$. Writing $v_2(z) = e \ge 1$ and $z = 2^e a b_0$ with $a, b_0$ odd coprime and $b = 2^{e-1} b_0 \ge 1$, unique factorization gives $\{|x - y^r|, x + y^r\} = \{2 a^k, 2^{k-1} b^k\}$ with $a$ odd and $\gcd(a, b) = 1$. Adding or subtracting and dividing by $2$ yields $2^{k-2} b^k \pm a^k = \pm y^r$. Since $k \ge 5$, we have $k - 2 \ge 3$, so $U = 2^{k-2} b^k$ and $V = a^k$ are both $3$-full with no prime divisor $p \ge 5$ of order $3$, while $W = y^r$ is $3$-full ($r \ge 3$), and $U, V, W$ are nonzero and pairwise coprime. This contradicts [P1, Corollary 7.3].
- *Subcase $2 \nmid z$:* Then $x$ and $y$ have opposite parity, so $|x - y^r|$ and $x + y^r$ are odd and coprime with $|x - y^r| < x + y^r$. Unique factorization yields unique coprime odd integers $1 \le a < b$ with $ab = z$, $|x - y^r| = a^k$, and $x + y^r = b^k$. Thus $b^k + a^k = 2 y^r$ (if $y^{2r} > x^2$) or $b^k - a^k = 2 y^r$ (if $x^2 > y^{2r}$). If $2 \mid y$, then $v_2(2 y^r) = 1 + r v_2(y) \ge 4$ while every odd $p \mid 2y^r$ has order $\ge r \ge 3$, so $b^k, a^k, 2y^r$ form a primitive sum of three $3$-full integers with two $5$-full terms, again contradicting [P1, Corollary 7.3]. Thus $y$ is odd. Since $a, b$ are odd with $1 \le a < b$, we have $b \ge a + 2 \ge 3$, whence $2 y^r = b^k \pm a^k \ge (a+2)^5 - a^5 \ge 242$ and therefore $y^r \ge 121$, forcing $y \ge 3$.

**(2) Same-side $x^2 + y^{2r} = z^k$:** Since $\gcd(x, y) = 1$, $x^2 + y^{2r} \equiv 1$ or $2 \pmod 4$. Because $k \ge 5$, $4 \nmid z^k$ forces $z$ odd, hence $x \not\equiv y \pmod 2$ and $z > 1$. In the Euclidean domain $\mathbb{Z}[i]$, $(x + i y^r)(x - i y^r) = z^k$. Any Gaussian prime dividing both factors divides their sum $2x$ and difference $2i y^r$, hence divides $2 = -i(1+i)^2$, contradicting $z$ odd. Thus $\gcd_{\mathbb{Z}[i]}(x + i y^r, x - i y^r) = 1$, so unique factorization gives $u \in \{\pm 1, \pm i\}$ and $\alpha = a_0 + b_0 i \in \mathbb{Z}[i]$ with $x + i y^r = u \alpha^k$ and $|\alpha|^2 = z$. Since $x, y \ne 0$, $z \ge 5$, $\gcd(a_0, b_0) = 1$, and $a_0 \not\equiv b_0 \pmod 2$. Subtracting the conjugate $x - i y^r = \bar{u}\bar{\alpha}^k$ yields $B + C = A$ with $B = u\alpha^k$, $C = -\bar{u}\bar{\alpha}^k$, $A = 2i y^r$. Any Gaussian prime dividing both $B$ and $C$ divides $\alpha$ and $\bar{\alpha}$, hence divides $2 a_0$ and $2 b_0$, contradicting $z$ odd; thus $A, B, C$ are pairwise coprime in $\mathbb{Z}[i]$. Since $3 \equiv 3 \pmod 4$ is inert in $\mathbb{Z}[i]$ and $\gcd(a_0, b_0) = 1$, $3 \nmid a_0^2 + b_0^2 = z$, so $3 \nmid B C$. Every Gaussian prime dividing $B$ or $C$ occurs to multiplicity divisible by $k \ge 5$, and every Gaussian prime $\mathfrak{p} \ne (1+i)$ dividing $A = 2i y^r$ divides $y^r$ and therefore has order $\ge r \ge 3$. Finally, $|B| = |C| = z^{k/2}$ and $|A| = 2 y^r < 2 \sqrt{x^2 + y^{2r}} = 2 z^{k/2}$. $\square$

## 3.2 Same-side height bound over $\mathbb{Z}[i]$ via Cover $D$ (Case A2)

We use [P1]'s dihedral cover $D$ ([P1, Eq. (3.1)]):
$$r^2 = -\frac{B}{C}, \qquad U^3 = \frac{1 + r}{1 - r}, \qquad L(U) = (1 - U,\; \zeta - \zeta^2 U), \qquad P_U = [L(U)],$$
with $\zeta = e^{2\pi i/3}$, $\rho = \zeta - \zeta^2$, order profile $a_D = 2\,\mathbf{1}_{[1, 2)} + \mathbf{1}_{[2, 5)}$ ($R(a_D) = 13/10$, $\Phi_D = (132\log 2 - 137\log 3 + 90\log 5 + 21\log 7 - 69\Gamma_0)/156 < -0.256040$), and [P1]'s hexagon metric $L_\infty \in \mathrm{SL}_2(\mathbb{R})$ with Gram matrix
$$G_{\mathrm{hex}} = L_\infty L_\infty^{\mathsf{T}} = \frac{2}{\sqrt{3}}\begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}, \qquad \det G_{\mathrm{hex}} = 1.$$
The six rational flags $P_\omega$ ($\omega^6 = 1$) split into three **short flags** $(0, 1), (1, -1), (1, 0)$ ($\omega = 1, \zeta, \zeta^2$) of height $S_{H0} = \frac{1}{2}\log(2/\sqrt{3}) \approx 0.071920$ and three **long flags** $(2, -1), (1, 1), (1, -2)$ ($\omega = -1, -\zeta, -\zeta^2$) of height $S_{H1} = S_{H0} + \frac{1}{2}\log 3 \approx 0.621227$.

**Lemma 3.2 (Height bound for Case A2 over $\mathbb{Z}[i]$).** *Assume Hypothesis (H). For any primitive sum $A = B + C$ in $\mathbb{Z}[i]$ arising from Lemma 3.1(2) ($x^2 + y^{2r} = z^k$, $r \ge 3, k \ge 5$), put $H_\alpha = \log|\alpha|^k = \frac{k}{2}\log z$. Then*
$$H_\alpha < 46.883 \log 2 < 47 \log 2, \qquad \text{i.e.,} \qquad |\alpha|^k < 2^{47}, \quad z^k < 2^{94}.$$

*Proof.* Work in a finite Galois extension $E/\mathbb{Q}$ containing $\mathbb{Q}(i, \zeta)$ and the $6$-point fibre $U$ above $-B/C$.

1. **Nonrationality of every mark $P_U$.** Since $|B| = |C| = z^{k/2}$ and $B + C = 2i y^r \ne 0$, $B - C = 2x \ne 0$, we have $-B/C \in S^1 \mathbin{\backslash} \{\pm 1\}$, so $r = e^{i\theta} \in S^1 \mathbin{\backslash} \{\pm 1, \pm i\}$ at every complex embedding. Consequently
   $$U^3 = \frac{1 + e^{i\theta}}{1 - e^{i\theta}} = i\cot(\theta/2) \in i\mathbb{R} \mathbin{\backslash} \{0, \pm i\},$$
   whence $|U| \ne 1$. Under complex conjugation, $\overline{P_U} = [1 - \bar{U} : \zeta^2 - \zeta\bar{U}] = P_{1/\bar{U}}$, so $P_U \in \mathbb{P}^1(\mathbb{Q})$ would require $U = 1/\bar{U}$, i.e. $|U| = 1$, a contradiction. Thus [P4, Theorem 3.3] applies with no stability restriction.

2. **Mean height identity over $\mathbb{Z}[i]$.** Choose $\mu^3 = 1 - r$ and set $\lambda = \mu U$, so $\lambda^3 = 1 + r$ and $\mu L(U) = \mu(1, \zeta) - \lambda(1, \zeta^2)$. Complex conjugation on $\mathbb{Q}(i)$ exchanges $(B, C)$ with $(-C, -B)$, so $|B| = |C| = e^{H_\alpha}$ and $|A| = 2 y^r = a e^{H_\alpha}$ ($a \in (0, 2)$) at both embeddings of $\mathbb{Q}(i)$. By orthogonality of $(1, \zeta)$ and $(1, \zeta^2)$ under $L_\infty$ ([P1, §3.2]),
   $$\|\mu L(U)\|_\infty^2 = \sqrt{3}\bigl(|1 + r|^{2/3} + |1 - r|^{2/3}\bigr) = \sqrt{3}\,Y,$$
   where cubing and using $|r| = 1$ gives $Y^3 = (|1+r|^2 + |1-r|^2) + 3|1-r^2|^{2/3} Y = 4 + 3 a^{2/3} Y$, i.e. $Y = Z_4(a^{2/3})$. Since $a < 2$ and $Z_4$ is strictly increasing, $Y < Z_4(2^{2/3}) = 2^{4/3}$ (as $(2^{4/3})^3 = 16 = 4 + 3 \cdot 2^{2/3} \cdot 2^{4/3}$), hence $\frac{1}{2}\log Y < \frac{2}{3}\log 2$.
   At every finite place $v \mid p$:
   - For $p \ge 5$: $\rho$ is a unit and $\gcd_{\mathbb{Z}[i]}(B, C) = 1$, so $\min_j \mathrm{v}((\mu L(U))_j) = \frac{1}{3}\min(0, \mathrm{v}(r)) = -\frac{1}{6}\mathrm{v}(C)$, i.e. $\log\|\mu L(U)\|_v = -\frac{1}{6}\log|C|_v$.
   - For $v \mid 2$: $z$ odd implies $B, C$ are $2$-adic units ($\mathrm{v}(r) = 0$) and $\rho$ is a unit, so $\min_j \mathrm{v}((\mu L(U))_j) = b_2/3 =: \delta_v$, where $b_2 = \min(\mathrm{v}(1+r), \mathrm{v}(1-r))$.
   - For $v \mid 3$: $3 \nmid B C$ implies $\mathrm{v}(r) = 0$, $b_3 = 0$, and $\min_j \mathrm{v}((\mu L(U))_j) = e(U) =: \delta_v$ (where $e(U) = \min(1/2, \mathrm{v}(1-U))$ for $\mathrm{v}(U) \ge 0$, else $0$).
   By the product formula on $C \in \mathbb{Z}[i]$, $\sum_v n_v (-\frac{1}{6}\log|C|_v) = \frac{1}{6}\log|C| = \frac{1}{6} H_\alpha$. Hence
   $$\overline{h_{L_\infty}(P_U)} < \frac{H_\alpha}{6} + \frac{1}{4}\log 3 + \frac{2}{3}\log 2 - \langle \overline{\delta_v} \rangle_2 \log 2 - \langle \overline{\delta_v} \rangle_3 \log 3.$$

3. **Local gains at $p \ge 5$.** Every rational prime $p \ge 5$ is unramified in $\mathbb{Q}(i)$, so $\mathrm{v}(B), \mathrm{v}(C), \mathrm{v}(A) \in \mathbb{Z}_{\ge 0}$. Take target rates $G_0(5), G_1(5)$ on $B, C$ respectively, certified with exact rational weights $w_0 = 21/20, w_1 = 4/5$ at $(c, d) = (5/2, 3/2)$:
   $$G_0(5) = \frac{1}{5} g_{a_D}^{\mathrm{iso}}\!\left(\tfrac{5}{2}, \tfrac{3}{2}; S_{H0}, \tfrac{21}{20}\right) \ge 0.130924, \qquad G_1(5) = \frac{1}{5} g_{a_D}^{\mathrm{iso}}\!\left(\tfrac{5}{2}, \tfrac{3}{2}; S_{H1}, \tfrac{4}{5}\right) \ge 0.053295,$$
   with sum $G_0(5) + G_1(5) \ge 0.184219$ and excess $\Delta_{D,5} = G_0(5) + G_1(5) - 1/6 \ge 0.017553 > 0$. By [P1, Lemma 5.3] and Lemma 2.1(3), every $v \mid p$ ($p \ge 5$) with $\mathrm{v}(B) = m \ge 5$ (resp. $\mathrm{v}(C) = m \ge 5$) achieves mean gain $\ge m G_0(5)$ (resp. $\ge m G_1(5)$), while every $v \mid p$ dividing $A = 2i y^r$ has $\mathrm{v}(A) \ge r \ge 3$, so $U$ or $1/U$ has valuation $\mathrm{v}(A)/3 \ge 1$ in a tame extension, giving $\mathrm{v}(\partial U_0) \ge 0$ and zero loss. Thus $\lambda_v \le 0$ for all $v \mid p$ with $p \ge 5$.

4. **Local loss at $v \mid 2$ (two parities of $y$).** Here $B, C \in \mathbb{Z}_2[i]^\times$, and [P1, Lemma 4.1] on $i^2 + 1 = 0$ gives $2i\,\partial i \in \mathcal{O}_{\mathbb{C}_2}$, hence $\mathrm{v}(\partial i) \ge -1$.
   - *Subcase $2 \nmid y$ ($2 \mid x$ since $z$ is odd):* Then $\mathrm{v}(A) = \mathrm{v}(2i y^r) = 1$, so $1 - r^2 = A/C$ has valuation $1$. Since $(1+r) + (1-r) = 2$ also has valuation $1$, necessarily $\mathrm{v}(1+r) = \mathrm{v}(1-r) = 1/2$, whence $b_2 = 1/2$ and $\delta_v = 1/6$. Applying [P1, Lemma 4.1] to $B - x - i y^r = 0$ and $C + x - i y^r = 0$ gives $\partial B \equiv \partial x + i \partial(y^r) + y^r \partial i$ and $\partial C \equiv -\partial x + i\partial(y^r) + y^r \partial i \pmod{\mathcal{O}_{\mathbb{C}_2}}$. Multiplying by $C, B \in \mathcal{O}_{\mathbb{C}_2}$ and subtracting yields
     $$C\,\partial B - B\,\partial C \equiv 2i y^r \partial x - 2i x \partial(y^r) - 2 x y^r \partial i \pmod{\mathcal{O}_{\mathbb{C}_2}}.$$
     Since $x, y^r \in \mathbb{Z}_2$ have $\partial x, \partial(y^r) \in \mathcal{O}_{\mathbb{C}_2}$ and $2 \mid x$ implies $\mathrm{v}(2 x y^r \partial i) \ge 1 + 1 - 1 = 1$, we obtain $C\,\partial B - B\,\partial C \in \mathcal{O}_{\mathbb{C}_2}$. From $C r^2 + B = 0$, the polynomial rule gives $2 C r\,\partial r + r^2 \partial C + \partial B \in \mathcal{O}_{\mathbb{C}_2}$; multiplying by $C$ and substituting $C r^2 = -B$ gives $2 C^2 r\,\partial r \in \mathcal{O}_{\mathbb{C}_2}$, so $\mathrm{v}(\partial r) \ge -1$. Finally, applying the polynomial rule to $U^3(1 - r) - (1 + r) = 0$ gives
     $$3 U^2 (1 - r)\,\partial U - (U^3 + 1)\,\partial r \in \mathcal{O}_{\mathbb{C}_2}.$$
     Because $U^3 + 1 = 2/(1 - r)$ has valuation $1 - 1/2 = 1/2$, $\mathrm{v}((U^3+1)\partial r) \ge -1/2$, and $\mathrm{v}(3 U^2(1-r)) = 1/2$, we obtain $\mathrm{v}(\partial U) \ge -1$ (so $\ell = 1$). On $a_D$ at $p = 2$, Lemma 2.2 pairs $(u, 2u, 4u)$ on $[1, 5/4)$ ($dR$-measure $1/5$, bonus $1/2 + 1/4 = 3/4$) and $(u, 2u)$ on $[5/4, 2)$ ($dR$-measure $3/10$, bonus $1/2$), yielding
     $$\mathcal{O}_{a_D, 2}(1) = \frac{10}{13}\left(\frac{1}{5}\!\left(-1 + \frac{3}{4}\right) + \frac{3}{10}\!\left(-1 + \frac{1}{2}\right)\right) = -\frac{2}{13}.$$
     Since $\gamma_v = 0$, $\lambda_v \le -\mathcal{O}_{a_D, 2}(1) - \delta_v = \frac{2}{13} - \frac{1}{6} = -\frac{1}{78}$.
   - *Subcase $2 \mid y$ ($x$ odd, $r \ge 3$):* Here $m = \mathrm{v}(A) = 1 + r v_2(y) \ge 4$. Writing $r = \pm(1 + 2\eta)$ in $r^2 = 1 - A/C$ gives $4 C(\eta + \eta^2) + 2 i y^r = 0$, i.e. $C(\eta + \eta^2) + i(y^r/2) = 0$, where $y^r/2 \in 4\mathbb{Z}_2$ has $\mathrm{v}(y^r/2) = m - 2 \ge 2$. Hensel's lemma gives $\mathrm{v}(\eta) = m - 2 \ge 2$, hence $b_2 = \min(\mathrm{v}(1+r), \mathrm{v}(1-r)) = \min(1, m-1) = 1$ and $\delta_v = 1/3$. Since $\partial C \equiv -\partial x + i\partial(y^r) + y^r\partial i \in \mathcal{O}_{\mathbb{C}_2}$ (as $\mathrm{v}(y^r\partial i) \ge 3 - 1 = 2$) and $\mathrm{v}((y^r/2)\partial i) \ge 2 - 1 = 1$, the polynomial rule on $C(\eta + \eta^2) + i(y^r/2) = 0$ (whose $\eta$-derivative $C(1+2\eta)$ is a unit) gives $\partial\eta \in \mathcal{O}_{\mathbb{C}_2}$. Taking $\partial\log$ of $\eta(1+\eta) = -i(y^r/2)/C$ via the product and $2$-power rules of [P1, Lemma 4.1] yields
     $$\partial\log\eta \equiv \partial\log i + \partial\log(y^r/2) - \partial\log C - \partial\log(1+\eta) \pmod{\mathcal{O}_{\mathbb{C}_2}},$$
     where every term on the right has valuation $\ge -1$, so $\mathrm{v}(\partial\log\eta) \ge -1$. For the root with $U_0 \in \{U, 1/U\}$ integral, $U_0^3 = -\eta/(1 + \eta)$ has $\mathrm{v}(U_0) = (m-2)/3$ and $3\,\partial\log U_0 \equiv \partial\log\eta - \partial\log(1+\eta) \pmod{\mathcal{O}_{\mathbb{C}_2}}$ ($3 \in \mathbb{Z}_2^\times$), whence $\mathrm{v}(\partial\log U_0) \ge -1$ and $\mathrm{v}(\partial U_0) \ge (m-2)/3 - 1 \ge -1/3$ ($\ell = 1/3$). Since $\mathcal{O}_{a_D, 2}(1/3) = 0$, $\lambda_v \le 0 - 1/3 = -1/3 < -1/78$.

5. **Local loss at $v \mid 3$.** Since $3$ is inert in $\mathbb{Q}(i)$, $\mathbb{Q}_3(i)/\mathbb{Q}_3$ is unramified and $3 \nmid BC$. If $3 \nmid y$, then $r$ lies in an unramified extension of $\mathbb{Q}_3$ and $U^3$ is a unit not reducing to $1$, so $\mathrm{v}(\partial\log(U^3)) \ge 0 \implies \mathrm{v}(\partial U) \ge -1$, and [P1, Eq. (6.2)] yields $\mathrm{v}(\partial s) \ge \min(-1/2, -1 + 1/2) = -1/2$. If $3 \mid y$, then $\mathrm{v}(A) = m \ge 3$, so $U_0^3 \in \mathbb{Q}_3(i)$ has valuation $m \ge 3$, giving $\mathrm{v}(\partial U_0) \ge m/3 - 2 \ge -1$ and again $\mathrm{v}(\partial s) \ge -1/2$. Thus $\lambda_v \le -\mathcal{O}_{a_D, 3}(1/2) = 7/78$.

6. **Conclusion.** Combining Steps 2–5 in (2.2) gives
   $$\Delta_{D, 5} H_\alpha < \frac{1}{4}\log 3 + \frac{2}{3}\log 2 + \Phi_D + \frac{7}{78}\log 3 - \frac{1}{78}\log 2.$$
   Interval certification (`covers/certify_all_cutoffs.py`, Step 3) confirms $H_\alpha / \log 2 < 46.8824 < 47$. $\square$

## 3.3 Opposite-sign height bound over $\mathbb{Z}$ via Covers $D$ and $X$ (Case A1)

**Lemma 3.3 (Height bound for Case A1: $b^k \pm a^k = 2 y^r$).** *Assume Hypothesis (H). Let $a, b, y$ be pairwise coprime odd positive integers with $1 \le a < b$, $r \ge 3$, $k \ge 5$, and $b^k \pm a^k = 2 y^r$. Put $M' = \max(b^k, 2 y^r)$ and $H' = \log M'$. Then*
$$H' < 68.534 \log 2 < 69 \log 2, \qquad \text{i.e.,} \qquad \max(b^k, 2 y^r) < 2^{69}.$$

*Proof.* Write the equation as a primitive sum $A = B + C$ with $A = 2 y^r$ and $\{|B|, |C|\} = \{b^k, a^k\}$ ordered so that $|B| \ge |C|$. Put $a_0 = |A|/M' \in (0, 1]$ and switch covers at $a_* = 4/5$.

- **Regime I ($a_0 \le 4/5$): Cover $D$ with $a_D = 2\,\mathbf{1}_{[1,2)} + \mathbf{1}_{[2,5)}$.**
  Since $|A| \le \frac{4}{5} M' < M'$, we have $B C < 0$, so $-B/C > 0$ and $-B/C \ne 1$ (as $A \ne 0$). Thus $r = \sqrt{-B/C} \in \mathbb{R} \mathbin{\backslash} \{0, \pm 1\}$ and $U^3 = (1+r)/(1-r) \in \mathbb{R} \mathbin{\backslash} \{0, \pm 1\}$, giving $|U| \ne 1$ and hence $P_U \notin \mathbb{P}^1(\mathbb{Q})$ by the proof of [P1, Lemma 3.1] (which uses only $BC < 0$ and $A \ne 0$). Put $|B| = M'$ and $|C| = (1 - a_0) M' \ge \frac{1}{5} M'$.
  - *$p \ge 5$:* Same order-$5$ rates $G_0(5) \ge 0.130924$ and $G_1(5) \ge 0.053295$ ($\Delta_{D, 5} \ge 0.017553$) as in Lemma 3.2 give $\lambda_v \le 0$.
  - *$p = 2$:* Here $v_2(A) = 1$ and $B, C$ are odd, so $1 - r^2 = A/C$ has valuation $1$, giving $b_2 = 1/2$, $\delta_2 = 1/6$, $2 C r\,\partial r \in \mathcal{O}_{\mathbb{C}_2} \implies \mathrm{v}(\partial r) \ge -1$, and $3 U^2(1-r)\,\partial U - (U^3+1)\,\partial r \in \mathcal{O}_{\mathbb{C}_2} \implies \mathrm{v}(\partial U) \ge -1$ ($\ell = 1$), hence $\lambda_2 \le -\mathcal{O}_{a_D, 2}(1) - 1/6 = 2/13 - 1/6 = -1/78$.
  - *$p = 3$:* If $3 \mid A$ or $3 \nmid ABC$, [P1, §6.3] gives $\mathrm{v}(\partial s) \ge -1/2$ and $\lambda_3 \le -\mathcal{O}_{a_D, 3}(1/2) = 7/78$. If $3 \mid B$ (resp. $3 \mid C$) with $m \ge 5$, [P1, Lemma 6.3] (with $b = m/2, h = 2$) gives short-flag parameters $(c_B, d_B, e_B) = ((m-3)/2, (m-5)/2, 1/2)$ (resp. long-flag parameters $(c_C, d_C, e_C) = ((m-1)/2, (m-3)/2, 0)$). By Lemma 2.1(4), for all $m \ge 5$,
    $$g^*(c_B, d_B; S_{H0}) \ge \frac{m - 5}{2}\,T_{D, 0}, \qquad g^*(c_C, d_C; S_{H1}) \ge \frac{m - 3}{2}\,T_{D, 1},$$
    where $T_{D, 0}/2 \ge 0.148056 > G_0(5)$ and $T_{D, 1}/2 \ge 0.053772 > G_1(5)$. Hence both tail losses $m(G_0(5) - T_{D,0}/2) + \frac{5}{2} T_{D,0} - \frac{1}{2}$ and $m(G_1(5) - T_{D,1}/2) + \frac{3}{2} T_{D,1}$ are decreasing in $m$ and strictly below $7/78$ for every $m \ge M_{0, D3} = 152$. For all integers $5 \le m \le 152$, `covers/certify_all_cutoffs.py` (Step 3) certifies $\lambda_3(3\mid B) \le -0.020442 < 7/78$ and $\lambda_3(3\mid C) \le 0.053876 < 7/78$. Thus $\lambda_3 \le 7/78$ in every case.
  - *Archimedean height and bound:* By [P1, Lemma 3.3] (monotonicity of $R_D$ in each argument), $R_D(a_0, 1, 1 - a_0) \le R_D(4/5, 1, 1) = \frac{1}{2}\log Z_4((4/5)^{2/3})$. Since $Z \mapsto Z^3 - 3(4/5)^{2/3} Z - 4$ is strictly increasing on $[(4/5)^{1/3}, \infty)$ and positive at $Z = 2.267$, we have $R_D < \frac{1}{2}\log(2.267)$. Noting $\log|B| = H'$ and $\log|C| \ge H' + \log(1/5)$, (2.2) gives
    $$\Delta_{D,5} H' < \frac{1}{4}\log 3 + \frac{1}{2}\log(2.267) + \Phi_D + \frac{7}{78}\log 3 - \frac{1}{78}\log 2 + G_1(5)\log 5,$$
    which certifies $H' / \log 2 < 49.587 < 50$.

- **Regime II ($a_0 \ge 4/5$): Cover $X$ with $a_X = 2\,\mathbf{1}_{[1,4)}$.**
  We use [P1]'s Cover $X$: $t^4 = -B/C$, $U^3 = i(1+t)/(1-t)$, $P_U = [L(U)]$ ($12$-point fibre), $R(a_X) = 3/2$, $\Phi_X = (69\log 2 - 7\log 3 - 15\log 5 - 9\Gamma_0)/18 < -0.318918$. Since $1 \le a < b$ are odd, $b^k > a^k$, so $-B/C \notin \{0, \pm 1\}$, and [P1, Lemma 3.1] proves $P_U \notin \mathbb{P}^1(\mathbb{Q})$.
  - *$p \ge 5$:* $A = 2y^r$ is $3$-full, and with exact rational weights $w_0 = 34/25, w_1 = 26/25$, $G_X(3) = (g_0(3,2;w_0) + g_1(3,2;w_1))/12 \ge 0.100096$, giving $\Delta_{X, 3} = G_X(3) - 1/12 \ge 0.016762 > 0$. Every $p \ge 5$ dividing $BC$ has order $\ge k \ge 5 > 4$ over ramification $4^3$, so $t$ or $1/t$ has valuation $\ge 5/4 > 1$ in a tame extension, giving $\mathrm{v}(\partial U) \ge 0$ and zero off-flag loss.
  - *$p = 2$:* Here $v_2(A) = 1$ and $B, C$ are odd, so $1 - t^4 = A/C$ has valuation $1$. Writing $t = 1 + u$, the polynomial $u^4 + 4u^3 + 6u^2 + 4u + A/C = 0$ has Newton polygon consisting of the single segment $(0, 1) \to (4, 0)$, so all $4$ roots satisfy $\mathrm{v}(1 - t) = 1/4$ and $\mathrm{v}(1 + t) = \mathrm{v}(2 + u) = 1/4$, giving $b_2 = 1/4$ and $\delta_2 = b_2/3 = 1/12$. By [P1, Lemma 4.1] on $C t^4 + B = 0$, $4 C t^3 \partial t \in \mathcal{O}_{\mathbb{C}_2} \implies \mathrm{v}(\partial t) \ge -2$. On $U^3(1 - t) - i(1 + t) = 0$,
    $$3 U^2(1 - t)\,\partial U - (U^3 + i)\,\partial t - (1 + t)\,\partial i \in \mathcal{O}_{\mathbb{C}_2}.$$
    Here $U^3 + i = 2i/(1 - t)$ has valuation $1 - 1/4 = 3/4$, so $\mathrm{v}((U^3+i)\partial t) \ge 3/4 - 2 = -5/4$, while $\mathrm{v}((1+t)\partial i) \ge 1/4 - 1 = -3/4 > -5/4$ and $\mathrm{v}(3 U^2(1-t)) = 1/4$. Hence $\mathrm{v}(\partial U) \ge -5/4 - 1/4 = -3/2$ ($\ell = 3/2$). On $a_X = 2\mathbf{1}_{[1,4)}$ at $p = 2$, [P1, Lemma 4.2(ii)] pairs $(u, 2u)$ on $[1, 2)$ ($dR$-measure $1/2$), yielding $\mathcal{O}_{a_X, 2}(3/2) = \frac{2}{3}\cdot\frac{1}{2}\min(0, (2 - 9/2)/2) = -5/12$. Since $\gamma_2 = v_2(A) G_X(3) = G_X(3)$, we obtain $\lambda_2 \le G_X(3) - (-5/12 + 1/12) = G_X(3) + 1/3 \le 0.433430$.
  - *$p = 3$:* Since $B, C$ are $5$-full and $A$ is $3$-full at $p = 3$, [P1, Lemma 6.5] yields $\lambda_3 \le 5/36$ verbatim.
  - *Archimedean height and bound:* By [P1, Lemma 7.2], $R_X^*(1, b, c) \le 0.368$ when $a_0 = 1$ (where $\log|A| = H'$) and $R_X^*(a_0, 1, 1 - a_0) \le 0.3652$ when $a_0 \in [4/5, 1)$ (where $\log|A| \ge H' - \log(5/4)$). Substituting into (2.2) gives
    $$\Delta_{X, 3} H' < \frac{1}{4}\log 3 + \Phi_X + \frac{5}{36}\log 3 + \left(G_X(3) + \frac{1}{3}\right)\log 2 + \max\!\left\{0.368,\; 0.3652 + G_X(3)\log\frac{5}{4}\right\},$$
    which certifies (`covers/certify_all_cutoffs.py`, Step 3) $H' / \log 2 < 68.534 < 69$. $\square$

## 3.4 Completion of Theorem A

Let $(x, y, z) \in \mathbb{Z}_{>0}^3$ be a pairwise coprime solution to any orientation of $\{2, 2r, k\}$ with $r \ge 3$ and $k \ge 5$.

- If $x^2 + y^{2r} = z^k$, Lemmas 3.1(2) and 3.2 yield $x + i y^r = u \alpha^k$ in $\mathbb{Z}[i]$ with $|\alpha|^k < 2^{47}$ ($z^k < 2^{94}$). The exact $128$-bit enumeration `gauss_2iyr 80 5` (`finite/logs/thmA2_gauss_H80.log`, Section 6) exhausts all $|\alpha|^k < 2^{80}$ ($z^k < 2^{160}$, $701{,}949{,}493$ Gaussian points) and finds $0$ solutions.
- If $|x^2 - y^{2r}| = z^k$, Lemmas 3.1(1) and 3.3 yield coprime odd positive integers $1 \le a < b$ and $y$ satisfying $b^k \pm a^k = 2 y^r$ with $\max(b^k, 2y^r) < 2^{69}$. The exact $128$-bit enumeration `two_yr 90` (`finite/logs/thmA1_two_yr_H90.log`, Section 6) exhausts all $\max(b^k, 2y^r) < 2^{90}$ ($8{,}731{,}882{,}143$ pairs) and finds $0$ solutions.

This completes the proof of Theorem A. $\square$

---

# 4. Proof of Theorem B: Complete Determination of $\{2, j, k\}$ ($j, k \ge 6$)

Let $A = B + C$ be any primitive sum in nonzero rational integers such that $A$ is $2$-full and both $B, C$ are $j_{\min}$-full, with $j_{\min} \in \{6, 7\}$. Without loss of generality $|B| \ge |C|$. Put $M = \max(|A|, |B|, |C|)$, $H = \log M$, and $a_0 = |A|/M \in (0, 1]$. We pair two genus-$0$ Belyi covers switching at $a_* = 17/20$ (for $j_{\min} = 6$) or $a_* = 87/100$ (for $j_{\min} = 7$).

## 4.1 Cover $D_2$ (degree $4$ over $\mathbb{Q}$, regime $a_0 \le a_*$)

**Lemma 4.1 (Cover $D_2$).** *Assume Hypothesis (H). Let $A = B + C$ be a primitive sum in nonzero integers with $A$ $2$-full, $B, C$ $j_{\min}$-full, $|B| \ge |C|$, and $|A| \le a_* M$.*

- *If $j_{\min} = 6$ and $a_* = 17/20$, then $H < 97.312 \log 2 < 98 \log 2$.*
- *If $j_{\min} = 7$ and $a_* = 87/100$, then $H < 34.639 \log 2 < 35 \log 2$.*

*Proof.* Define the degree-$4$ Belyi polynomial over $\mathbb{Z}$
$$F_{D_2}(v) = B (v^2 - 1)^2 - 4 C v^2 = 0, \qquad (v^2 - 1)^2 + 4 v^2 = (v^2 + 1)^2,$$
whose ramification is $(2^2, 2^2, 2^2)$: $\{0, \infty\}$ over $B = 0$, $\{1, -1\}$ over $C = 0$, and $\{i, -i\}$ over $A = 0$. The resultant $\operatorname{Res}((v^2 - 1)^2, 4 v^2) = 2^8$ is supported solely at $p = 2$, so **$p = 2$ is the only bad prime** (there is no bad prime $p = 3$). Equip $\mathbb{P}^1$ with the Euclidean metric $L = I_2$ ($G = I_2$), giving $S_B = 0$ on the two flags $(1, 0), (0, 1)$ over $B = 0$ and $S_C = \frac{1}{2}\log 2$ on the two flags $(1, 1), (1, -1)$ over $C = 0$.

1. **Nonrationality and exact archimedean height.** Since $|A| \le a_* M < M$, we have $|B| = M$ and $BC < 0$, so $C/B = -r^2$ with $0 < r = \sqrt{|C|/|B|} \le 1$. The equation becomes $(v - 1/v)^2 = -4 r^2$, whose four roots are
   $$v = \pm i r \pm \sqrt{1 - r^2}.$$
   Since $r > 0$, all four roots are strictly non-real, hence nonrational ($\notin \mathbb{P}^1(\mathbb{Q})$), so [P4, Theorem 3.3] applies without stability restriction. Moreover every root satisfies $|v|^2 = r^2 + (1 - r^2) = 1$, whence $\|(1, v)\|_2 = \sqrt{2}$ identically. Since $\operatorname{lc}(F_{D_2}) = B$ has $|B| = M$ and $\operatorname{cont}_p(F_{D_2}) = 1$ for every odd prime $p$, Gauss's lemma and the product formula yield the exact mean height identity
   $$\overline{h_{I_2}([1:v])} = \frac{H}{4} + \frac{1}{2}\log 2 - \delta_2 \log 2, \qquad \delta_2 = \frac{v_2(\operatorname{cont}(F_{D_2}))}{4}.$$

2. **Local gains at all odd primes $p \ge 3$.** Let $p \ge 3$.
   - If $p \mid A$ ($v_p(A) = m \ge 2$): $(v^2 + 1)^2 = 4(A/B) v^2$ has $v_p(v^2 + 1) = m/2 \ge 1$ and $2v \in \mathbb{Z}_p^\times$, so $v$ is integral in a tame extension ($p \ne 2$) with $\mathrm{v}(\partial(v^2+1)) \ge m/2 - 1 \ge 0$, giving $\mathrm{v}(\partial v) \ge 0$ and zero off-flag loss.
   - If $p \mid B$ ($m \ge j_{\min}$): all $4$ roots approach $\{0, \infty\}$ with $(c, d) = (m/2, m/2 - 1)$. By Lemma 2.1(3), the mean gain is $\ge m G_B$, where $G_B = j_{\min}^{-1} g_a^{\mathrm{iso}}(j_{\min}/2, j_{\min}/2 - 1; S_B, w_B)$.
   - If $p \mid C$ ($m \ge j_{\min}$): all $4$ roots approach $\{\pm 1\}$ with $(c, d) = (m/2, m/2 - 1)$, giving mean gain $\ge m G_C$, where $G_C = j_{\min}^{-1} g_a^{\mathrm{iso}}(j_{\min}/2, j_{\min}/2 - 1; S_C, w_C)$.
   With profiles and exact rational weights
   - $j_{\min} = 6$: $a = 2\mathbf{1}_{[1, 33/20)} + \mathbf{1}_{[33/20, 3)}$, $(w_B, w_C) = (41/25, 69/50)$, $\Phi \le -0.329752$, $G_B \ge 0.168498$, $G_C \ge 0.086382$, $\Delta = G_B + G_C - 1/4 \ge 0.004881 > 0$;
   - $j_{\min} = 7$: $a = 2\mathbf{1}_{[1, 9/4)} + \mathbf{1}_{[9/4, 3)}$, $(w_B, w_C) = (52/25, 77/50)$, $\Phi \le -0.421754$, $G_B \ge 0.168261$, $G_C \ge 0.094512$, $\Delta = G_B + G_C - 1/4 \ge 0.012773 > 0$;
   we have $\lambda_v \le 0$ for every odd prime $p \ge 3$.

3. **Exact $p = 2$ local losses (all three divisibility cases).**
   - *Case (i): $2 \mid A$ ($m = v_2(A) \ge 2$, $B, C$ odd).* Then $\operatorname{cont}_2(F_{D_2}) = 1$ ($\delta_2 = 0$). Write $A = 2^m A_0$ ($A_0$ odd), $m = 2q + r$ ($q \ge 1, r \in \{0, 1\}$), and choose $\eta_r$ with $B \eta_r^2 = 2^r A_0$ ($\mathrm{v}(\eta_r) = r/2$). By [P1, Lemma 4.1] on $B \eta_r^2 - 2^r A_0 = 0$, $2 B \eta_r \partial\eta_r \in \mathcal{O}_{\mathbb{C}_2}$, so $\mathrm{v}(\partial\eta_r) \ge -1 - r/2$. Now $(v^2 + 1)^2 = 4(A/B) v^2$ factors as $v^2 \pm 2^{q+1}\eta_r v + 1 = 0$ over $\mathbb{Z}_2[\eta_r]$. Applying [P1, Lemma 4.1] gives
     $$(2v \pm 2^{q+1}\eta_r)\,\partial v \pm 2^{q+1} v\,\partial\eta_r \in \mathcal{O}_{\mathbb{C}_2}.$$
     Since $\mathrm{v}(2^{q+1} v\,\partial\eta_r) \ge (q + 1) - 1 - r/2 = q - r/2 \ge 1/2 > 0$ and $\mathrm{v}(2v \pm 2^{q+1}\eta_r) = 1$, we obtain $\mathrm{v}(\partial v) \ge -1$ ($\ell = 1$) for **every** $m \ge 2$. Hence $\lambda_2(A) \le -\mathcal{O}_{a, 2}(1)$.
   - *Case (ii): $2 \mid B$ ($m = v_2(B) \ge j_{\min} \ge 6$, $A, C$ odd).* Since $4 \mid B$ and $4 \mid 4C$, $\operatorname{cont}_2(F_{D_2}) = 4$, giving $\delta_2 = 2/4 = +1/2$. By symmetry $v \mapsto 1/v$, take the $2$ roots near $0$: $v^2 = (B/(4C))(1 - v^2)^2$ gives contact $c = \mathrm{v}(v) = (m - 2)/2 = m/2 - 1 \ge 2$. Taking $\partial\log$ of $v^2(1 - v^2)^{-2} = B/(4C)$ via [P1, Lemma 4.1] yields
     $$2\!\left(1 + \frac{2v^2}{1 - v^2}\right)\partial\log v \equiv \partial\log\!\left(\frac{B}{4C}\right) \equiv \frac{m - 2}{2} \pmod{\mathcal{O}_{\mathbb{C}_2}}.$$
     Since $\mathrm{v}(2 v^2) \ge 5 > 0$, the coefficient of $\partial\log v$ has exact valuation $1$, while $(m-2)/2$ has valuation $\ge 0$ if $2 \mid m$ and $-1$ if $2 \nmid m$. Thus $d = c - 1$ if $2 \mid m$ and $d = c - 2$ if $2 \nmid m$.
   - *Case (iii): $2 \mid C$ ($m = v_2(C) \ge j_{\min} \ge 6$, $A, B$ odd).* Here $\operatorname{cont}_2(F_{D_2}) = 1$ ($\delta_2 = 0$). By symmetry $v \mapsto -v$, take the $2$ roots near $\epsilon \in \{1, -1\}$ and write $v = \epsilon + s$. Then $v^2 - 1 = 2s(\epsilon + s/2)$, so dividing $B(v^2-1)^2 = 4 C v^2$ by $4$ gives $B s^2(\epsilon + s/2)^2 = C(\epsilon + s)^2$, whence $c = \mathrm{v}(s) = m/2 \ge 3$ and $\mathrm{v}(s/2) = m/2 - 1 \ge 2$. Taking $\partial\log$ gives
     $$2\!\left(1 + \frac{s/2}{\epsilon + s/2} - \frac{s}{\epsilon + s}\right)\partial\log s - \frac{2(s/2)\,\partial\log 2}{\epsilon + s/2} \equiv \partial\log(C/B) \equiv \frac{m}{2} \pmod{\mathcal{O}_{\mathbb{C}_2}}.$$
     Since $\mathrm{v}((s/2)\partial\log 2) \ge (m/2 - 1) - 1 = m/2 - 2 \ge 1 > 0$ and the coefficient of $\partial\log s$ has exact valuation $1$, we obtain $d = c - 1$ if $2 \mid m$ and $d = c - 2$ if $2 \nmid m$.
   - *Uniform certification over all $m \ge j_{\min}$:* By Lemma 2.1(4), for $m \ge j_{\min}$, the losses in Cases (ii)–(iii) satisfy $m G_B - (g_B + 1/2) \le m(G_B - T_B/2) + 3 T_B - 1/2$ and $m G_C - g_C \le m(G_C - T_C/2) + 2 T_C$, with certified asymptotic slopes $T_B/2 > G_B$ and $T_C/2 > G_C$. Checking all finite integers $m \in [j_{\min}, M_{0, B}]$ and $m \in [j_{\min}, M_{0, C}]$ (`covers/certify_all_cutoffs.py`, Step 4: $(M_{0, B}, M_{0, C}) = (23, 42)$ for $j_{\min} = 6$, $(20, 14)$ for $j_{\min} = 7$) certifies $\lambda_2 \le \lambda_2(A) \le 0.214286$ ($j_{\min} = 6$) and $\lambda_2 \le \lambda_2(A) \le 0.272728$ ($j_{\min} = 7$).

4. **Conclusion.** Since $\log|B| = H$ and $\log|C| \ge H + \log(1 - a_*)$, (2.2) gives
   $$\Delta\,H \le \frac{1}{2}\log 2 + \Phi + \lambda_2 \log 2 + G_C \log\!\frac{1}{1 - a_*},$$
   yielding $H/\log 2 < 97.3114 < 98$ ($j_{\min} = 6$) and $H/\log 2 < 34.6385 < 35$ ($j_{\min} = 7$). $\square$

## 4.2 Cover $C_6$ (degree $12$ Galois-invariant fibre over $\mathbb{Q}$, regime $a_0 \ge a_*$)

**Lemma 4.2 (Cover $C_6$).** *Assume Hypothesis (H). Let $A = B + C$ be a primitive sum in nonzero integers with $A$ $2$-full, $B, C$ $j_{\min}$-full, and $|A| \ge a_* M$.*

- *If $j_{\min} = 6$ and $a_* = 17/20$, then $H < 97.173 \log 2 < 98 \log 2$.*
- *If $j_{\min} = 7$ and $a_* = 87/100$, then $H < 94.940 \log 2 < 95 \log 2$.*

*Proof.* Set $U = (v - \zeta)/(v - \zeta^2)$ ($\zeta = e^{2\pi i/3}$). The $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$-invariant $12$-point fibre $\{P_U : U^6 = -B/C\} \cup \{P_W : W^6 = -C/B\}$ ($P_U = [1 - U : \zeta - \zeta^2 U]$) is the zero locus of the primitive integer polynomial
$$F_{12}(v) = \bigl(C(v-\zeta)^6 + B(v-\zeta^2)^6\bigr)\bigl(B(v-\zeta)^6 + C(v-\zeta^2)^6\bigr) \in \mathbb{Z}[v].$$
Writing $g_1(v) = (v - \zeta)^6$, $g_2(v) = (v - \zeta^2)^6$ and using $B + C = A$, $g_1 g_2 = (v^2 + v + 1)^6$, and $(g_1 - g_2)^2 = -27 v^2(v-1)^2(v+1)^2(v+2)^2(2v+1)^2$, $F_{12}$ takes the exact $\mathbb{Z}$-polynomial form
$$F_{12}(v) = A^2 (v^2 + v + 1)^6 - 27 B C\,v^2 (v - 1)^2 (v + 1)^2 (v + 2)^2 (2v + 1)^2 = 0. \tag{4.1}$$
We equip $\mathbb{P}^1$ with [P1]'s hexagon metric $G_{\mathrm{hex}} = \frac{2}{\sqrt{3}}\begin{pmatrix}1 & 1/2 \\ 1/2 & 1\end{pmatrix}$ and its $6$ rational flags ($3$ short $\{0, \infty, -1\}$ of height $S_{H0}$; $3$ long $\{1, -2, -1/2\}$ of height $S_{H1}$). The $S_3$ group $\langle v \mapsto -1 - v,\, v \mapsto 1/v \rangle \subset \mathrm{PGL}_2(\mathbb{Z})$ leaves (4.1) and $G_{\mathrm{hex}}$ invariant and acts transitively on the $3$ short flags and transitively on the $3$ long flags. By the $B \leftrightarrow C$ symmetry of the two factors, the average over the $12$ roots equals the average over the $6$ roots of $U^6 = -B/C$.

1. **Nonrationality.** If $P_U \in \mathbb{P}^1(\mathbb{Q})$, then $\overline{P_U} = P_U$ forces $|U| = 1$, hence $|B| = |C|$. Since $\gcd(B, C) = 1$, $|B| = |C| = 1$, so $A = B + C \in \{0, \pm 2\}$, contradicting that $A$ is nonzero and $2$-full.

2. **Exact archimedean height.** By orthogonality of $(1, \zeta)$ and $(1, \zeta^2)$ under $L_\infty$ ([P1, §3.2]), writing $b = |B|/M$, $c = |C|/M$:
   $$\overline{h_{L_\infty}(P_U)} = \frac{H}{6} + \frac{1}{4}\log 3 + \frac{1}{2}\log\!\bigl(b^{1/3} + c^{1/3}\bigr) - \langle \overline{e_3(U)} \rangle_3 \log 3.$$
   - If $|A| = M$ ($a_0 = 1$, $b + c = 1$): concavity of $t \mapsto t^{1/3}$ gives $b^{1/3} + c^{1/3} \le 2(1/2)^{1/3} = 2^{2/3}$, so $R_{\mathrm{top}} = \frac{1}{4}\log 3 + \frac{1}{3}\log 2$.
   - If $a_0 \in [a_*, 1)$: then $\max(b, c) = 1$ and $\min(b, c) = 1 - a_0 \le 1 - a_*$, so $R_{\mathrm{mid}} \le \frac{1}{4}\log 3 + \frac{1}{2}\log(1 + (1 - a_*)^{1/3})$.

3. **Local gains at $p \ge 5$.** Take profile $a_{C_6} = 2\mathbf{1}_{[1, 39/20)} + \mathbf{1}_{[39/20, 19/4)}$ ($\Phi \le -0.259754$) and exact rational weights $(w_0, w_1) = (39/50, 59/100)$ at $(c, d) = (2, 1)$, giving target rate
   $$G_A = \frac{g_0(2, 1; S_{H0}, w_0) + g_1(2, 1; S_{H1}, w_1)}{4} \ge 0.173237 > \frac{1}{6}, \qquad \Delta = G_A - \frac{1}{6} \ge 0.006571.$$
   At any $p \ge 5$ dividing $A$ ($v_p(A) = m \ge 2$), the $6$ roots split evenly into $3$ short and $3$ long roots with $(c, d) = (m, m - 1)$, achieving mean gain $\ge m G_A$ by Lemma 2.1(3). At any $p \ge 5$ dividing $BC$ ($m \ge j_{\min} \ge 6$), $U$ or $1/U$ has valuation $m/6 \ge 1$ in a tame extension, giving zero off-flag loss.

4. **Exact $p = 2$ and $p = 3$ local losses.**
   - *$p = 2$, $2 \mid BC$ ($m \ge j_{\min} \ge 6$):* From $6\,\partial\log U_0 \equiv \partial\log(2^m u_0) \equiv m/2 \pmod{\mathcal{O}_{\mathbb{C}_2}}$ ($U_0 \in \{U, 1/U\}$ integral, $\mathrm{v}(U_0) = m/6$), we get $\mathrm{v}(\partial\log U_0) \ge -1$ if $2 \mid m$ (giving $\mathrm{v}(\partial U_0) \ge m/6 - 1 \ge 0$, i.e. $\ell_2 = 0$), and $\mathrm{v}(\partial\log U_0) \ge -2$ if $2 \nmid m$ ($m \ge m_{\mathrm{odd}} = 7$, giving $\mathrm{v}(\partial U_0) \ge m/6 - 2 \ge -5/6$, i.e. $\ell_2 = 5/6$). Hence $\lambda_2(BC) \le -\mathcal{O}_{a_{C_6}, 2}(5/6) \le 0.096283$.
   - *$p = 2$, $2 \mid A$ ($m \ge 2$, $B, C$ odd):* Use the $\mathbb{Z}$-equation (4.1). By $S_3$-symmetry, check the $2$ roots near short flag $v = 0$ and the $2$ roots near long flag $v = -2$. Write (4.1) as $v^2(v+2)^2 Q_0(v) = A^2 / (27 B C)$, where $Q_0(v) = (v-1)^2(v+1)^2(2v+1)^2 / (v^2+v+1)^6$ is a $2$-adic unit with $Q_0'(v) \in \mathbb{Z}_2[[v]]$ near both $0$ and $-2$.
     - For $m = 2$ ($A = 4 A_0$): writing $v = 2\gamma$ divides by $16$ to give $\gamma^2(\gamma+1)^2 Q_0(2\gamma) = A_0^2/(27 B C)$; taking square roots gives $\gamma^2 + \gamma + 1 \equiv 0 \pmod 2$ (separable over $\mathbb{F}_2$, unit $\gamma$-derivative), so $\partial\gamma \in \mathcal{O}_{\mathbb{C}_2}$ and $\partial v = \partial(2\gamma) \in \mathcal{O}_{\mathbb{C}_2}$, giving $c = 1 = m - 1, d = 0 = m - 2$.
     - For $m \ge 3$: Newton polygon gives $\mathrm{v}(v) = m - 1 \ge 2$ near $0$ (and $\mathrm{v}(v+2) = m - 1$ near $-2$). Taking $\partial\log$ of $v^2(v+2)^2 Q_0(v) = A^2/(27 BC)$ near $v = 0$ gives
       $$2\!\left(1 + \frac{v}{v + 2} + \frac{v Q_0'(v)}{2 Q_0(v)}\right)\partial\log v + \frac{2\,\partial 2}{v + 2} \equiv 2\,\partial\log A - \partial\log(27 B C) \equiv m \equiv 0 \pmod{\mathcal{O}_{\mathbb{C}_2}}.$$
       Since $\mathrm{v}(v/(v+2)) = m - 2 \ge 1$ and $\mathrm{v}(2\,\partial 2 / (v+2)) = 1 + 0 - 1 = 0$, the coefficient of $\partial\log v$ has exact valuation $1$ and all remaining terms lie in $\mathcal{O}_{\mathbb{C}_2}$, yielding $\mathrm{v}(\partial\log v) \ge -1$ and hence $c = m - 1, d = m - 2$ (and identically for $s_2 = v + 2$ near $-2$).
   - *$p = 3$, $3 \mid BC$ ($m \ge 6$) or $3 \nmid ABC$:* From $6\,\partial\log U_0 \equiv \partial\log(\pm B/C) \pmod{\mathcal{O}_{\mathbb{C}_3}}$ ($\mathrm{v}(U_0) = m/6 \ge 1$ if $3 \mid BC$, or $0$ if $3 \nmid ABC$), $\mathrm{v}(\partial U_0) \ge \min(-1, m/6 - 2) = -1$. Passing to the rational flag coordinate multiplies $\partial U_0$ by $\zeta - \zeta^2$ (valuation $+1/2$, [P1, Eq. (6.2)]), giving $\mathrm{v}(\partial s) \ge -1/2$ ($\ell_3 = 1/2$) and $\lambda_3(\text{off}) \le -\mathcal{O}_{a_{C_6}, 3}(1/2) \le 0.094609$.
   - *$p = 3$, $3 \mid A$ ($m \ge 2$, $B, C$ coprime to $3$):* In (4.1), $27 \mid A^2$ and $27 \mid 27 BC$, giving $\operatorname{cont}_3(F_{12}) = 27$ ($\delta_3 = 3/12 = 1/4$, matching $(1/2 + 0)/2$ from $e_3 = 1/2$ on short flags and $e_3 = 0$ on long flags). By [P1, Lemma 6.3] (with $b = m, h = 2$, or directly from (4.1) near $v = 0$ and $v = 1$), the $6$ short roots have $(c, d, e_3) = (m - 3/2, m - 5/2, 1/2)$ and the $6$ long roots have $(c, d, e_3) = (m - 1/2, m - 3/2, 0)$.
   - *Uniform tail certification:* With asymptotic slope $\mathrm{slope}_A = (T_0 + T_1)/2 > G_A$, `covers/certify_all_cutoffs.py` (Step 4) certifies all finite integers $2 \le m \le M_{0, 2A} = 13$ at $p = 2$ and $2 \le m \le M_{0, 3A} = 6$ at $p = 3$ together with the Lemma 2.1(4) tails, yielding $\lambda_2 \le 0.119070$ and $\lambda_3 \le 0.094609$.

5. **Conclusion.** Combining Steps 2–4 in (2.2) gives
   $$H \le \frac{1}{\Delta}\max\!\left\{R_{\mathrm{top}} + C_{23},\; R_{\mathrm{mid}} + C_{23} + G_A \log\frac{1}{a_*}\right\}, \qquad C_{23} = \Phi + \lambda_2\log 2 + \lambda_3\log 3,$$
   certifying $H/\log 2 < 97.1729 < 98$ for $(j_{\min}, a_*) = (6, 17/20)$ and $H/\log 2 < 94.9393 < 95$ for $(j_{\min}, a_*) = (7, 87/100)$. $\square$

## 4.3 Completion of Theorem B

Part 1 of Theorem B follows immediately from Lemmas 4.1 and 4.2 by taking $\max(H_{D_2}, H_{C_6})$. For Part 2, any pairwise coprime positive integer solution to $x^2 + y^j = z^k$, $x^2 + z^k = y^j$, or $y^j + z^k = x^2$ ($j, k \ge 6$) is a primitive sum of one $2$-full and two $6$-full integers, hence satisfies $M = \max(x^2, y^j, z^k) < 2^{98}$ by Part 1. Every $j$-th power $u^j < 2^{100}$ ($j \ge 6$) either equals $1$ (represented once in $S$) or has $u \ge 2$ and $6 \le j \le 99$, so the finite set $S = \{u^j < 2^{100} : u \ge 1, j \ge 6\}$ is exact for all $j, k \ge 6$ simultaneously. The exact $128$-bit enumeration `p6_p6 100` (`finite/logs/thmB_p6_p6_H100.log`, Section 6) tests all $8{,}970{,}430{,}596$ pairs in $S$ ($|S| = 133{,}943$) across both sums and differences and finds `primitive_unique=0`. This proves Theorem B. $\square$

---

# 5. Proof of Theorem C: $x^2 \pm y^3 = z^k$ via $X(\Gamma(2) \cap \Gamma_0(3))$

Throughout this section, let $A, B, C$ be pairwise coprime positive integers with $A$ $2$-full, $B$ $3$-full, and $C$ $k$-full ($k \ge 8$) satisfying either $A + B = C$ (positive case) or $A - B = C$ with $B \le C$ (signed case). Putting $Y = +B$ in the positive case and $Y = -B$ in the signed case unifies both cases as
$$A + Y = C, \qquad b := \frac{Y}{C} = 1 - \frac{A}{C} < 1,$$
with $b \in (0, 1)$ in the positive case and $b \in [-1, 0)$ in the signed case. (In the power equation $x^2 \pm y^3 = z^k$, $(A, B, C) = (x^2, y^3, z^k)$.)

## 5.1 Explicit degree-$24$ modular cover, symmetry, and nonrationality

**Lemma 5.1 (Modular cover $\Gamma(2) \cap \Gamma_0(3)$).** *Define the integer polynomials*
$$N_0(v) = (v^2 - v + 1)^3(v^6 - 3v^5 + 60v^4 - 115v^3 + 60v^2 - 3v + 1)^3,$$
$$D_0(v) = v^2 (v - 1)^2 (v - 2)^6 (v + 1)^6 (2v - 1)^6 = K(v)^2, \qquad K(v) = v(v-1)(v-2)^3(v+1)^3(2v-1)^3,$$
$$H(v) = f_{M1}(v) f_{M2}(v) f_{M3}(v), \qquad M_0(v) = H(v)^2,$$
*where $f_{M1}(v) = v^4 - 14v^3 + 24v^2 - 14v + 1$, $f_{M2}(v) = v^4 + 10v^3 - 12v^2 + 4v - 2$, and $f_{M3}(v) = 2v^4 - 4v^3 + 12v^2 - 10v - 1$. Then:*

1. *(Belyi identity and factorization.)* $4 N_0(v) - 27 D_0(v) = M_0(v)$ identically in $\mathbb{Z}[v]$, and the degree-$24$ rational map $4 N_0 / (27 D_0)$ factors into two rational maps
   $$\text{Step 1 (deg 6): } \frac{4(\lambda^2 - \lambda + 1)^3}{27 \lambda^2 (\lambda - 1)^2} = \frac{Y}{C}, \qquad \text{Step 2 (deg 4): } \lambda(v) = -\frac{v(v - 2)^3}{(2v - 1)^3}.$$
2. *(Symmetry and bad primes.)* The group $S_3 = \langle v \mapsto 1 - v,\, v \mapsto 1/v \rangle \subset \mathrm{PGL}_2(\mathbb{Z})$ leaves $4 N_0 / (27 D_0)$ invariant, acts transitively on the $3$ short cusps $\{0, 1, \infty\}$ (width $2$ each), transitively on the $3$ long cusps $\{2, -1, 1/2\}$ (width $6$ each), and transitively on $\{f_{M1}, f_{M2}, f_{M3}\}$. The resultant $\operatorname{Res}(4 N_0, 27 D_0)$ is supported solely on $\{2, 3\}$.
3. *(Nonrationality and conjugate factorization.)* For $F(v) = 4 C N_0(v) - 27 Y D_0(v) = C M_0(v) + 27 A D_0(v)$ and $t = \sqrt{27(1 - b)} = \sqrt{27 A / C} > 0$,
   $$C^{-1} F(v) = H(v)^2 + t^2 K(v)^2 = \bigl(H(v) - i t K(v)\bigr)\bigl(H(v) + i t K(v)\bigr).$$
   Every root $v$ of $F(v) = 0$ is strictly non-real, hence nonrational ($\notin \mathbb{P}^1(\mathbb{Q})$).

*Proof.* Parts (1) and (2) are exact polynomial identities certified symbolically in `covers/certify_all_cutoffs.py` (Step 1). For (3), any real root $v \in \mathbb{R}$ of $H(v)^2 + t^2 K(v)^2 = 0$ ($t > 0$) would satisfy $H(v) = K(v) = 0$, impossible since $K(v) = 0$ only at $v \in \{0, 1, 2, -1, 1/2\}$, where $H(v) \ne 0$. $\square$

## 5.2 Metric, exact height identity, and certified Rouché enclosure

Equip $\mathbb{P}^1$ with the $S_3$-invariant determinant-one hexagon metric $L = (2/\sqrt{3})^{1/2}\begin{pmatrix} 1 & -1/2 \\ 0 & \sqrt{3}/2 \end{pmatrix}$ of Gram matrix $G_- = \frac{2}{\sqrt{3}}\begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix}$, so that $\|L(1, v)\|_2^2 = \frac{2}{\sqrt{3}}(|v - 1/2|^2 + 3/4)$. The $6$ rational cusps over $C = 0$ split into $3$ short flags $(1, 0), (0, 1), (1, 1)$ ($6/24 = 1/4$ of the fibre, width $2$, height $S_{H0} = \frac{1}{2}\log(2/\sqrt{3})$) and $3$ long flags $(1, -1), (1, 2), (2, 1)$ ($18/24 = 3/4$ of the fibre, width $6$, height $S_{H1} = S_{H0} + \frac{1}{2}\log 3$).

Since $\deg N_0 = 24$ (monic) and $\deg D_0 = 22$, $\operatorname{lc}(F) = 4 C$. For $p \ge 5$, $\gcd(C, Y) = 1$ and $\operatorname{Res}(4 N_0, 27 D_0)$ supported on $\{2, 3\}$ imply $p \nmid \operatorname{cont}(F)$. At $p = 2$, $D_0(v) \equiv v^8(v+1)^8 \not\equiv 0 \pmod 2$, so $\operatorname{cont}_2(F) = 4$ if $2 \mid Y$ ($\delta_2 = 2/24 = 1/12$) and $1$ otherwise ($\delta_2 = 0$). At $p = 3$, $D_0(v) \equiv v^2(v-1)^2(v+1)^{12}(-v-1)^6 \not\equiv 0 \pmod 3$, so $\operatorname{cont}_3(F) = 27$ if $3 \mid C$ ($\delta_3 = 3/24 = 1/8$) and $1$ otherwise ($\delta_3 = 0$). Because $P_-(v; t) = \overline{P_+(v; t)}$ where $P_+(v; t) = H(v) - i t K(v)$ (degree $12$, leading coefficient $2$), Gauss's lemma and the product formula yield
$$\overline{h_L([1:v])} = \frac{\log C}{24} + R_{\mathrm{arch}}(b) - \delta_2\log 2 - \delta_3\log 3, \qquad R_{\mathrm{arch}}(b) = \frac{1}{12}\!\left(\log 2 + \sum_{j=1}^{12}\frac{1}{2}\log\!\left(\frac{2}{\sqrt{3}}\bigl(|v_j - \tfrac{1}{2}|^2 + \tfrac{3}{4}\bigr)\right)\right), \tag{5.1}$$
where $v_1, \dots, v_{12}$ are the $12$ roots of $P_+(v; t) = 0$.

**Lemma 5.2 (Certified interval Rouché enclosure of $R_{\mathrm{arch}}(b)$).**

- *For every $b \in [0, 1]$ ($t \in [0, \sqrt{27}]$), $R_{\mathrm{arch}}(b) \le 0.700496$.*
- *For every $b \in [-1, 1]$ ($t \in [0, \sqrt{54}]$), $R_{\mathrm{arch}}(b) \le 0.712989$.*

*Proof.* On any subinterval $t \in [t_0, t_1]$ with midpoint $t_{\mathrm{ref}}$, let $\tilde{v}_1, \dots, \tilde{v}_{12}$ be approximate roots of $P_+(\cdot; t_{\mathrm{ref}})$ partitioned into disjoint cluster disks $D(c_i, r_i)$ of multiplicities $m_i$ ($\sum m_i = 12$; $4$ triple clusters at $t_{\mathrm{ref}} = \sqrt{27}$ where $b = 0$, and $12$ simple disks elsewhere). On every boundary circle $|z - c_i| = r_i$ (covered by $12$ interval arcs), letting $\widetilde{P}(z) = 2\prod_{j=1}^{12}(z - \tilde{v}_j)$, interval arithmetic verifies
$$|P_+(z; t) - \widetilde{P}(z)| \le |P_+(z; t_{\mathrm{ref}}) - \widetilde{P}(z)| + \max(|t_0 - t_{\mathrm{ref}}|, |t_1 - t_{\mathrm{ref}}|)\,|K(z)| < |\widetilde{P}(z)|$$
for all $t \in [t_0, t_1]$. By Rouché's theorem, $P_+(\cdot; t)$ has exactly $m_i$ roots inside each $D(c_i, r_i)$, so $|v_j - 1/2| \le |c_i - 1/2| + r_i$ for every root in cluster $i$. Executing this adaptive two-step Rouché certifier in `covers/certify_all_cutoffs.py` (Step 2) covers $[0, \sqrt{27}]$ in $503$ subintervals (maximum upper bound $0.70049567$) and $[0, \sqrt{54}]$ in $617$ subintervals (maximum upper bound $0.71298862$). $\square$

## 5.3 Exact local estimates at $p \ge 5$, $p = 2$, and $p = 3$

**Lemma 5.3 (Local bounds on $X(\Gamma(2) \cap \Gamma_0(3))$).** *Fix any profile $a(u) \in \{0, 1, 2\}$ and $k \ge 8$, and put*
$$G_z = \frac{1}{k}\!\left(\frac{1}{4} g_a^{\mathrm{iso}}\!\left(\tfrac{k}{2}, \tfrac{k}{2}-1; S_{H0}, w_0\right) + \frac{3}{4} g_a^{\mathrm{iso}}\!\left(\tfrac{k}{6}, \tfrac{k}{6}-1; S_{H1}, w_1\right)\right).$$

1. *($p \ge 5$.) For every $p \ge 5$, $\lambda_p \le 0$ (with target $\gamma_p = v_p(C) G_z$).*
2. *($p = 2$.) For every $2$-full $A$, $3$-full $B$, and $k$-full $C$:*
   - *Case 2A ($2 \mid B$, $m = v_2(B) \ge 3$): $\delta_2 = 1/12$ and $\mathrm{v}(\partial v) \ge -5/3$ ($\ell_2 = 5/3$), so $\lambda_2 \le -\mathcal{O}_{a, 2}(5/3) - 1/12$.*
   - *Case 2B ($2 \mid A$, $m = v_2(A) \ge 2$): $\delta_2 = 0$ and $\mathrm{v}(\partial v) \ge -3/2$ ($\ell_2 = 3/2$), so $\lambda_2 \le -\mathcal{O}_{a, 2}(3/2)$.*
   - *Case 2C ($2 \mid C$, $m = v_2(C) \ge k$): $\delta_2 = 0$; the $6$ short roots satisfy $(c_s, d_s) = ((m-4)/2,\, c_s - s_2(m))$ and the $18$ long roots satisfy $(c_l, d_l) = (m/6,\, c_l - s_2(m))$, where $s_2(m) = 1$ if $2 \mid m$ and $2$ if $2 \nmid m$.*
3. *($p = 3$.) For every $2$-full $A$, $3$-full $B$, and $k$-full $C$:*
   - *Cases 3A ($3 \mid B$, $m \ge 3$), 3B ($3 \nmid ABC$), and 3C ($3 \mid A$, $m \ge 2$): $\delta_3 = 0$ and $\mathrm{v}(\partial v) \ge -1/2$ ($\ell_3 = 1/2$), so $\lambda_3 \le -\mathcal{O}_{a, 3}(1/2)$.*
   - *Case 3D ($3 \mid C$, $m = v_3(C) \ge k$): $\delta_3 = 1/8$; the $6$ short roots satisfy $(c_s, d_s) = ((m-3)/2,\, c_s - s_{3,\mathrm{s}}(m))$ and the $18$ long roots satisfy $(c_l, d_l) = ((m+3)/6,\, c_l - s_{3,\mathrm{l}}(m))$, where $(s_{3,\mathrm{s}}(m), s_{3,\mathrm{l}}(m)) = (0, 1)$ if $3 \mid m$ and $(1, 2)$ if $3 \nmid m$.*

*Proof.* Note that $S_3 \subset \mathrm{PGL}_2(\mathbb{Z})$ preserves all $p$-adic valuations, contacts, and first-order coefficients $\partial s$ at every prime $p$.

**(1) $p \ge 5$:** Since $\operatorname{Res}(4 N_0, 27 D_0)$ is supported on $\{2, 3\}$, all ramification over $A = 0$ (indices $2^{12}$), $B = 0$ (indices $3^8$), and $C = 0$ (indices $2^3, 6^3$) is tame at $p \ge 5$. When $p \mid A$ ($v_p(A) \ge 2$) or $p \mid B$ ($v_p(B) \ge 3$), the local coordinate $s$ has valuation $\ge 2/2 = 1$ or $\ge 3/3 = 1$ in a tame extension, so $\mathrm{v}(\partial s) \ge 0$ by [P1, Lemma 4.1] (zero off-flag loss). When $p \mid C$ ($v_p(C) = m \ge k$), the $6$ short roots have $(c, d) = (m/2, m/2 - 1)$ and the $18$ long roots have $(c, d) = (m/6, m/6 - 1)$; Lemma 2.1(3) gives mean gain $\ge m G_z$, so $\lambda_p \le 0$.

**(2) $p = 2$:** Let $Q_2(v, \lambda) = \lambda(2v - 1)^3 + v(v - 2)^3 = 0$ be Step 2.

- *Case 2A ($2 \mid B$, $m = v_2(Y) \ge 3$, $A, C$ odd):* $\delta_2 = 1/12$. In Step 1, $(\lambda^2 - \lambda + 1)^3 = (27/4)(Y/C)\lambda^2(\lambda - 1)^2$ has RHS valuation $m - 2 \ge 1$, so $\lambda$ reduces to a root of $\lambda^2 + \lambda + 1 = 0$ in $\mathbb{F}_4$. Thus $\lambda^2(\lambda - 1)^2$ is a $2$-adic unit and $\mathbb{Q}_2(\lambda)/\mathbb{Q}_2$ is tame of ramification index $e_0 \mid 3$; by [P1, Lemma 4.1], $\mathrm{v}(\partial\lambda) \ge -1 + 1/3 = -2/3$. Along $Q_2(v, \lambda) = 0$, substituting $\lambda = -v(v-2)^3/(2v-1)^3$ gives the exact identity
  $$\frac{\partial Q_2}{\partial v} = \frac{2(v - 2)^2(v + 1)^2}{2v - 1}.$$
  Modulo $2$, $Q_2(v, \lambda) \equiv v^4 + \lambda = 0$, so $v$ reduces to a primitive cube root of unity in $\mathbb{F}_4$. Hence $v - 2$, $v + 1$, and $2v - 1$ are $2$-adic units, giving $\mathrm{v}(\partial Q_2/\partial v) = 1$ and $\mathrm{v}(\partial Q_2/\partial\lambda) = \mathrm{v}((2v-1)^3) = 0$. The polynomial rule yields $\mathrm{v}(\partial v) \ge -2/3 - 1 = -5/3$.

- *Case 2B ($2 \mid A$, $m = v_2(A) \ge 2$, $B, C$ odd):* $\delta_2 = 0$. Rewrite Step 1 as $(\lambda+1)^2(2\lambda-1)^2(\lambda-2)^2 C + 27\lambda^2(\lambda-1)^2 A = 0$. By $S_3$-symmetry ($\lambda \mapsto 1-\lambda, 1/\lambda$), take the $2$ roots near $\lambda = -1$ and put $\lambda = -1 + s$. Since $\lambda - 1 = -2 + s$, Newton polygon gives $\mathrm{v}(s) = m/2 + 1 \ge 2$.
  - If $m$ is even ($A = 2^m A_0$), setting $s = 2^{m/2 + 1} u$ ($u$ a unit) and dividing by $2^{m+2}$ gives $u^2(-3+2s)^2(-3+s)^2 C + 27(-1+s)^2(-1+2^{m/2}u)^2 A_0 = 0$; its $u$-derivative has exact valuation $1$, so $\mathrm{v}(\partial u) \ge -1$ and $\mathrm{v}(\partial s) \ge m/2 \ge 1$.
  - If $m \ge 3$ is odd, taking $\partial\log$ of $s^2(-3+2s)^2(-3+s)^2 C = -27(-1+s)^2(-2+s)^2 A$ gives $(2 + O(2^{m/2}))\partial\log s \equiv \partial\log(4 A/C) \pmod{\mathcal{O}_{\mathbb{C}_2}}$, whence $\mathrm{v}(\partial\log s) \ge -2$ and $\mathrm{v}(\partial s) \ge (m/2 + 1) - 2 = m/2 - 1 \ge 1/2 > 0$.
  Thus $\partial s \in \mathcal{O}_{\mathbb{C}_2}$ for every $m \ge 2$. Substituting $\lambda = -1 + s$ into Step 2 gives the exact identity
  $$Q_2(v, -1 + s) = f_{M1}(v) + s(2v - 1)^3 = 0.$$
  Putting $v = 1 + w$, $f_{M1}(1 + w) = w^4 - 10w^3 - 12w^2 - 4w - 2$ is Eisenstein at $p = 2$, and $\mathrm{v}(s(2w+1)^3) = m/2 + 1 \ge 2 > 1$, so all $4$ roots satisfy $\mathrm{v}(w) = 1/4$. By [P1, Lemma 4.1],
  $$\bigl(f_{M1}'(1 + w) + 6 s(2w + 1)^2\bigr)\,\partial w + (2w + 1)^3\,\partial s \in \mathcal{O}_{\mathbb{C}_2}.$$
  Since $f_{M1}'(1 + w) = 4w^3 - 30w^2 - 24w - 4$ has term valuations $11/4, 3/2, 13/4, 2$ (unique minimum $3/2$), $\mathrm{v}(6 s(2w+1)^2) \ge 3 > 3/2$, and $(2w+1)^3\partial s \in \mathcal{O}_{\mathbb{C}_2}$, we obtain $\mathrm{v}(\partial v) = \mathrm{v}(\partial w) \ge -3/2$.

- *Case 2C ($2 \mid C$, $m = v_2(C) \ge k \ge 8$, $A, B$ odd):* $\delta_2 = 0$. In Step 1 near $\lambda = 0$, $\lambda^2 = \frac{4 C}{27 Y}\frac{(\lambda^2-\lambda+1)^3}{(\lambda-1)^2}$ gives $\mathrm{v}(\lambda) = (m+2)/2 \ge 5$, and taking $\partial\log$ gives $(2 + O(\lambda))\partial\log\lambda \equiv (m+2)/2 \pmod{\mathcal{O}_{\mathbb{C}_2}}$, whence $\mathrm{v}(\partial\log\lambda) \ge -s_2(m)$. In Step 2:
  - *Short root ($6/24$ total by $S_3$):* $v = -\lambda(2v-1)^3/(v-2)^3$ has $c_s = \mathrm{v}(v) = \mathrm{v}(\lambda) - 3 = (m-4)/2 \ge 2$. Taking $\partial\log$ yields $(1 + O(v/2))\partial\log v \equiv \partial\log\lambda + \frac{3\,\partial 2}{v - 2} \pmod{\mathcal{O}_{\mathbb{C}_2}}$; since $\mathrm{v}(3\,\partial 2/(v-2)) = -1 \ge -s_2(m)$, we get $\mathrm{v}(\partial\log v) \ge -s_2(m)$ and $d_s = c_s - s_2(m)$.
  - *Long roots ($18/24$ total by $S_3$):* Put $v = 2 + s$ in $(2+s)s^3 = -\lambda(3+2s)^3$, giving $c_l = \mathrm{v}(s) = (\mathrm{v}(\lambda) - 1)/3 = m/6 \ge 4/3$. Taking $\partial\log$ gives $\bigl(3 + \frac{s}{2+s} - \frac{6s}{3+2s}\bigr)\partial\log s + \frac{\partial 2}{2+s} \equiv \partial\log\lambda \pmod{\mathcal{O}_{\mathbb{C}_2}}$. The coefficient of $\partial\log s$ is a $2$-adic unit and $\mathrm{v}(\partial 2/(2+s)) = -1 \ge -s_2(m)$, giving $\mathrm{v}(\partial\log s) \ge -s_2(m)$ and $d_l = c_l - s_2(m)$.

**(3) $p = 3$:** Factor Step 1 via $\lambda^2 - \lambda + 1 = 3\alpha$ and $u = 2\lambda - 1$:
$$\text{Step 1a: } 4\alpha^3 C = (3\alpha - 1)^2 Y, \qquad \text{Step 1b: } u^2 = 3(4\alpha - 1).$$

- *Cases 3A ($3 \mid B$, $m = v_3(Y) \ge 3$) and 3B ($3 \nmid ABC$):* Here $\delta_3 = 0$. Put $U = 4\alpha - 1$. In Case 3A, $\mathrm{v}(\alpha) = m/3 \ge 1$, so $U \equiv -1 \pmod 3$, and taking $\partial\log$ of $4\alpha^3 C = (3\alpha - 1)^2 Y$ gives $(3 + O(3\alpha))\partial\log\alpha \equiv \partial\log(Y/C) \pmod{\mathcal{O}_{\mathbb{C}_3}}$, hence $\mathrm{v}(\partial\log\alpha) \ge -2$ and $\mathrm{v}(\partial\alpha) \ge m/3 - 2 \ge -1$. In Case 3B, $C - Y = A$ with $3 \nmid ABC$ forces $Y \equiv -C \pmod 3$ (since $Y \equiv C \pmod 3$ would imply $3 \mid A$), so $Y/C \equiv -1 \pmod 3$ and $4\alpha^3 \equiv -1 \implies \alpha \equiv -1 \pmod 3$, hence $U \equiv 1 \pmod 3$; differentiating Step 1a gives $6(2\alpha^2 C - (3\alpha - 1)Y)\,\partial\alpha \in \mathcal{O}_{\mathbb{C}_3}$ where $2\alpha^2 C - (3\alpha - 1)Y \equiv C \not\equiv 0 \pmod 3$, so again $\mathrm{v}(\partial\alpha) \ge -1$. Thus in both 3A and 3B, $U \in \mathbb{Z}_3[\alpha]^\times$ and $\mathrm{v}(\partial\alpha) \ge -1$.
  Step 1b ($u^2 = 3 U$) then gives $\mathrm{v}(u) = 1/2$ and $2 u\,\partial u - 12\,\partial\alpha \in \mathcal{O}_{\mathbb{C}_3}$, where $\mathrm{v}(12\,\partial\alpha) \ge 1 - 1 = 0$, hence $\mathrm{v}(\partial u) \ge -1/2$.
  Substitute $v = -1 + r u$ and $\lambda = (u+1)/2$ into $2 Q_2/9 = 0$ and reduce $u^2 = 3 U$; this yields the exact $\mathbb{Z}_3$-polynomial
  $$G(r, u, \alpha) = 2 U^2 r^3(r + 4) + 6 U r(2r + 3) + 3 - u\bigl(4 U r^2(r + 3) + 3(2r + 1)\bigr) = 0.$$
  Its $4$ roots split into two classes:
  - *$1$ root ($6/24$ total) with $r \equiv -4 \pmod{\mathfrak{m}_3}$ ($\mathrm{v}(r + 4) = 1/2$):* Here $G_r(-4, 0, \alpha) = -2 U(64 U + 39) \equiv -2 U^2 \not\equiv 0 \pmod 3$ is a $3$-adic unit, $\mathrm{v}(G_u) = 0$, and $G_\alpha = 4(4 U r^3(r+4) + 6r(2r+3) - 4 u r^2(r+3))$ has $\mathrm{v}(G_\alpha) \ge 1/2$. Thus $\mathrm{v}(G_u\partial u) \ge -1/2$ and $\mathrm{v}(G_\alpha\partial\alpha) \ge 1/2 - 1 = -1/2$, giving $\mathrm{v}(\partial r) \ge -1/2$ and $\mathrm{v}(\partial(r u)) \ge \min(-1/2, 1/2 - 1/2) = -1/2$.
  - *$3$ roots ($18/24$ total) with $\mathrm{v}(r) = 1/3$:* Inspecting term valuations gives $\mathrm{v}(G_r) = \mathrm{v}(8 U^2 r^3) = 1$ (every other term has valuation $\ge 4/3$), $\mathrm{v}(G_u) \ge 1$, and $\mathrm{v}(G_\alpha) \ge 1$. Thus $\mathrm{v}(G_u\partial u) \ge 1/2$ and $\mathrm{v}(G_\alpha\partial\alpha) \ge 0$, so $\mathrm{v}(\partial r) \ge -1$ and $\mathrm{v}(\partial(r u)) \ge \min(1/3 - 1/2,\, 1/2 - 1) = -1/2$.

- *Case 3C ($3 \mid A$, $m = v_3(A) \ge 2$, $B, C$ coprime to $3$):* Here $\delta_3 = 0$. Setting $\alpha = 1 + t$ converts Step 1a into
  $$t^2(4t + 3) C + (3t + 2)^2 A = 0.$$
  Let $\pi^4 = 3$ ($\mathrm{v}(\pi) = 1/4$, tame at $p = 3$ so $\mathrm{v}(\partial\pi) = -3/4$), and set $v = -1 + \pi^3\gamma$ and $Z = u\pi/3$ (so $u = \pi^3 Z$). Substituting $v = -1 + \pi^3\gamma$, $\lambda = (1 + \pi^3 Z)/2$, and $3 = \pi^4$ into $2 Q_2 / \pi^{12} = 0$ yields the exact $\mathbb{Z}_3[\pi]$-polynomial
  $$Q_{\mathrm{red}}(\gamma, Z, \pi) = (2\gamma^4 + 1) + Z(2\gamma - \pi)^3 - 2\pi\gamma(2\gamma^2 - 2\pi\gamma + \pi^2) = 0.$$
  Whenever $\mathrm{v}(Z) > 0$, $Q_{\mathrm{red}} \equiv 2\gamma^4 + 1 \pmod{\mathfrak{m}_3}$, so $\gamma$ is a $3$-adic unit and $\partial Q_{\mathrm{red}}/\partial\gamma \equiv 8\gamma^3 \pmod{\mathfrak{m}_3}$ is a $3$-adic unit. Since $\partial Q_{\mathrm{red}}/\partial Z = (2\gamma - \pi)^3$ is a unit and $\mathrm{v}(\partial\pi) = -3/4$, the polynomial rule gives $\mathrm{v}(\partial\gamma) \ge \min(-3/4,\, \mathrm{v}(\partial Z))$ and therefore $\mathrm{v}(\partial v) = \mathrm{v}(\pi^3\partial\gamma + 3\pi^2\gamma\partial\pi) \ge \min(0,\, 3/4 + \mathrm{v}(\partial Z))$. It remains to bound $\mathrm{v}(Z) > 0$ and $\mathrm{v}(\partial Z) \ge -5/4$:
  - *Subcase $m = 2$ ($A = 9 A_0$, $3 \nmid A_0$):* Newton polygon gives $\mathrm{v}(t) = 2/3$. Putting $s = 3/t$ ($\mathrm{v}(s) = 1/3$) gives
    $$E(s) = 4 A_0 s^3 + 36 A_0 s^2 + (81 A_0 + 3 C) s + 12 C = 0,$$
    with $\mathrm{v}(E'(s)) = \mathrm{v}(3 C) = 1$, hence $\mathrm{v}(\partial s) \ge -1$. From $u^2 = 3(3 + 4t) = 9(s + 4)/s$, $Z = u\pi/3$ satisfies $s Z^2 - \pi^2(s + 4) = 0$, giving $\mathrm{v}(Z) = 1/12 > 0$. Differentiating gives $2 s Z\,\partial Z + (Z^2 - \pi^2)\partial s - 2\pi(s + 4)\partial\pi \in \mathcal{O}_{\mathbb{C}_3}$, where $\mathrm{v}((Z^2-\pi^2)\partial s) \ge 1/6 - 1 = -5/6$, $\mathrm{v}(2\pi(s+4)\partial\pi) = -1/2$, and $\mathrm{v}(2 s Z) = 5/12$, yielding $\mathrm{v}(\partial Z) \ge -5/6 - 5/12 = -5/4$ and hence $\mathrm{v}(\partial v) \ge 3/4 - 5/4 = -1/2$.
  - *Subcase $m = 3$ ($A = 27 A_0$, $3 \nmid A_0$):* Putting $t = 3 t_0$ divides by $27$ to give $4 C t_0^3 + C t_0^2 + (9t_0 + 2)^2 A_0 = 0$, with unit $t_0$-derivative $2 C t_0 \pmod 3$, so $\partial t_0 \in \mathcal{O}_{\mathbb{C}_3}$. Moreover $1 + 4 t_0$ is a $3$-adic unit (at $t_0 \equiv -1 \pmod 3$, the equation reduces to $A_0 \not\equiv 0 \pmod 3$), so $Z^2 = \pi^2(1 + 4 t_0)$ gives $\mathrm{v}(Z) = 1/4 > 0$ and $\mathrm{v}(\partial Z) \ge -3/4$, hence $\mathrm{v}(\partial v) \ge 0$.
  - *Subcase $m \ge 4$:* The Newton polygon of $t^2(4t + 3) C + (3t + 2)^2 A = 0$ splits into two segments:
    - *$2$ roots with $\mathrm{v}(t) = (m-1)/2 \ge 3/2$:* Taking $\partial\log$ of $t^2(4t+3) C = -(3t+2)^2 A$ gives $\mathrm{v}(\partial t) \ge (m-1)/2 - 1 \ge 1/2$, and $Z^2 = \pi^2(1 + 4t/3)$ gives $\mathrm{v}(Z) = 1/4 > 0$, $\mathrm{v}(\partial Z) \ge -3/4$, hence $\mathrm{v}(\partial v) \ge 0$.
    - *$1$ root with $w_0 := 4t + 3$ of valuation $m - 2 \ge 2$:* Here $\mathrm{v}(t) = 1$, $t = (-3 + w_0)/4$, and taking $\partial\log$ of $w_0 = -(3t+2)^2 A / (t^2 C)$ yields $(1 + O(3^{m-3}))\partial\log w_0 \equiv \partial\log A + O(3^{-1}) \pmod{\mathcal{O}_{\mathbb{C}_3}}$, so $\mathrm{v}(\partial\log w_0) \ge -1$. Then $Z^2 = w_0 / \pi^2$ gives $\mathrm{v}(Z) = (m - 3)/2 + 1/4 \ge 3/4 > 0$ and $2\,\partial\log Z \equiv \partial\log w_0 - 2\,\partial\log\pi \implies \mathrm{v}(\partial\log Z) \ge -1$, whence $\mathrm{v}(\partial Z) \ge m/2 - 9/4 \ge -1/4 > -3/4$ and again $\mathrm{v}(\partial v) \ge 0$.
- *Case 3D ($3 \mid C$, $m = v_3(C) \ge k \ge 8$, $A, B$ coprime to $3$):* Here $\delta_3 = 1/8$.
  - *Short roots ($6/24$ total, $S_3$-equivalent to $v$ near $0$):* From $4 C N_0(v) = 27 Y D_0(v)$ with $N_0(0) = 1$ and $D_0(v) = 64 v^2(1 + O(v))$, $c_s = \mathrm{v}(v) = (m-3)/2 \ge 5/2$. Taking $\partial\log$ gives $(2 + O(v))\partial\log v \equiv (m-3)/3 \pmod{\mathcal{O}_{\mathbb{C}_3}}$, so $\mathrm{v}(\partial\log v) \ge -s_{3,\mathrm{s}}(m)$ and $d_s = c_s - s_{3,\mathrm{s}}(m)$.
  - *Long roots ($18/24$ total, $S_3$-equivalent to $v = -1 + 3t$ near $-1$):* Cancelling $3^{18}$ from $4 C N_0(-1+3t) = 27 Y D_0(-1+3t)$ gives $4(C/27) N_{0,t}(t) = Y t^6 D_{0,t}(t)$, where $N_{0,t}(t) = 1 - 36t + 612t^2 + \dots \in \mathbb{Z}[t]$ and $D_{0,t}(t) = 4 - 108t + 1353t^2 + \dots \in \mathbb{Z}[t]$. Thus $\mathrm{v}(t) = (m-3)/6 \ge 5/6$ and $s = v + 1 = 3t$ has contact $c_l = 1 + (m-3)/6 = (m+3)/6 \ge 11/6$. Taking $\partial\log$ gives $(6 + O(3^{8/3}))\partial\log t \equiv (m-3)/3 \pmod{\mathcal{O}_{\mathbb{C}_3}}$, so $\mathrm{v}(\partial\log t) \ge -s_{3,\mathrm{l}}(m)$. Finally $\partial s = \partial(3t) = s\,\partial\log t + t\,\partial 3$ has $\mathrm{v}(s\,\partial\log t) \ge c_l - s_{3,\mathrm{l}}(m)$ and $\mathrm{v}(t\,\partial 3) = c_l - 1 \ge c_l - s_{3,\mathrm{l}}(m)$, giving $d_l = c_l - s_{3,\mathrm{l}}(m)$. $\square$

## 5.4 Certified single-exponential cutoffs for $k \ge 8$ (Table 2)

**Proposition 5.4 (Certified height bounds for $k \ge 8$).** *Assume Hypothesis (H). For each $k_0 \in \{8, 9, \dots, 19\}$ and every $k \ge k_0$, using the rational order profile $a(u) = 2\mathbf{1}_{[1, T_1)} + \mathbf{1}_{[T_1, T_2)}$ and exact rational weights $(w_0, w_1)$ in Table 2, we have $\Delta = G_z - 1/24 > 0$, and every primitive sum $A + Y = C$ ($A$ $2$-full, $|Y|$ $3$-full, $C$ $k$-full, $Y/C = b < 1$) satisfies*
$$\frac{\log C}{\log 2} < \frac{R_{\mathrm{arch}} + \Phi(a) + \lambda_2\log 2 + \lambda_3\log 3}{\Delta \log 2},$$
*yielding the certified upper bounds $H_{\mathrm{pos}}(k_0)$ (for $b \in (0, 1)$) and $H_{\mathrm{sgn}}(k_0)$ (for $b \in [-1, 1] \mathbin{\backslash} \{0\}$) in Table 2.*

*Proof.* For each $k_0 \in \{8, \dots, 19\}$, Lemma 2.1(4) gives the asymptotic $p = 2$ and $p = 3$ gain slope $\mathrm{slope}_z = \frac{1}{4}(T_0/2) + \frac{3}{4}(T_1/6) = (T_0 + T_1)/8$, certified strictly above $G_z$, with explicit tail thresholds $M_{0, 2z}$ and $M_{0, 3z}$. Checking every finite integer $m \in [k_0, M_{0, 2z}]$ at $p = 2$ (Case 2C) and $m \in [k_0, M_{0, 3z}]$ at $p = 3$ (Case 3D), together with Cases 2A–2B and 3A–3C, `covers/certify_all_cutoffs.py` (Step 5) certifies every entry of Table 2 in $35$-digit `mpmath.iv` interval arithmetic. $\square$

**Table 2.** Certified parameters and single-exponential height bounds for $X(\Gamma(2) \cap \Gamma_0(3))$ (`covers/certified_cutoffs.json`). Each row holds for all $k \ge k_0$.

```{=latex}
\begingroup\scriptsize\setlength{\tabcolsep}{2pt}
```

| $k_0$ | Profile $(T_1, T_2)$ | Weights $(w_0, w_1)$ | $24 G_z \ge$ | $\Phi \le$ | $\lambda_2 \le$ | $\lambda_3 \le$ | $H_{\mathrm{pos}}$ (int) | $H_{\mathrm{sgn}}$ (int) |
|--:|-------|--------|-----|-----|-----|-----|---------|---------|
| $8$ | $(13/5,\, 7/2)$ | $(43/20,\, 21/100)$ | $1.04895$ | $-0.38624$ | $0.44629$ | $0.19560$ | $593.059$ (**594**) | $601.896$ (**602**) |
| $9$ | $(13/5,\, 17/4)$ | $(58/25,\, 17/50)$ | $1.11427$ | $-0.33304$ | $0.40410$ | $0.15192$ | $246.767$ (**247**) | $250.552$ (**251**) |
| $10$ | $(13/5,\, 4)$ | $(263/100,\, 43/100)$ | $1.16561$ | $-0.35369$ | $0.40846$ | $0.16432$ | $169.437$ (**170**) | $172.049$ (**173**) |
| $11$ | $(21/8,\, 4)$ | $(29/10,\, 1/2)$ | $1.20276$ | $-0.35474$ | $0.40870$ | $0.16522$ | $138.413$ (**139**) | $140.546$ (**141**) |
| $12$ | $(53/20,\, 4)$ | $(79/25,\, 57/100)$ | $1.22994$ | $-0.35578$ | $0.40894$ | $0.16610$ | $122.066$ (**123**) | $123.947$ (**124**) |
| $13$ | $(27/10,\, 4)$ | $(171/50,\, 16/25)$ | $1.25079$ | $-0.35778$ | $0.40940$ | $0.16779$ | $111.940$ (**112**) | $113.664$ (**114**) |
| $14$ | $(11/4,\, 4)$ | $(367/100,\, 71/100)$ | $1.26724$ | $-0.35968$ | $0.40984$ | $0.16940$ | $105.072$ (**106**) | $106.690$ (**107**) |
| $15$ | $(14/5,\, 4)$ | $(98/25,\, 39/50)$ | $1.28051$ | $-0.36150$ | $0.41026$ | $0.17095$ | $100.122$ (**101**) | $101.664$ (**102**) |
| $16$ | $(57/20,\, 4)$ | $(417/100,\, 21/25)$ | $1.29148$ | $-0.36324$ | $0.41066$ | $0.17242$ | $96.374$ (**97**) | $97.858$ (**98**) |
| $17$ | $(29/10,\, 4)$ | $(441/100,\, 91/100)$ | $1.30062$ | $-0.36489$ | $0.41105$ | $0.17383$ | $93.463$ (**94**) | $94.902$ (**95**) |
| $18$ | $(29/10,\, 4)$ | $(117/25,\, 97/100)$ | $1.30839$ | $-0.36489$ | $0.41105$ | $0.17383$ | $91.108$ (**92**) | $92.510$ (**93**) |
| $19$ | $(29/10,\, 4)$ | $(247/50,\, 26/25)$ | $1.31501$ | $-0.36489$ | $0.41105$ | $0.17383$ | $89.195$ (**90**) | $90.568$ (**91**) |

```{=latex}
\endgroup
```

## 5.5 Completion of Theorem C

**Lemma 5.5 (Descent for $|x^2 - z^{2r}| = y^3$, $r \ge 4$).** *Let $x, y, z$ be pairwise coprime positive integers with $|x^2 - z^{2r}| = y^3$, $r \ge 4$, and $M = \max(x^2, y^3, z^{2r}) < 2^H$.*

1. *If $y$ is odd, there are coprime odd integers $1 \le a < b$ with $\{|x - z^r|, x + z^r\} = \{a^3, b^3\}$ and $2z^r = b^3 \pm a^3$. Put $A = \pm a$, $B = b$, $S = A + B$ and $Q = A^2 - AB + B^2$, so that $SQ = 2z^r$, $S > 0$ is even and $Q > 0$ is odd. Then either $3 \nmid z$, $S = 2u^r$ and $Q = v^r$, or $3 \mid z$, $S = 2 \cdot 3^{r-1} u^r$ and $Q = 3 v^r$, with $u, v \ge 1$, $v$ odd, $3 \nmid v$ and $\gcd(u, v) = 1$. Conversely $A, B$ are recovered from $(S, Q)$ by $4Q - S^2 = 3(B - A)^2$.*
2. *If $y$ is even, there are coprime integers $a \ge 1$ odd and $b \ge 1$ with $y = 2ab$, $\{|x - z^r|, x + z^r\} = \{2a^3, 4b^3\}$, and $z^r = a^3 + 2b^3$ (if $z^{2r} > x^2$) or $z^r = |2b^3 - a^3|$ (if $x^2 > z^{2r}$).*

*Proof.* (1) If $y$ is odd then $x, z$ have opposite parity, so $|x - z^r|$ and $x + z^r$ are odd, coprime (a common prime divides $2x$ and $2z^r$) and have product $y^3$; hence both are cubes $a^3 < b^3$ of coprime odd integers. Their sum and difference are $2\max(x, z^r)$ and $2\min(x, z^r)$, which gives $2z^r = b^3 \pm a^3 = A^3 + B^3 = SQ$. Here $S$ is even and $Q = S^2 - 3AB$ is odd, and $\gcd(S, Q)$ divides $3AB$ and $S$; as $\gcd(A, B) = 1$ and $\gcd(S, AB) = 1$, $\gcd(S, Q) \in \{1, 3\}$. If $3 \mid S$ then $3 \nmid AB$, so $v_3(Q) = v_3(S^2 - 3AB) = 1$. Thus if $3 \nmid z$ the factors $S/2$ and $Q$ are coprime with product $z^r$ (note $v_2(SQ) = 1 + r v_2(z)$ and $Q$ is odd), giving $S = 2u^r$, $Q = v^r$. If $3 \mid z$ then $3 \mid SQ$; since $Q = S^2 - 3AB \equiv S^2 \pmod 3$, $3 \mid Q$ forces $3 \mid S$, so in either case $3 \mid S$ and hence $v_3(Q) = 1$, $Q/3$ is coprime to $3S$, and $v_3(S) = r v_3(z) - 1 \equiv r - 1 \pmod r$, giving $Q = 3v^r$ and $S = 2 \cdot 3^{r-1} u^r$. The identity $4(A^2 - AB + B^2) - (A + B)^2 = 3(B - A)^2$ is direct.
(2) If $y$ is even then $x, z$ are odd, $\gcd(|x - z^r|, x + z^r) = 2$ and their sum $2\max(x, z^r) \equiv 2 \pmod 4$, so exactly one of them is $2 \pmod 4$. Their product $y^3$ has $v_2 = 3v_2(y) \ge 3$, so they are $2a^3$ and $4b^3$ with $a$ odd, $\gcd(a, b) = 1$ and $y = 2ab$. Halving the sum and the difference gives the two expressions for $z^r$. $\square$

The program `d23_2r` (`finite/fc_descent_search.cpp`) enumerates, for every $r \ge 4$, the parameters of Lemma 5.5 over ranges containing all those allowed by $M < 2^H$: in case 1 all $(u, v)$ with $S \le 2B_{\lim}$ and $Q \le 3B_{\lim}^2$, where $B_{\lim} = \lfloor (2\lfloor\sqrt{2^H - 1}\rfloor)^{1/3}\rfloor + 1$ exceeds $b$ because $a^3 + b^3 \le 2\sqrt{M}$; and in case 2 all $a, b$ allowed by $a^3 + 2b^3 \le \sqrt{M}$ (with both signs of $2b^3 - a^3$). It also covers the orientation $x^2 + z^{2r} = y^3$ through the Gaussian-integer parametrization $x + iz^r = (a + bi)^3$, which Theorem C does not need. The derivation of these ranges is in `finite/DESCENTS.md` (Lemma D3); the two calibration solutions $1^8 + 2^3 = 3^2$ and $43^8 + 96222^3 = 30042907^2$ are recovered.


Part 1 is Proposition 5.4 (noting for $k = 11$ that $z^{11} < 2^{138.413} \implies z \le \lfloor 2^{138.413/11} \rfloor = 6135$). For Parts 2 and 3, let $(x, y, z) \in \mathbb{Z}_{>0}^3$ be pairwise coprime and satisfy either $x^2 + y^3 = z^k$ or $x^2 - y^3 = z^k$ with $y^3 \le z^k$, where $k \ge 13$.

- First observe that $z = 1$ is impossible: $x^2 + y^3 = 1$ has no positive integer solution ($x^2 + y^3 \ge 2$), and $x^2 - y^3 = 1$ with $y^3 \le z^k = 1$ forces $y = 1$, hence $x^2 = 2$, impossible. Thus $z \ge 2$.
- Setting $M = \max(x^2, y^3, z^k)$, we have $M = z^k < 2^{H_{\mathrm{pos}}(\min(k, 19))}$ in the positive case, and $M = x^2 = z^k + y^3 \le 2 z^k < 2^{H_{\mathrm{sgn}}(\min(k, 19)) + 1}$ in the signed case.
- In every case $k \ge 13$, the certified bound on $M$ is strictly beaten by the exact $128$-bit finite enumerations in Section 6:
  - $k \in \{14, 16, 18\}$: $M < 2^{107.690} < 2^{108}$, exhausted through Lemma 5.5 by `d23_2r 108` (`finite/logs/thmC_d23_2r_H108.log`; the only hits have $2r = 8$, hence none for $2r \ge 14$). For even $k = 2r$ both orientations of Theorem C have the form $|x^2 - z^{2r}| = y^3$ ($z^{2r} - x^2 = y^3$ and $x^2 - z^{2r} = y^3$).
  - $k \ge 19$: $M < 2^{91.568} < 2^{92}$ and $z \ge 2$ forces $k \le 91$, exhausted by `p3_pk_deep 92 19 91` (`finite/logs/thmC_kge19_H92.log`; sole primitive hit $1^k + 2^3 = 3^2$, which has $z = 1$).
  - $k = 17$: $M < 2^{95.902} < 2^{96}$, exhausted by `p3_pk_deep 96 17 17` (`finite/logs/thmC_k17_H96.log`; sole primitive hit $1^{17} + 2^3 = 3^2$).
  - $k = 15$: $M < 2^{102.664} < 2^{103}$, exhausted by `p3_pk_deep 103 15 15` (`finite/logs/thmC_k15_H103.log`; sole primitive hit $1^{15} + 2^3 = 3^2$).
  - $k = 13$: $M < 2^{114.664} < 2^{115}$, exhausted by `p3_pk_deep 115 13 13` (`finite/logs/thmC_k13_H115.log`; sole primitive hit $1^{13} + 2^3 = 3^2$).

Thus no primitive positive integer solution with $z \ge 2$ exists for any $k \ge 13$. This completes the proof of Theorem C. $\square$

---

# 6. Computational Verification and Reproducibility

The numerical bounds and finite searches are checked by the following programs, all included in the archive:

1. **Interval-arithmetic and symbolic certifier (`covers/certify_all_cutoffs.py`, refuses `python -O`):**
   - Uses $35$-digit outward-rounded interval arithmetic (`mpmath.iv`), exact `fractions.Fraction`, and `SymPy` to verify: (a) calibration against [P1] ($\Phi_D$, $\Phi_X$, $G_X(3) > 0.10009$); (b) symbolic Belyi identities and resultants of Covers $D_2$, $C_6$, and $\Gamma(2) \cap \Gamma_0(3)$; (c) two-step degree-$12$ interval Rouché bounds on $R_{\mathrm{arch}}(b)$ for $b \in [0, 1]$ ($503$ subintervals) and $b \in [-1, 1]$ ($617$ subintervals); and (d) all $p = 2, 3$ losses for every integer valuation $m \in [m_{\min}, M_0]$ plus the asymptotic homogeneity tail for $m > M_0$.
   - Replay command: `python3 covers/certify_all_cutoffs.py` (writes `covers/certified_cutoffs.json`).

2. **Exact $128$-bit integer C++17 enumerators (`finite/`):**
   - Zero floating-point arithmetic is used anywhere; all square, cube, and higher-power tests use exact `unsigned __int128` / `__int128` arithmetic (with $256$-bit comparison helpers where needed) and exact integer verification.
   - All three sources (`fc_power_search.cpp`, `fc_descent_search.cpp`, `fc_p2_except_search.cpp`) compile cleanly with `clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread` and complete all calibration self-tests under `-fsanitize=undefined,address`.
   - Independent zero-sieve brute-force Python cross-checks (`finite/crosscheck_small.py`, refusing `python -O`) verify exact set cardinalities, raw and primitive hit counts, and tight odd-$H$ boundaries.
   - Replay: `shasum -a 256 -c SHA256SUMS` at the archive root, then `bash replay.sh all` in `finite/` (Apple M5 Max, $18$ threads). The script rebuilds the three programs, runs the sanitizer builds and `crosscheck_small.py`, and compares every log in `finite/logs/` line by line, ignoring only wall-clock times.

3. **Independent re-implementation (`verify/`, all refusing `python -O`):**
   - `verify_covers.py` with `exactlib.py` recomputes the height bounds of Sections 3–5 from the stated covers, profiles and weights in exact rational arithmetic, with the transcendental constants and the Rouché step enclosed in `mpmath` intervals at 50 digits, and compares the results with `covers/certified_cutoffs.json`.
   - `calib_paper.py` reproduces values printed in [P1] (for example $\Phi_D$, $\Phi_X$) from the same library (34 assertions).
   - `counts.py` recomputes from the definitions, without the C++ code, the set sizes and exact candidate counts of the three searches that report no solutions (`two_yr 90`, `gauss_2iyr 80 5`, `p6_p6 100`; the Gaussian count by Möbius inversion) and of both cases of Lemma 5.5 in `d23_2r 108`, including the $3 \mid z$ family and asserts equality with the logs, so that a coverage error such as a skipped exponent would be detected.
   - `fc_enum.py` is a separate enumerator of primitive sums with one square; `stress.py` compares it with a brute-force search, checks the ten known primitive Fermat–Catalan solutions, tests boundary cases and checks that 8 deliberate mutations are detected; `cross_descents.py` and `cross_cpp.py` compare the C++ programs with independent Python code on small ranges.

Runtimes from a fresh unzip are recorded in `logs/` (the certifier and the independent re-implementation take 3 to 4 minutes each; the full enumeration replay 3 to 4 minutes on 18 cores).

**Table 3.** Locked finite enumerations (`finite/logs/`, Apple M5 Max, $18$ threads). Every row strictly exceeds the required height cutoff from Sections 3–5 (including the $+1$-bit margin $M < 2^{H_{\mathrm{sgn}}+1}$ for signed Theorem C).

```{=latex}
\begingroup\scriptsize
```

| Case | Required bound | Command | Work (exact count) | Time | Primitive hits |
| --- | --- | --- | --- | ---: | --- |
| Thm A1 ($b^k \pm a^k = 2y^r$) | $M' < 2^{68.534}$ | `two_yr 90` | 133858 odd powers; 8731882143 pairs | 10.724 s | 0 |
| Thm A2 ($x^2 + y^{2r} = z^k$ over $\mathbb{Z}[i]$) | $\lvert\alpha\rvert^k < 2^{46.883}$ | `gauss_2iyr 80 5` | 80355 powers; 701949493 points | 3.292 s | 0 |
| Thm B ($j, k \ge 6$) | $M < 2^{97.312}$ | `p6_p6 100` | 133943 powers; 8970430596 pairs | 0.339 s | 0 |
| Thm C ($k = 14, 16, 18$) | $M < 2^{107.690}$ | `d23_2r 108` | 24089258909 pairs | 4.621 s | 3, all with $2r = 8$ |
| Thm C ($k \ge 19$) | $M < 2^{91.568}$ | `p3_pk_deep 92 19 91` | 780510237767 effective pairs | 1.688 s | 1 ($1^k + 2^3 = 3^2$) |
| Thm C ($k = 17$) | $M < 2^{95.902}$ | `p3_pk_deep 96 17 17` | 422789000908 effective pairs | 0.388 s | 1 ($1^{17} + 2^3 = 3^2$) |
| Thm C ($k = 15$) | $M < 2^{102.664}$ | `p3_pk_deep 103 15 15` | 4954399470558 effective pairs | 3.671 s | 1 ($1^{15} + 2^3 = 3^2$) |
| Thm C ($k = 13$) | $M < 2^{114.664}$ | `p3_pk_deep 115 13 13` | 313403819989048 effective pairs | 57.162 s | 1 ($1^{13} + 2^3 = 3^2$) |

```{=latex}
\endgroup
```

**What is checked vs. not checked:** The code and proofs check every algebraic descent, Belyi polynomial identity, local $p$-adic estimate, archimedean Rouché enclosure, interval-arithmetic inequality, and exact integer enumeration listed above. Neither our scripts nor this manuscript verify the results collected in Hypothesis (H) or [P1, Corollary 7.3], which are taken as explicit conditional hypotheses. The programs check the numbers that the local $p$-adic arguments produce, not the case analyses themselves, which are proved on paper only.

---

# 7. Scope, Limits, and Remaining Open Regimes

1. **Conditional status:** Theorems A, B, and C depend on unrefereed OpenAI preprints dated December 14, 2026 (Hypothesis (H) for all three theorems; [P1, Corollary 7.3] for Lemma 3.1(1) in Theorem A only). Should any gap emerge in these results, the height inequalities would need to be re-established accordingly; our Belyi covers, algebraic descents, $p$-adic analyses, Rouché enclosures, and finite enumerations are otherwise self-contained.
2. **Remaining open hyperbolic Fermat–Catalan regimes** (even assuming [P1] and [P4]):
   - **Signature $\{2, 5, k\}$ for odd $k \ge 7$** (since even $k = 2r \ge 6$ is closed by Theorem A): Cover $D_2$ requires $j, k \ge 6$ because $G_B(5) + G_C(5)$ falls short of $1/4$ for order profiles $a \in \{1, 2\}$. Closing $\{2, 5, k\}$ ($k \ge 7$) requires either a higher-degree Belyi cover with ramification $(2^*, 5^*, 5^*)$ or a new order-$3$ local lemma in $H_{0,3}$.
   - **Signature $\{2, 3, k\}$ in the small-$z^k$ regime ($z^k < y^3$, i.e. $x^2 + z^k = y^3$ and $y^3 + z^k = x^2$ with $z^k < y^3$) for every $k \ge 13$:** On $X(\Gamma(2) \cap \Gamma_0(3))$, the height parameter is $z^k$, so the cover bounds $z^k$ rather than $\max(x^2, y^3)$ when $|b| = y^3/z^k > 1$. Closing the small-$z^k$ orientations requires a companion cover targeting $y^3$ (or $x^2$) with $k$-full off-flag tolerance.
   - **Exponents $8 \le k \le 12$ in signature $(2, 3, k)$:** Under the same hypothesis, Theorem C gives explicit bounds, for example $z^{11} < 2^{138.413} < 2^{139}$ ($z \le 6135$, $x^2 + y^3 = z^{11}$) and $z^{11} < 2^{140.546} < 2^{141}$ (signed). We have not run the corresponding enumerations, whose ranges exceed those in Table 3. The case $k = 11$ is proved under GRH by [FNS20, Theorem 1.4], and $k = 8, 9, 10, 12$ unconditionally (Table 1).
   - **Signature $\{2, 4, k\}$ and $\{2, 6, k\}$:** Already unconditionally determined in the published literature (Section 1.4).

---

**Version 2 (16 December 2026).** Changes from v1 (doi:10.5281/zenodo.25242929): the title says *positive*; the proof of Lemma 5.5 spells out why $3 \mid z$ forces $v_3(Q) = 1$; `verify/counts.py` now also recomputes the candidate counts of both cases of Lemma 5.5 in `d23_2r 108`; the comparison with Zhou and Jaswal is stated more precisely; code comments were cleaned. No theorem, bound or computation changed.

# 8. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. The conditional hypotheses [P1] and [P4] are themselves AI-generated preprints that have not been peer reviewed.

# 9. References

ArXiv identifiers (with the versions read) and DOIs were checked against arXiv, Crossref and DataCite metadata on 2026-12-15. Paywalled works not read directly are marked [not read].

- **[abc26]** OpenAI, *The $abc$ conjecture*, preprint, December 11, 2026, <https://github.com/openai/math>. (Theorem A.)
- **[BC12]** M. A. Bennett and I. Chen, *Multi-Frey $\mathbb{Q}$-curves and the Diophantine equation $a^2 + b^6 = c^n$*, Algebra Number Theory **6** (2012), no. 4, 707–730. doi:10.2140/ant.2012.6.707. (Author preprint: Theorem 1.)
- **[BCDY14]** M. A. Bennett, I. Chen, S. R. Dahmen, and S. Yazdani, *On the equation $a^3 + b^{3n} = c^2$*, Acta Arith. **163** (2014), no. 4, 327–343. doi:10.4064/aa163-4-3. (Journal PDF: Theorem 1.1.)
- **[BCDY15]** M. A. Bennett, I. Chen, S. R. Dahmen, and S. Yazdani, *Generalized Fermat equations: a miscellany*, Int. J. Number Theory **11** (2015), no. 1, 1–28. doi:10.1142/S179304211530001X. (Journal PDF: Theorems 1 & 2, Proposition 6, Tables 1–3.)
- **[BEN10]** M. A. Bennett, J. S. Ellenberg, and N. C. Ng, *The Diophantine equation $A^4 + 2^\delta B^2 = C^n$*, Int. J. Number Theory **6** (2010), no. 2, 311–338. doi:10.1142/S1793042110002971. (Author draft: Theorem 1.)
- **[Beu98]** F. Beukers, *The Diophantine equation $Ax^p + By^q = Cz^r$*, Duke Math. J. **91** (1998), no. 1, 61–88. doi:10.1215/S0012-7094-98-09105-0. [not read; paywalled]
- **[Bro12]** D. Brown, *Primitive integral solutions to $x^2 + y^3 = z^{10}$*, Int. Math. Res. Not. IMRN **2012** (2012), no. 2, 423–436; arXiv:0911.2932v3. doi:10.1093/imrn/rnr022. (arXiv v3: Theorem 1.1.)
- **[Bru99]** N. Bruin, *The Diophantine equations $x^2 \pm y^4 = \pm z^6$ and $x^2 + y^8 = z^3$*, Compos. Math. **118** (1999), no. 3, 305–321. doi:10.1023/A:1001529706709. [journal paywalled; verified via Bruin PhD thesis, Leiden 1999, Theorems 1.3.1–1.3.2]
- **[Bru03]** N. Bruin, *Chabauty methods using elliptic curves*, J. Reine Angew. Math. **562** (2003), 27–49. doi:10.1515/crll.2003.076. (Journal PDF: Theorems 1.1–1.3.)
- **[Bru05]** N. Bruin, *The primitive solutions to $x^3 + y^9 = z^2$*, J. Number Theory **111** (2005), no. 1, 179–189; arXiv:math/0311002v1. doi:10.1016/j.jnt.2004.11.008. (arXiv v1: Theorem 1.1.)
- **[BS04]** M. A. Bennett and C. M. Skinner, *Ternary Diophantine equations via Galois representations and modular forms*, Canad. J. Math. **56** (2004), no. 1, 23–54. doi:10.4153/CJM-2004-002-2. (Journal PDF: Theorems 1.1–1.2.)
- **[Che08]** I. Chen, *On the equation $s^2 + y^{2p} = \alpha^3$*, Math. Comp. **77** (2008), no. 262, 1223–1227. doi:10.1090/S0025-5718-07-02083-2. [not read; paywalled — scope via Dahmen 2011]
- **[Che10]** I. Chen, *On the equation $a^2 + b^{2p} = c^5$*, Acta Arith. **143** (2010), no. 4, 345–375. doi:10.4064/aa143-4-3. [not read; paywalled — scope via BCDY 2015 Table 3]
- **[Chi26a]** F. Chiba, *The Fermat–Catalan conjecture (formal-conjectures statement) in Lean, from OpenAI's formal proof of the abc conjecture*, Zenodo, doi:10.5281/zenodo.25149216 (2026-12-13).
- **[Chi26b]** F. Chiba, *Data and code for "Verification of the Beal conjecture up to $2^{144}$, and related computations on generalized Fermat equations"*, Zenodo, doi:10.5281/zenodo.25212017 (2026-12-15) [record description read; the paper's search ranges were not checked by us].
- **[Dah11]** S. R. Dahmen, *A refined modular approach to the Diophantine equation $x^2 + y^{2n} = z^3$*, Int. J. Number Theory **7** (2011), no. 5, 1303–1316; arXiv:1002.0020v1. doi:10.1142/S1793042111004472. (arXiv v1: Theorem 1, Corollary 2, Theorem 3.)
- **[DM97]** H. Darmon and L. Merel, *Winding quotients and some variants of Fermat's Last Theorem*, J. Reine Angew. Math. **490** (1997), 81–100. doi:10.1515/crll.1997.490.81. (Author preprint: Main Theorem Pt. 2.)
- **[FNS20]** N. Freitas, B. Naskręcki, and M. Stoll, *The generalized Fermat equation with exponents $2, 3, n$*, Compos. Math. **156** (2020), no. 1, 77–113; arXiv:1703.05058v3. doi:10.1112/S0010437X19007693. (arXiv v3: Theorem 1.4, conditional on GRH.)
- **[FS25]** N. Freitas and M. Stoll, *The Generalized Fermat Equation $x^2 + y^3 = z^{25}$*, arXiv:2506.10667v1 (2025). (arXiv v1: Theorem 1.1.)
- **[Hro26]** S. Hrovat, *Two consequences of the abc conjecture: Brocard's problem and the Fermat–Catalan conjecture*, Palomar Registry entry PALOMAR-2026-12-15-000011 (2026-12-15).
- **[Jas26]** M. Jaswal, *New exponents for the generalized Fermat equation $x^2 + y^3 = z^n$*, Zenodo, doi:10.5281/zenodo.23088579 (2026-10-01) [unrefereed preprint; record description read: $n = 11, 17, 19$ unconditionally, $n = 25$ via [FS25], $n = 13, 23, 26, 29$ under GRH].
- **[MJ22]** P. Michaud-Jacobs, *On some generalized Fermat equations of the form $x^2 + y^{2n} = z^p$*, Mathematika **68** (2022), no. 2, 344–361; arXiv:2107.03908v5. doi:10.1112/mtk.12127. (arXiv v5: Theorem 1.)
- **[P1]** OpenAI, *Beal's conjecture and primes of order three*, preprint, December 14, 2026, 45 pp., <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf>. (PDF & TeX: Theorems 1.1–1.3; Lemmas 3.1–3.3, 4.1–4.2, 5.1–5.3, 6.3, 6.5, 7.2; Corollaries 7.3, 9.4.)
- **[P4]** OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, December 14, 2026, 207 pp., <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf>. (PDF & TeX: Theorems 2.1, 3.1, 3.3; Lemmas 2.2, 2.4.)
- **[PM26]** S. Pineda Montoya, *Finite certificates for the generalized Fermat equation of signature $(2,3,93)$*, Zenodo, doi:10.5281/zenodo.25225258 (2026-12-15) [unrefereed].
- **[Poo98]** B. Poonen, *Some Diophantine equations of the form $x^n + y^n = z^m$*, Acta Arith. **86** (1998), no. 3, 193–205. doi:10.4064/aa-86-3-193-205. [not read; paywalled]
- **[Pri26]** M. V. Prizmic, *Erdős Problem #373 and other abc consequences proved unconditionally in Lean via OpenAI's abc theorem, with OEIS conjecture proofs (snapshot of 13 December 2026, b)*, Zenodo, doi:10.5281/zenodo.25135074 (2026-12-13).
- **[PSS07]** B. Poonen, E. F. Schaefer, and M. Stoll, *Twists of $X(7)$ and primitive solutions to $x^2 + y^3 = z^7$*, Duke Math. J. **137** (2007), no. 1, 103–158; arXiv:math/0508174v1. doi:10.1215/S0012-7094-07-13714-1. (arXiv v1: Theorem 1.1, Table 1.)
- **[RG25]** A. Ratcliffe and B. Grechuk, survey of the generalized Fermat equation, Expo. Math. **43** (2025), article 125688; arXiv:2412.11933v2. doi:10.1016/j.exmath.2025.125688. (arXiv v2: Tables 1.1–1.3, Proposition 1.3.)
- **[Sik13]** S. Siksek, *Explicit Chabauty over number fields*, Algebra Number Theory **7** (2013), no. 4, 765–793; arXiv:1010.2603v2. doi:10.2140/ant.2013.7.765. (arXiv v2: Theorem 1, $x^2 + y^3 = z^{10}$.)
- **[Sik24]** A. S. Sikora, *Fermat–Catalan and Tijdeman–Zagier conjectures for products*, arXiv:2410.21552v1 (2024). (arXiv v1: §2.)
- **[SS14]** S. Siksek and M. Stoll, *The generalised Fermat equation $x^2 + y^3 = z^{15}$*, Arch. Math. (Basel) **102** (2014), no. 5, 411–421; arXiv:1309.4421v2. doi:10.1007/s00013-014-0639-z. (arXiv v2: Theorem 1.1.)
- **[Zho26]** Z.-P. Zhou, *Inter-universal Teichmüller theory and explicit Diophantine results over the rational numbers. II*, arXiv:2510.05448v2 (2026). (arXiv v2 abstract: $t \le 87$ for $(2, 3, t)$ and $\min\{r, s\} \le 15$ for $(2, r, s)$, assuming inter-universal Teichmüller theory.)
