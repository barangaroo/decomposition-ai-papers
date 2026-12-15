---
title: 'No coprime positive solutions to $x^2+y^5=z^k$ ($k \ge 7$) or $x^2+y^3=z^{11}$, assuming two unrefereed OpenAI preprints of 14 December 2026'
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '16 December 2026 · doi:10.5281/zenodo.25249813 · Preprint, not peer reviewed'
geometry: margin=2.3cm
fontsize: 10pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \usepackage{tikz}
  - \usepackage{needspace}
  - \setlength{\emergencystretch}{6em}
  - \sloppy
---

# Abstract

This paper continues [Pul26], which proved, under a hypothesis (H) made of cited statements from two unrefereed OpenAI preprints of 14 December 2026 ([P4] *Absolute spectral height inequalities on the projective line* and [P1] *Beal's conjecture and primes of order three*), that the generalized Fermat equations $x^2 + y^j = z^k$ with $j, k \ge 6$ (in every arrangement of the three terms) and $x^2 + y^3 = z^k$ with $k \ge 13$ have no solutions in pairwise coprime positive integers. Under the same hypothesis (H) we prove the following.

1. **Theorem D.** $x^2 + y^3 = z^{11}$ has no solution in pairwise coprime positive integers. Together with [Pul26] and published results for $k \le 12$ (Corollary D.1), the only such solutions of $x^2 + y^3 = z^k$ with $k \ge 7$ are $2213459^2 + 1414^3 = 65^7$, $15312283^2 + 9262^3 = 113^7$ and $13^2 + 7^3 = 2^9$.
2. **Theorem E.** For every $k \ge 7$, none of $x^2 + y^5 = z^k$, $x^2 + z^k = y^5$, $y^5 + z^k = x^2$ has a solution in pairwise coprime positive integers. Together with [Pul26] and published results (Corollary E.1), for all $j, k \ge 4$ the only such solutions of the three equations $x^2 + y^j = z^k$, $x^2 + z^k = y^j$, $y^j + z^k = x^2$ are $2^5 + 7^2 = 3^4$ and $3^5 + 11^4 = 122^2$.
3. **Theorem F.** There is no relation $A + B = C$ in pairwise coprime positive integers in which one term is $2$-full and the other two are $7$-full.

The method applies the spectral height inequality of [P4] to genus-$0$ Belyi covers. Theorem D uses the degree-$24$ modular cover $X(\Gamma(2) \cap \Gamma_0(3)) \to X(1)$ of [Pul26] with a new order profile, which lowers the height bound for $k = 11$ from $z \le 6135$ to $z \le 5053$. Theorem E uses a new degree-$12$ cover $F_{12} = 4(J - 1)/J^2$, where $J$ is the $\lambda$-invariant form of the $j$-map of $\Gamma(2)$, together with the degree-$4$ cover of [Pul26]. The resulting single-exponential height bounds are certified in $35$-digit interval arithmetic, and every case below them is excluded by exact integer searches (for Theorem D, all $41{,}231{,}177{,}930{,}753{,}692$ pairs $(y, z)$ with $z \le 5055$, in $256$-bit arithmetic). Before this work, the solutions of $x^2 + y^3 = z^{11}$ were determined under GRH [FNS20]; the GRH input there (class groups of five number fields) also follows from the unrefereed OpenAI preprint [ERH26] of 11 December 2026, so under that different hypothesis $x^2 + y^3 = z^{11}$ is determined in all signs, which covers Theorem D. Theorems E and F have no such counterpart: no case of $\{2, 5, k\}$ with odd $k \ge 7$ was determined in peer-reviewed work. All results are conditional on the cited preprints, and this paper has not been peer reviewed.

---

# 1. Introduction

## 1.1 Setting

A **primitive sum** is a relation $A + B + C = 0$ (equivalently $A + B = C'$) in nonzero pairwise coprime integers. A nonzero integer $T$ is **$m$-full** if $v_p(T) \ge m$ for every prime $p \mid T$ (so $1$ is $m$-full and every $m$-th power is $m$-full). We write $M = \max(|A|, |B|, |C|)$ and $H = \log M$ (natural logarithm). For a signature $\{2, j, k\}$ we consider the three equations
$$x^2 + y^j = z^k, \qquad x^2 + z^k = y^j, \qquad y^j + z^k = x^2 \tag{1.1}$$
in pairwise coprime positive integers $x, y, z$; we call them the three **arrangements**. A solution of any of them is a primitive sum of one square, one $j$-th power and one $k$-th power.

## 1.2 Hypothesis

We use the hypothesis of [Pul26, §1.2] without change.

**Hypothesis (H).** The following statements of the two OpenAI preprints of 14 December 2026, read at commit `d8a83e95f2784780115951f4e26343f0de305676` of the `openai/math` repository: [P4, Theorems 2.1, 3.1, 3.3, Lemmas 2.2, 2.4] and [P1, Lemmas 3.1, 3.2, 3.3, 4.1, 4.2, 5.1, 5.2, 5.3, 6.3, 6.5, 7.2].

[P1, Corollary 7.3], which [Pul26] used for Theorem A only, is not used here. Every theorem below assumes (H) in full, and uses only order profiles $a(u) \in \{1, 2\}$ and rational flags, as in [Pul26]. The statements of [P4] and [P1] are not checked by this paper or its programs. We use from [Pul26]: the master comparison (2.2), the isolated gain $g_a^{\mathrm{iso}}$ (2.3) and Lemmas 2.1, 2.2 (§2); the degree-$4$ cover $D_2$ (Lemma 4.1); the degree-$24$ cover $X(\Gamma(2) \cap \Gamma_0(3))$ (Lemmas 5.1–5.3 and Proposition 5.4); Theorem B and Theorem C(2). Numbers such as (2.2) or Lemma 5.3 refer to [Pul26] when prefixed by it.

## 1.3 Main results

**Theorem D (No positive coprime solutions of $x^2 + y^3 = z^{11}$).** *Assume (H).*

1. *Let $A, B, C$ be pairwise coprime positive integers with $A$ $2$-full, $B$ $3$-full and $C$ $11$-full. If $A + B = C$, then $C < 2^{135.334}$. If $A - B = C$ and $B \le C$, then $C < 2^{137.482}$.*
2. *There are no pairwise coprime positive integers $x, y, z$ with $x^2 + y^3 = z^{11}$.*

**Corollary D.1 ($x^2 + y^3 = z^k$ for all $k \ge 7$).** *Assume (H). The only solutions of $x^2 + y^3 = z^k$ with $k \ge 7$ in pairwise coprime positive integers are*
$$2213459^2 + 1414^3 = 65^7, \qquad 15312283^2 + 9262^3 = 113^7, \qquad 13^2 + 7^3 = 2^9.$$

**Theorem E (Signature $\{2, 5, k\}$).** *Assume (H).*

1. *Let $A + B + C = 0$ be a primitive sum with $A$ $2$-full, $B$ $5$-full and $C$ $k$-full. Then $M < 2^{88.311}$ if $k \ge 11$, $M < 2^{96.208}$ if $k \ge 9$, $M < 2^{124.953}$ if $k \ge 7$, and $M < 2^{377.766}$ if $k \ge 6$.*
2. *For every $k \ge 7$, none of $x^2 + y^5 = z^k$, $x^2 + z^k = y^5$, $y^5 + z^k = x^2$ has a solution in pairwise coprime positive integers.*

**Corollary E.1 (Signature $\{2, j, k\}$ for $j, k \ge 4$).** *Assume (H). For all integers $j, k \ge 4$, the only solutions of the three equations (1.1) in pairwise coprime positive integers are*
$$2^5 + 7^2 = 3^4 \qquad \text{and} \qquad 3^5 + 11^4 = 122^2.$$

**Theorem F ($2$-full plus two $7$-full terms).** *Assume (H). There are no pairwise coprime positive integers $A, B, C$ with $A + B = C$ such that one of the three terms is $2$-full and the other two are $7$-full.*

In the language of Browning and Verzobio [BV26], Theorem F says that the orbifold $(\mathbb{P}^1, \frac{1}{2}[0] + \frac{6}{7}[1] + \frac{6}{7}[\infty])$ has no integral Campana points with positive pairwise coprime coordinates.

**Figure 1** compares each height bound with the range searched exhaustively.

```{=latex}
\begin{center}
% generated by figures/make_fig1.py
\begin{tikzpicture}[font=\small]
\node[anchor=east] at (-0.1,-0.00) {D, $x^2+y^3=z^{11}$};
\fill[gray!25] (0,-0.22) rectangle (6.641,0.22);
\fill[black!70] (0,-0.10) rectangle (6.640,0.10);
\node[anchor=west,font=\scriptsize] at (6.691,-0.00) {135.333 / 135.338};
\node[anchor=east] at (-0.1,-0.62) {E, $k\ge 11$};
\fill[gray!25] (0,-0.84) rectangle (1.080,-0.40);
\fill[black!70] (0,-0.72) rectangle (0.997,-0.52);
\node[anchor=west,font=\scriptsize] at (1.130,-0.62) {88.311 / 89};
\node[anchor=east] at (-0.1,-1.24) {E, $k\in\{9,10\}$};
\fill[gray!25] (0,-1.46) rectangle (2.040,-1.02);
\fill[black!70] (0,-1.34) rectangle (1.945,-1.14);
\node[anchor=west,font=\scriptsize] at (2.090,-1.24) {96.208 / 97};
\node[anchor=east] at (-0.1,-1.86) {E, $k\in\{7,8\}$};
\fill[gray!25] (0,-2.08) rectangle (5.400,-1.64);
\fill[black!70] (0,-1.96) rectangle (5.394,-1.76);
\node[anchor=west,font=\scriptsize] at (5.450,-1.86) {124.953 / 125};
\node[anchor=east] at (-0.1,-2.48) {F, $(2,7,7)$-full};
\fill[gray!25] (0,-2.70) rectangle (1.800,-2.26);
\fill[black!70] (0,-2.58) rectangle (1.793,-2.38);
\node[anchor=west,font=\scriptsize] at (1.850,-2.48) {94.940 / 95};
\draw (0,-2.93) -- (7.200,-2.93);
\draw (0.000,-2.93) -- (0.000,-3.01) node[below,font=\scriptsize] {80};
\draw (2.400,-2.93) -- (2.400,-3.01) node[below,font=\scriptsize] {100};
\draw (4.800,-2.93) -- (4.800,-3.01) node[below,font=\scriptsize] {120};
\draw (7.200,-2.93) -- (7.200,-3.01) node[below,font=\scriptsize] {140};
\node at (3.600,-3.68) {$\log_2$ of the largest term (bits)};
\end{tikzpicture}
\end{center}
```

**Figure 1.** For each finite case, the dark bar is the certified upper bound on $\log_2$ of the largest term (Sections 2–4, interval arithmetic) and the light bar is the height up to which the exact search of Section 5 was run. Every light bar reaches past its dark bar. For Theorem D the plotted quantity is $\log_2 z^{11}$, and the search ran to $z = 5055$.

## 1.4 Comparison with known results

**Table 1.** Status before this paper (literature search of 15–16 December 2026; logs in the archive) and the results proved here. "Positive" means pairwise coprime positive $x, y, z$.

```{=latex}
\begingroup\small
```

| Equation | Known before | This paper, assuming (H) |
|---|---|---|
| $x^2 + y^3 = z^k$, positive | $k = 7$ [PSS07], $8$ [Bru03], $9$ [Bru05], $10$ [Bro12, Sik13], $12$ [BCDY15, Prop. 6], $15$ [SS14]; $k = 11$ under GRH [FNS20, Thm 1.4], hence also assuming [ERH26]; $k \ge 13$ assuming (H) [Pul26, Thm C] | $k = 11$ (Theorem D); all $k \ge 7$ listed (Corollary D.1) |
| $\{2, 5, k\}$, three arrangements | $k = 5$ [DM97], $k = 6$ [BC12, BCDY15]; even $k = 2r \ge 6$ assuming (H) and [P1, Cor. 7.3] [Pul26, Thm A] | every $k \ge 7$ (Theorem E) |
| $\{2, j, k\}$, $j, k \ge 4$ | $j = 4$: [BEN10, Bru99, Bru03, BS04] (as compiled in [BCDY15, Table 1]); $j, k \ge 6$ assuming (H) [Pul26, Thm B] | complete list (Corollary E.1) |
| $2$-full $+$ $7$-full $=$ $7$-full | counting bounds for $(p, q, r)$-full sums [BV26, Thm 1] | none exist (Theorem F) |

```{=latex}
\endgroup
```

**The ERH preprint.** The same repository as [P1] and [P4] contains the OpenAI preprint [ERH26] (11 December 2026), which claims the Riemann hypothesis for all Dedekind zeta functions and for which OpenAI reports a Lean formalization. [FNS20, Theorem 1.4] uses GRH only to certify the class groups of five number fields of degree $36$, so assuming [ERH26] it determines all primitive solutions of $x^2 + y^3 = z^{11}$ in every sign, including $x^2 - y^3 = z^{11}$, which Theorem D does not cover. Theorem D is therefore new only as a route from a different hypothesis, (H), and as an independent check; Corollary D.1 holds under either hypothesis for $k = 11$. We did not use or check [ERH26].

Unrefereed claims on the same equations: Jaswal [Jas26a] claims $x^2 + y^3 = z^{11}$ unconditionally (with $17$ and $19$, and further exponents via [FS25] or GRH); Jaswal [Jas26b] claims $x^2 + y^5 = z^7$ conditionally on an unrefereed thesis, and [Jas26c] claims $x^2 + y^5 = z^9$. We have not checked these claims. Assuming Mochizuki's inter-universal Teichmüller theory, Zhou [Zho26] obtains $\min\{j, k\} \le 15$ for $(2, j, k)$ and $k \le 87$ for $(2, 3, k)$. Freitas, Mocanu and Sánchez-Rodríguez [FMSR25] revisit $x^2 + y^3 = z^p$ without removing GRH at $p = 11$. The survey [RG25] lists $(2, 5, 7)$ among the smallest open signatures. Apart from the route through [ERH26] and [FNS20] for $k = 11$ described above, we found no earlier proof of Theorems D, E or F or of Corollaries D.1 and E.1 (arXiv, OpenAlex, Semantic Scholar citations of [FNS20], [KP25] and [BV26], Zenodo, GitHub including `google-deepmind/formal-conjectures`, and the `openai/math` repository, searched on 15 and 16 December 2026); this is not a claim of priority. Several groups work from the same December 14 preprints.

## 1.5 Structure of the proofs

Each theorem has the same shape: a Belyi cover turns a primitive sum into a fibre of nonrational points; [P4, Theorem 3.3] in the form [Pul26, (2.2)] compares the local gains at primes dividing the terms with the height of the fibre; local losses at $2$ and $3$ and the archimedean term are bounded explicitly; the result is $M < 2^{H_0}$ for an explicit $H_0$; and an exact search below $2^{H_0}$ finds no solution.

**Table 0 (proof map).** For each theorem, the cover used, the height bound and the search.

| Result | Cover and new ingredient | Height bound | Search |
|---|---|---|---|
| Theorem D | $X(\Gamma(2) \cap \Gamma_0(3))$, new $3$-segment profile (§2) | $z^{11} < 2^{135.334}$ | $z \le 5055$, $256$-bit (Table 3) |
| Theorem E | new cover $F_{12}$ (Lemma 3.1) and $D_2$ (§3) | Table 2 | $M < 2^{89}, 2^{97}, 2^{125}$ (Table 3) |
| Theorem F | covers of [Pul26, Thm B(1)] | $M < 2^{94.940}$ | all $7$-full numbers $< 2^{95}$ (§4) |

---

# 2. Theorem D: $x^2 + y^3 = z^{11}$

## 2.1 Height bound

*Proof of Theorem D(1).* Write $Y = B$ in the case $A + B = C$ and $Y = -B$ in the case $A - B = C$, so $A + Y = C$ and $b = Y/C \in (0, 1)$ or $[-1, 0)$ respectively. We use the degree-$24$ cover $X(\Gamma(2) \cap \Gamma_0(3)) \to X(1)$ exactly as in [Pul26, §5]: its fibre above $Y/C$ consists of $24$ nonrational points [Pul26, Lemma 5.1(3)]; its six rational cusps split into three short flags of height $S_{H0} = \frac{1}{2}\log(2/\sqrt{3})$ and three long flags of height $S_{H1} = S_{H0} + \frac{1}{2}\log 3$; the mean height of the fibre is [Pul26, (5.1)]; the local estimates at $p \ge 5$, $p = 2$ and $p = 3$ are [Pul26, Lemma 5.3], which holds for every profile $a(u) \in \{0, 1, 2\}$ and every $k \ge 8$. The only change from [Pul26, Proposition 5.4] is the order profile and the weights: we take the non-monotone profile
$$a(u) = \mathbf{1}_{[1,\, 107/100)}(u) + 2 \cdot \mathbf{1}_{[107/100,\, 53/20)}(u) + \mathbf{1}_{[53/20,\, 4)}(u)$$
and weights $(w_0, w_1) = (71/25, 49/100)$ on the short and long flags. Compared with the two-segment profile of [Pul26, Table 2], the order-$1$ segment at the start lowers the $(2, 2)$ self-overlap at $p = 2$ in $C_2^0(a)$, which lowers $\Phi(a)$.

With $k = 11$, the certifier `extensions/covers_ext/certify_ext.py` (Step 1; output `certified_ext.json`, key `Target_1_k11`) computes in $35$-digit interval arithmetic:

- $24\,G_z \ge 1.201372$, so $\Delta = G_z - 1/24 \ge 0.008390 > 0$, where $G_z$ is the rate of [Pul26, Lemma 5.3] with $k = 11$;
- $\Phi(a) \le -0.376148$;
- $\lambda_2 \le 0.404378$ and $\lambda_3 \le 0.166066$, the maximum over all cases of [Pul26, Lemma 5.3(2), (3)]; the valuations $m = v_2(C)$ and $m = v_3(C)$ are checked one by one for $11 \le m \le 19$ and $11 \le m \le 15$ respectively, and larger $m$ are covered by the asymptotic slope of [Pul26, Lemma 2.1(3)];
- $R_{\mathrm{arch}}(b) \le 0.700496$ for $b \in [0, 1]$ and $\le 0.712989$ for $b \in [-1, 1]$, by the interval Rouché argument of [Pul26, Lemma 5.2] ($509$ and $629$ subintervals).

As in [Pul26, Proposition 5.4], [Pul26, (2.2)] gives
$$\frac{\log C}{\log 2} < \frac{R_{\mathrm{arch}} + \Phi(a) + \lambda_2 \log 2 + \lambda_3 \log 3}{\Delta \log 2},$$
which evaluates to less than $135.33314$ for $b \in (0, 1)$ and less than $137.48122$ for $b \in [-1, 0)$. $\square$

For $C = z^{11}$ the first bound gives $z \le 5053$, since $11 \log_2 5054 = 135.3353\ldots$; the second gives $z \le 5785$, since $11 \log_2 5786 = 137.4818\ldots$. The independent verifier `extensions/verify_ext/verify_covers_ext.py`, which shares no code with the certifier, recomputes $\Phi(a)$ and $G_z$ from the profile and weights in exact rational arithmetic; it takes $R_{\mathrm{arch}} \le 0.699994$, the bound $0.69999348$ certified by the independent Rouché computation of `verify/verify_covers.py` rounded up, (included; the bound does not depend on the profile) and $\lambda_2, \lambda_3$ from the certificate, and obtains $135.247 \le 135.333$. So $\lambda_2$ and $\lambda_3$ are computed only once, by the certifier.

## 2.2 Search and proof of Theorem D(2)

*Proof of Theorem D(2).* Let $x^2 + y^3 = z^{11}$ with $x, y, z$ pairwise coprime and positive. By part (1) with $(A, B, C) = (x^2, y^3, z^{11})$, $z \le 5053$. If $z = 1$ there is no solution with $x, y \ge 1$. For $2 \le z \le 5055$ the program `extensions/ext1_k11/k11_sieve.cpp` tests every $y$ with $1 \le y \le \lfloor (z^{11} - 1)^{1/3} \rfloor$ for whether $z^{11} - y^3$ is a perfect square with $\gcd(y, z) = 1$. Because $5055^{11} > 2^{135}$, all arithmetic is exact in $256$ bits (four $64$-bit limbs); no floating point is used. For each $z$ the program sieves $y$ by quadratic-residue conditions on $z^{11} - y^3$ modulo $Q = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdots 31$ (combined by the Chinese remainder theorem) and modulo further small primes up to $149$; every condition used is necessary for $z^{11} - y^3$ to be a square, so no solution can be discarded, and each surviving candidate gets an exact integer square-root test. The run covers
$$\sum_{z=1}^{5055} \bigl\lfloor (z^{11} - 1)^{1/3} \bigr\rfloor = 41{,}231{,}177{,}930{,}753{,}692$$
pairs $(y, z)$ (this is the size of the range, recomputed independently; it does not by itself show that the sieve examined every pair), performs $4{,}997{,}686{,}001$ exact square tests, and finds no solution (Table 3). $\square$

The self-test of `k11_sieve` recovers $13^2 + 7^3 = 2^9$, $2213459^2 + 1414^3 = 65^7$ and $15312283^2 + 9262^3 = 113^7$ when run with $k = 9$ and $k = 7$, and the independent verifier `verify_ext4b_and_k11.py` finds a $138$-bit solution $545834462683662111960^2 + 30372916201681^3 = 23894024939^4$ with $k = 4$ through the full $256$-bit code path. These positive controls show that the sieve does not discard known solutions. They do not exercise every residue class: for $z \ge 1820$ the program switches to a CRT level that includes the modulus $29$, and a residue class wrongly dropped there would not be seen by the controls. Two further checks address this. First, `extensions/ext1_k11/indep_k11.py` runs a separately written search with different filter moduli ($5, 7, 11, 13, 37, 41$ and the primes $43$ to $97$, none of them $2$, $3$, $29$ or $31$) and checks every surviving candidate exactly in Python; it finds no solution for $z \in \{700, 1821, 2000, 3000, 5053\}$ and recovers the three known solutions for $k = 7, 9$. Second, `stress.py` compiles mutants of `k11_sieve.cpp` that drop one residue class (mod $29$ or mod $5$) and checks that each mutant is detected, either because its output line differs from the recorded one or because it loses a known solution. The full range $z \le 5055$ rests on `k11_sieve` alone; its five chunk logs were reproduced line for line by a second run.

## 2.3 Proof of Corollary D.1

*Proof.* Let $x, y, z$ be pairwise coprime positive integers with $x^2 + y^3 = z^k$, $k \ge 7$.

- $k = 7$: by [PSS07, Theorem 1.1] the primitive integer solutions of $x^2 + y^3 = z^7$ with $xyz \ne 0$ are, up to the sign of $x$, $(3, -2, 1)$, $(71, -17, 2)$, $(2213459, 1414, 65)$, $(15312283, 9262, 113)$ and $(21063928, -76271, 17)$. Those with $y > 0$ are the two listed.
- $k = 8$: $(X, Y, Z) = (z, -y, x)$ satisfies $X^8 + Y^3 = Z^2$ with $Y < 0$; by [Bru03, Theorem 1.3] (statement read in Bruin's thesis, Theorem 1.3.3) every primitive solution of $X^8 + Y^3 = Z^2$ has $Y \ge 0$.
- $k = 9$: $(X, Y, Z) = (-y, z, x)$ satisfies $X^3 + Y^9 = Z^2$; by [Bru05, Theorem 1.1] the only solution with $X < 0 < Y$ is $(-7, 2, 13)$, i.e. $13^2 + 7^3 = 2^9$.
- $k = 10$: by [Bro12, Theorem 1.1] and [Sik13, Theorem 1] the nontrivial primitive solutions have $(|x|, y, |z|) = (3, -2, 1)$, so none has $y > 0$.
- $k = 11$: none, by Theorem D(2).
- $k = 12$: $x^2 + y^3 = (z^2)^6$; by [BCDY15, Proposition 6] the coprime nonzero solutions of $a^2 + b^3 = c^6$ have $b = -2$.
- $k \ge 13$: none, by [Pul26, Theorem C(2)]. $\square$

---

# 3. Theorem E: signature $\{2, 5, k\}$

## 3.1 The cover $F_{12}$

Let $J(v) = \dfrac{4(v^2 - v + 1)^3}{27 v^2 (v - 1)^2}$, the degree-$6$ map $X(2) \to X(1)$ in the Legendre coordinate (it is the Step 1 map of [Pul26, Lemma 5.1(1)]). Classically $27 v^2(v-1)^2 (J(v) - 1) = (v + 1)^2 (v - 2)^2 (2v - 1)^2$. Define
$$F_{12}(v) = \frac{4\,(J(v) - 1)}{J(v)^2} = \frac{27\, Q_5(v)^2}{4\,(v^2 - v + 1)^6}, \qquad Q_5(v) = v(v - 1)(v + 1)(v - 2)(2v - 1). \tag{3.1}$$
Given a primitive sum written as $B_0 - B_\infty = A_{\mathrm{cov}}$ (nonzero, pairwise coprime) with $\beta = B_\infty / B_0 \in (-\infty, 1) \mathbin{\backslash} \{0\}$, we take the fibre $F_{12}(v) = 1/\beta$, i.e. the roots of
$$\mathcal{F}(v) = 4 B_0 (v^2 - v + 1)^6 - 27 B_\infty Q_5(v)^2 \in \mathbb{Z}[v], \tag{3.2}$$
a polynomial of degree $12$ with leading coefficient $4 B_0$. Solving $B_0 J^2 - 4 B_\infty J + 4 B_\infty = 0$ shows that the fibre is the union of the two fibres $J(v) = J_\pm$ of the degree-$6$ map, where
$$J_\pm = 2\beta \pm 2\sqrt{\beta(\beta - 1)}, \qquad \eta := \frac{J - 2}{J} \text{ satisfies } \eta^2 = -\frac{A_{\mathrm{cov}}}{B_\infty}, \quad J = \frac{2}{1 - \eta}. \tag{3.3}$$
We use the hexagon metric $G_- = \frac{2}{\sqrt{3}}\begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix}$ of [Pul26, §5.2], with short flags $0, 1, \infty$ (height $S_{H0}$) and long flags $-1, 2, 1/2$ (height $S_{H1}$). The group $S_3 = \langle v \mapsto 1 - v, v \mapsto 1/v \rangle$ preserves $J$, $F_{12}$ and $G_-$, permutes the short flags and the long flags transitively, and preserves valuations and first-order coefficients at every prime [Pul26, proof of Lemma 5.3].

**Lemma 3.1 (Properties of $F_{12}$).** *In the setting above:*

1. *$4 (v^2 - v + 1)^6 - 27 Q_5(v)^2 = H_6(v)^2$ with $H_6(v) = (v^2 - 4v + 1)(v^2 + 2v - 2)(2v^2 - 2v - 1)$. The map $F_{12}$ has ramification $(2^6)$ over $0$ (at the six flags), $(2^6)$ over $1$ (at the roots of $H_6$) and $(6^2)$ over $\infty$ (at the roots of $v^2 - v + 1$), and $\operatorname{Res}(27 Q_5^2,\, 4 (v^2 - v + 1)^6) = 2^{20} \cdot 3^{72}$.*
2. *For real $v$, $J(v) \ge 1$, hence $F_{12}(v) = 1 - \bigl((J(v) - 2)/J(v)\bigr)^2 \in [0, 1]$. So for $\beta \in (-\infty, 1) \mathbin{\backslash} \{0\}$, i.e. $1/\beta \notin [0, 1]$, all $12$ roots of (3.2) are non-real, hence not in $\mathbb{P}^1(\mathbb{Q})$.*
3. *(Archimedean term.) The mean height of the fibre is $\overline{h_{G_-}([1 : v])} = \frac{1}{12}\log|B_0| + R_{\mathrm{arch}}(\beta) - \delta_2 \log 2 - \delta_3 \log 3$, with $\delta_p = v_p(\operatorname{cont}\mathcal{F})/12$ and certified bounds $R_{\mathrm{arch}}(\beta) \le 0.626962$ on $[0, 1]$, $\le 0.5920$ on $[0, 1/2]$, $\le 0.519959$ on $[0, 1/12]$, and, on $(-\infty, 0)$, $R_{\mathrm{arch}}$ increasing in $|\beta|$ with $R_{\mathrm{arch}}(-1/12) \le 0.513636$, $R_{\mathrm{arch}}(-1/2) \le 0.599104$, $R_{\mathrm{arch}}(-1) \le 0.642502$, $R_{\mathrm{arch}}(-2) \le 0.690938$, $R_{\mathrm{arch}}(-12) \le 0.830552$.*
4. *(Local terms.) Suppose $A_{\mathrm{cov}}$ is $2$-full and $B_0$, $B_\infty$ are $5$-full. Write $m = v_p(\cdot)$ of the term divisible by $p$, and let $(c, d)$ denote contact and first-order bound as in [Pul26, §2.2] (contact $c$ with a rational flag, $\mathrm{v}(\partial s) \ge d$), and $\ell$ an off-flag loss ($\mathrm{v}(\partial v) \ge -\ell$ at points not near a flag).*
   - *$p \ge 5$: if $p \mid B_0$, all $12$ roots lie near the six flags, two at each, with $(c, d) = (m/2, m/2 - 1)$; if $p \mid A_{\mathrm{cov}}$ or $p \mid B_\infty$ with $m \ge 6$, there is no off-flag loss; if $p \mid B_\infty$ with $m = 5$, $\mathrm{v}(\partial v) \ge -1/6$.*
   - *$p = 2$: if $2 \mid A_{\mathrm{cov}}$: $\delta_2 = 0$, $\ell = 1$. If $2 \mid B_\infty$: $\delta_2 = 1/6$, $\ell = \max(0, (14 - m)/6)$. If $2 \mid B_0$: $\delta_2 = 0$ and all $12$ roots lie near the flags with $c = m/2$, $d = c - 1$ for even $m$ and $d = c - 2$ for odd $m$.*
   - *$p = 3$: if $3 \mid A_{\mathrm{cov}}$ or $3 \nmid A_{\mathrm{cov}} B_0 B_\infty$: $\delta_3 = 0$, $\ell = 1/2$. If $3 \mid B_\infty$: $\delta_3 = 0$, $\ell = 2/3$ for $m = 5$ and $\ell = 1/2$ for $m \ge 6$. If $3 \mid B_0$: $\delta_3 = 1/4$, the six roots near short flags have $(c, d) = ((m - 3)/2, (m - 5)/2)$ and the six near long flags have $(c, d) = ((m - 1)/2, (m - 3)/2)$.*

*Proof.* (1) The identity, the factorization of $H_6$ and the resultant are exact polynomial computations (SymPy, Step 2 of the certifier; repeated independently in `verify_covers_ext.py` and in `stress.py`). The ramification follows from (3.1): $Q_5$ has the five simple roots $0, 1, -1, 2, 1/2$ and $\deg Q_5^2 = 10 < 12$, so $\infty$ is a double zero of $F_{12}$; $H_6$ has six simple roots; $v^2 - v + 1$ has two roots, each of multiplicity $6$ in the denominator.

(2) Write $v^2 - v + 1 = (v - \tfrac{1}{2})^2 + \tfrac{3}{4}$ and $v^2 (v - 1)^2 = ((v - \tfrac{1}{2})^2 - \tfrac{1}{4})^2$. With $X = (v - \frac{1}{2})^2 \ge 0$, $J \ge 1$ is $4(X + \frac{3}{4})^3 \ge 27 (X - \frac{1}{4})^2$, which holds because $4(X + \frac34)^3 - 27(X - \frac14)^2 = X(2X - \frac{9}{2})^2 \ge 0$ (an exact identity, checked in `stress.py`). Then $F_{12} = 4(J - 1)/J^2 = 1 - ((J - 2)/J)^2 \in [0, 1]$.

(3) $\mathcal{F}$ factors over $\mathbb{Q}(J_\pm)$ as $\prod_{\pm} \bigl(4 (v^2 - v + 1)^3 - 27 J_\pm v^2 (v - 1)^2\bigr)$ up to the constant $B_0$, so by Gauss's lemma and the product formula the mean height is as stated with $R_{\mathrm{arch}}(\beta)$ the average of $\frac{1}{2}\log\|(1, v)\|_{G_-}^2$ over the roots, corrected by the leading coefficients. For $\beta \in [0, 1]$, $J_- = \overline{J_+}$ and the bound is certified by the interval Rouché method of [Pul26, Lemma 5.2] applied to the sextic $4(v^2 - v + 1)^3 - 27 J v^2 (v - 1)^2$ ($152$ subintervals). For $\beta < 0$, $J_+ \in (0, 1)$ and $J_- < 0$ are real; with $t = v(v - 1)$ each sextic becomes the cubic $4(t + 1)^3 = 27 J t^2$ in $t$, whose real root $t_1 < -1/4$ and the Vieta relation for the other two roots give the closed form
$$S_D(J) = \frac{1}{6}\log\!\left(\frac{(1 - 2 t_1)^3}{3\sqrt{3}\, t_1^2}\right), \qquad \frac{dS_D}{dt_1} = \frac{-2(1 + t_1)}{6\, t_1 (1 - 2 t_1)},$$
which is monotone on the relevant range; the listed values are certified by interval bisection on $t_1$ (Step 2 of the certifier; recomputed independently from the twelve roots in `verify_covers_ext.py`).

(4) We use the tower (3.3): $\eta \mapsto J = 2/(1 - \eta) \mapsto v$, where $v$ is a root of the sextic $4 N(v) = 27 J D(v)$ with $N = (v^2 - v + 1)^3$, $D = v^2 (v - 1)^2$. Throughout, $\partial$ is the first-order operator of [P4, §2] and we use the rules of [P1, Lemma 4.1] as in [Pul26]: for an integral equation $f(s, a_1, \ldots) = 0$, $f_s \partial s + \sum f_{a_i} \partial a_i \in \mathcal{O}$; $\partial \log n \equiv v_p(n)/p \pmod{\mathcal{O}}$ for $n \in \mathbb{Z}$, so $\mathrm{v}(\partial \log n) \ge -1$; $\partial$ kills roots of unity of order prime to $p$.

*$p \ge 5$.* All ramification indices of $F_{12}$ ($2$ and $6$) are prime to $p$, and the bad primes are $2, 3$ by (1). If $p \mid B_0$, then $1/\beta \equiv 0$ and the roots approach the zeros of $Q_5$ and $\infty$, each with ramification $2$, so $\mathrm{v}(s) = m/2$ in a tame extension and $2\,\partial \log s \equiv \partial\log B_0 \pmod{\mathcal{O}}$ gives $d = c - 1$. If $p \mid A_{\mathrm{cov}}$ (resp. $p \mid B_\infty$), the roots approach the irrational roots of $H_6$ (resp. of $v^2 - v + 1$) with local coordinate of valuation $m/2 \ge 1$ (resp. $m/6$), and $\mathrm{v}(\partial s) \ge \mathrm{v}(s) - 1$, which is $\ge 0$ when $m/2 \ge 1$ or $m/6 \ge 1$, and is $-1/6$ when $m = 5$ at $B_\infty$.

*$p = 2$.* Reducing (3.2) mod $2$: if $2 \nmid B_0 B_\infty$ then $\mathcal{F} \equiv Q_5^2 \equiv v^4 (v + 1)^4 \not\equiv 0$, and if $2 \mid B_0$, $\mathcal{F} \equiv B_\infty Q_5^2 \not\equiv 0$; if $2 \mid B_\infty$, $4 \mid \mathcal{F}$ exactly ($4 B_0 N^2$ has content $4$ and $2^m \mid B_\infty$). This gives the stated $\delta_2$.

- $2 \mid A_{\mathrm{cov}}$. Then $\eta^2 = -A_{\mathrm{cov}}/B_\infty$ has $\mathrm{v}(\eta) = m/2 \ge 1$ and $2\,\partial\log\eta \equiv m/2$, so $\mathrm{v}(\partial\eta) \ge m/2 - 2 \ge -1/2$ for $m \ge 3$ and $\ge 0$ for $m = 2$. Put $J' = J/2 = 1/(1 - \eta)$, a unit with $\mathrm{v}(\partial J') \ge -1/2$. The sextic is $f(v) = 2 N(v) - 27 J' D(v) = 0$, which reduces to $D \equiv v^2 (v + 1)^2 \pmod 2$: the roots lie at distance $2^{-1/2}$ from the flags $0, 1, \infty$. At a root near $0$, $\mathrm{v}(f_v) = \mathrm{v}(2 N'(v)) = 1$ (since $N'(0) = -3$ and the other terms of $f_v$ have valuation $\ge 3/2$), $\mathrm{v}(f_{J'} \partial J') \ge 1 - 1/2$ and $\mathrm{v}(N\,\partial 2) = 0$. Hence $\mathrm{v}(\partial v) \ge -1$, i.e. $\ell = 1$.
- $2 \mid B_\infty$, $m \ge 5$. Then $N^2 = 27 B_\infty Q_5^2/(4 B_0)$ has valuation $m - 2$, so the roots approach the primitive sixth roots of unity $\zeta, \bar\zeta$, which lie in the unramified extension; with $s = v - \zeta$, $s^6 (v - \bar\zeta)^6 \cdot 4 B_0 = 27 B_\infty Q_5(v)^2$, where $v - \bar\zeta$ and all factors of $Q_5(\zeta)$ are $2$-adic units. So $\mathrm{v}(s) = (m - 2)/6$. Taking $\partial\log$, the coefficient of $\partial\log s$ is $6 + O(s)$, of valuation $1$, and the right side is $\partial\log B_\infty - \partial\log 4 \equiv (m - 2)/2 \pmod{\mathcal{O}}$. Hence $\mathrm{v}(\partial\log s) \ge -2$ and $\mathrm{v}(\partial v) = \mathrm{v}(\partial s) \ge (m - 2)/6 - 2 = (m - 14)/6$.
- $2 \mid B_0$. Then $Q_5^2 = 4 B_0 N^2/(27 B_\infty)$ has valuation $m + 2$. The six flags reduce mod $2$ in pairs ($0 \equiv 2$, $1 \equiv -1$, $1/2 \equiv \infty$); near $0$, $Q_5 = v(v - 2)\cdot W(v)$ with $W$ a unit, so $v(v - 2)$ has valuation $(m + 2)/2$, and since $\mathrm{v}(v - 2) = 1$ at roots near $0$, $c = \mathrm{v}(v) = m/2$; the Newton polygon of $v^2(v-2)^2 W^2 - \varepsilon$ ($\mathrm{v}(\varepsilon) = m + 2$) has a segment of slope $-m/2$ of length $2$ (two roots with $\mathrm{v}(v) = m/2$) and one of slope $-1$ of length $2$ (the two roots near $2$, with $\mathrm{v}(v - 2) = m/2$ by the same computation centred at $2$); $S_3$ maps the pair $\{0, 2\}$ to $\{1, -1\}$ and to $\{\infty, 1/2\}$. Taking $\partial\log$: $2\,\partial\log v\,(1 + O(2^{m/2 - 1})) \equiv \partial\log(4 B_0) - 2\,\partial\log(v - 2)|_{\partial v = 0} \equiv (m + 2)/2 + 2\,\partial 2/(v - 2) \pmod{\mathcal{O}}$, and $\mathrm{v}(2\,\partial 2/(v - 2)) = 0$. So $\mathrm{v}(\partial\log v) \ge -1$ for even $m$ and $\ge -2$ for odd $m$.

*$p = 3$.* Reducing (3.2) mod $3$ gives $\mathcal{F} \equiv B_0 N^2 \not\equiv 0$ unless $3 \mid B_0$, in which case $3^3 \parallel \operatorname{cont}\mathcal{F}$ ($Q_5$ is primitive), so $\delta_3 = 1/4$, and $\delta_3 = 0$ otherwise. The sextic $4N = 27 J D$ is the Step 1 equation of [Pul26, Lemma 5.3(3)] with $Y/C$ replaced by $J$. The proof of Cases 3A–3B there uses only that the right side is a $3$-adic unit $\not\equiv 1$ with $\partial$ integral; precisely: writing $v^2 - v + 1 = 3\alpha$ and $u = 2v - 1$, $4\alpha^3 = (3\alpha - 1)^2 J$ and $u^2 = 3(4\alpha - 1)$; if $J$ is a unit with $J \not\equiv 1$ (mod the maximal ideal) and $\mathrm{v}(\partial J) \ge 0$, then $\alpha$ is a unit with $\alpha \not\equiv 1$ (the residue field has bijective cubing), the coefficient $6(2\alpha^2 - 3\alpha J + J)$ of $\partial\alpha$ has valuation exactly $1$, so $\mathrm{v}(\partial\alpha) \ge -1$, $U = 4\alpha - 1$ is a unit, $\mathrm{v}(u) = 1/2$ and $\mathrm{v}(\partial u) \ge -1/2$, hence $\mathrm{v}(\partial v) \ge -1/2$.

- $3 \mid A_{\mathrm{cov}}$: $\mathrm{v}(\eta) = m/2 \ge 1$, $J \equiv 2$, $\mathrm{v}(\partial\eta) \ge m/2 - 1 \ge 0$, so $\mathrm{v}(\partial J) \ge 0$ and $\ell = 1/2$.
- $3 \nmid A_{\mathrm{cov}} B_0 B_\infty$: from $B_0 = A_{\mathrm{cov}} + B_\infty \not\equiv 0$ we get $-A_{\mathrm{cov}}/B_\infty \not\equiv 1$, hence $\eta^2 \equiv -1$ and $\eta \in \mathbb{F}_9 \mathbin{\backslash} \mathbb{F}_3$ modulo the maximal ideal; then $1 - \eta$ is a unit, $J = 2/(1 - \eta) \not\equiv 1$ (this would need $\eta \equiv -1$), and $\partial\eta, \partial J \in \mathcal{O}$. So $\ell = 1/2$.
- $3 \mid B_\infty$, $m \ge 5$: $\mathrm{v}(\eta) = -m/2$, so $\mathrm{v}(J) = m/2$ and $N = 27 J D/4$ has valuation $3 + m/2$; the roots approach $\zeta = \zeta_6$ or $\bar\zeta$ in $\mathbb{Q}_3(\sqrt{-3})$, where $\mathrm{v}(\zeta - \bar\zeta) = 1/2$ and $D(\zeta)$ is a unit, so $s = v - \zeta$ has $3\,\mathrm{v}(s) + 3/2 = 3 + m/2$, i.e. $\mathrm{v}(s) = 1/2 + m/6$. From $\zeta^2 - \zeta + 1 = 0$, $(2\zeta - 1)\partial\zeta \in \mathcal{O}$ and $\mathrm{v}(\partial\zeta) \ge -1/2$. Taking $\partial\log$ of $s^6 (v - \bar\zeta)^6 \cdot 4 B_0 = 27 B_\infty Q_5(v)^2$: the coefficient of $\partial\log s$ is $6 + 6s/(v - \bar\zeta) - 2s\,X(v)$ with $X = \frac{1}{v+1} + \frac{1}{v-2} + \frac{2}{2v-1} + \frac{1}{v} + \frac{1}{v-1}$; since $\frac{1}{\zeta+1} + \frac{1}{\zeta-2} + \frac{2}{2\zeta-1} = -\sqrt{-3}$, and each term of $X$ changes by an element of valuation $\ge \mathrm{v}(s) - 1 \ge 1/3$ between $\zeta$ and $v$, $X(v)$ is integral and $\mathrm{v}(s X(v)) \ge \mathrm{v}(s) = 1/2 + m/6 > 1$, so the coefficient has valuation exactly $1$; $\partial\log B_\infty \equiv m/3$; $\partial\log 27 \in \mathcal{O}$; the factors $v + 1$, $v - 2$, $2v - 1$ of $Q_5$ have valuation $1/2$ at $\zeta$, so their $\partial\log$ have valuation $\ge -1$; $\partial\log(v - \bar\zeta)^6 \in \mathcal{O}$. Hence $\mathrm{v}(\partial\log s) \ge -2$, $\mathrm{v}(\partial s) \ge m/6 - 3/2$, and $\mathrm{v}(\partial v) \ge \min(m/6 - 3/2, -1/2)$: $-2/3$ for $m = 5$ and $-1/2$ for $m \ge 6$.
- $3 \mid B_0$: one of $J_\pm$ tends to $\infty$ and the other to $1$, so six roots approach the short flags and six the long flags. Near $v = 0$: $27 B_\infty v^2 (Q_5/v)^2 = 4 B_0 N^2$ with $Q_5/v$ and $N$ units, so $c = (m - 3)/2$, and $2\,\partial\log v \equiv \partial\log B_0 - \partial\log 27 \equiv m/3 - 1$, so $d = c - 1$. Near $v = -1$, put $t = v + 1$: $Q_5/t$ at $t = 0$ is $18$ (valuation $2$) and $N(-1) = 27$, so $3 + 4 + 2\,\mathrm{v}(t) = m + 6$ and $c = (m - 1)/2$ (for $m \ge 5$ this exceeds $\mathrm{v}(3) = 1$, so the roots separate from the flags $2$ and $1/2$). Taking $\partial\log$, the factors $t - 3$ and $2t - 3$ of $Q_5$ contribute $\partial\log(t - 3) \equiv -\partial 3/(t - 3) \equiv 1/3$ and likewise $1/3$, modulo terms with $\partial t$ multiplied by $t/3$ (valuation $c - 1 > 0$), and $\partial\log N^2 \in \mathcal{O}$; so $2\,\partial\log t \equiv m/3 - 4/3 \pmod{\mathcal{O}}$ and $\mathrm{v}(\partial\log t) \ge -1$, i.e. $d = c - 1$. $\square$

The local cases (4) are proved here on paper only; the programs check the numbers they produce, not the case analysis.

## 3.2 Height bounds: proof of Theorem E(1)

*Proof of Theorem E(1).* Let $A + B + C = 0$ be primitive with $A$ $2$-full, $B$ $5$-full, $C$ $k$-full ($k \ge 6$). Fix $b_{\max} \in (0, 1]$: $b_{\max} = 1$ for $k \ge 11$, $1/2$ for $k \ge 9$, $1/12$ for $k \ge 6$. The largest term determines the signs: if $|T| = M$ for one term $T$, the other two have the sign opposite to $T$. We use five cases; in each, $F_{12}$ is applied with $A_{\mathrm{cov}} = -A$ (so $A_{\mathrm{cov}}$ is $2$-full) in one of two modes:
**Mode 2A**: $B_0 = B$, $B_\infty = -C$ (gains at the $5$-full term; no loss at $p \ge 5$ since $k \ge 6$);
**Mode 2B**: $B_0 = C$, $B_\infty = -B$ (gains at the $k$-full term; at primes $p \ge 5$ with $v_p(B) = 5$ an off-flag loss of at most $\frac{1}{30}\,\mu(\{a = 2\})/R(a)$ per unit of $v_p(B)\log p$, from Lemma 3.1(4)).

- **Case I** ($|B| = M$): Mode 2A, $\beta = -C/B \in (-1, 1) \mathbin{\backslash} \{0\}$.
- **Case IIa** ($|A| = M$, $|B| \ge b_{\max}|C|$): Mode 2A, $\beta = -|C|/|B| \in [-1/b_{\max}, 0)$, and $\log M = \log|B| + \log(1 + |\beta|)$.
- **Case IIb** ($|A| = M$, $|B| < b_{\max}|C|$): Mode 2B, $\beta = -|B|/|C| \in (-b_{\max}, 0)$, and $\log M = \log|C| + \log(1 + |\beta|)$.
- **Case IIIa** ($|C| = M$, $|B| < b_{\max} M$): Mode 2B, $\beta = |B|/|C| \in (0, b_{\max})$.
- **Case IIIb** ($|C| = M$, $|B| \ge b_{\max} M$; empty if $b_{\max} = 1$): the cover $D_2$ of [Pul26, Lemma 4.1] with its $B$-slot taken by $C$ ($k$-full, flag height $0$, $|C| = M$) and its $C$-slot taken by $B$ ($5$-full, flag height $\frac12\log 2$, $\log|B| \ge H - \log(1/b_{\max})$). The proof of [Pul26, Lemma 4.1] applies with $j_{\min}$ replaced by $k$ in the $B$-slot and by $5$ in the $C$-slot: the only places where $j_{\min} \ge 6$ is used are the inequalities $\mathrm{v}(2v^2) > 0$ and $\mathrm{v}((s/2)\,\partial\log 2) > 0$ in its Cases (ii)–(iii), which hold for $m \ge 5$ (in Case (ii), $\mathrm{v}(2v^2) = m - 1 \ge 4$; in Case (iii), $m/2 - 2 \ge 1/2$). The conclusion becomes $\Delta H \le \frac12\log 2 + \Phi + \lambda_2 \log 2 + G_C \log(1/b_{\max})$ with $\Delta = G_B(k) + G_C(5) - \frac14$.

In Cases I–IIIa, [Pul26, (2.2)] with Lemma 3.1 gives, for the $B_0$-term with gain rate $G_{12}$ per unit of $v_p(B_0)\log p$ (with $G_{12} > 1/12$, as certified),
$$\Bigl(G_{12} - \tfrac{1}{12}\Bigr)\log|B_0| \le R_{\mathrm{arch}}(\beta) + \Phi(a) + \lambda_2 \log 2 + \lambda_3 \log 3 \;(+\ \text{the Mode 2B loss}),$$
where $\lambda_2, \lambda_3$ are the maxima over all cases of Lemma 3.1(4) (checked for each $m$ up to a threshold and by the slope of [Pul26, Lemma 2.1(3)] beyond it). Converting $\log|B_0|$ to $H$ as indicated in each case and taking the maximum over the cases, the certifier (Step 2; key `Target_2_25k`) obtains the bounds of Table 2 in $35$-digit interval arithmetic. The profiles are three-segment step functions with values $1, 2, 1$, listed with their weights in `certified_ext.json`. The independent verifier recomputes all four regimes. $\square$

```{=latex}
\needspace{14\baselineskip}
```

**Table 2.** Certified bounds for primitive $(2, 5, k)$-full sums (`certified_ext.json`, key `Target_2_25k`; $H$ in bits). The final bound is the maximum of the three columns.

| Regime | $b_{\max}$ | $D_2$ (Case IIIb) | $F_{12}$ Mode 2A | $F_{12}$ Mode 2B | $M < 2^{H}$ |
|---|---:|---:|---:|---:|---:|
| $k \ge 11$ | $1$ | — | $88.3105$ | $76.1746$ | $88.311$ |
| $k \ge 9$ | $1/2$ | $29.4890$ | $96.2075$ | $85.4791$ | $96.208$ |
| $k \ge 7$ | $1/12$ | $85.9467$ | $119.3995$ | $124.9524$ | $124.953$ |
| $k \ge 6$ | $1/12$ | $294.0897$ | $119.3995$ | $377.7651$ | $377.766$ |

## 3.3 Search and proof of Theorem E(2)

*Proof of Theorem E(2).* Let $x, y, z$ be pairwise coprime positive integers satisfying one of $x^2 + y^5 = z^k$, $x^2 + z^k = y^5$, $y^5 + z^k = x^2$ with $k \ge 7$. These give a primitive sum with a $2$-full, a $5$-full and a $k$-full term, so Theorem E(1) applies to $M = \max(x^2, y^5, z^k)$.

If $z = 1$, the first equation has no solution and the other two do not involve $k$; they are $x^2 + 1 = y^5$ and $y^5 + 1 = x^2$ with $M < 2^{125}$ and are covered by the search `single 7 125` below. If $z \ge 2$ and $k \ge 89$, then $z^k \ge 2^{89} > 2^{88.311}$, a contradiction; so $7 \le k \le 88$. The program `extensions/ext2_25k/fc_25k_sieve.cpp` enumerates, for each $k$ and each $z \ge 1$ and $y \ge 1$ with all terms below $2^H$, the three arrangements and tests the remaining term for being a square, with exact $128$-bit arithmetic (and $256$-bit where a product could exceed $2^{128}$) and residue sieves whose conditions are all necessary. Four runs cover all cases: `sweep 11 0 89` ($11 \le k \le 88$, $H = 89$), `sweep 9 10 97` ($k \in \{9, 10\}$, $H = 97$), `single 8 125` and `single 7 125`. Together they cover $18{,}978{,}500{,}577{,}626$ pairs $(y, z)$ and find no primitive solution (Table 3). $\square$

The self-test of `fc_25k_sieve` recovers $7^2 + 2^5 = 3^4$, $3^5 + 11^4 = 122^2$, the non-primitive $38^2 + 41^2 = 5^5$ (which must be rejected by the coprimality test) and $1 + 2^3 = 3^2$, and `crosscheck_25k.py` compares it with a brute-force Python search on small ranges in all three arrangements.

## 3.4 Proof of Corollary E.1

*Proof.* By symmetry take $4 \le j \le k$; a solution of (1.1) has $\gcd$ conditions as there.

- $j = k = 4$: $x^2 \pm y^4 = \pm z^4$ have no positive coprime solutions (Fermat; see [DM97, Main Theorem, part 2] for $x^n + y^n = z^2$ and [BCDY15, Proposition 6]).
- $j = 4$, $k \ge 5$: $x^2 + y^4 = z^k$ has none [BEN10, Theorem 1]. The other two arrangements are $y^4 \pm z^k = x^2$. If $4 \mid k$, put $w = z^{k/4}$: they become $y^4 \pm w^4 = x^2$, which have no solution in positive coprime integers (Fermat; [BCDY15, Proposition 6]). Otherwise write $z^k = Z^n$ with $n = k$ if $k$ is odd and $(Z, n) = (z^2, k/2)$ if $k \equiv 2 \pmod 4$, so $n$ is odd; for $n \ge 5$ the signed equation $a^2 + b^n = c^4$ of [BCDY15, Table 1], row $(2, n, 4)$, $n \ge 4$, covers both arrangements, and its only primitive solutions have $n = 5$ and $|b| \in \{2, 3\}$, giving $2^5 + 7^2 = 3^4$ and $3^5 + 11^4 = 122^2$; since $2$ and $3$ are not squares, these occur only for $k = 5$, not for $k = 10$ (for $k = 5$ see also [Bru03, Theorem 1.2] (statement read in Bruin's thesis, Theorems 1.3.4–1.3.5); for prime $k \ge 7$, [BS04, Theorems 1.1–1.2]). The remaining case $n = 3$, i.e. $k = 6$, has no solution [Bru99] (Bruin's thesis, Theorem 1.3.1).
- $j = k = 5$: $y^5 \pm z^5 = x^2$ has no positive coprime solution [DM97, Main Theorem, part 2].
- $j = 5$, $k = 6$: none, by [BC12, Theorem 1] ($x^2 + z^6 = y^5$) and [BCDY15, Theorem 1].
- $j = 5$, $k \ge 7$: none, by Theorem E(2).
- $j, k \ge 6$: none, by [Pul26, Theorem B(2)]. $\square$

---

# 4. Theorem F: one $2$-full and two $7$-full terms

*Proof of Theorem F.* Let $A + B = C$ be a primitive sum of positive integers with one term $2$-full and the other two $7$-full. By [Pul26, Theorem B(1)] (the case $j_{\min} = 7$), $\max(A, B, C) < 2^{94.940} < 2^{95}$. Let $F_7$ be the set of $7$-full integers below $2^{95}$; $|F_7| = 358{,}436$ (computed by the program and independently in `crosscheck_full.py`). A solution has two terms $u, w \in F_7$ with $\gcd(u, w) = 1$ such that $u + w$ or $|u - w|$ is $2$-full. Every $2$-full integer $N < 2^{95}$ is uniquely $N = a^2 b^3$ with $b$ squarefree. Since $310000^2 \cdot 750000^3 > 2^{95}$, either $b \le 750000$ or $a \le 310000$. The program `extensions/ext4b_full_sums/full_2_r_r.cpp` exhausts both possibilities in exact $128$-bit arithmetic: for each squarefree $b \le 750000$ (resp. each $a \le 310000$) it finds all coprime pairs in $F_7$ with $b^3$ (resp. $a^2$) dividing the sum or difference by a depth-first search over residues (Montgomery arithmetic), and checks each candidate for being $2$-full; small $b \le 8$ and $a \le 20$ are handled by direct scans. It covers all $64{,}238{,}003{,}830$ unordered pairs implicitly and finds no primitive solution in any arrangement (Table 3). $\square$

The self-test of `full_2_r_r` recovers $8 + 1323 = 1331$ ($2^3 + 3^3 \cdot 7^2 = 11^3$) with $r = 3$, and `crosscheck_full.py` compares it with brute force for $r = 3, 4, 5, 6$ on small heights (32, 4, 0, 0 primitive hits) and checks that a cutoff violating $a_0^2 b_0^3 > 2^H$ is rejected.

---

# 5. Computations and reproducibility

All programs are in the archive. The root script `extensions/replay.sh` rebuilds the four C++17 programs (with `-O3 -Wall -Wextra -Werror`, and with UBSan and ASan), runs their self-tests, runs the four Python cross-checks (each refuses `python -O`), reruns the interval certifier and checks that it reproduces `certified_ext.json` exactly, runs the two independent verifiers, and replays the search logs line by line (ignoring wall-clock times). `bash replay.sh quick` (11 to 13 minutes on 18 cores) replays the Theorem E searches in full and the Theorem D search for $z \le 2000$; `bash replay.sh full` also replays Theorem D for $2001 \le z \le 5055$, the Theorem F search, and the independent Theorem D search at $z = 3000, 5053$ (about 80 more minutes). `extensions/verify_ext/stress.py` recomputes the key identities and counts independently and checks that mutations of the inputs and of the Theorem D search code are detected; `extensions/ext1_k11/indep_k11.py` is the independent search described in §2.2.

**Table 3.** Exact searches (Apple M5 Max, 16–18 threads; logs in the archive). "Pairs" is the number of pairs $(y, z)$ in the searched range, recomputed independently; it is the size of the range, not by itself evidence that the sieve examined each pair (see §2.2).

```{=latex}
\begingroup\scriptsize
```

| Result | Bound used | Command | Pairs $(y, z)$ or nodes | Time | Solutions |
|------|------|-------|--------|---:|---:|
| Thm D | $z \le 5053$ | `k11_sieve scan 11`, $z \le 5055$ | $4.123 \cdot 10^{16}$ (exact count in §2.2) | $3232.2$ s | $0$ |
| Thm E, $11 \le k \le 88$ | $M < 2^{88.311}$ | `sweep 11 0 89` | $481{,}920{,}930$ | $0.02$ s | $0$ |
| Thm E, $k \in \{9, 10\}$ | $M < 2^{96.208}$ | `sweep 9 10 97` | $3{,}525{,}703{,}938$ | $0.03$ s | $0$ |
| Thm E, $k = 8$ | $M < 2^{124.953}$ | `single 8 125` | $3{,}335{,}727{,}691{,}260$ | $5.7$ s | $0$ |
| Thm E, $k = 7$ | $M < 2^{124.953}$ | `single 7 125` | $15{,}638{,}765{,}261{,}498$ | $22.2$ s | $0$ |
| Thm F | $M < 2^{94.940}$ | `search 7 95` (\*) | $8.13 \cdot 10^{10}$ nodes | $924.0$ s | $0$ |

```{=latex}
\endgroup
```

The Theorem E rows are runs of `fc_25k_sieve`. (\*) Full arguments: `full_2_r_r search 7 95 310000 750000 20 8`, i.e. $a \le 310000$, $b \le 750000$, direct scans for $a \le 20$ and $b \le 8$.

**What is checked and what is not.** The programs check the polynomial identities, the interval inequalities that give each height bound, the numerical values of the local losses for every valuation up to the stated thresholds, and the exhaustive searches. They do not check the case analyses of Lemma 3.1(4) and [Pul26, Lemma 5.3], which are proved on paper, nor the cited statements of [P4] and [P1], which are hypotheses. Nothing is formalized in a proof assistant. The full Theorem D search ($z \le 5055$, about 54 minutes) and the Theorem F search were run once to produce the archived logs, and a second time on 16 December 2026 with an earlier version of `replay.sh` whose C++ sources are byte-identical to the archived ones (the differences are section labels, the independent-search steps and wording in the verifier output); every chunk line and the Theorem F lines were reproduced (`extensions/replay_full_2026-12-16.log`, with a note at its top). The quicker checks were replayed from a fresh unzip of the archive (`logs/`).

---

# 6. Scope and limits

1. All results assume Hypothesis (H), which consists of statements of two OpenAI preprints that have not been peer reviewed. If any of them fails, the height bounds must be re-established; the covers, local analyses, interval certificates and searches here do not depend on them otherwise.
2. Corollaries D.1 and E.1 also use [Pul26, Theorems B and C], which assume the same hypothesis, and published results for the remaining exponents.
3. Not covered by (H) here: $x^2 - y^3 = z^{11}$ with $y^3 \le z^{11}$ (Theorem D(1) bounds it by $z \le 5785$, not searched; it follows from [FNS20] assuming [ERH26]); the arrangements of $\{2, 3, k\}$ with $y^3 > z^k$ for $k \ge 7$; and sums of one $2$-full and two $6$-full numbers below $2^{98}$, for which [Pul26, Theorem B(1)] gives the bound but no search has been run.
4. For the minus-sign equations $x^2 - 2 = z^k$ and $x^2 - 3 = z^k$, which the same cover also bounds, [Lom26] states unconditional complete solutions: for $x^2 - 2 = z^p$ with every odd prime $p$, and (in its abstract) for the analogous equation with $3$ in place of $2$. We therefore do not include our conditional version.

# 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. The hypotheses [P1] and [P4] are themselves AI-generated preprints that have not been peer reviewed.

# 8. References

ArXiv identifiers (with the versions read) and DOIs were checked against arXiv, Crossref and DataCite metadata. Works not read directly are marked [not read].

- **[BC12]** M. A. Bennett and I. Chen, *Multi-Frey $\mathbb{Q}$-curves and the Diophantine equation $a^2 + b^6 = c^n$*, Algebra Number Theory **6** (2012), no. 4, 707–730. doi:10.2140/ant.2012.6.707. (Theorem 1.)
- **[BCDY15]** M. A. Bennett, I. Chen, S. R. Dahmen and S. Yazdani, *Generalized Fermat equations: a miscellany*, Int. J. Number Theory **11** (2015), no. 1, 1–28. doi:10.1142/S179304211530001X. (Theorem 1, Proposition 6, Table 1.)
- **[BEN10]** M. A. Bennett, J. S. Ellenberg and N. C. Ng, *The Diophantine equation $A^4 + 2^\delta B^2 = C^n$*, Int. J. Number Theory **6** (2010), no. 2, 311–338. doi:10.1142/S1793042110002971. (Theorem 1.)
- **[Bro12]** D. Brown, *Primitive integral solutions to $x^2 + y^3 = z^{10}$*, Int. Math. Res. Not. IMRN **2012** (2012), no. 2, 423–436; arXiv:0911.2932v3. doi:10.1093/imrn/rnr022. (Theorem 1.1.)
- **[Bru99]** N. Bruin, *The Diophantine equations $x^2 \pm y^4 = \pm z^6$ and $x^2 + y^8 = z^3$*, Compos. Math. **118** (1999), no. 3, 305–321. doi:10.1023/A:1001529706709. [journal not read; statement via Bruin's thesis, Leiden 1999, Theorem 1.3.1]
- **[Bru03]** N. Bruin, *Chabauty methods using elliptic curves*, J. Reine Angew. Math. **562** (2003), 27–49. doi:10.1515/crll.2003.076. [journal not read; the statements used are read in Bruin's thesis, Leiden 1999, Theorems 1.3.3–1.3.5, and the journal theorem numbers 1.2, 1.3 are as cited in the literature]
- **[Bru05]** N. Bruin, *The primitive solutions to $x^3 + y^9 = z^2$*, J. Number Theory **111** (2005), no. 1, 179–189; arXiv:math/0311002v1. doi:10.1016/j.jnt.2004.11.008. (Theorem 1.1.)
- **[BS04]** M. A. Bennett and C. M. Skinner, *Ternary Diophantine equations via Galois representations and modular forms*, Canad. J. Math. **56** (2004), no. 1, 23–54. doi:10.4153/CJM-2004-002-2. (Theorems 1.1–1.2; cited only as "see also", the statement used being [BCDY15, Table 1].)
- **[BV26]** T. Browning and M. Verzobio, preprint on primitive sums of three squarefull ($2$-full) and higher-full integers, arXiv:2608.24512v1 (2026). (Theorem 1.)
- **[DM97]** H. Darmon and L. Merel, *Winding quotients and some variants of Fermat's Last Theorem*, J. Reine Angew. Math. **490** (1997), 81–100. doi:10.1515/crll.1997.490.81. (Main Theorem, part 2.)
- **[ERH26]** OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, preprint, 11 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf>. [not checked; cited for its main claim only]
- **[FMSR25]** N. Freitas, D. Mocanu and I. Sánchez-Rodríguez, *Revisiting the equation $x^2 + y^3 = z^p$*, arXiv:2512.10781v1 (2025).
- **[FNS20]** N. Freitas, B. Naskręcki and M. Stoll, *The generalized Fermat equation with exponents $2, 3, n$*, Compos. Math. **156** (2020), no. 1, 77–113; arXiv:1703.05058v3. doi:10.1112/S0010437X19007693. (Theorem 1.4, conditional on GRH.)
- **[FS25]** N. Freitas and M. Stoll, *The generalized Fermat equation $x^2 + y^3 = z^{25}$*, arXiv:2506.10667v1 (2025).
- **[Jas26a]** M. Jaswal, *New exponents for the generalized Fermat equation $x^2 + y^3 = z^n$*, Zenodo, doi:10.5281/zenodo.23088579 (2026) [unrefereed; record description read].
- **[Jas26b]** M. Jaswal, *The generalized Fermat equation $x^2 + y^5 = z^7$*, Zenodo, doi:10.5281/zenodo.22983879 (2026) [unrefereed; record description read].
- **[Jas26c]** M. Jaswal, *The generalized Fermat equation $x^2 + y^5 = z^9$*, Zenodo, doi:10.5281/zenodo.23004660 (2026) [unrefereed; record description read].
- **[KP25]** E. Katz and K. Pratt, *On the Lebesgue–Nagell equation $x^2 - 2 = y^p$*, arXiv:2507.12397v3 (2025, revised 2026).
- **[Lom26]** D. Lombardo, *Interpolation determinants and the Lebesgue–Nagell equation $a^2 - D = b^p$*, arXiv:2609.23899v2 (submitted 20 September 2026, revised 14 December 2026). (Abstract: all solutions of $a^2 - 2 = b^p$ for odd primes $p$; $D = 3, 5$ also treated.)
- **[P1]** OpenAI, *Beal's conjecture and primes of order three*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf>. (Lemmas 3.1–3.3, 4.1, 4.2, 5.1–5.3, 6.3, 6.5, 7.2.)
- **[P4]** OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf>. (Theorems 2.1, 3.1, 3.3; Lemmas 2.2, 2.4.)
- **[PSS07]** B. Poonen, E. F. Schaefer and M. Stoll, *Twists of $X(7)$ and primitive solutions to $x^2 + y^3 = z^7$*, Duke Math. J. **137** (2007), no. 1, 103–158; arXiv:math/0508174v1. doi:10.1215/S0012-7094-07-13714-1. (Theorem 1.1.)
- **[Pul26]** A. R. Pullagurla, *No coprime positive solutions to $x^2 + y^j = z^k$ (any arrangement) for $j, k \ge 6$ or even $j \ge 6$, $k \ge 5$, or to $x^2 \pm y^3 = z^k$ with $y^3 \le z^k$ for $k \ge 13$, assuming two OpenAI preprints (computer-assisted)*, version 2, Zenodo, doi:10.5281/zenodo.25246359 (2026).
- **[RG25]** A. Ratcliffe and B. Grechuk, survey of the generalized Fermat equation, Expo. Math. **43** (2025), article 125688; arXiv:2412.11933v2. doi:10.1016/j.exmath.2025.125688. (§1.1.)
- **[Sik13]** S. Siksek, *Explicit Chabauty over number fields*, Algebra Number Theory **7** (2013), no. 4, 765–793; arXiv:1010.2603v2. doi:10.2140/ant.2013.7.765. (Theorem 1.)
- **[SS14]** S. Siksek and M. Stoll, *The generalised Fermat equation $x^2 + y^3 = z^{15}$*, Arch. Math. (Basel) **102** (2014), no. 5, 411–421; arXiv:1309.4421v2. doi:10.1007/s00013-014-0639-z. (Theorem 1.1.)
- **[Zho26]** Z.-P. Zhou, *Inter-universal Teichmüller theory and explicit Diophantine results over the rational numbers. II*, arXiv:2510.05448v2 (2026). (Abstract.)
