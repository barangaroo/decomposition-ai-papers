---
title: >-
  Fermat's equation has no nonzero solutions in $\mathbb{Q}(i)$ for $n \ge 3$, conditional on two unrefereed OpenAI preprints and their consequences (computer-assisted)
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '16 December 2026 · doi:10.5281/zenodo.25253511 · Preprint, not peer reviewed'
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

We prove, under a hypothesis (H\*) made of cited statements from two unrefereed OpenAI preprints of 14 December 2026 (one of which, [P1], itself claims a proof of Beal's conjecture), together with consequences of them derived in our earlier unrefereed record [Pul26], that Fermat's equation $x^n + y^n = z^n$ has no solution in nonzero elements of the Gaussian field $\mathbb{Q}(i)$ for any $n \ge 3$. Under the same hypothesis we prove the analogous statement over $\mathbb{Q}(\sqrt{-2})$ for every $n \ge 4$ and over $\mathbb{Q}(\sqrt{-7})$ for every $n \ge 3$ with $n \ne 4$. Over $\mathbb{Q}(\zeta_3)$ we show that for $n \ge 6$ every solution consists of roots of unity up to a common factor; this part also follows from a stronger statement of [P1, Theorem 1.3] together with our search. In the rings of integers of the first three fields, there are no pairwise coprime nonzero solutions of $u x^p + v y^q = w z^r$ with units $u, v, w$ and $p, q, r \ge 6$, and no nonzero solutions of $u x^p + v y^q = 1$ with $p, q \ge 5$. Before this work, Fermat's equation over $\mathbb{Q}(i)$ for all $n \ge 3$ was known conditionally on Serre's modularity conjecture over $\mathbb{Q}(i)$ (Ţurcaş, 2018), and unconditionally for those $n$ that have one of $3, 4, 5, 7, 11, 13, 17$ as a divisor.

The method applies the spectral height inequality of the first preprint to the degree-$6$ cover $U^6 = -B/C$ of the projective line. This gives an explicit height bound for every primitive sum $A = B + C$ of elements of the ring of integers in which every prime factor occurs to a high power. The step added here is a local analysis at the wildly ramified prime above $2$ in $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$, using only the different of the local field. The height bounds are certified in $35$-digit interval arithmetic by two separately written programs. Every case below them is excluded by exhaustive exact searches, each run by two separately written programs. The searches go up to norm $2^{62}$ over $\mathbb{Z}[i]$ and up to $2^{115}$ over $\mathbb{Z}[\zeta_3]$. The proof assumes (H\*); its paper steps were checked by AI referees, and the paper has not been peer reviewed.

---

# 1. Introduction

## 1.1 Main results

Throughout, $K$ is one of the four imaginary quadratic fields $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$, $\mathbb{Q}(\zeta_3)$, with ring of integers $\mathcal{O}_K = \mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[\tau]$ ($\tau = (1 + \sqrt{-7})/2$), $\mathbb{Z}[\omega]$ ($\omega = (1 + \sqrt{-3})/2$). Each of these rings is a principal ideal domain. Its unit group $\mu_K$ is $\{\pm 1, \pm i\}$, $\{\pm 1\}$, $\{\pm 1\}$ or the sixth roots of unity, respectively. A nonzero $T \in \mathcal{O}_K$ is **$m$-full** if every prime ideal dividing $T$ divides it at least $m$ times (units are $m$-full). A **primitive sum** is a relation $A = B + C$ in nonzero, pairwise coprime $A, B, C \in \mathcal{O}_K$. $N$ is the norm from $K$ to $\mathbb{Q}$.

**Hypothesis (H\*).** (i) The following statements of two OpenAI preprints of 14 December 2026, read at commit `d8a83e95f2784780115951f4e26343f0de305676` of the `openai/math` repository: [P4, Theorems 2.1 and 3.3, Proposition 3.4, Lemma 2.4] and [P1, Lemmas 4.1 and 6.3], together with the integrality of $\partial$ on integers of unramified extensions of $\mathbb{Q}_p$, which is established in the proof of [P1, Lemma 4.1]. (ii) The comparison inequality (2.1), the isolated gains (2.3) and the scaling rule of Lemma 2.1(2) of our earlier record [Pul26, §2], which are derived there from [P4, Theorem 3.3, Lemma 2.4] and have not been peer reviewed.

The statements in (H\*) are not checked in this paper. [P4] is *Absolute spectral height inequalities on the projective line* and [P1] is *Beal's conjecture and primes of order three*; neither has been peer reviewed, and [P1] claims, among other things, a proof of Beal's conjecture over $\mathbb{Z}$. Readers should weigh our results accordingly: they are only as reliable as these preprints.

**Theorem 1 (Fermat's equation).** *Assume (H\*).*

1. *For every integer $n \ge 3$ there are no nonzero $x, y, z \in \mathbb{Q}(i)$ with $x^n + y^n = z^n$.*
2. *For every integer $n \ge 4$ there are no nonzero $x, y, z \in \mathbb{Q}(\sqrt{-2})$ with $x^n + y^n = z^n$.*
3. *For every integer $n \ge 3$ with $n \ne 4$ there are no nonzero $x, y, z \in \mathbb{Q}(\sqrt{-7})$ with $x^n + y^n = z^n$.*
4. *For every integer $n \ge 6$, every solution of $x^n + y^n = z^n$ in nonzero $x, y, z \in \mathbb{Q}(\zeta_3)$ has $x/z$ and $y/z$ in $\mu_6$.*

The excluded cases are genuine: over $\mathbb{Q}(\sqrt{-2})$ the cubic $x^3 + y^3 = z^3$ has infinitely many solutions, over $\mathbb{Q}(\sqrt{-7})$ there is $(1 + \sqrt{-7})^4 + (1 - \sqrt{-7})^4 = 2^4$, and over $\mathbb{Q}(\zeta_3)$ there are the unit solutions $1 + \zeta_3 = -\zeta_3^2$, which give solutions of $x^n + y^n = z^n$ in roots of unity whenever $\gcd(n, 6) = 1$ (see [Tur18, §1]).

**Theorem 2 (Sums of three high powers).** *Assume (H\*). Let $p, q, r \ge 6$ and $u, v, w \in \mu_K$.*

1. *If $K \in \{\mathbb{Q}(i), \mathbb{Q}(\sqrt{-2}), \mathbb{Q}(\sqrt{-7})\}$, there are no pairwise coprime nonzero $x, y, z \in \mathcal{O}_K$ with $u x^p + v y^q = w z^r$.*
2. *If $K = \mathbb{Q}(\zeta_3)$, every pairwise coprime nonzero solution $x, y, z \in \mathbb{Z}[\omega]$ of $u x^p + v y^q = w z^r$ has $x, y, z \in \mu_6$.*

**Theorem 3 (Catalan's equation with unit coefficients).** *Assume (H\*).*

1. *If $K \in \{\mathbb{Q}(i), \mathbb{Q}(\sqrt{-2}), \mathbb{Q}(\sqrt{-7})\}$, $p, q \ge 5$ and $u, v \in \mu_K$, there are no nonzero $x, y \in \mathcal{O}_K$ with $u x^p + v y^q = 1$.*
2. *If $K = \mathbb{Q}(\zeta_3)$, $p, q \ge 6$ and $u, v \in \mu_6$, every solution $x, y \in \mathbb{Z}[\omega] \mathbin{\backslash} \{0\}$ of $u x^p + v y^q = 1$ has $x, y \in \mu_6$.*

For $\mathbb{Q}(\zeta_3)$, [P1, Theorem 1.3] states that every primitive sum of $4$-full Eisenstein integers has $M < 2^{55}$ ($M$ the largest absolute value), that is, largest norm below $2^{110}$. This is stronger than our Proposition 4(1) for $\mathbb{Q}(\zeta_3)$ (which needs $6$-full terms and gives $2^{115}$). Theorems 1(4), 2(2) and 3(2) therefore also follow from [P1, Theorem 1.3] together with our $\mathbb{Z}[\omega]$ search, which reaches $2^{115}$; our derivation is an independent route under (H\*). The new content of this paper is the case of $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$ and $\mathbb{Q}(\sqrt{-7})$.

All three theorems follow from the next height bound and exhaustive searches below it.

**Proposition 4 (Height bounds).** *Assume (H\*). Let $A = B + C$ be a primitive sum in $\mathcal{O}_K$.*

1. *If $A$, $B$ and $C$ are $6$-full, then $\max(N(A), N(B), N(C)) < 2^{H_6(K)}$, with $H_6 = 62$, $69$, $67$, $115$ for $K = \mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$, $\mathbb{Q}(\zeta_3)$.*
2. *If $K \ne \mathbb{Q}(\zeta_3)$, one of $A, B, C$ is a unit and the other two are $5$-full, then $\max(N(A), N(B), N(C)) < 2^{H_5(K)}$, with $H_5 = 91$, $101$, $106$ for $K = \mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$.*

The certified bounds on $\log_2 \max N$ are slightly smaller than these integers (Figure 1, Table 4).

**Figure 1** compares, for each case of Proposition 4, the two certified bounds with the bound up to which the exhaustive search ran.

```{=latex}
\begin{center}
% generated by figures/make_fig1.py
\begin{tikzpicture}[font=\small]
\node[anchor=east] at (-0.1,-0.00) {$\mathbb{Q}(i)$, exponents $\ge 6$};
\fill[gray!20] (0,-0.24) rectangle (1.650,0.24);
\fill[gray!55] (0,-0.15) rectangle (1.575,0.15);
\fill[black!85] (0,-0.07) rectangle (1.094,0.07);
\node[anchor=west,font=\scriptsize] at (1.700,-0.00) {54.592 / 61.001 / 62};
\node[anchor=east] at (-0.1,-0.62) {$\mathbb{Q}(\sqrt{-2})$, exponents $\ge 6$};
\fill[gray!20] (0,-0.86) rectangle (2.175,-0.38);
\fill[gray!55] (0,-0.77) rectangle (2.109,-0.47);
\fill[black!85] (0,-0.69) rectangle (1.628,-0.55);
\node[anchor=west,font=\scriptsize] at (2.225,-0.62) {61.700 / 68.116 / 69};
\node[anchor=east] at (-0.1,-1.24) {$\mathbb{Q}(\sqrt{-7})$, exponents $\ge 6$};
\fill[gray!20] (0,-1.48) rectangle (2.025,-1.00);
\fill[gray!55] (0,-1.39) rectangle (2.006,-1.09);
\fill[black!85] (0,-1.31) rectangle (1.623,-1.17);
\node[anchor=west,font=\scriptsize] at (2.075,-1.24) {61.635 / 66.746 / 67};
\node[anchor=east] at (-0.1,-1.86) {$\mathbb{Q}(i)$, Catalan, exponents $\ge 5$};
\fill[gray!20] (0,-2.10) rectangle (3.825,-1.62);
\fill[gray!55] (0,-2.01) rectangle (3.755,-1.71);
\fill[black!85] (0,-1.93) rectangle (3.152,-1.79);
\node[anchor=west,font=\scriptsize] at (3.875,-1.86) {82.033 / 90.073 / 91};
\node[anchor=east] at (-0.1,-2.48) {$\mathbb{Q}(\sqrt{-2})$, Catalan, exponents $\ge 5$};
\fill[gray!20] (0,-2.72) rectangle (4.575,-2.24);
\fill[gray!55] (0,-2.63) rectangle (4.533,-2.33);
\fill[black!85] (0,-2.55) rectangle (3.925,-2.41);
\node[anchor=west,font=\scriptsize] at (4.625,-2.48) {92.332 / 100.439 / 101};
\node[anchor=east] at (-0.1,-3.10) {$\mathbb{Q}(\sqrt{-7})$, Catalan, exponents $\ge 5$};
\fill[gray!20] (0,-3.34) rectangle (4.950,-2.86);
\fill[gray!55] (0,-3.25) rectangle (4.877,-2.95);
\fill[black!85] (0,-3.17) rectangle (4.266,-3.03);
\node[anchor=west,font=\scriptsize] at (5.000,-3.10) {96.883 / 105.021 / 106};
\node[anchor=east] at (-0.1,-3.72) {$\mathbb{Q}(\zeta_3)$, exponents $\ge 6$};
\fill[gray!20] (0,-3.96) rectangle (5.625,-3.48);
\fill[gray!55] (0,-3.87) rectangle (5.602,-3.57);
\fill[black!85] (0,-3.79) rectangle (5.214,-3.65);
\node[anchor=west,font=\scriptsize] at (5.675,-3.72) {109.526 / 114.693 / 115};
\draw (0,-4.17) -- (6.000,-4.17);
\draw (0.000,-4.17) -- (0.000,-4.25) node[below,font=\scriptsize] {40};
\draw (1.500,-4.17) -- (1.500,-4.25) node[below,font=\scriptsize] {60};
\draw (3.000,-4.17) -- (3.000,-4.25) node[below,font=\scriptsize] {80};
\draw (4.500,-4.17) -- (4.500,-4.25) node[below,font=\scriptsize] {100};
\draw (6.000,-4.17) -- (6.000,-4.25) node[below,font=\scriptsize] {120};
\node at (3.000,-4.92) {$\log_2$ of the largest norm $N(A)$ (bits)};
\end{tikzpicture}
\end{center}
```

**Figure 1.** Certified upper bounds on $\log_2$ of the largest norm in a primitive sum, for each case of Proposition 4. Black: bound from the certifier with the sharper local constants (Section 5, `certify_nf.py`). Dark grey: bound from the separately written certifier that uses only the generic constants of Lemma 4.2 (`local_nf.py`); Proposition 4 rests on this one. Light grey: the bound $H$ up to which the exhaustive searches of Section 6 ran. The numbers at the right are the three values. The horizontal axis starts at $40$ bits, so bar lengths are not proportional to the values. "Catalan" marks Proposition 4(2).

## 1.2 Comparison with known results

**Table 1.** Status of the equations before this paper and the results proved here. "As stated in [Tur18]" means that we read the attribution in [Tur18, §1] (arXiv:1710.10163v2) and not the original paper.

```{=latex}
\begingroup\small
```

| Equation, field | Known before | This paper, assuming (H\*) |
|---|---|---|
| $x^3 + y^3 = z^3$ | only trivial solutions over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-7})$; infinitely many over $\mathbb{Q}(\sqrt{-2})$ (as stated in [Tur18]) | — |
| $x^4 + y^4 = z^4$ | over imaginary quadratic fields, nontrivial solutions only over $\mathbb{Q}(\sqrt{-7})$ [Aig52] (as stated in [Tur18]) | — |
| $x^p + y^p = z^p$, $p = 5, 7, 11, 13, 17$ | none over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$ ($\mathbb{Q}(\sqrt{-7})$: $p \le 13$) [GR78, HP84]; $p = 13$ attributed by [Tur18] to Tzermias (as stated in [Tur18]) | — |
| $x^n + y^n = z^n$, all $n \ge 3$, $\mathbb{Q}(i)$ | assuming Serre's modularity conjecture over $\mathbb{Q}(i)$ [Tur18, Corollary 1.2] | Theorem 1(1) |
| $x^p + y^p + z^p = 0$, $p \ge 5$ prime, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$ | assuming Serre's modularity conjecture [Tur18, Theorem 1.1] | Theorem 1(2), (3), every $n$ |
| $x^n + y^n = z^n$, $n \ge 6$, $\mathbb{Q}(\zeta_3)$ | unit solutions exist for $\gcd(n, 6) = 1$ [Tur18, §1]; $4$-full sums bounded by $M < 2^{55}$ [P1, Theorem 1.3], unrefereed | only unit solutions (Theorem 1(4); also from [P1, Theorem 1.3] and our search) |
| $u x^p + v y^q = w z^r$, $p, q, r \ge 6$ | — | Theorem 2 |
| $u x^p + v y^q = 1$ | over $\mathbb{Q}$: Mihăilescu [Mih04] | Theorem 3 ($p, q \ge 5$; $\mathbb{Q}(\zeta_3)$: $p, q \ge 6$) |

```{=latex}
\endgroup
```

Caraiani and Newton [CN23] prove that every elliptic curve over $\mathbb{Q}(\sqrt{-d})$, $d = 1, 2, 3, 5$, is modular. In their introduction they explain that applications to Fermat's equation need more information about mod $p$ Galois representations than modularity provides. Freitas–Siksek-type criteria over general number fields remain conditional on modularity conjectures over imaginary quadratic fields [Cak25, Sah26]. Our proof uses no modularity, and its hypothesis (H\*) is of a different kind: unrefereed height inequalities and local lemmas.

The same `openai/math` repository contains the preprint [V26] (11 December 2026, not peer reviewed). Its Theorem A claims an effective truncated Vojta inequality over number fields: an exceptional set and an additive constant that can be computed. Applied to the line with three marked points over $\mathbb{Q}(i)$, it would bound the exponent of any solution of Fermat's equation by a computable constant. It gives no value of this constant for $\mathbb{Q}(i)$ and does not determine the solutions for any particular exponent. Its explicit bound for coprime integer triples is of size $\mathrm{tow}_6(10^{15}N)$, a tower of six exponentials (appendix of [V26]).

We searched arXiv, OpenAlex (including the works citing [Tur18] and [Tur20]), Crossref, Zenodo, GitHub (including pull requests of `google-deepmind/formal-conjectures`) and every preprint in the `openai/math` repository at commit `d8a83e95f2784780115951f4e26343f0de305676`, which was its latest commit on 16 December 2026 (log in the archive). We found no earlier proof of Theorems 1–3 and no other proof of Fermat's equation over $\mathbb{Q}(i)$ for all $n \ge 3$ that avoids Serre's modularity conjecture. This is not a claim of priority. Several groups are working from the same 14 December preprints.

## 1.3 Structure of the proof

**Table 2.** Map of the proof.

| Step | Statement | Uses | Where |
|---|---|---|---|
| Comparison inequality | (2.1), (2.2), (2.3) | [P4, Theorem 3.3, Lemma 2.4] via [Pul26, §2] | §2 |
| Cover $U^6 = -B/C$: nonrational marks, mean height | Lemma 3.1 | (H\*) for $\mathbb{Q}(\zeta_3)$ only: [P4, Theorem 2.1, Proposition 3.4] | §3 |
| First-order coefficients in any local field | Lemma 4.1 | [P1, Lemma 4.1] | §4 |
| Local contacts and losses at $2$, $3$, $7$ and $p \ge 5$ | Lemma 4.2, Table 3 | Lemma 4.1, [P1, Lemma 6.3] | §4 |
| Height bounds | Proposition 4, Table 4 | the above, interval arithmetic | §5 |
| Searches below the bounds | Table 5 | exact integer arithmetic | §6 |
| Fermat, Beal, Catalan | Theorems 1–3 | the above, [Tur18, §1] for $n \le 5$ | §6 |

---

# 2. The comparison inequality

We use the notation of [Pul26, §2], which follows [P4, §§2–3] and [P1, §§3–5]. Let $E/\mathbb{Q}$ be a finite Galois extension containing $K$ and $\zeta_3$. At a finite place $v \mid p$ of $E$ put $n_v = [E_v : \mathbb{Q}_p]/[E : \mathbb{Q}]$ and let $\mathrm{v}$ be the valuation with $\mathrm{v}(p) = 1$. For an order profile $a : (0, \infty) \to \{0, 1, 2\}$ (a step function of compact support) put $dR(u) = du/u^2$, $R(a) = \int a\,dR$, $R_2(a) = \int \mathbf{1}_{\{a = 2\}}\,dR$ and $B(a) = \int a\,du/u$. For a metric $L \in \mathrm{SL}_2(\mathbb{R})$ let $h_L$ be the projective height of [Pul26, §2.1].

Let $P \in \mathbb{P}^1(E) \mathbin{\backslash} \mathbb{P}^1(\mathbb{Q})$ be a nonrational mark. At each place $v$ choose a rational flag basis $(\alpha_v, \beta_v) \in \mathrm{GL}_2(\mathbb{Z})$, a weight $w_v \ge 0$, and write $P = [\alpha_v + s \beta_v]$. Suppose $\mathrm{v}(s) \ge c_v \ge 0$ and $\mathrm{v}(\partial s) \ge d_v$ with $d_v \le c_v$, where $\partial$ is the first-order coefficient of [P1, §4]. Then [P4, Theorem 3.3] in the form [Pul26, (2.1)] gives
$$\sum_p \sum_{v \mid p} n_v g_v \log p \le h_L(P) + \Phi(a), \tag{2.1}$$
where $\Phi(a)$ is the explicit constant of [Pul26, (2.1)], which depends only on $a$. Here $g_v$ may be any of the isolated local gain bounds of [Pul26, (2.3)]:
$$g_v \ge g^{\mathrm{iso}}(c_v, d_v; S_v, w_v) = \frac{1}{R(a)}\left(\int_0^\infty I_{a(z)}(w_v z)\,dR(z) - S_v w_v\right), \tag{2.2}$$
where $I_1(x) = \min\{x/2,\ c_v - x/2\}$ and $I_2(x) = \min\{x,\ d_v,\ 2c_v - x\}$,
with $S_v = h_L([\alpha_v])$ (all flag heights below are positive). In particular, at weight $w_v = 0$:
$$g_v \ge \frac{R_2(a)}{R(a)} \min\{0, d_v\}. \tag{2.3}$$
We use the scaling rule [Pul26, Lemma 2.1(2)]: $g^*(\lambda c, \lambda d; S) = \lambda g^*(c, d; S)$ for $\lambda > 0$, where $g^* = \sup_{w \ge 0} g^{\mathrm{iso}}$. Since $g^*$ is nondecreasing in $d$, it follows that
$$g^*(c, c - \Delta; S) \ge \frac{c}{m_0}\, g^*(m_0, m_0 - 1; S) \qquad \text{whenever } \Delta \ge 1,\ c \ge \Delta m_0. \tag{2.4}$$
Indeed, with $\lambda = c/(\Delta m_0) \ge 1$, we have $c - \Delta \ge \lambda \Delta (m_0 - 1)$, hence $g^*(c, c - \Delta) \ge g^*(\lambda \Delta m_0, \lambda \Delta (m_0 - 1)) = \lambda\Delta\, g^*(m_0, m_0 - 1) = (c/m_0)\, g^*(m_0, m_0 - 1)$.

# 3. The cover $U^6 = -B/C$

We use the cover and metric of [P1, §3] and [Pul26, Lemma 4.2]. Let $\zeta = \zeta_3 = e^{2\pi i/3}$ and $\rho = \zeta - \zeta^2 = \sqrt{-3}$. For $U \ne 1$ put
$$P_U = [\,1 - U : \zeta - \zeta^2 U\,] \in \mathbb{P}^1.$$
The six roots of unity $U \in \mu_6$ map to the six rational points $0, \infty, -1$ (three short flags, height $S_{H0} = \frac{1}{2}\log(2/\sqrt{3})$) and $1, -2, -1/2$ (three long flags, height $S_{H1} = S_{H0} + \frac{1}{2}\log 3$) under the hexagon metric $L_\infty$ with Gram matrix $\frac{2}{\sqrt{3}}\begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$ [P1, §3.2]. Given a primitive sum $A = B + C$ in $\mathcal{O}_K$, we take the six marks $P_U$ with
$$U^6 = -B/C, \qquad U^6 - 1 = -A/C, \tag{3.1}$$
and order the terms so that $|A| = \max(|A|, |B|, |C|)$ in the complex absolute value. (A primitive sum can be rewritten with any of its three terms on the left, after moving a sign into the units.)

**Lemma 3.1.**

1. *If $K \ne \mathbb{Q}(\zeta_3)$, then no mark $P_U$ is rational.*
2. *If $K = \mathbb{Q}(\zeta_3)$, then (2.1) holds for every mark after adding $S_{H0} + B(a)/2$ to its right-hand side, assuming [P4, Theorem 2.1, Proposition 3.4].*
3. *(Mean height.) The average of $h_{L_\infty}(P_U)$ over the six roots of (3.1) is at most $\frac{1}{6} \log|A| + \frac{1}{4}\log 3 + \frac{1}{2}\log 2$.*

*Proof.* (1) If $[1 - U : \zeta - \zeta^2 U] = [1 : q]$ with $q \in \mathbb{Q}$, then $U = (q - \zeta)/(q - \zeta^2)$, so $|U| = 1$ because $q - \zeta^2 = \overline{q - \zeta}$. If instead the rational point is $[0 : 1]$, then $U = 1$, which is excluded. Hence $|B/C| = |U|^6 = 1$. Moreover $U \in \mathbb{Q}(\zeta)$ and $U^6 = -B/C \in K$, so $U^6 \in K \cap \mathbb{Q}(\zeta) = \mathbb{Q}$. A rational number of absolute value one is $\pm 1$, so $B = \mp C$. Since $B$ and $C$ are coprime, both are units, and $A = B + C \in \{0, \pm 2C\}$. Then $A = 0$, or $N(A) = 4$, in which case $A$ is a unit times $2$. In $\mathbb{Z}[i]$ and $\mathbb{Z}[\sqrt{-2}]$ the element $2$ is a unit times the square of a prime of norm $2$, so it is not $5$-full. In $\mathbb{Z}[\tau]$ it is the product of two distinct primes of norm $2$, so it is not $5$-full either. Both possibilities contradict the hypotheses of Proposition 4. (In case 2 of Proposition 4, $A$ is $5$-full because the unit term is $B$ or $C$, as $|A|$ is the largest.)

(2) This is [Pul26]'s use of [P4, Theorem 2.1, Proposition 3.4] for a possibly rational mark. Write $M = R(a) + \sum_v n_v w_v$ for the total mass. If the data are stable, [P4, Theorem 2.1] gives (2.1). If a flag line $\alpha \ne P_U$ carries more than half of $M$, the second statement of [P4, Theorem 3.3] (valid for rational marks) gives (2.1), since all flag heights are nonnegative. Otherwise the line $P_U$ carries mass $R(a)$ alone, so the mass on that line is $(M + \varepsilon)/2$ with $0 \le \varepsilon \le R(a)$ in the notation of [P4, Proposition 3.4]. Then [P4, Proposition 3.4], applied with a short flag $\beta \ne P_U$ of height $S_{H0}$ and $B_\beta = 0$, adds at most $\frac{\varepsilon}{R(a)}(S_{H0} + B(a)/2) \le S_{H0} + B(a)/2$, after division by $R(a)$.

(3) Under $L_\infty$ the rows $(1, \zeta)$ and $(1, \zeta^2)$ are orthogonal of squared length $\sqrt{3}$ [P1, §3.2], so $\|\tau(L(U)) L_\infty\|^2 = \sqrt{3}\,(1 + |\tau U|^2) \le 2\sqrt{3}\max(1, |\tau U|)^2$ for every complex embedding $\tau$. At a finite place $v$, the coordinates of $L(U) = (1 - U, \zeta - \zeta^2 U)$ have $v$-adic absolute value at most $\max(1, |U|_v)$, because $\zeta$ is integral. Summing over all places gives $h_{L_\infty}(P_U) \le \frac{1}{4}\log 3 + \frac{1}{2}\log 2 + h(U)$, where $h$ is the absolute logarithmic Weil height. Finally $h(U) = \frac{1}{6} h(B/C) = \frac{1}{6}\log\max(|B|, |C|) \le \frac{1}{6}\log|A|$: here $B$ and $C$ are coprime integers of an imaginary quadratic field, so only the archimedean place contributes to $h(B/C)$, and $|A|$ is the largest absolute value. $\square$

Since $K$ has a single complex place, $\log|A| = \frac{1}{2}\log N(A)$ and $\log_2 \max N = 2\log|A|/\log 2$.

# 4. Local analysis

**Lemma 4.1 (First-order coefficients in a local field).** *Assume [P1, Lemma 4.1]. Let $F/\mathbb{Q}_p$ be a finite extension with ramification index $e$ and different exponent $\delta$, normalised so that $\mathrm{v}(p) = 1$. Then $\mathrm{v}(\partial x) \ge -\delta$ for every integer $x$ of $F$, and $\mathrm{v}(\partial \log x) \ge -\delta - 1/e$ for every $x \in F^\times$. If $x$ is a unit of $F$, then $\mathrm{v}(\partial \log x) \ge -\delta$.*

*Proof.* This is the argument of [P1, Lemma 4.1] with the tameness hypothesis removed. Let $F_0$ be the maximal unramified subextension and $\pi$ a uniformiser with Eisenstein polynomial $f$ over $\mathcal{O}_{F_0}$; then $\mathcal{O}_F = \mathcal{O}_{F_0}[\pi]$ and $\mathrm{v}(f'(\pi)) = \delta$. By [P1, Lemma 4.1], $\partial$ is integral on $\mathcal{O}_{F_0}$. Applying the polynomial rule of [P1, Lemma 4.1] to $f(\pi) = 0$, with the coefficients of $f$ treated as arguments, gives $f'(\pi)\,\partial\pi \in \mathcal{O}_{\mathbb{C}_p}$, hence $\mathrm{v}(\partial\pi) \ge -\delta$. Writing $x = \sum_j a_j \pi^j$ with $a_j \in \mathcal{O}_{F_0}$ and applying the polynomial rule again gives $\mathrm{v}(\partial x) \ge -\delta$. Finally $x = \pi^k \varepsilon$ with $\varepsilon$ a unit gives $\partial\log x \equiv k\,\partial\pi/\pi + \partial\varepsilon/\varepsilon$ modulo $\mathcal{O}_{\mathbb{C}_p}$ [P1, Lemma 4.1], and $\mathrm{v}(\partial\pi/\pi) \ge -\delta - 1/e$. $\square$

For a tame extension $\delta = 1 - 1/e$, which recovers the bound $\mathrm{v}(\partial\log x) \ge -1$ of [P1, Lemma 4.1]. The wildly ramified cases used below are $\mathbb{Q}_2(i)$ ($e = 2$, $\delta = 1$) and $\mathbb{Q}_2(\sqrt{-2})$ ($e = 2$, $\delta = 3/2$).

Fix a place $w$ of $K$ above $p$, with $e = e(K_w/\mathbb{Q}_p)$, $\delta$ the different exponent of $K_w/\mathbb{Q}_p$ and $q$ the size of the residue field. For a primitive sum $A = B + C$ at most one term is divisible by $w$. Write $M = \mathrm{ord}_w$ of that term, so its valuation is $b = M/e$.

**Lemma 4.2 (Local data on the cover).** *Assume [P1, Lemmas 4.1 and 6.3]. At every place $v$ of $E$ above $w$, each of the six marks $P_U$ admits a flag basis and contact data $(c, d)$ as in Section 2, as follows.*

1. *(Off-flag terms.) If $w \mid BC$, take weight $0$; then $\mathrm{v}(\partial s) \ge -\ell$ with*
$$\ell = -\chi_p\!\left(\frac{M}{6e} - \delta - \frac{1}{e} - \mathrm{v}(6)\right),$$
*where $\chi_p(t) = \min\{0, t\}$ for $p \ne 3$ and $\chi_3(t) = \min\{-\tfrac12, t + \tfrac12\}$.*
2. *(Unit terms.) If $w \nmid ABC$, which requires $q > 2$, take weight $0$; then $\mathrm{v}(\partial s) \ge \chi_p(-\delta - \mathrm{v}(6))$.*
3. *(Contact at $A$.) Suppose $w \mid A$.*
   - *$p = 2$ and $b > 2$: every mark has contact $c = b - 1$ with the flag of the nearest sixth root of unity, with $d = c - \max\{1, \delta + 1/e\}$.*
   - *$p = 3$, $b \ge 3/2$ and $K_w(\rho)/\mathbb{Q}_3$ tame: three marks have contact $c = b - 3/2$ with short flags and three have contact $c = b - 1/2$ with long flags, with $d = c - 1$.*
   - *$p \ge 5$: every mark has contact $c = b$ with the flag of the nearest sixth root of unity, with $d = c - \delta - 1/e$.*

*In each case of item 3 the six marks are split evenly between the three short and the three long flags.*

*Proof.* All bracket choices change $\partial\log$ only by integral elements [P1, Lemma 4.1], so the relations below hold modulo $\mathcal{O}_{\mathbb{C}_p}$. By (3.1) and the product rule, $6\,\partial\log U \equiv \partial\log B - \partial\log C$. The sixth roots of unity have integral first-order coefficients at $p \ne 3$, since they are unramified there. At $p = 3$, $\mathrm{v}(\partial\zeta) \ge -1/2$ by Lemma 4.1 applied to $\mathbb{Q}_3(\zeta)$.

*Charts.* For an integral $U_0 \in \{U, 1/U\}$ that does not reduce to $1$, the ratio $s = (\zeta - \zeta^2 U_0)/(1 - U_0)$ (or its analogue for $1/U$) is an integral chart parameter. By the quotient rule [P1, Lemma 4.1], the coefficient of $\partial U_0$ in $\partial s$ is $\pm\rho/(1 - U_0)^2$, and the terms in $\partial\zeta$ have valuation at least $0$ ($p \ne 3$) or $-1/2$ ($p = 3$). Since $\mathrm{v}(\rho) = 0$ for $p \ne 3$ and $1/2$ for $p = 3$, we get $\mathrm{v}(\partial s) \ge \chi_p(\mathrm{v}(\partial U_0))$. For $p = 3$ this is [P1, (6.2)].

(1) If $w \mid B$, then $\mathrm{v}(U) = M/(6e) > 0$, so $U_0 = U$ reduces to $0$. By Lemma 4.1, $\mathrm{v}(\partial\log B) \ge -\delta - 1/e$ and $\mathrm{v}(\partial\log C) \ge -\delta$. Hence $\mathrm{v}(\partial\log U) \ge -\delta - 1/e - \mathrm{v}(6)$ and $\mathrm{v}(\partial U) \ge M/(6e) - \delta - 1/e - \mathrm{v}(6)$. The case $w \mid C$ is symmetric with $U_0 = 1/U$.

(2) If $w \nmid ABC$, then $U$ is a unit. If $U$ reduced to $1$, then $U^6 - 1 = -A/C$ would not be a unit; so the chart applies. As above, $\mathrm{v}(\partial U) = \mathrm{v}(\partial\log U) \ge -\delta - \mathrm{v}(6)$. In the residue field, $B$ and $C$ are nonzero with $B + C \ne 0$, which is impossible over $\mathbb{F}_2$.

(3) Write $U = \omega_0 + u$, where $\omega_0 \in \mu_6$ is the sixth root of unity nearest to $U$. Since $\prod_{\omega \in \mu_6}(U - \omega) = U^6 - 1 = -A/C$, the product rule gives
$$\partial\log u + \sum_{\omega \ne \omega_0} \partial\log(U - \omega) \equiv \partial\log A - \partial\log C.$$

*$p \ge 5$.* The differences $\omega_0 - \omega$ for $\omega \ne \omega_0$ are units, so $\mathrm{v}(u) = b$. Moreover $\partial\log(U - \omega) \equiv \partial u/(\omega_0 - \omega + u)$ has valuation at least $\mathrm{v}(u) + \mathrm{v}(\partial\log u)$. These terms only multiply $\partial\log u$ by a unit $1 + O(u)$. Hence $\mathrm{v}(\partial\log u) \ge \min(-\delta - 1/e, -\delta) = -\delta - 1/e$ by Lemma 4.1. In the chart at $\omega_0$ of [P1, §6] (the proof of [P1, (6.1)]), $s = u\,\kappa/\ell(U)$ with $\kappa$ and $\ell(U)$ units of integral, unramified coefficients. So $\mathrm{v}(s) = b$ and $\mathrm{v}(\partial s) \ge b - \delta - 1/e$.

*$p = 2$.* Here $-\omega_0$ is the only other sixth root of unity at distance less than one from $\omega_0$, and $\mathrm{v}(2\omega_0) = 1$. In $u(u + 2\omega_0) W(u) = \varepsilon$, with $W$ a unit and $\mathrm{v}(\varepsilon) = b > 2$, the Newton polygon gives one root $u$ with $\mathrm{v}(u) = b - 1 > 1$ near each $\omega_0$. The factor $U + \omega_0 = 2\omega_0 + u$ contributes $\partial\log(2\omega_0 + u) \equiv (\partial u + \partial(2\omega_0))/(2\omega_0 + u)$ with $\mathrm{v}(\partial(2\omega_0)) \ge 0$. Its $\partial u$ part is $\partial\log u$ times $u/(2\omega_0 + u)$, of valuation $b - 2 > 0$; the rest has valuation at least $-1$. The other four factors are as for $p \ge 5$. Hence
$$\mathrm{v}(\partial\log u) \ge \min\{\mathrm{v}(\partial\log A - \partial\log C),\, -1\} \ge \min\{-\delta - 1/e,\, -1\},$$
and the unramified chart at $\omega_0$ (where $\rho$, $\kappa$ and $\ell(U)$ are $2$-adic units) gives $c = b - 1$ and $d = c - \max\{1, \delta + 1/e\}$.

*$p = 3$.* Exactly one of $U^3 \mp 1$ is divisible by the prime above $3$, because their difference is $2$. As $U^6 = 1 - A/C$ and $\mathrm{v}(A/C) = b \ge 3/2$, the binomial series gives $U^3 = \epsilon\,(1 - A/C)^{1/2}$ with $\epsilon = \pm 1$ and $(1 - A/C)^{1/2} \in K_w$. Thus $(\epsilon U)^3 = 1 + q'$ with $q' \in K_w$ and $\mathrm{v}(q') = b$. Three roots have $\epsilon = 1$ and three have $\epsilon = -1$. [P1, Lemma 6.3], applied in the tame field $K_w(\rho)$ (ramification index $2$), gives $c = b - 3/2$ at a short flag for $\epsilon = 1$ and $c = b - 1/2$ at a long flag for $\epsilon = -1$, each with $d \ge c - 1$. We do not use the height correction $e$ of that lemma; it would only lower the bound. $\square$

**Table 3.** Local data at the bad places, from Lemma 4.2, for profiles with $m_0 = 6$ (exponents $\ge 6$) and $m_0 = 5$ (Proposition 4(2)). The column $\ell$ is the worst value over all $M \ge m_0$ (for $p = 2$ at a ramified place this is $M = m_0$).

```{=latex}
\begingroup\small
```

| $K$, place | $e$, $\delta$, $q$ | $\ell$ for $w \mid BC$, $m_0 = 6$ / $5$ | $\ell$ for $w \nmid ABC$ | $(c, d)$ for $w \mid A$ |
|---|---|---|---|---|
| $\mathbb{Q}(i)$, $(1 + i)$ | $2$, $1$, $2$ | $2$ / $25/12$ | impossible | $(b - 1, b - 5/2)$ |
| $\mathbb{Q}(i)$, $(3)$ | $1$, $0$, $9$ | $1/2$ / $2/3$ | $1/2$ | short $(b - \frac32, b - \frac52)$, long $(b - \frac12, b - \frac32)$ |
| $\mathbb{Q}(\sqrt{-2})$, $(\sqrt{-2})$ | $2$, $3/2$, $2$ | $5/2$ / $31/12$ | impossible | $(b - 1, b - 3)$ |
| $\mathbb{Q}(\sqrt{-2})$, places above $3$ | $1$, $0$, $3$ | $1/2$ / $2/3$ | $1/2$ | as for $\mathbb{Q}(i)$ at $3$ |
| $\mathbb{Q}(\sqrt{-7})$, places above $2$ | $1$, $0$, $2$ | $1$ / $7/6$ | impossible | $(b - 1, b - 2)$ |
| $\mathbb{Q}(\sqrt{-7})$, $(3)$ | $1$, $0$, $9$ | $1/2$ / $2/3$ | $1/2$ | as for $\mathbb{Q}(i)$ at $3$ |
| $\mathbb{Q}(\sqrt{-7})$, $(\sqrt{-7})$ | $2$, $1/2$, $7$ | $1/2$ / $7/12$ | $1/2$ | $(b, b - 1)$ |
| $\mathbb{Q}(\zeta_3)$, $(2)$ | $1$, $0$, $4$ | $1$ / — | $1$ | $(b - 1, b - 2)$ |
| $\mathbb{Q}(\zeta_3)$, $(\sqrt{-3})$ | $2$, $1/2$, $3$ | $1$ / — | $1$ | short $(b - \frac32, b - \frac52)$, long $(b - \frac12, b - \frac32)$ |
| unramified $p \ge 5$ | $1$, $0$ | $0$ / $1/6$ (only $M = 5$) | $0$ | $(b, b - 1)$ |

```{=latex}
\endgroup
```

At $\mathbb{Q}_2(i)$, Lemma 4.2(1) gives $\ell = -\min\{0, M/12 - 5/2\}$, whose worst value over $M \ge 6$ is $2$ at $M = 6$. A finer computation separates even from odd $M$: for even $M$, $\partial\log(1 + i)^M = \frac{M}{2}(\partial\log 2 + \partial\log i)$, with $\partial\log 2 \equiv \frac12$ and $\mathrm{v}(\partial i) \ge -1$. This lowers the worst value to $23/12$ (at $M = 7$). The second certifier (Section 5) uses such finer constants; Proposition 4 does not need them.

# 5. Proof of Proposition 4

Fix $K$ and a primitive sum with $|A|$ largest, satisfying the hypotheses of Proposition 4 with $m_0 = 6$ (case 1) or $m_0 = 5$ (case 2). Fix a profile $a$ with values in $\{1, 2\}$ and weights $w^{(0)}, w^{(1)} \ge 0$, and put
$$G = \frac{g^{\mathrm{iso}}(m_0, m_0 - 1; S_{H0}, w^{(0)}) + g^{\mathrm{iso}}(m_0, m_0 - 1; S_{H1}, w^{(1)})}{2 m_0}.$$
Average (2.1) over the six marks. Lemma 3.1(3) bounds the right-hand side by $\frac{1}{6}\log|A| + \frac14\log 3 + \frac12\log 2 + \Phi(a)$; Lemma 3.1(2) adds $S_{H0} + B(a)/2$ for $\mathbb{Q}(\zeta_3)$.

On the left, $\log|A| = \sum_{w \mid A} n_w\, b_w \log p_w$ by the product formula. At each place $w \mid A$ the six marks gain at least $G \cdot b_w$ on average, up to a deficit $\lambda_w$:

- at unramified $p \ge 5$, (2.4) with $\Delta = 1$ and $c = b_w = M \ge m_0$ gives $\lambda_w \le 0$;
- at the bad places, $\lambda_w$ is the maximum over $M \ge m_0$ of $G\,b - \frac12\bigl(g^*(c_{\mathrm{sh}}, d_{\mathrm{sh}}; S_{H0}) + g^*(c_{\mathrm{lo}}, d_{\mathrm{lo}}; S_{H1})\bigr)$, with $(c, d)$ from Lemma 4.2(3). This is evaluated exactly for each $M$ up to the first $M^*$ with $c_{\min} \ge \Delta m_0$. For $M \ge M^*$, (2.4) gives the tail bound $\lambda_w \le G\,(b - c_{\min})$, which is $G$ at $p = 2$, $\frac32 G$ at $p = 3$ and $0$ at $p = 7$.

At places $w \nmid A$ the marks lose at most $\ell_w R_2(a)/R(a)$ by (2.3) and Lemma 4.2(1)–(2). Let $\lambda_p$ be the maximum of all these losses and deficits over the places above $p$; since $\sum_{w \mid p} n_w = 1$, the total contribution of $p$ is at most $\lambda_p \log p$. At unramified $p \ge 5$ the only loss is at $M = 5$ in case 2: $\ell = 1/6$ on the single non-unit term among $B, C$, which is at most $\frac{1}{30}\frac{R_2}{R}$ per unit of $\log|A|$. Collecting terms,
$$\Bigl(G - \frac16 - \kappa\Bigr)\log|A| \le \frac14\log 3 + \frac12\log 2 + \Phi(a) + [S_{H0} + \tfrac{B(a)}{2}]_{\mathbb{Q}(\zeta_3)} + \sum_{p \in \{2, 3, 7\}} \lambda_p \log p, \tag{5.1}$$
with $\kappa = 0$ in case 1 and $\kappa = \frac{1}{30}R_2/R$ in case 2. The program `verify/local_nf.py` evaluates (5.1) in $35$-digit interval arithmetic for the profiles $a = \mathbf{1}_{[1, 13/10)} + 2\cdot\mathbf{1}_{[13/10, 29/10)} + \mathbf{1}_{[29/10, 37/10)}$ (all cases) and weights on a rational grid. It derives every $\ell$ and $(c, d)$ from the formulas of Lemma 4.2, using only $e$, $\delta$ and $q$ as input, and it obtains the bounds in the column "generic" of Table 4. The constant $\Phi(a) \le -0.398246$ is computed by `local_nf.py` itself through `exactlib.py` from the formula of [Pul26, (2.1)]; `verify_nf.py` uses the same library, and `certify_nf.py` computes it with separately written code, and the values agree. In every case $G - \frac16 - \kappa > 0$, and $2\log|A|/\log 2$ is below $H_6(K)$ or $H_5(K)$. $\square$

**Table 4.** Certified bounds on $\log_2 \max(N(A), N(B), N(C))$. "Generic": `local_nf.py`, the proof of Proposition 4 above. "Refined": `certify_nf.py`, which uses the finer constants mentioned after Table 3 and the two-frequency bounds of [P1, Lemma 4.2] via [Pul26, Lemma 2.2]; it is an independent second bound and is not needed for the proof. "Searched": the exponent $H$ of Proposition 4.

| Case | Generic | Refined | Searched $H$ |
|---|---:|---:|---:|
| $\mathbb{Q}(i)$, $6$-full | 61.001 | 54.592 | $62$ |
| $\mathbb{Q}(\sqrt{-2})$, $6$-full | 68.116 | 61.700 | $69$ |
| $\mathbb{Q}(\sqrt{-7})$, $6$-full | 66.746 | 61.635 | $67$ |
| $\mathbb{Q}(\zeta_3)$, $6$-full | 114.693 | 109.526 | $115$ |
| $\mathbb{Q}(i)$, unit $+$ two $5$-full | 90.073 | 82.033 | $91$ |
| $\mathbb{Q}(\sqrt{-2})$, unit $+$ two $5$-full | 100.439 | 92.332 | $101$ |
| $\mathbb{Q}(\sqrt{-7})$, unit $+$ two $5$-full | 105.021 | 96.883 | $106$ |

# 6. Searches and proofs of Theorems 1–3

**Searches.** For each case of Proposition 4, the program `verify/nf_power_search.cpp` lists every element $x^k$, with $x$ a non-unit up to units, $k \ge m_0$ and $N(x)^k < 2^H$, in exact $128$-bit coordinates. It then tests every relation $u X + Y = w Z$ among these powers (and the power $1$) with $u, w \in \mu_K$, using a hash table and an exact Euclidean gcd. Table 5 gives the counts. The relations found are $\omega^2 + 1 = \omega$ and its unit multiples, in $\mathbb{Z}[\omega]$ only. The same sets are searched again by two separately written programs: `verify/beal_indep.py` and `verify/catalan_indep.py` for $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$ and $\mathbb{Z}[\tau]$, and `verify/indep_q3.c` for $\mathbb{Z}[\omega]$. They use different enumeration, canonical forms and gcd code. Their power counts agree with those of the main program, and they find no primitive relation among non-units.

**Table 5.** Exhaustive searches (Apple M5 Max; logs in the archive). "Powers": distinct $x^k$ up to units, including $1$ (`indep_q3` reports $429{,}278$, as it does not list the power $1$). Hits: primitive relations among non-units.

| Ring | Mode, bound | Powers | Pairs tested | Time | Hits |
|---|---|---:|---:|---:|---:|
| $\mathbb{Z}[i]$ | beal, $k \ge 6$, $2^{62}$ | 1,772 | 1,570,878 | 0.003s | 0 |
| $\mathbb{Z}[i]$ | catalan, $k \ge 5$, $2^{91}$ | 275,143 | — | 0.042s | 0 |
| $\mathbb{Z}[\sqrt{-2}]$ | beal, $k \ge 6$, $2^{69}$ | 5,212 | 13,585,078 | 0.014s | 0 |
| $\mathbb{Z}[\sqrt{-2}]$ | catalan, $k \ge 5$, $2^{101}$ | 1,502,672 | — | 0.236s | 0 |
| $\mathbb{Z}[\tau]$ | beal, $k \ge 6$, $2^{67}$ | 4,513 | 10,185,841 | 0.010s | 0 |
| $\mathbb{Z}[\tau]$ | catalan, $k \ge 5$, $2^{106}$ | 3,167,659 | — | 0.535s | 0 |
| $\mathbb{Z}[\omega]$ | beal, $k \ge 6$, $2^{115}$ | 429,279 | 92,140,444,560 | 242.911s | 0 |
| $\mathbb{Z}[\omega]$ | `indep_q3`, $k \ge 6$, $2^{115}$ | 429,279 | 92,140,015,281 | — | 0 |

*Proof of Theorem 3.* Let $u x^p + v y^q = 1$ with $x, y$ nonzero. If $y$ is a non-unit and $x$ a unit, then $N(v y^q) = N(1 - u x^p) \le 4 < 2^5 \le N(y)^q$, which is impossible; the same holds with $x$ and $y$ exchanged. If $x$ and $y$ are both units, then $1$ is a sum of two units, which is impossible in $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$ and $\mathbb{Z}[\tau]$. If both are non-units, then $(u x^p, v y^q, 1)$ gives a primitive sum with one unit term and two $5$-full terms ($6$-full for $\mathbb{Z}[\omega]$). By Proposition 4, all norms are below $2^{H}$, and the catalan-mode searches (for $\mathbb{Z}[\omega]$, the $6$-full search, which includes the power $1$) find no such relation. For $\mathbb{Z}[\omega]$ this leaves only $x, y$ units. $\square$

*Proof of Theorem 2.* Let $u x^p + v y^q = w z^r$ with $x, y, z$ pairwise coprime and nonzero. If exactly one of $x, y, z$ is a unit, divide by that term; this gives an equation of Theorem 3 with exponents at least $6$. If exactly two are units, the third power has norm at most $4$ but at least $2^6$, which is impossible. If all three are units, a unit is a sum of two units, which is impossible in the first three rings. If none is a unit, the three terms give a primitive sum of $6$-full elements, so Proposition 4(1) bounds all norms by $2^{H_6(K)}$. The searches of Table 5 then exclude it. $\square$

*Proof of Theorem 1.* Let $n \ge 6$ and $x^n + y^n = z^n$ with $x, y, z \in K^\times$. Since $\mathcal{O}_K$ is a principal ideal domain, we may scale to $x, y, z \in \mathcal{O}_K$ with no common prime factor. Then they are pairwise coprime: a prime dividing two of them divides the $n$-th power of the third. Theorem 2 with $p = q = r = n$ and $u = v = w = 1$ gives (1)–(3) for $n \ge 6$ and gives (4). For $3 \le n \le 5$ we use the published results as stated in [Tur18, §1]. For $n = 3$, the cubic has only trivial points over $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-7})$ (Mordell–Weil group $\mathbb{Z}/3\mathbb{Z}$). For $n = 4$, Aigner's theorem [Aig52] covers $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$. For $n = 5$, Gross and Rohrlich [GR78, Theorem 5.1] cover all three fields. $\square$

# 7. Verification

The archive contains every program and log. From the archive root:

```
cd verify
bash run_searches.sh     # all searches of Table 5 (about 25 min, 16 threads)
python3 certify_nf.py    # refined certifier; writes certified_nf.json
python3 verify_nf.py     # recomputes Phi and the refined cutoffs
python3 local_nf.py      # generic certifier: proof of Proposition 4
python3 stress.py        # recounts, mutation tests, -O refusal (about 2 min)
```

`local_nf.py` prints `ALL INDEPENDENT CUTOFFS COVERED BY THE SEARCHES` only after asserting that every searched bound $H$ is at least its certified bound. The stress file asserts 21 checks: the independent recounts of Table 5 at the full bounds and their power counts, positive controls, and 6 of 6 mutations detected (a unit twist dropped from each search mode, a searched bound lowered, the different exponent at $1 + i$ raised, $\Phi$ perturbed, the gcd test removed). These checks include a rebuild of both $\mathbb{Z}[\omega]$ programs and a rerun at the reduced bound $2^{90}$, comparing their power, pair and hit counts. Every Python program refuses `python -O`.

**What is checked and what is not.** The programs check the interval inequalities behind the height bounds, the local constants as functions of $(e, \delta, q, M)$, and the exhaustive searches. They do not check the case analysis of Lemma 4.2, which is proved on paper, nor the cited statements of [P4], [P1] and [Pul26, §2], which are hypotheses or cited results. Nothing is formalized in a proof assistant.

# 8. Scope and limits

1. All results assume (H\*), which consists of statements of two OpenAI preprints that have not been peer reviewed (one of them claims a proof of Beal's conjecture) and of their consequences derived in our unrefereed record [Pul26, §2]. If any of them fails, Proposition 4 must be re-established. The cover, the local analysis, the interval certificates and the searches here do not depend on (H\*) otherwise.
2. Lemma 4.1 removes the tameness hypothesis from [P1, Lemma 4.1] by the same argument. Its proof uses only the polynomial and product rules stated in that lemma, together with integrality of $\partial$ on unramified integers, which the proof of that lemma establishes.
3. The cases $n = 3, 4, 5$ of Theorem 1 rely on [Aig52] and [GR78], which we did not read; we use them as stated in [Tur18, §1].
4. The proofs on paper (Lemmas 3.1, 4.1, 4.2 and Section 6) were checked by AI referees with no other context. They have not been peer reviewed.
5. Announced results on effective Vojta or $abc$ inequalities for which we found no written proof are not discussed.
6. Not covered: Fermat's equation over other imaginary quadratic fields, $x^n + y^n = z^n$ over $\mathbb{Q}(\zeta_3)$ for $n \le 5$, Theorem 3 over $\mathbb{Q}(\zeta_3)$ with an exponent equal to $5$, and sums with an exponent below $6$ (or below $5$ in Theorem 3).

# 9. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. The hypotheses [P1] and [P4] are themselves AI-generated preprints that have not been peer reviewed.

# 10. References

- **[Aig52]** A. Aigner, *Über die Möglichkeit von $x^4 + y^4 = z^4$ in quadratischen Körpern*, Monatsh. Math. **56** (1952), 335–338. [not read; cited as in [Tur18]]
- **[Cak25]** B. G. Cakti, *Solving Fermat-type equations over quadratic fields*, arXiv:2509.14280v2 (2025); Int. J. Number Theory (2026), doi:10.1142/s1793042126500922. (Abstract.)
- **[CN23]** A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic fields*, arXiv:2301.10509v4 (2023, revised 2026). (Abstract and §1.)
- **[GR78]** B. H. Gross and D. E. Rohrlich, *Some results on the Mordell–Weil group of the Jacobian of the Fermat curve*, Invent. Math. **44** (1978), 201–224. doi:10.1007/BF01403161. [not read; Theorem 5.1 cited as in [Tur18]]
- **[HP84]** F. H. Hao and C. J. Parry, *The Fermat equation over quadratic fields*, J. Number Theory **19** (1984), 115–130. doi:10.1016/0022-314X(84)90096-9. [not read; cited as in [Tur18]]
- **[Mih04]** P. Mihăilescu, *Primary cyclotomic units and a proof of Catalan's conjecture*, J. Reine Angew. Math. (2004). doi:10.1515/crll.2004.048. [not read]
- **[P1]** OpenAI, *Beal's conjecture and primes of order three*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf>. (Theorem 1.3; Lemmas 4.1, 4.2, 6.3; equations (4.3), (6.1), (6.2); §§3, 4, 6.)
- **[P4]** OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf>. (Theorems 2.1, 3.3; Proposition 3.4; Lemma 2.4.)
- **[Pul26]** A. R. Pullagurla, *No coprime positive solutions to $x^2 + y^j = z^k$ (any arrangement) for $j, k \ge 6$ or even $j \ge 6$, $k \ge 5$, or to $x^2 \pm y^3 = z^k$ with $y^3 \le z^k$ for $k \ge 13$, assuming two OpenAI preprints (computer-assisted)*, version 2, Zenodo, doi:10.5281/zenodo.25246359 (2026). (§2: (2.1), (2.3), Lemmas 2.1, 2.2; Lemma 4.2.)
- **[Sah26]** S. Sahoo, *Generalized Fermat equation over number fields*, arXiv:2608.28117v2 (2026). (Abstract.)
- **[Tur18]** G. C. Ţurcaş, *On Fermat's equation over some quadratic imaginary number fields*, Res. Number Theory **4** (2018), Paper 24; arXiv:1710.10163v2. doi:10.1007/s40993-018-0117-y. (Theorem 1.1, Corollary 1.2, §1.)
- **[Tur20]** G. C. Ţurcaş, *On Serre's modularity conjecture and Fermat's equation over quadratic imaginary fields of class number one*, J. Number Theory **209** (2020), 516–530. doi:10.1016/j.jnt.2019.08.011. [not read; cited only as a searched source]
- **[V26]** OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, preprint, 11 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf>. (Abstract, Theorem A, appendix on towers.) Not used in our proofs.
