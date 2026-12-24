---
title: 'Three squarefull numbers close together: the least common difference is 24 and the least spread is 5, assuming two unrefereed OpenAI preprints'
author: 'Aditya Reddy Pullagurla (decomposition.ai)'
date: '23 December 2026 · DOI 10.5281/zenodo.25557892 · Preprint, not peer reviewed'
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

A positive integer is *squarefull* (also called \mbox{power}ful) if every prime dividing it divides it at least twice; $1$ counts as squarefull. **This is a conditional record.** Assuming statements of two unrefereed OpenAI preprints of 14 December 2026, [AS] *Absolute spectral height inequalities on the projective line* and [EMW] *The Erdős–Mollin–Walsh conjecture and gaps in \mbox{power}ful progressions* (listed in Section 1.2 and quoted in Appendix A; where an argument of these preprints is reused outside a statement's literal hypotheses, the paper says so and repeats it), we prove two exact statements about three squarefull numbers that lie close together.

1. **Theorem 1.** If $n-d$, $n$, $n+d$ are squarefull with $n>d\ge1$, then $d\ge 24$, with equality only for $1, 25, 49$. This proves, under (H), the value $24$ that Bajpai, Bennett and Chan suspected after computation [BBC24, §7].
2. **Theorem 2.** If $A<B<C$ are squarefull, then $C-A\ge5$, with equality only for $4, 8, 9$. Equivalently, five consecutive positive integers never contain three squarefull numbers, and $[4,9]$ is the only run of six consecutive positive integers that does.

[EMW, Theorem 1.1] proves $d\ge3$ in Theorem 1 (no three consecutive squarefull integers, and no squarefull progression with step two), so it also gives $C-A\ge3$ in Theorem 2. Each proof has two parts. A height comparison of the type developed in [AS, §10] and [EMW, §15], applied to new points (twelfth roots built from the triple), bounds the size of a counterexample by at most $2^{135}$ in an explicit weighted sense. An exact search, in the two quadratic lattices of [EMW, §16] for small squarefree parts and by direct enumeration for large ones, then leaves only $1,25,49$ and $4,8,9$; every other candidate is excluded by a prime that divides one term exactly once, with a recursive primality certificate. All constants in the height bounds are checked in rational arithmetic, and every finite step was run by two independent programs that agree on their candidate lists. The cited preprint statements are assumed, not checked; nothing here is proved unconditionally. Preprint, not peer reviewed.

---

# 1. Introduction

## 1.1 Results

Throughout, an integer $n\ge1$ is **squarefull** (also called \mbox{power}ful, as in [EMW] and Erdős problem #364) if $v_p(n)\ne1$ for every prime $p$, where $v_p$ is the $p$-adic valuation; in particular $1$ is squarefull. *Hypothesis (H)* denotes the list of statements of [AS] and [EMW] given in Section 1.2.

**Theorem 1 (Least common difference; conditional on (H)).** *Assume (H). Let $n>d\ge1$ be integers such that $n-d$, $n$ and $n+d$ are all squarefull. Then $d\ge24$, and $d=24$ holds only for $n=25$, that is, for $1^2, 5^2, 7^2$.*

**Theorem 2 (Least spread; conditional on (H)).** *Assume (H). Let $1\le A<B<C$ be squarefull integers. Then $C-A\ge5$, and $C-A=5$ holds only for $(A,B,C)=(4,8,9)=(2^2,2^3,3^2)$. Consequently any five consecutive positive integers contain at most two squarefull numbers, and the only six consecutive positive integers containing three squarefull numbers are $4,5,\dots,9$.*

Theorem 1 concerns equally spaced triples and Theorem 2 arbitrary triples, so neither implies the other; the proof of Theorem 2 uses Theorem 1 only to exclude equal gaps of size $1$ and $2$. Figure 1 shows the two extremal triples.

```{=latex}
\begin{center}
% figures/fig1.tex, drawn by figures/make_fig1.py
\begin{tikzpicture}[font=\small]
\draw[->] (0,0) -- (13.770,0) node[right] {$n$};
\draw (0.000,0.08) -- (0.000,-0.08) node[below] {0};
\draw (2.700,0.08) -- (2.700,-0.08) node[below] {10};
\draw (5.400,0.08) -- (5.400,-0.08) node[below] {20};
\draw (8.100,0.08) -- (8.100,-0.08) node[below] {30};
\draw (10.800,0.08) -- (10.800,-0.08) node[below] {40};
\draw (13.500,0.08) -- (13.500,-0.08) node[below] {50};
\draw (0.540,0) circle (0.04);
\draw (0.810,0) circle (0.04);
\draw (1.350,0) circle (0.04);
\draw (1.620,0) circle (0.04);
\draw (1.890,0) circle (0.04);
\draw (2.700,0) circle (0.04);
\draw (2.970,0) circle (0.04);
\draw (3.240,0) circle (0.04);
\draw (3.510,0) circle (0.04);
\draw (3.780,0) circle (0.04);
\draw (4.050,0) circle (0.04);
\draw (4.590,0) circle (0.04);
\draw (4.860,0) circle (0.04);
\draw (5.130,0) circle (0.04);
\draw (5.400,0) circle (0.04);
\draw (5.670,0) circle (0.04);
\draw (5.940,0) circle (0.04);
\draw (6.210,0) circle (0.04);
\draw (6.480,0) circle (0.04);
\draw (7.020,0) circle (0.04);
\draw (7.560,0) circle (0.04);
\draw (7.830,0) circle (0.04);
\draw (8.100,0) circle (0.04);
\draw (8.370,0) circle (0.04);
\draw (8.910,0) circle (0.04);
\draw (9.180,0) circle (0.04);
\draw (9.450,0) circle (0.04);
\draw (9.990,0) circle (0.04);
\draw (10.260,0) circle (0.04);
\draw (10.530,0) circle (0.04);
\draw (10.800,0) circle (0.04);
\draw (11.070,0) circle (0.04);
\draw (11.340,0) circle (0.04);
\draw (11.610,0) circle (0.04);
\draw (11.880,0) circle (0.04);
\draw (12.150,0) circle (0.04);
\draw (12.420,0) circle (0.04);
\draw (12.690,0) circle (0.04);
\draw (12.960,0) circle (0.04);
\draw (13.500,0) circle (0.04);
\fill (0.270,0) circle (0.09);
\fill (1.080,0) circle (0.09);
\fill (2.160,0) circle (0.09);
\fill (2.430,0) circle (0.09);
\fill (4.320,0) circle (0.09);
\fill (6.750,0) circle (0.09);
\fill (7.290,0) circle (0.09);
\fill (8.640,0) circle (0.09);
\fill (9.720,0) circle (0.09);
\fill (13.230,0) circle (0.09);
\draw[thick] (0.270,0.15) .. controls (0.270,1.35) and (6.750,1.35) .. (6.750,0.15);
\node at (3.510,1.25) {$+24$};
\draw[thick] (6.750,0.15) .. controls (6.750,1.35) and (13.230,1.35) .. (13.230,0.15);
\node at (9.990,1.25) {$+24$};
\draw[thick,dashed] (1.080,-0.65) -- (1.080,-0.8) -- (2.430,-0.8) -- (2.430,-0.65);
\node[below] at (1.755,-0.8) {$4,8,9$: spread $5$};
\node[above] at (6.750,1.45) {$1, 25, 49$: common difference $24$};
\end{tikzpicture}

\end{center}
```

**Figure 1.** The squarefull numbers up to $50$ (filled dots; computed exactly by `paper/figures/make_fig1.py`). The arcs show the arithmetic progression $1, 25, 49$ with common difference $24$ (Theorem 1) and the bracket shows the triple $4, 8, 9$ of spread $5$ (Theorem 2). Under (H) neither can be improved, and both are the unique extremal triples.

**Table 1.** Known results on three squarefull numbers close together, and the results of this paper. "Unrefereed" marks preprint claims that have not been peer reviewed.

```{=latex}
\begingroup\small
```

| Question | Known before | This paper, assuming (H) |
|---|---|---|
| Three consecutive squarefull integers ($d=1$) | none exist [EMW, Thm 1.1] (unrefereed); a Lean formalization of this case is claimed in [Daw26] (proposed for formal-conjectures in issue #11183 and pull request #11188, open on 23 December 2026); stated as a conjecture of Erdős and of Mollin and Walsh, as recorded in [EMW, §1] and [Cha23, Conjecture 4] | — |
| Least common difference $d$ of $n-d, n, n+d$ squarefull | infinitely many with $d\le5n^{1/2}$, and exponent $1/2$ optimal under abc [Cha23, Thm 7]; abc-conditional lower bounds for $m$-term progressions of $k$-full numbers [BBC24, Thm 1.1]; $d_3=24$ suspected after computation [BBC24, §7]; $d\ge3$ [EMW, Thm 1.1] (unrefereed); $d > n^{1-3/\sqrt{10}}/52$ [EMW, Thm 1.2(i)] (unrefereed) | $d\ge24$, equality only at $1,25,49$, the value suspected after computation in [BBC24, §7] (Theorem 1) |
| Least spread $C-A$ of squarefull $A<B<C$ | $C-A\ge3$, from [EMW, Thm 1.1] with $d=1$ (unrefereed); $n_{k+2}-n_k>n_k^c$ for some $c>0$ with no numerical value, Lean proofs claimed in [Xin26, Smi26, Le26] (unrefereed) | $C-A\ge5$, equality only at $4,8,9$ (Theorem 2) |

```{=latex}
\endgroup
```

## 1.2 The conditional inputs

Every theorem in this paper assumes the statements of two OpenAI preprints listed below. Both are dated 14 December 2026, are distributed in the public repository `openai/math`, and were read at commit `d8a83e95f2784780115951f4e26343f0de305676` (unchanged at the later commit `25d68c071b4859f800ddbe07a3d51f37830104d2` of 20 December 2026). Neither had been peer reviewed when this paper was written (23 December 2026). We read the statements in the source and checked their hypotheses for our points; we did **not** check their proofs. This paper and its programs do not verify them.

**Hypothesis (H).** The statements in the first column of Table 2 are true as stated in [AS] and [EMW]. Most are numbered; two are not (the splitting displayed in [AS, §6.2], and the moduli (15.4) with the nonreality of the point, which are established in the proof of [EMW, Lemma 15.6]), and Table 2 marks them. Their exact texts are quoted in Appendix A (the repository is distributed under the Apache License 2.0).

**Table 2.** The statements forming (H), their hypotheses, and where they are used. "Literal" means that the hypotheses of the statement are checked for our data; "through the proof" means that the paper repeats or adapts an argument of the source outside the statement's literal hypotheses, as said in the last column.

```{=latex}
\begingroup\small
```

| Statement (quoted in Appendix A) | Hypotheses | Used in, and how |
|---|---|---|
| [AS, Theorem 10.2] (Independent orders), with the data of [AS, Definition 10.1], the envelopes (10.3) and the form (10.4) | $E/\mathbb Q$ finite Galois and totally imaginary; conjugation-compatible determinant-one Hermitian metrics; stability for the masses (10.1) | §3.1 (M3), §4 (W4), §5 (V3); literal. M3 then sums the same-automorphism and reflected terms itself, following the computation in the proof of [AS, Theorem 10.9]; Theorem 10.9 is not assumed |
| [AS, (10.1)] and the stability condition stated after it | definition of the mass $M(L)$ of a line; stable means every $M(L)$ is at most half the total | §3.1 (M4), §4 (W4), §5 (V3); literal (a definition, used as stated) |
| [AS, Lemma 10.3] (Relative change of coefficients) | a flag over a subfield $F\subset E$ and evaluated data satisfying (10.6) | §3.1 (M3); literal |
| [AS, Lemma 2.4] (Isolated layers) | a marked frequency $z=p^su$ with $P(z)=[\alpha_v+t\beta_v]$, $\nu(t)\ge c\ge0$, $\nu(\partial t)\ge d$, $d\le c$, in the frame of [AS, §2] | §3.1 (M4), §4 (W5); through the proof: M4 and W5 repeat the argument in the relative frame of [AS, §10.2] |
| [AS, §6.2], the displayed splitting $S=\prod_c S_c$, $S_c=A[X]/(P_{\pi_w,\rho}(X))$ and the selected component $c(\tau)$ (unnumbered) | none beyond the setting of [AS, §6.2] | §3.2 (note on the local rings); literal (the displayed facts are used as stated) |
| [EMW, Lemma 15.6] (Field of the point); the moduli (15.4) and the nonreality of the point, from its proof (unnumbered) | $z$ as in [EMW, (15.3)] | §3.1 (M2); the lemma is used literally (our point in M2 is the point of [EMW, (15.3)]); (15.4) and nonreality are taken from its proof, and both are elementary: $|y|=x+\sqrt{x^2-1}$ or its reciprocal, and a real point has split ratio of modulus $1$ |
| [EMW, Definition 15.7] and (15.5) | the split height of $[L(z)]$ for $z$ as in (15.3) | §3.1 (M2) uses (15.5), literal (same point); §4 (W3) and §5 (V2) use only Definition 15.7, literal, and compute the height directly |
| [EMW, Lemma 15.8] (Wedge estimate) | $E\supset F$ totally imaginary, Galois over $\mathbb Q$, $k=[E:F]\ge2$; a point $[L(z)]$ over $E$ whose split ratios have moduli $M^{\pm1}$, $M>1$, at every embedding; (3.3) at every finite place. Conclusion: for every $F$-line $\ell$, $\sum_{v \text{ active},\,F\alpha_v=\ell}n_vc_v\le h_{\rm sp}+l$ | §3.1 (M4): literal. §4 (W4) and §5 (V3) for the points $z_\pm$: through the proof, because the moduli of the split ratios of $z_\pm$ need not be the same $M^{\pm1}$ at every embedding; the proof only uses that the determinant with a flag row is nonzero, which holds since each point is nonreal at every embedding (W3, V2) |
| [EMW, (15.9)], [EMW, (15.10)], [EMW, (15.11)] | the active data, the even-power expansion and the inactive defects for the point of (15.3) | §3.1 (M4, M6): literal (same point). §4 (L1–L4) and §5 (V5–V8) recompute the corresponding data for $z_\pm$, using (15.10) at one place (V8) and the arguments of [EMW, §15.4] through their proofs, as stated there |
| [EMW, Definition 15.11] and [EMW, Lemma 15.12] (Transfer of first-order bounds) | integral lifts in $A_{F_0}$ and defect bounds | §3.1 (M4), §4 (L1–L4), §5 (V5–V8); literal |
| [EMW, Lemma 2.7] (Infinitesimal calculation) | the ring $A_K$ for a finite extension $K/\mathbb Q_p$ | §3.2 (note), §4 (L1); literal |

```{=latex}
\endgroup
```

We also use, with full proofs given here, the lattice method of [EMW, §§16.1–16.2] (Lemma 4 and Section 3.4), and we compare with [EMW, Theorems 1.1, 1.2, 15.4 and Proposition 16.1]; these are cited as prior results, not assumed. Where the text below says "as in [AS, ...]" or "as in [EMW, ...]" for a step not listed in Table 2 (for example the elementary reductions in M1), the step is proved in this paper. No other unproved statement is used. In particular Theorems 1 and 2 are **not** proved unconditionally, and the numerical bounds below are exact only relative to (H).

## 1.3 Prior work

The term *\mbox{power}ful* (also squarefull) and the counting results for these numbers are surveyed in [EMW, §1.1]. The question of three consecutive squarefull integers ($d=1$ in Theorem 1) is recorded there, and in [Cha23, Conjecture 4], as a conjecture of Erdős and of Mollin and Walsh; [EMW, Theorem 1.1] claims a proof, together with the case $d=2$, and [EMW, Theorem 1.2(i)] claims the lower bound $d>n^{\beta}/52$ with $\beta=1-3/\sqrt{10}$. A Lean formalization of the case $d=1$, built on OpenAI's formalized sources, is claimed in [Daw26] (commit `d1344db`, 15 December 2026) and proposed as the solution of `erdos_364` in formal-conjectures issue #11183 and pull request #11188 (both open on 23 December 2026). Chan [Cha23] gives infinitely many three-term progressions of squarefull numbers with $d\le5n^{1/2}$ and proves, assuming the abc conjecture, that the exponent $1/2$ is optimal [Cha23, Theorem 7]; Bajpai, Bennett and Chan [BBC24, Theorem 1.1] give abc-conditional lower bounds for $m$-term progressions of $k$-full numbers. Bajpai, Bennett and Chan [BBC24, §7] define $d_3$ as the least common difference of three squarefull numbers in arithmetic progression and write that they suspect, after computation, that $d_3=24$, attained at $1,25,49$; Theorem 1 proves this under (H). Neither [Cha23] nor [EMW] states the value $24$. We have not read the other earlier papers cited in [EMW, §1.1] and refer to it for them.

Erdős problem #364 [Blo364, FC364] asks whether three consecutive squarefull integers exist, and its strong form asks for a constant $c>0$ with $n_{k+2}-n_k>n_k^c$ for the $k$-th squarefull number $n_k$. Three public repositories claim Lean proofs of the strong form: [Xin26] (12 December 2026), [Smi26] and [Le26]. [Smi26] states that its proof supplies no numerical value for $c$, [Le26] that it gives no numerical threshold, and [Xin26] that it gives "no practical numerical exponent"; so none determines the least value of $n_{k+2}-n_k$. The repository [OMA26] contains Lean proofs of auxiliary steps (for example, that no squarefull number is $2$ modulo $4$, and a lower bound for the distance from $s^3v^2$ to a square) in reductions of Erdős problems #364 and #938, not a proof of either. Theorem 2 determines the least value of $n_{k+2}-n_k$, namely $5$, under (H), and says nothing about growth. The witness $1, 25, 49$ of Theorem 1 is elementary. The value $24$ was suspected after computation in [BBC24, §7]; we found no earlier proof of it, conditional or not. We found no earlier statement, and no proof, that $5$ is the least spread of three squarefull numbers. The search covered arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo, GitHub pull requests, issues, repositories and code (including `google-deepmind/formal-conjectures`), erdosproblems.com and the `openai/math` repository, on 23 December 2026; OpenAlex and zbMATH Open queries partly failed (rate limits and timeouts). The dated search log is in the archive. This is not a claim of priority. Several groups work from the same 14 December preprints.

## 1.4 Method and proof map

For each theorem a counterexample is first bounded in size. Given a triple, we form an algebraic point on the projective line, a twelfth root of a quadratic unit built from the triple, whose height is about $\frac1{12}\log N$ for the relevant term $N$. At each prime $p$ dividing $N$ to order $m\ge2$, the point lies $p$-adically close to one of twelve rational flags, and the height inequality of [AS] converts these approximations into a lower bound for a weighted sum of local contributions. Comparing the two sides gives an explicit cutoff of the form $N k^3 < 2^h$, where $k$ is the product of the primes dividing $N$ to odd order. Theorem 2 uses two such points for the same triple (the two orientations $T_\pm$ in §4), so that every prime of $N$ is charged to one of them. The finite range below the cutoff is then searched exactly.

**Table 3 (proof map).**

| Step | Content | Proved in | Evidence |
|---|---|---|---|
| Proposition 3 | cutoff $N b_0^3<2^h$ for steps $d<24$ (M1–M6) | §3.1 | paper; constants by `minimum/input/*.py` |
| Reduction | the step $d=24$ and gcd cases (T2) | §3.2 | paper; `minimum/verify.py` |
| Lemma 4 | two binary forms for a squarefull neighbour (ideal identities) | §3.3 | paper |
| Computational result 5 | finite exclusion for Theorem 1 (S1–S4, T3) | §3.2, §3.4 | two C++ searches, certificates |
| Proposition 6 | cutoffs for spread at most $4$ (W1–W6, L1–L4) | §4, §4.1 | paper; `diameter/bounds.py` |
| Computational result 7 | finite exclusion for spread at most $4$ (W7) | §4.2 | two C++ searches, certificates |
| Proposition 8 | cutoffs for spread $5$ (V1–V8) | §5, §5.1 | paper; `span/margins.py`, `span/independent.py` |
| Computational result 9 | finite exclusion for spread $5$ (V9–V12) | §5.2 | four searches, certificates |

Sections 3–5 keep the step labels M1–M6, T2–T3, S1–S4, W1–W7, L1–L4 and V1–V12, which are also the labels printed by the verification programs.

---

# 2. Setting and conventions

The height comparison in Sections 3–5 uses the language of [AS] and [EMW]; we recall only what is needed to read the arguments, and refer to the sources for the definitions.

*Places and valuations.* We work in a finite Galois extension $E$ of $\mathbb Q$ that contains all the algebraic numbers in play. At a finite place $v\mid p$ the valuation is normalized by $v(p)=1$, and the place carries the weight $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$, so the weights over $p$ sum to $1$. Logarithms are natural, and all finite decimals denote exact rationals.

*Points, flags and heights.* A point is a line $P=[L]$ in $E^2$ spanned by a row vector $L$; its logarithmic height $h(P)$ is computed with a metric at each archimedean place and the maximum norm at finite places. The rational targets (*flags*) are the lines $[L(t)]$ for the roots of unity $t$ fixed in each section; each has an explicit height. At a finite place the point is *active* if it is $p$-adically close to a flag: its *contact* $c$ is the valuation of the local parameter of the point in an integral unimodular basis adapted to the flag, and $d'$ (or $d$) is a lower bound for the valuation of the first-order coefficient of that parameter, the bracket of [EMW, §15.4]. An *inactive* place uses an integral chart, and its *defect* $\Delta\ge0$ means that the first-order coefficient has valuation at least $-\Delta$.

*Order profiles and the comparison.* An order profile $a(u)\in\{0,1,2\}$ assigns to each frequency $u>0$ the number of layers read there, and $dR=du/u^2$. The spectral inequality of [AS] bounds the weighted sum of local contributions $g_v$ (a lower bound for the pivots minus the weighted flag height) by the height of the point plus a fee $\Phi$ that depends only on the profile. At an active place with weight $w$ the isolated lower bounds for one and two layers at frequency $u$ are $I_1(X)=\min(X/2,c-X/2)$ and $I_2(X)=\min(X,d',2c-X)$ with $X=uw/\log p$ (§3.1, M4). Comparing the gains forced by the prime factorization of a counterexample with the height bound gives the cutoffs.

*Verification programs.* File names such as `verify/minimum/verify.py` refer to the archive. Each program asserts every inequality it checks; Section 6 lists the commands.

# 3. Proof of Theorem 1

## 3.1 Height cutoff for steps below 24

This section assumes (H). From [AS] we use Theorem 10.2 with the masses (10.1), Lemma 10.3 and the relative frame of [AS, §10.2]; the summation in M3 follows the computation in the proof of [AS, Theorem 10.9] and is carried out here, and the isolated-slot argument of [AS, Lemma 2.4] is repeated for this frame in M4. From [EMW] we use Lemma 15.6 and (15.4) for the point, (15.5) for its height, Lemma 15.8 for stability, and (15.9), (15.11), Definition 15.11 and Lemma 15.12 for the local estimates (Table 2 and Appendix A).

**Proposition 3 (Cutoff for steps below 24; conditional on (H)).** *Assume (H). Let $n>d>0$ be integers with $d<24$ such that $n-d,n,n+d$ are squarefull. Put $g=\gcd(n,d)$, $N=n/g$, $D=d/g$, let $l=1$ if $g=1$ and otherwise let $l$ be the unique prime dividing $g$, and put*
$$
 b_0=\prod_{v_p(N)\ge3,\ v_p(N)\ {\rm odd}}p.
$$
*Then $N b_0^3<2^h$, where $h$ is the entry for $(l,D)$ in the table `verify/minimum/input/bits.txt` (thirty rows, largest $h=104$).*

**Table 5.** The cutoff exponents $h$ of Proposition 3 (the file `verify/minimum/input/bits.txt`), and the two rows added for $d=24$ in §3.2.

| $l$ | $h$ for $D=1,2,3,\dots$ |
|---|---|
| 1 | 48, 48, 60, 48, 71, 68, 78, 48, 55, 79, 88, 65, 91, 86, 95, 48, 97, 63, 100, 76, 102, 96, 104 (for $D=1,\dots,23$); 72 (for $D=24$, §3.2) |
| 2 | 49, 48, 72, 48, 83 (for $D=1,\dots,5$); 72 (for $D=6$, §3.2) |
| 3 | 50, 58 (for $D=1,2$) |

The proof occupies M1–M6. The proposition alone asserts no nonexistence; the finite computation of §3.4 is needed for that.

*Remark (comparison with [EMW, Theorem 15.4]).* For $d=1$ and $d=2$, where $g=1$, $N=n$ and $b_0$ is the squarefree $s$ in $n=r^2s^3$, Proposition 3 gives $ns^3<2^{48}$ (Table 5). [EMW, Theorem 15.4] gives $ns^3<2^{112.15}$ for $d=1$ and $ns^3<2^{127.35}$ for $d=2$. The entries $48$ are the floor of M1 (the case $N/D<2^{19}$), not the output of the height comparison itself. The two bounds come from different inequalities: [EMW, Theorem 15.4] applies the first-order spectral inequality [EMW, Theorem 3.5] on one frequency interval ([EMW, Definition 3.6], $b=\sqrt3$), while Proposition 3 applies [AS, Theorem 10.2] in the relative frame over $F$ with the five-interval order profile $1,2,1,2,1$ of M2 and the weights of M4, which give the rates and fee of M5. We have not measured how much of the difference each of these choices accounts for.

### M1. Statement and reduction

Keep the notation of Proposition 3. We first record the elementary reductions. For $p\mid g$ at least one of $N,N-D$ is prime to $p$, hence $v_p(g)\ge2$. As in the proof of the gap estimate in [EMW] this makes $g$ squarefull. Below 24 its possibilities are $1,4,8,9,16$, so $D\le23/l^2$. Only $l$ can be a simple prime divisor of a reduced term. With $D$ odd and $l\ne2$, at least one even term is 2 modulo 4 unless $4\mid N$. If $N/D<2^{19}$ then $Nb_0^3\le N^2<(23\cdot2^{19})^2<2^{48}$. All rows allow at least 48 bits. Assume henceforth $x=N/D\ge2^{19}$ and write $H=\log N$.

### M2. Twelve directions

Use EMW's $F=\mathbb Q(\sqrt3)$, $\zeta=\exp(\pi i/6),\ K=\mathbb Q(\zeta)$. Choose
$$
 \eta^2=1-x^2,\quad z^6=ix+\eta,\qquad
 P_0=\begin{pmatrix}1&\zeta\\1&\zeta^{-1}\end{pmatrix},
 \quad L(u)=(u,1)P_0,\quad P=[L(z)].
$$
Take $E$ finite Galois over $\mathbb Q$ containing $K,z,\eta$, so it is totally imaginary. Use norm $\|y\iota(P_0)^{-1}\|_2$ at embedding $\iota$. The matrix has determinant of absolute value one, the metrics respect complex conjugation and the finite sup norms are unchanged by $P_0$. For $t\in\mu_{12}$, $[L(t)]$ is an $F$-line of height $\ell=\log(2)/2$. The heights of $P$ and its conjugates over $F$ agree. Indeed the image of $P_0$ under an automorphism fixing $F$ changes at most by a row swap. By [EMW, Lemma 15.6] and its proof, every conjugate of $P$ over $F$ is nonreal. The split ratios have absolute values $e^{\pm2h_*}$ with $12h_*=\log(x+\sqrt{x^2-1})$ [EMW, (15.4)]. [EMW, (15.5)] gives
$$
 h(P)=h_*+\tfrac12\log(1+e^{-4h_*})+
           \tfrac1{12}\log(D/\gcd(2,D))
 \le \tfrac{H+\log(2/\gcd(2,D))}{12}+.0051.
$$
Here $x+\sqrt{x^2-1}>1.99 x$.

Let the step function $a$ have consecutive values $1,2,1,2,1$ on the intervals cut out by
$$
 1,\quad 1.70,\quad 4.85,\quad 6.13,\quad 8.82,\quad 9.68
$$
and vanish elsewhere. All finite decimals are rational. Write $dR=du/u^2,\ R=\int a\,dR,\ Q_2=\int a^2\,dR,\ \theta=R^{-1}\int_{a=2}dR$.
Use only automorphisms $\sigma$ fixing $F$, each of order profile $a$ and line $\sigma^{-1}P$ at every positive order. All other profiles vanish. The evaluated mark on the chosen slots is $P$.

### M3. Relative normalization

At a finite place $v\mid p$ choose the $F$-flag and weight $w_v$ as in M4. Use $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$. The local gain of [AS, §10.1] equals the relative gain of [AS, §10.2] by Lemma 10.3, since both order and evaluated point depend only on the restriction to $F$. Only the identity embedding of $F$ contributes. Write $V_v,C_v$ for the *relative* pivot and contact sums and $\delta_v$ for the local different of the completion of $F$, with $\nu_v(p)=\log p$.

Under stability, [AS, Theorem 10.2] with the given metrics gives
$$
 \sum_v n_v \frac{V_v-2w_v h(\alpha_v)}{R}
 \le h(P)+\Phi,\quad
 \Phi=\frac{C+D_++\sum_v n_v C_v}{2R}
        +\frac{\log(12)}{8R}Q_2.
$$
To check the factors, use a separate class for each selected automorphism with its one line, and take envelope equal to profile. Every complex conjugation fixes $F$ pointwise, so the envelope is admissible. The same-automorphism and reflected terms of $A_{*,\mathbf b}(\mathbf a)$ sum to $[E:F](C+D_+)$, where $C$ and $D_+$ are the forms [AS, (2.3)] and [AS, (2.4)] (the latter with $+1$ throughout) of the profile $a$; this is the computation in the proof of [AS, Theorem 10.9], repeated here for the classes just chosen, and Theorem 10.9 itself is not used. The factor on each height before summing is $1/[E:\mathbb Q]$, and on the form it is $1/(2[E:\mathbb Q])$. The relative gain is $(V_v-C_v/2-\delta_v Q_2/4)/2$, with $\sum n_v\delta_v=\log(12)/2$. Multiply by $2/R$. This uses equality of the selected heights from M2, the only place where the common metric of Theorem 10.9 would otherwise be needed. In particular the flag price is **twice** the flag height.

For the relative contact, two distinct shifts separated by $j>0$ use the same component exactly when the residue degree $f_p$ in $F$ divides $j$. [AS, §10.2] assigns the valuation $(\log p)/e_p$ times $p^{-s}$, where $s$ is the larger shift. After integration this contributes
$$
 \frac{\log p}{e_p}\int a(u)a(u/p^j)\,dR(u).
$$
There is no equal-shift pair. The support ratio is $9.68$. The primes 5 and 7 are inert, and 2 and 3 have $e_p=2,\ f_p=1$. The sole possible ratios are $2,4,8,3,9$.

### M4. Local terms and stability

Take the flags from [EMW, §15.4]. For $m=v_p(N)\ge2$, call the place active, with contact and first-layer coefficient bounds $c,d'$ as in (15.9), in units of $\log p$.
For $p>3$ these are $m,m-1$, for $p=3$ they are $m-1,m-3/2$, for $p=2$ both are $m-1$. Let $w_v=t c\log p$ with
$$
 t=.216\ (p=2),\quad t=.1787\ (p>2,\ m=2),\quad
 t=.1891\ (p>2,\ m\ge3).
$$
Use weight zero at every inactive place, $c=0,\ d'=-\Delta$ from [EMW, (15.11)].

For stability use the masses in [AS, (10.1)]. Marked lines do not coincide with flags and their mass $R/2$ is split uniformly among at least two conjugates. On any one flag line the mass is at most $.216(h(P)+\ell)$ by [EMW, Lemma 15.8], applied literally: $E$ is Galois over $\mathbb Q$ and totally imaginary with $[E:F]\ge2$, the split ratios of $P$ have moduli $M^{\pm1}$, $M>1$, at every embedding by [EMW, (15.4)], the flags are primitive $\mathcal O_F$-rows representing $[L(t)]$, $t\in\mu_{12}$, condition [EMW, (3.3)] holds with the contacts $c_v$ of (15.9), and $h(P)$ is the split height; the weights satisfy $w_v\le .216\,c_v\log p$. The active contact sum is at least $H-\log18$ since we lose at most a factor 3 for any simple divisor and at most 6 at 2 and 3. Thus total flag mass is at least $.1787(H-\log18)$. Half of this exceeds the single-line bound by the displayed height estimate for $H\ge19\log2$.

For clarity we spell out the isolated-slot comparison. Earlier requests at other slots only restrict a pivot's domain. Discard them for a lower bound, keeping earlier layers of the slot itself. Transport by the Frobenius shift to the zero component. This repeats the argument of [AS, Lemma 2.4], which is stated in the frame of [AS, §2], in the relative frame of [AS, §10.2]; the lemma is used here through its proof, and the argument is given in full in this paragraph and the next. The frame there is the factor over the completion $F_0$ of $F$, with kernel generator $\xi=\pi-[\pi^\flat]$, up to a unit. This is EMW's local ring in §15.4. With $\nu_v/\log p$ as valuation, the row in flag coordinates is $(1,s)$, with $v(s)\ge c$ and
$\widetilde s=[s^\flat]+\xi B\bmod\xi^2,\ v(\theta B)\ge d'$.
Here $\theta$ inside a local evaluation denotes the frame map. The bounds are precisely the EMW data for a bracket, by Lemma 15.12 and §15.4. At zero weight one uses either unit chart in an integral basis. The nonintegral part of the derivative is bounded by the defect in (15.11), preserved by the unimodular change of basis over the unramified extension $K/F$.

For $X=u w_v/\log p$, the constant terms after shifting are brackets of valuations $X/2,\ v(s)-X/2$. Let $r$ be their minimum. For rational shifts the larger is divisible by the smaller in the integral frame, by division of compatible root systems. Subtract this multiple to kill the other column. On the first kernel take the pivot column multiplied by $\xi$ and the changed column. Their second readings have valuations $r$ and $v(\theta B)-r$ respectively. This follows from the term $\xi B T_{-X/2}$ in the second column, with an extra factor of valuation $X-v(s)$ when the second column is pivot. The sum of the two pivots is at least $\min(2r,d')$. The shift rescaling $p^{-s_0}$ for shift $s_0$ is absorbed by $dR$ at the actual frequency. Continuity extends to real shifts. Thus the isolated lower bounds for orders one and two are
$$
 I_1(X)=\min(X/2,c-X/2),\quad I_2(X)=\min(X,d',2c-X).
$$
In particular each inactive place contributes at least $-\theta\Delta\log p$ to the left of M3.

### M5. Integration

The rational script `verify/minimum/input/cutoff.py` uses the reciprocal intervals $[a,b]$ with order $k$. Put $J(x)=x\log x,\ J(0)=0,\ \Gamma=\gamma+\log(2\pi)$. Integration of the two AS kernels gives the following terms.

* Add $k^2[J(b)-J(a)-J(b-a)-(b-a)\Gamma]/2$ to $C$. For each later interval $[c,d]$ of order $j$, subtract $kj[J(d-a)-J(c-a)-J(d-b)+J(c-b)]/2$.
* For each ordered pair including the diagonal add $kj[J(b+d)-J(a+d)-J(b+c)+J(a+c)]/4$ to $D_+$.

These are the rectangle integrals with $J''(x)=1/x$. The script bounds logarithms by the series for $2\operatorname{arctanh}((x-1)/(x+1))$ on $[1,2]$ with geometric remainder. It uses $\Gamma>2.41508$ from Machin's identity with alternating series and $\gamma>H_{200}-\log(200)-1/400$, where $H_j$ is the harmonic sum. The latter follows by summing the trapezoid upper estimates for the integral of $1/x$ on consecutive unit intervals. We get
$$
 \Phi<.13646,\qquad \theta< T=.32504 .
$$
At active places divide the contribution by $c\log p$. Then $c$ in $I$ is replaced by 1, $d'$ by $d'/c$ and the price is $t\log2/R$. Integrate the affine pieces exactly at their rational breaks using $\int_a^b (Au+B)dR=A\log(b/a)+B(1/a-1/b)$. For the pairs of weight and lower bound for $d'/c$
$$
 (.1787,1/2),\quad (.1891,2/3),\quad (.216,1)
$$
the net rates exceed $.10148,.11959,.12967$, respectively. The second computation `verify/minimum/input/independent_height.py` uses jumps of the reciprocal step function and a different log series.

### M6. Collecting prime powers

Put $A=.01812,\ B=1/12+A$. Charge $mB+3A\mathbf 1_{m\ge3,\ m\ \mathrm{odd}}$ at each prime to exponent $m$ in $N$, in units of $\log p$. At $p>3$ the rates in M5 pay the whole charge for $m\ge2$, since the first two rates exceed $B,B+A$. At 2 or 3 with $m\ge2$ they pay it up to a loss at most $.1$ or $T/2$, respectively. Check $m=2,3$ directly (the script uses the full rational lower bounds). For $m\ge3$ the allowance is smallest at 3 by the slope comparison.

At $p\mid D$ the loss from (15.11) is at most
$T(1+\mathbf1_{p=3}/2-(v_p(D)-\mathbf1_{p=2})/6)_+$.
At $p\nmid D$, $p>3$, the endpoints have no simple factor and $m=1$ is impossible. At 2 with $D$ odd and $l\ne2$ use $.1$ by M1. For $l=2$ the cost at an inactive 2 is at most $T$ for $m=0$ and $B+T/2<T$ for $m=1$. At 3 with $3\nmid D$ and $m=0$ one has $v_3(N^2-D^2)\ge1$, at least 2 if $l\ne3$. This costs at most $T$ if $l=3$ and $T/2$ otherwise. The case $m=1$ at 3 requires $l=3$ and costs at most $B+T/2<T$.

Adding these losses $L_p$, M3 and M2 give
$$
 A\log(N b_0^3)
 <.13646+.0051+\mathbf1_{2\nmid D}\frac{\log2}{12}
       +\sum_p L_p\log p.
$$
For every row the right side is less than $A h\log2$. Run both Python scripts without arguments to check the complete table.

## 3.2 Reduction including the step 24

Theorem 1 extends the range of steps in [EMW, Theorem 1.1 and Proposition 16.1], which treat $d=1,2$. We use their method of splitting a norm into square and cube ideals and their sign test in a cone (§3.3, §3.4). Our finite calculation includes $d=1,2$ again and uses the cutoff of Proposition 3, which assumes (H). It does not assume any conjecture about the spacing of consecutive squarefull numbers.

### T2. Reduction including equality

Let $g=\gcd(n,d),\ N=n/g,\ D=d/g$. For $d\le24$, $g$ is squarefull and at most 24, hence $g\in\{1,4,8,9,16\}$. Put $l=1$ if $g=1$, otherwise let $l$ be the one prime dividing it. We must have $\gcd(N,D)=1$, and none of $N,N\pm D$ has a prime of exponent one outside $l$. When $D$ is odd and $l\ne2$, this forces $4\mid N$ by reduction modulo 4. Let $b$ be the squarefree part of $N$, including simple primes. Write $c=b/\gcd(b,l)$. Every prime of $c$ occurs at least three times, so
$$
 N=b c^2 j^2,\qquad j\in\mathbb Z_{>0}.
$$
The weight $c$ divides $b_0$ in M1, even if $l$ occurs with exponent 3 or higher. The enlargement makes the search include some centers outside the original cutoff.

The first thirty lines of `verify/minimum/rows.txt` are byte for byte `verify/minimum/input/bits.txt`. They yield $Nc^3<2^h$ when $d<24$. The only possibilities for $d=24$ are $g=1,4,8$. In the last case $4N,12$ satisfy the same requirements as $n,d$, since replacing a factor 8 by 4 leaves at least two factors of 2 and does not change any odd prime. Use row $l=2,D=3$. For $g=1,4$, add the rows $(1,24,72),(2,6,72)$. Indeed M1's small-height estimate still works since $(24\cdot2^{19})^2<2^{48}$. M2–M6 have the same hypotheses and stability estimate. The only denominator primes are 2 and 3, and $D$ is even. The last right side of M6 is bounded above by
$$
 .14156+.32504(\log 2+\tfrac43\log 3)<72(.01812)\log 2.
$$
The two added rows follow. The script `verify/minimum/verify.py` checks the original file digest and the last inequality using rational bounds for the logarithms.

### T3. Finite statement

For each row $(l,D,h)$ search the enlarged range of all squarefree $b$ with $\gcd(b,D)=1$ and
$$
 N=b c^2 j^2>D,\quad Nc^3\le2^h,\quad \gcd(N,D)=1,\quad
 4\mid N\ \text{if }D\text{ odd and }l\ne2.
$$
Require that $N+D,N-D$ be squarefull away from $l$.

**Computational result 5 (Finite exclusion for Theorem 1).** *For every row $(l,D,h)$ of Table 5 (including the two rows for $d=24$), the only $N$ in the range just described for which $N-D$ and $N+D$ are squarefull away from $l$ is $(l,D,b,N)=(1,24,1,25)$.*

By T2, Proposition 3 and Computational result 5 give Theorem 1.

Here are the details of the computational proof. Lemma 4 (§3.3) proves the necessary two-lattice conditions, and §3.4 proves the coverage and explains the two programs. The checks are replayed by the commands of Section 6. Both runs give the same set of 344 labeled candidates $(l,D,b,N)$, with 283 distinct pairs $(N,N+D)$. The larger count distinguishes restrictions at different exceptional primes. The first run can discard on either side in its direct range, while the second checks the upper neighbor throughout. These are necessary-condition lists. Of the 344 entries, 339 occur in the original thirty rows. Their labels alone need not prescribe a particular original step.

For each entry other than $(1,24,1,25)$, `verify/minimum/obstructions.txt` supplies $p\ne l$ with $p\mid N-D,\ p^2\nmid N-D$. `verify/minimum/primes.txt` supplies the certificates used by `verify/minimum/verify.py`. Start with 2 and check each subsequent $p$ using a witness $a$ and the complete set of prime divisors of $p-1$. Verify $a^{p-1}=1\bmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$ for every listed prime $q$. For each prime divisor $s$ of $p$, the order of $a\bmod s$ is then exactly $p-1$, forcing $s\ge p$. This proves primality inductively. The script checks the divisibilities and matches the obstruction list to both candidate lists with only the stated exception. The remaining entry works by the displayed squares.

### Note on the relative local rings in M4

After Frobenius transport on the Witt factor, the chosen component of [AS, §6.2] is the quotient of the ordinary Witt ring by adjoining a root of the transported Eisenstein polynomial. The comparison map preserving brackets and the scalar inclusion in [EMW, Lemma 2.7] send it to $A_{F_0}$, with this root sent to $\pi$. Modulo $\pi$ the map is the identity on the integral tilt. Both rings are $\pi$-adically complete, separated and without $\pi$-torsion. In the source these properties follow from the Eisenstein presentation, which makes the ring free over the ordinary Witt ring, with $(p)=(\pi^{e})$. In the target use the unique expansions of [EMW, Lemma 2.7]. Lifting modulo successive powers proves surjectivity, and division by $\pi$ in the kernel followed by separatedness proves injectivity. Thus the generators and brackets used for the second pivot agree.

## 3.3 Two binary forms for a squarefull neighbour

We adapt the two lattices of [EMW, §§16.1–16.2]. We allow a general reduced step, simple prime factors left by the common divisor, and a change of quadratic order at 2. This part is elementary and does not use (H).

**Lemma 4 (Two binary forms).** *Let $N>D$ be coprime positive integers and $l\in\{1\}\cup\{\text{primes}\}$, such that $N+D$ is squarefull away from $l$ (no prime other than $l$ divides it exactly once) and $l=2$ whenever $N+D$ is even. With $b,B,\tau,\epsilon,O,\alpha,M',\lambda$ as defined below, there are an integer $r\in\{1,l\}$, a primitive ideal $J=\mathbb Za+\mathbb Z(x+u)$ of $O$ satisfying the reduction conditions displayed below, and primitive vectors $t,s$ of the lattices $T=\bar KJ^3$ and $S=I'K\bar J^2$ such that $q(t)^2q(s)^3=M'/r$ and $f(t,t,s,s,s)=\pm1$, where $q$ is the norm divided by the lattice index and $f$ is the integral multilinear form displayed below. In particular $N=\epsilon\tau^2 r\,q(t)^2q(s)^3-D$.*

*Proof.* In the application to T3, $N+D$ is squarefull away from $l$, and $4\mid N$ whenever $D$ is odd and $l\ne2$, so $N+D$ is odd unless $l=2$. Start with positive coprime $N>D$ and one of the reduced rows $(l,D,h_*)$. Let $b$ be the squarefree part of $N$, so $N=b h^2$ for a choice of sign of $h$. It is prime to $D$. Set $B=Db,\ \omega=\sqrt{-B},\ M=N+D$. Choose $\tau,\epsilon$ as follows.

* If $M$ is odd take $\tau=\epsilon=1$.
* Otherwise $D,b,h$ are odd and $B\equiv DN\pmod4$. For $B\equiv1$ one has $M\equiv2\pmod4$. Take $\tau=1,\epsilon=2$. For $B\equiv3$ one has $4\mid M$. Take $\tau=2,\epsilon=1$.

Write $\delta=\tau-1$, $u=(\delta+\omega)/\tau,\ V=(B+\delta)/\tau^2$, and $O=\mathbb Z[u]$. Thus $u^2=\delta u-V$. Let
$$
 \alpha=(D+h\omega)/\tau\in O,\qquad
 M'=M/(\epsilon\tau^2),\qquad
 \lambda=\epsilon D.
$$
Then the norm of $\alpha$ is $\lambda M'$, and its trace $2D/\tau$ is prime to $M'$. If $M$ is even then $l=2$. Consequently $M'=r A^2 C^3$ with $r=1$ or $r=l$ prime, where $r$ is the product of simple prime factors of $M'$. When $\tau=2$, the exponent 3 of 2 in $M$ leaves a single 2 in $M'$.

### Ideal identities

Put $I=(D,\omega)$, with parentheses denoting generation as an ideal of $O$. Its square is $DO$ by $\gcd(D,b)=1$. If $\epsilon=2$, put $P=(2,1+\omega)$. Then $P^2=2O$ since $B\equiv1\bmod4$ and $4,2(1+\omega),(1+\omega)^2$ generate 2. Otherwise put $P=O$. Write $I'=IP$. This ideal is invariant under conjugation and $(I')^2=\lambda O$. It contains $\alpha$. Indeed for $\tau=2$ reduce modulo $I$, where 2 is invertible, and for $\epsilon=2$ use $\alpha\in I\cap P=IP$. Also $\tau\operatorname{Re}(I')\subset D\mathbb Z$, by the generators of $I$ and $D\mid B$.

For $j\mid M'$ put $K_j=(j,\alpha)$. Then $K_j\bar K_j=jO$ by the norm and coprimality of the trace to $j$. For $ij\mid M'$ we have $K_iK_j=K_{ij}$. The left contains $ij,i\alpha,\alpha^2$, hence contains $\operatorname{Tr}(\alpha)\alpha$ and therefore $\alpha$. The reverse inclusion in $K_{ij}$ follows by expanding the product. Finally $I' K_{M'}=\alpha O$ since the product contains $\lambda\alpha,M'\alpha$ and $M'I'\subset\alpha O$ by $I'\bar\alpha\subset\lambda O$.

Set $K=K_r,\ X=\bar K K_A,\ Y=I'K K_C,\ \beta=\lambda r^2\alpha,\ L=XY$. Then
$$
 X^2Y^3=\beta O,\quad L^3=\beta X,\quad YL^2=\beta O,\quad
 L\bar L=wO,\quad w=\lambda r^2 A C .
$$
The factor $\bar K^2K^3=r^2K$ absorbs a simple prime with no impurity in the target equation.

### Reduction

Whenever $J\bar J=aO$, $a>0$, the index of $J\subset O$ is $a$. Indeed the $u$-coefficients of products $x\bar y$ generate the same additive group as the determinants of lattice vectors in basis $1,u$. Choose a shortest nonzero $z\in L$, and define
$$
 J=z\bar L/w,\quad a=|z|^2/w,\quad t=z^3/\beta,\quad s=\bar z^2\beta/w^2 .
$$
Then $J\subset O,\ J\bar J=aO,\ LJ=zO$. This ideal is primitive, since $J\subset kO,\ k>1$ would give $z/k\in L$. A common divisor of all second coordinates would divide the first coordinates as well, by multiplication by $u$. Hence $J=\mathbb Za+\mathbb Z(x+u)$. Reducing $x$ modulo $a$ and conjugating the entire construction if needed gives
$$
 0\le 2x+\delta\le a,\qquad
 ac=x^2+\delta x+V,\qquad a\le c,\qquad
 \gcd(a,2x+\delta,c)=1.
$$
Here $c\ge a$ follows by writing $x+u=z\bar v/w$ with $v\in L$, so $c=|v|^2/w$. The gcd test expresses $J\bar J=aO$, by taking the span of $a,x+u,x+\bar u,c$. Thus $3a^2\tau^2\le4B$. If $r>1$, $K_r$ is a primitive ideal of index $r$ with $K_r\bar K_r=rO$. We can list every possibility as $(r,y+u)$ for $0\le y<r,\ y^2+\delta y+V\equiv0\bmod r$, keeping only $\gcd(r,2y+\delta,(y^2+\delta y+V)/r)=1$.

### Test

We have $tO=XJ^3,\ sO=Y\bar J^2$. In particular
$$
 t\in T=\bar K J^3,\quad s\in S=I'K\bar J^2,\quad t^2s^3=\lambda r^2 a^6\alpha .
$$
The two lattice indices are $r a^3,\lambda r a^2$, respectively. With $q$ the norm divided by the corresponding index, we require
$$
 q(t)^2 q(s)^3=M'/r,\quad
 f(t,t,s,s,s)=\pm1,\quad
 f(t_1,t_2,s_1,s_2,s_3)=
 \frac{\tau\operatorname{Re}(t_1t_2s_1s_2s_3)}{D\lambda r^2 a^6}.
$$
The sign allows independent changes of sign of either vector. This multilinear form is integral because $T^2S^3=\lambda r^2 a^6 I'K$ and $\tau\operatorname{Re}(I')\subset D\mathbb Z$. Consequently both vectors must be primitive. The norm forms are integer-valued, with integral doubled cross terms since $J\bar J$ for each lattice is its index times $O$. Every solution yields a candidate $N=\epsilon\tau^2 r q(t)^2q(s)^3-D$, which can be checked directly. Only the forward implication is needed. $\square$

## 3.4 The finite search

### S1. Partition

Use the parameters of T2. The powers are bounded by $Nc^3\le2^h$ with $N=bc^2j^2$, so $c^6\le2^h$, hence $b\le l\,2^{h/6}$. In every block enumerate the inclusive stated interval of $b$, filtering for squarefreeness and $\gcd(b,D)=1$, then skip if $bc^2>\lfloor2^h/c^3\rfloor=U$. `verify/minimum/verify.py` checks that the intervals for each row are adjacent starting at 1, end at or beyond the required range, and respect the switch between the two methods. The two runs switch at 16,384 and 14,336 respectively. Both use the enlarged range even when $c<b_0$.

In the large-$b$ part enumerate every positive $j$ with $bc^2j^2\le U$. The first run tests divisibility by small primes on both neighbors, discarding a simple factor outside $l$. It tests the survivors by exact trial division. The second run tests $N+D$ alone. In testing a number $y$, divide out the exceptional prime freely if present. Divide by the consecutive primes in order, removing full powers, rejecting each simple factor outside $l$. Stop once the next prime exceeds the cube root of the remainder. After disregarding $l$ again if necessary the rest is squarefull just when it is a square, since three remaining prime factors counted with multiplicity would be too large. The first code can leave $l$ for this last step. Both sieves cover 2,200,000, with $y\le2^{63}$ on these branches. In the second, after testing 2, a fast exact divisibility check for odd $p$ multiplies by $p^{-1}$ modulo $2^{64}$. The resulting residue is at most $\lfloor(2^{64}-1)/p\rfloor$ exactly when it is the ordinary quotient. The inverse is checked by multiplication.

### S2. Lattices and indices

For smaller $b$ apply the ideal reduction. Enumerate $\tau=\epsilon=1$ in all cases. The second parity case is possible only when $l=2$ and $B$ is odd. Then use the additional order or factor given there according to $B\bmod4$. The option $r=l>1$ requires $l\nmid B$, since $N+D$ is prime to $Db$. Also $r=2$ requires $\tau=2$, as $M'$ is odd in both cases with $\tau=1$. Enumerate all the reduced $J$'s and all possible $K$'s of the lemma. Write $q$ for each norm divided by its lattice index.

The first program uses $1,u$ coordinates. It loops over $a,x$ as in the lemma and computes $c$ there by exact division. The second uses complex coordinates $(X+Y\omega)/\tau$. For the second generator of $J$ write $X=\tau x+\delta,\ Y=1$. Then $X^2+B=\tau^2 ac$, $0\le2X/\tau\le a$. The second code ranges up to $X\le a$ in both orders, which includes the required range and extra conjugates when $\tau=1$. The $K$-loop uses the same change of coordinates modulo $r$. It suffices to use $I'=(D,\omega)$ in the ordinary case, $(2D,D+\omega)$ for $\epsilon=2$, and $(D,(D+\omega)/2)$ for $\tau=2$ as additive lattices. In each case the two generators belong to the required ideal and have its index.

In `verify/minimum/pairs.cpp`, each product lattice is built from the four products of basis vectors. The vertical coordinates generate an ideal of $\mathbb Z$ by the Euclidean algorithm. A vector with that positive generator as second coordinate and a horizontal vector of length the known index divided by that coordinate form the new basis. Reducing first coordinates modulo the index preserves the lattice (it contains the index times the whole ring). The program checks containment of all generators and the determinant.

In `verify/minimum/alternate.cpp`, first form all products in a generating set. Start with two independent products. If a generator lies outside their span over the integers, subtract a nearest integral combination of the two in basis coordinates. Replace one vector with this residue so the absolute determinant is positive and at most half its previous value. Every vector stays in the target lattice. Equality with the known covolume $\tau$ times the index proves that the two vectors span it. The implementation also checks containment of the whole generating set.

### S3. Enumeration

Set $L=\lfloor(U+D)/(\epsilon\tau^2 r)\rfloor$. A solution requires $q(t)^2 q(s)^3\le L$. At least one vector has norm at most $\lfloor L^{1/5}\rfloor$. List both possibilities. Each norm is prime to $B$, because $M$ is. It is also odd for $\tau=1$. For a short vector with norm $m$, the other vector has exponent $k=2$ or 3 and norm at most
$$
 T=\left\lfloor(L/m^{5-k})^{1/k}\right\rfloor .
$$
Both searches use exact Gauss reduction. In the resulting basis the norm is $A x^2+B'xy+C y^2$ with $0<A\le C,\ |B'|\le A$. After ordering by length, a nearest integer subtraction when the last condition fails strictly reduces the sum of squared lengths.

The first search orients the basis $u,v$ so $B'\le0$. The rays $u,u+v,v,-u$ split a half-plane into three unimodular cones with nonnegative cross terms. For the short vector, enumerate the two nonnegative coordinates monotonically, requiring the first positive and the gcd one. For the long vector, test the initial rays and subdivide each open cone by the sum of its generators. Norms increase in each coordinate so if the sum fails the cap the entire open cone fails it. The second search uses the two quadrants of a half-plane, with signs of the first coordinate opposite. It uses $2q(x,y)\ge Ax^2+Cy^2$ for a monotone bound, for both short and long vectors. It tests the actual norm before accepting. This permits negative cross terms. In both cases a half-plane suffices because we allow either sign in $f=\pm1$.

A primitive vector with positive coordinates $i,j$ in a cone is the sum ray if $i=j$, and otherwise has coordinates $i-j,j$ or $i,j-i$ in a child cone. This decreases their sum and proves coverage. Each new ray strictly increases the monotone form on interior points. The caps therefore give finite searches.

Both searches prune a sector if the coefficients of the remaining homogeneous binary form $F$ of degree $k$ have one weak sign. They are integers by multilinearity. A mixed coefficient is a multiple of $k$ since $k=2,3$. A positive-coordinate input could give absolute value one only if just one endpoint coefficient were nonzero. This would be a pure power. But up to a nonzero factor $F$ is the real part of a nonzero complex constant times the $k$-th power of a real-linear coordinate on the plane. It has $k$ distinct lines of zeros. Thus the pruning is valid, as in [EMW, §16.2].

The first code uses symmetric multilinear coefficients before binomial factors and obtains the coefficients of each child by repeated adjacent sums. The second evaluates at the axes and the sum (also the difference for the cubic), reconstructs ordinary coefficients, and uses the explicit substitutions $F(x+y,y),F(x,x+y)$. It proceeds with its own diagonal cap and its own stack. Both keep the norm-product candidate $N=\epsilon\tau^2r m^{5-k}q^{k}-D$ and recheck the central divisibility, size, parity and gcd. They deduplicate only at the end. The two searches share the necessary ideal conditions.

### S4. Arithmetic and outputs

Build using `verify/minimum/compile.sh` with assertions required, signed overflow and undefined behavior traps. All lattice arithmetic uses signed 64- or 128-bit integers. Narrowings of computed large coordinates and coefficients check equality. Roots in the first program start from a floating estimate, range checked before conversion, followed by integer correction in both directions and assertions of the two enclosing powers. In the second they use integer bit trials. Every radicand is below $2^{106}$, so the tested square, cube and fifth powers stay below $2^{128-1}$. The inverse test in the large-$b$ branch of the second program deliberately uses unsigned ring operations modulo $2^{64}$. The stack bound is asserted on each insertion. A failed assertion, an arithmetic trap or an incomplete process fails the run. The recorded counts are outputs to reproduce, never quotas for stopping the searches.

Each counts file has columns $l,D,h,\mathrm{first},\mathrm{last},\mathrm{switch}$, then numbers of lattice pairs, short vectors processed, initial ray evaluations, mediant visits, direct centers, direct centers passing a preliminary test, and emitted labels before deduplication. The last seven columns are diagnostics specific to each algorithm. For example the first direct count follows the central tests and the second precedes them. Completeness requires rerunning the two programs. A check of the counts files by itself cannot establish it.

The first run covered 444 blocks, 11,674,206 lattice pairs and 4,838,976 direct centers after the central tests. The second covered 1,368 blocks, 20,325,418 lattice pairs and 10,956,873 direct centers before filtering. The independent-output comparison and obstruction check are in `verify/minimum/verify.py`. `verify/minimum/stress.py` also compares against straightforward generation of $u^2v^3$ and $l u^2v^3$ using caps $2^{24},2^{32}$ across all 32 rows, including the equality case. The small comparison uses three switch positions and different tests of the upper and lower neighbors. It exercises the admission of simple powers left after division.

# 4. Proof of Theorem 2: spread at least five

### W1. Statement and inputs

This section proves the inequality $C-A\ge5$ of Theorem 2; Section 5 treats equality. It assumes (H): from [EMW] we use Lemmas 2.7 and 15.12 and §15.4 for the local rings and derivative rules, and Lemma 15.8; from [AS] the relative comparison of §10 as derived in M2–M5, which supplies the metrics, kernels, frame, isolated pivots and their integrated rates. Equal gaps are excluded by Theorem 1. The two-lattice enumeration of Lemma 4 and §3.4 is used only on upper neighbours, under the hypotheses stated there; all cases are enlarged so that the searches produce necessary conditions.

**Proposition 6 (Cutoffs for spread at most four; conditional on (H)).** *Assume (H). Suppose $A<B<C$ are squarefull with $C-A\le4$, and let $N$, $g$ and the row be chosen as in W2 below, with $k$ the product of the primes dividing $N$ to odd order. Then $Nk^3<2^{\rm bits}$, where bits is the last column of the table in W2.*

**Computational result 7 (Finite exclusion for spread at most four).** *For each row of the table in W2 there is no odd $N$ with $Nk^3<2^{\rm bits}$ for which the three numbers of the row are squarefull.*

Together these give $C-A\ge5$ for all squarefull $A<B<C$; the spread $5$ is attained by $4,8,9$. Equivalently, any five consecutive positive integers contain at most two squarefull numbers. Proposition 6 is proved in W2–W6 with the local calculations L1–L4 of §4.1, and Computational result 7 in W7 (§4.2).

### W2. Choose an odd term

Suppose $C-A\le4$. By Theorem 1 the gaps cannot be equal (equal gaps $1$ or $2$ would give a progression of step $1$ or $2$; [EMW, Theorem 1.1] also excludes this). A squarefull integer cannot be 2 modulo 4. Enumerating the residues of the first number gives the table. Here $t=C-A,\ s=B-A,\ r=A\bmod4$. Choose an odd $N$ from the triple, write the other terms as $N+a,N+b$ with $a<b$, and put $D=b-a$. The neighbor for the final computation is $N+g$.

| $t$ | $s$ | $r$ | $a$ | $b$ | $g$ | $D$ | bits |
|---:|---:|---:|---:|---:|---:|---:|---:|
|3|1|0|−1|2|2|3|104|
|3|2|1|2|3|2|1|104|
|4|1|0|−1|3|3|4|96|
|4|1|3|1|4|4|3|104|
|4|3|0|−3|1|1|4|96|
|4|3|1|3|4|4|1|104|

We have $\gcd(N,g)=1$. The only possible odd prime in $g$ is 3, and two squarefull numbers differing by 3 cannot both be divisible by 3, since they would both be divisible by 9. This also excludes $3\mid N$ for every row except $D=3$. Let $k$ be the product of the primes of odd exponent in $N$. We will bound $Nk^3$ by $2^{\rm bits}$. If $N<2^{47}$ this follows from $k^3\le N$, so suppose $N\ge2^{47}$.

### W3. Two choices of normalization

Put $E_0=(N+a)(N+b)$ and take the square roots in a common finite Galois extension containing $\zeta=\exp(\pi i/6)$ and all roots below. Use
$$
 Y=\frac{2N+a+b+2\sqrt{E_0}}{D},\qquad
 T_\pm=\frac{a+b\pm2\sqrt{ab}}{D},\qquad z_\pm^{12}=Y/T_\pm .
$$
The conjugate sign in $Y$ gives its inverse, $T_+T_-=1$, and
$$
 (Y-T_+)(Y-T_-)=4NY/D.
$$
This last identity allocates the full contact at each ordinary prime of $N$ to one of the two marks.

Use $F=\mathbb Q(\sqrt3),\ P_\pm=[L(z_\pm)]$ with the metrics and matrix $P_0$ of M2. At an infinite place let $Y_0=\max(|Y|,1/|Y|)$. We have
$$
 N-4\le Y_0\le4(N+4)/D,\quad 1/16\le |T_\pm|\le16.
$$
The first bounds follow by squaring $\sqrt{N+a}+\sqrt{N+b}$ and dividing by $D$, the others from the displayed formula and product. Both ratios are therefore on the same side of the unit circle and separated from it by a factor of at least $2^{42}$. Each mark is nonreal at every embedding and its $F$-conjugates have the same height.

For a single mark put $R=Y/T_\pm$. Unimodularity at finite places and the product formula give a height consisting of $1/24$ times the weighted sum of $|\log|R||$ at all places and, at infinity, the additional term $\frac12\log(1+\exp(-|\log|R||/6))$ averaged over embeddings. This follows by subtracting $\tfrac12\log|z_\pm|$ from each log norm. The two archimedean absolute values of logarithms sum to $2\log Y_0$. Write $v(p)=1$ at a prime above $p$. Both $Y,T_\pm$ are units away from $D$ by their monic quadratic equations with reciprocal roots. For $D=4$ their traces are integral also at 2. For $D=3$, both $a+b$ and $2N+a+b$ are units at 3. Indeed $N+a,N+b$ cannot both be divisible by 3 and are congruent modulo 3. The valuations of $Y,T_\pm$ at 3 thus have absolute value 1, so one ratio has valuation zero and the other has absolute valuation 2. Consequently for $H=\log N$
$$
 h(P_+)+h(P_-)
 < H/12+\tfrac1{12}\log(4/\gcd(4,D))+.008.
$$
The error includes $\log(1+4/N)/12$ and at most $2^{-7}$ from the archimedean tails.

### W4. The comparison at a single point

Use the profile, order class and weights of M2–M5. At each finite place choose either a flag of weight zero or an active twelfth-root flag. In units of $\log p$ let $c,d'$ denote the contact and first derivative bounds in M4. Active primes here are odd. Use the weight $.1787c\log p$ for $d'/c\ge1/2$ or $.1891c\log p$ when the stronger $d'/c\ge2/3$ is available. Denote the corresponding lower contributions divided by $\log p$ by $.10148c$ and $.11959c$. At inactive places use nonpositive lower contributions as established below.

For either mark the weighted sum of these contributions, with the $\log p$ factors and local weights $n_v$, is at most $h(P)+.13646$. Indeed under stability apply M3 with $\Phi<.13646$. Its derivation uses only the common field, weights, profile and invariance of the selected heights, with no restriction on the degree of the mark over $F$. If stability fails, a flag has more than half the total mass, since the marked mass is evenly distributed over at least two lines distinct from the flags. The wedge product with that flag bounds its unweighted contact sum by $h(P)+\log(2)/2$. This is the argument of [EMW, Lemma 15.8], used through its proof: the lemma assumes that the split ratios have the same moduli $M^{\pm1}$ at every embedding, which need not hold for $z_\pm$, but its proof only uses that the determinant of a flag row with a row representing the point is nonzero, which holds because each mark is nonreal at every embedding (W3), together with the product formula and the contacts at the active places. Thus the proposed active contributions together are less than
$$
 .11959\,(2\cdot.1891/.1787)(h(P)+\log(2)/2)
 <h(P)+.13646.
$$
The height is nonnegative by the product formula applied to either nonzero split coordinate. This handles each point individually even if the distribution across the two marks is uneven.

### W5. Several frequencies at zero weight

Let $p=2,3$. In the relative frame at the identity of $F$, all shifts share the same component since the residue degree is one. The local uniformizer has valuation $1/2$. Fix a primitive chart $(1,s)$ in the weight-zero basis. Use the same $s$ at every slot and set $e=\max(0,-v(\partial s))$, bounded by the defect $\Delta$ from the local calculations. The derivative is measured using the bracket and $\xi=\pi-[\pi^\flat]$ after transport to shift zero. Under that transport the algebraic lift is the same in every slot by uniqueness. In particular $e$ is common to all of them. The bracket comparison only changes the coefficient by an integral term.

Write $\theta_i=\theta(\varphi^i\otimes1)$ on the component. For any integral frame element $X$ we have
$$
 v(\theta_jX)\ge\min\{\tfrac12,\tfrac12 p^{j-i},
                               p^{j-i}v(\theta_iX)\}.
$$
After transport to $i=0$, subtract a bracket of the evaluation and use divisibility by $\xi$. The transported bracket has valuation multiplied by $p^{j-i}$, including at negative shifts, while $\theta_{j-i}\xi$ has valuation $\frac12\min(1,p^{j-i})$ at nonzero shifts. For $i=j$ the inequality is immediate.

At base frequency $u\in[1,p)$, with orders $k_j=a(p^j u)$ in the notation for the profile in M2, select a double slot $i$. If none exists use zero. Read both layers there first, with total at least $-e$ in slot units by the isolated calculation. The first equation forces $\theta_i X_1=-s\theta_i X_2$. On its kernel the second reading before imposing vanishing is
$$
 \theta\big((X'_1+[s^\flat]X'_2)/\xi\big)
       +(\partial s)\theta_i X_2
$$
with primes on the $X$'s denoting transport to shift zero. The first summand is integral. Thus on the joint kernel both inputs have evaluation of valuation at least $e$ at $i$. At every other requested slot $j$ they each have valuation at least
$$
 r_j=\min\{1/2,\ p^{j-i}/2,\ p^{j-i}e\}.
$$
The first reading there is at least $r_j$. If the second is requested, its value on the kernel of the first has valuation at least $\min(0,r_j-e)$ by the same displayed formula. All extra kernel restrictions can only increase the pivots. This gives, against $du/u^2$ and in units of $\log p$, the lower bound
$$
 -p^{-i}e+\sum_{j\ne i,\ k_j>0}p^{-j}
       \left(r_j+\mathbf1_{k_j=2}\min(0,r_j-e)\right).
$$
Minimize over $0\le e\le\Delta$ and then maximize over the choice of $i$. The pieces are affine, with all possible internal breaks among $1/(2p^k)$ for $0\le k<\#\{\text{slots}\}$, since the support is a full interval starting at 1. Subdivide $[1,p)$ where any order changes. Negating the integral and dividing by the profile mass, `verify/diameter/bounds.py` gives the following upper bounds for the cost of one inactive place.

| $p$ | $\Delta$ | loss in units of $\log p$ |
|---:|---:|---:|
|2|3/2|.28643|
|3|1/2|.064|
|3|1|.22354|
|3|4/3|.332|

The scalar contacts and different remain on the right of the comparison as in M3.

### W6. Summation

The local calculations L1–L4 of §4.1 give the following. Each prime $p>3$ of exponent $m\ge2$ in $N$ is active in one mark with $c=m,\ d'=m-1$, the other having no cost. At 2 both are inactive with $\Delta\le3/2$. When $D\ne3$, both are inactive at 3 with $\Delta\le1$. When $D=3$, one has $\Delta\le4/3$, the other either $\Delta\le1/2$ for $3\nmid N$ or active bounds $c=m-1,\ d'=m-3/2$ for $m=v_3(N)\ge2$. The choice of the active mark can depend on the place.

Write $\alpha=.01812,\ \beta=1/12+\alpha$. At every odd prime of $N$ the two contributions cover $m\beta+3\alpha\mathbf1_{m\ \rm odd}$ apart from losses at 3. Indeed $.10148>\beta,\ .11959>\beta+\alpha$. At an active 3 the shortfall for that mark alone is at most $.12$, by direct evaluation at $m=2,3$ and the slope thereafter. Thus adding W4 for the two points, using W3 and W5, gives
$$
 \alpha\log(N k^3)<2\cdot.13646+.008+
   \tfrac1{12}\log(4/\gcd(4,D))
   +2\cdot.28643\log2+L_3\log3,
$$
where $L_3=.332+.12$ for $D=3$, and $2\cdot.22354$ otherwise. The right side is less than $\alpha\log(2)$ times the bits in W2. This proves Proposition 6, the bound used in the finite exclusion of §4.2.

## 4.1 Local calculations

### L1. Lift estimates

Use the setup of W3 and work in the relative ramified Witt ring over the completion $F_0$ of $F=\mathbb Q(\sqrt3)$ as in [EMW, §15.4]. For an integral algebraic $u$ and an integral lift $U$, write
$\widetilde u=U+\xi u_1\bmod \xi^2$. Lower bounds on $v(\theta u_1)$ of the form $-\Delta\le0$ transfer to any integral lift, as the change after division has integral evaluation. In intermediate calculations with positive bounds we retain the chosen lift. The scalar lift on unramified extensions has zero error and Gauss valuation equal to its valuation. The bracket of $u$ has Gauss valuation $v(u)$. Division by $\xi$ loses $g_0=v(\pi)$ in Gauss valuation, $1/2$ at 2 and 3, and 1 elsewhere. These are the facts of [EMW, Lemma 2.7], [EMW, Definition 15.11] and [EMW, Lemma 15.12]; the statement about division by $\xi$ is the computation used in [EMW, (15.10)] and in the proof of Lemma 15.12. Sum and product rules below follow by expansion modulo $\xi^2$. In particular if a lift $T$ of an algebraic unit has zero error and a lift $U$ of another unit has error valuation at least $q$, then $U/T$ has that bound as well. The same holds when both errors have that bound, since integral lifts of units are invertible in the local integral ring.

For $Z^k=y$ and integral lifts $U,V$ of $Z,y$, the coefficient identity is
$$
 kZ^{k-1}\theta Z_1=\theta y_1+\theta((V-U^k)/\xi).
$$
Thus if $y$ is a scalar from an unramified extension, the bracket for $Z$ gives the bound $v(Z)-g_0-v(k)$. If $Z$ is a unit, $V$ has error of valuation at least $q$, and $V-U^{12}$ has Gauss valuation at least $w$, we get the bound
$\min(q,w-g_0)-v(12)$.

To compute in the chart of W5, use $Z=z_\pm$ or $z_\pm^{-1}$ integral as appropriate. Inversion interchanges the two split coordinates. All entries of $P_0$ lie in an unramified extension of $F_0$: they lie in $K=F(\zeta)$, and $K/F$ is unramified at every finite place because the discriminant of the basis $1,\zeta$ over $F$ is $(\zeta-\zeta^{-1})^2=-1$. A chart with unit denominator is therefore a fractional linear transformation with integral unramified coefficients and unit denominator. By [EMW, Lemma 15.12] the defect estimate for $Z$ passes to the chart. For active flags the following stronger statement is useful. If $Z$ is unramified with $v(Z-t)\ge c>0,\ t\in\mu_{12}$, use the flag $[L(t)]$ as in [EMW, §15.4]. Its unimodular basis gives an unramified parameter $s$ of valuation at least $c$, by the determinant $-i(Z-t)$. The scalar and bracket lifts each have Gauss valuation at least $c$, so $d'\ge c-g_0$. We use active flags only in the original chart $Z=z_\pm$.

### L2. Primes greater than 3

Here $p>3$. In W2 the factors $a,b,D$ are supported on 2 and 3. Hence $Y,T_\pm$ are units, $T_\pm$ are unramified and $T_+-T_-$ is a unit. If $p\mid N$, neither branch term is divisible by $p$, so $Y$ is unramified as well. Exactly one of the two differences in W3 has valuation $m=v_p(N)$, the other zero. Twelfth roots of units are unramified over the unramified field, with the twelve roots of unity distinct in the residue field. The close ratio therefore gives $v(z_\pm-t)=m$ for one $t$ and the active bounds $c=m,\ d'=m-1$. The other mark has zero defect.

If $p\nmid N$, a unit $\sqrt{E_0}$ is unramified. Otherwise $v(E_0)\ge2$ because both branch terms are squarefull. The square-root estimate in L1 gives $v(\theta(\sqrt{E_0})_1)\ge v(E_0)/2-1\ge0$. Thus the units $Y/T_\pm$ admit integral lifts with integral error. In the coefficient identity for the twelfth root, the bracket and the chosen lift have matching evaluations, so their difference there is divisible by $\xi$ in the integral ring. The derivative is a unit. Both resulting defects are zero.

### L3. At 2

We first show that $Y,T_\pm$ have integral lifts with errors of valuation at least $1/2$, each within Gauss valuation at least 1 of an odd-order root of unity. For $D=1,3$ the expressions have an odd rational constant part plus $2\sqrt v$ times a 2-adic unit for an integer $v$ with $v_2(v)\ge1$. Indeed each of $ab,E_0$ is even in these rows. For $D=4$ the branch terms are consecutive multiples of four. Put $u=(N+a)/4$. Then $Y=2u+1+2\sqrt{u(u+1)}$ for a choice of radical sign. In these rows $T_\pm=(\pm1\pm\sqrt{-3})/2$ with signs as appropriate, so each is a cube root of unity or its negative. They lie in the unramified extension, and the possible negative sign changes the value by a multiple of 2.

Here is the required positive error estimate for the radical terms. If $v_2(v)\ge2$, lift the radical by its bracket. L1 gives $v(\theta(\sqrt v)_1)\ge v_2(v)/2-3/2$. Multiplication by 2 suffices. If $v_2(v)=1$, write $v=2w$. A square root of the odd unit $w$ is unramified over $F_0$. In fact $i$ is unramified over $F_0$, $\sqrt5$ is unramified by the simple-root equation $t^2-t-1=0$, and the four unit classes modulo eight are those of $1,-1,5,-5$, with all units $1\bmod8$ squares. Put $j^2=i$. Then $\sqrt2=(1+i)/j$ up to sign. We have $v(j-1)=1/4$ from $(1+(j-1))^2=i$ and $v(i-1)=1/2$. Use $J=1+[(j-1)^\flat]$ as lift. The scalar lift of $i$ differs from $J^2$ by Gauss valuation at least $1/2$. L1 gives error at least $-1$ in valuation for $j$. Thus $2(1+i)\sqrt w/J$ has error valuation at least $1/2$ and Gauss valuation $3/2$. This proves the assertion for all the displayed radical terms, including either sign. Odd rational constants differ from 1 by valuation at least 1.

Take the quotient lifts, so a lift $V$ of either $R=Y/T_\pm$ differs from an odd-order root by Gauss valuation at least 1 and has error valuation at least $1/2$. Let $\omega$ be the odd-order root lifting the residue of $Z=z_\pm$. Then $\omega^{12}$ is the indicated odd-order root. Since the first odd binomial coefficient beyond the constant in the twelfth power is at degree 4, $v(Z-\omega)\ge1/4$. Otherwise the term of degree 4 would have uniquely least valuation below 1. In $U=\omega+[(Z-\omega)^\flat]$ the same expansion gives $G(V-U^{12})\ge1$, with $G$ the Gauss valuation. L1 now yields
$$
 v(\theta Z_1)\ge\min(1/2,1-1/2)-2=-3/2.
$$

### L4. At 3

Every square root of a rational 3-adic number lies in the maximal unramified extension of $F_0$, since $\sqrt3\in F_0$ and square roots of units are unramified. Thus $Y,T_\pm$ are unramified. If $D\ne3$, they are units, so $R=Y/T_\pm$ is an unramified unit. More generally, for such a unit satisfying $v(R-\omega^{12})\ge w$ with $w=1/2$ or 1 and $\omega$ the prime-to-3 root lifting the residue of $Z$, the bound for $Z$ is $w-3/2$. Indeed the first binomial coefficient prime to 3 beyond the constant is at degree 3. Hence $v(Z-\omega)\ge w/3$ and the lift $\omega+[(Z-\omega)^\flat]$ has twelfth power within Gauss valuation at least $w$ of the scalar $R$. This proves the claim by L1. For $D\ne3$ one can take $w=1/2$ since the unramified field over $F_0$ has value group $\frac12\mathbb Z$.

If $D=3$, $E_0,ab$ are units congruent to 1 modulo 3, so both square roots already lie in $\mathbb Q_3$. The valuations from W3 give one ratio with valuation of absolute value 2. Choose its integral orientation. For that root $v(Z)=1/6$, so L1 gives $1/6-1/2-1=-4/3$. The unit ratio belongs to $\mathbb Q_3$. When $3\nmid N$, take $w=1$ since its prime-to-3 representative is $1$ or $-1$, giving defect at most $1/2$.

When $m=v_3(N)\ge2$, let $T$ have the same valuation as $Y$. Then $v(Y/T-1)=m$. Indeed if both have valuation 1, $v(Y-1/T)=-1$, and if both have valuation $-1$ the same equality holds. Substitute in the product identity in W3. The series for the 3-adic logarithm and exponential give a twelfth root of $Y/T$ congruent to 1 to depth $m-1$ in $\mathbb Q_3$, since division of the log by 12 leaves valuation at least $1>1/2$. Every choice of the root differs by a twelfth root of unity. This supplies the active bounds $c=m-1,\ d'=m-3/2$.

## 4.2 Upper neighbours and the exact exclusion

Use the offsets in `verify/diameter/positions.txt` in the order of W2. Let $k$ be the squarefree part of $N$, so $N=k^3 j^2$ for an integer $j>0$. In each row $N$ is odd, $g$ is positive and prime to $N$, and $N+g$ must be squarefull. For $N\le g$ test the possible positive values directly after the residue test. For $N>g$ we use Lemma 4 and the enumerations of §3.4 (S1–S4) with the following inputs and changes.

| upper gap $g$ | allowed exceptional prime $l$ | bits |
|---:|---:|---:|
|2|1|104|
|4|1|104|
|1|2|96|
|3|2|96|

The step $D$ of that pair argument means $g$ here. Its squarefree part $b$ means $k$. When $g$ is odd we deliberately allow 2 as exceptional and impose no divisibility-by-four condition on the center. The corresponding ideal proof uses just the parity restriction where applicable and the factorization of the *upper* neighbor away from $l$. On the odd centers needed here the weight in the enumeration is $k$, since $\gcd(k,l)=1$. All the bounds and ideal equations apply.

Do not impose a simple-prime test on $N-g$. In the first code this test exists in the direct branch. `verify/diameter/replay.py` sets its switch above every enumerated $b$, so that only the lattice branch runs. The second program checks just the upper neighbor in both branches. Its direct subset starts at $k=14336$, with the largest center bounded there by $2^{104}/14336^3<2^{63}-4$ for $l=1$ or $2^{96}/7168^3<2^{63}-4$ for $l=2$, even when allowing even centers before filtering. Both programs retain only odd centers in their output lists through the driver. Their command blocks extend to $k>l\,2^{h/6}$ or the last integer before this strict inequality. Every input between the bounds is accounted for.

The full runs use 1,050 and 316 blocks. The first and second lists agree on all 70 labels $(g,k,N)$. The rest of the calculation uses these necessary-condition lists and includes the small cases $N\le g$ independently. For each row the first number is $A=N+\min(0,a)$. Require $A>0$ and the indicated residue $A\bmod4$, and test the three entries $A,A+s,A+t$. `verify/diameter/tests.txt` lists all 54 resulting tests with one of the three entries and a prime dividing that entry exactly once. The recursive certificates in `verify/diameter/primes.txt` verify all primes beyond 2. Each line specifies $p$, a base $a$, and all prime divisors $q$ of $p-1$. The verifier checks the completeness of the factor list by division, $a^{p-1}=1\bmod p$, and $\gcd(a^{(p-1)/q}-1,p)=1$ for every $q$. Thus $a$ has order $p-1$ modulo every prime factor of $p$, proving $p$ prime by induction. These 54 obstructions exclude every row. This proves Computational result 7, and with Proposition 6 the inequality $C-A\ge5$ of Theorem 2.

# 5. Proof of Theorem 2: the equality case

### V1. Reduction

This section assumes (H) in the form used in W1, including the relative spectral comparison of M2–M5 and the local apparatus of L1. No assumption on the spacing of primes or on the distribution of squarefull numbers is used. We show that the only three squarefull numbers of spread at most $5$ are $4,8,9$.

**Proposition 8 (Cutoffs for spread five; conditional on (H)).** *Assume (H). Let $A<B<C=A+5$ be squarefull, and choose $N$, $g$ and the family as in the table of V1 below, with $k$ the product of the primes dividing $N$ to odd order. Then $Nk^q<2^h$ for each row $(q,h)$ of the table in V4 that belongs to the family.*

**Computational result 9 (Finite exclusion for spread five).** *Within the bounds of Proposition 8 (made explicit in V9), the only triple of squarefull numbers $A<B<A+5$ is $(4,8,9)$.*

Proposition 8 is proved in V1–V4 with the local estimates V5–V8 of §5.1, and Computational result 9 in V9–V12 (§5.2). With §4 they give Theorem 2.

By §4 (Proposition 6 and Computational result 7) the only remaining triples have the form $(A,A+s,A+5)$ with $1\le s\le4$. Removing residues 2 modulo 4 leaves the rows below. Write $r=A\bmod4,\ N=A+i,\ D=b-a,\ k=\prod_{v_p(N)\text{ odd}}p$. The other numbers are $N+a,N+b$. Choose $g$ as the positive offset used for the lattice search. The last column indexes the cutoffs in V4.

| $s$ | $r$ | $i$ | $a$ | $b$ | $g$ | family |
|---:|---:|---:|---:|---:|---:|---:|
|1|0|1|−1|4|4|1|
|1|3|0|1|5|5|1|
|2|3|2|−2|3|3|0|
|3|0|3|−3|2|2|0|
|4|0|0|4|5|5|1|
|4|3|0|4|5|4|1|

Always $\gcd(N,g)=1$. Indeed $N$ is odd at even $g$, and two squarefull numbers differing by a prime $p$ cannot both be divisible by $p$, since both would be divisible by $p^2$. For the same reason $3\nmid N$ in family 0. Each cutoff $Nk^q<2^h$ below follows immediately from $k^3\le N$ if $N<2^{58}$, so take $N\ge2^{58}$.

### V2. The two marks

Use W3, in particular
$$
 E_0=(N+a)(N+b),\quad Y=(2N+a+b+2\sqrt{E_0})/D,\quad
 T_\pm=(a+b\pm2\sqrt{ab})/D,
$$
$$
 z_\pm^{12}=Y/T_\pm,\qquad (Y-T_+)(Y-T_-)=4NY/D .
$$
Put $R_\pm=Y/T_\pm$. At infinity $4(N-5)/D\le\max(|Y|,|Y|^{-1})\le4(N+5)/D$ and $1/20\le|T_\pm|\le20$. Thus the larger of $|R|,|R|^{-1}$ exceeds $2^{53}$ for either ratio. This gives nonreal marked lines $P_\pm=[L(z_\pm)]$ at every embedding and the same archimedean sum rule as W3.

Here $D=1,4,5$. For 4 both traces are integral. When $D=5$, the offsets are congruent nonzero residues modulo 5. The branch terms are also congruent nonzero residues, being squarefull with difference 5. Thus $Y,T_\pm$ have traces of valuation $-1$ at 5 and norm product with their respective reciprocals equal to 1. Their valuations are $1$ or $-1$. One ratio has absolute valuation 2 and the other is a unit. Away from $D$ both ratios are units. Hence W3 gives
$$
 h(P_+)+h(P_-)<\tfrac1{12}(\log N+\log 4)+.003.
$$
The finite cost $\log5/12$ at $D=5$ cancels the archimedean saving there. The error uses $5/(12N)+2^{-53/6}<.003$.

### V3. Comparison

Use the order pattern $1,2,1,2,1$ on successive frequency intervals starting at 1. The profiles are given by the table `Z0` of `verify/span/margins.py`, reproduced in Table 6.

**Table 6.** Order profiles for spread five. The five interval endpoints after $1$ (the orders are $1,2,1,2,1$) and the three weights for $d'/c\ge1/2,\ 2/3,\ 1$.

| family | $q$ | $h$ | endpoints after $1$ | weights |
|---:|---:|---:|---|---|
| 0 | 0 | 121 | 1.698, 4.318, 7.711, 9.945, 10.936 | .16849, .17974, .20000 |
| 0 | 2 | 123 | 1.772, 4.658, 7.325, 9.820, 10.908 | .16694, .17651, .20000 |
| 0 | 3 | 135 | 1.919, 5.109, 6.741, 9.506, 10.834 | .16567, .17530, .20000 |
| 1 | 3 | 121 | 1.734, 4.937, 6.215, 9.000, 9.974 | .17583, .18598, .21500 |
 Denote the resulting comparison fee by $\Phi$ (we use a rational upper bound) and the mass fraction $\int\mathbf1_{\rm double}\,du/u^2$ divided by total order mass by $\theta$. The formulas of M3–M5 apply unchanged. The endpoint is below 11 and 5 and 7 are inert, so only ratios $2,4,8,3,9$ occur in the scalar contacts.

For contact $c$ and $d'/c$ at least $1/2,2/3,1$, respectively, use the corresponding weight times $c\log p$. Write $g_2,g_3,g_*$ for rational lower bounds on their respective rates per $c\log p$ from M4. All are below .14. As in W4 the contribution of each mark, summed with local place weights, is at most $h(P)+\Phi$. In the unstable case use
$\gamma=.28\max(\text{weights})/\min(\text{weights})$. A single flag carries more than half the active mass. The wedge argument of W4 (the proof of [EMW, Lemma 15.8], used as explained there) gives an upper bound $\gamma(h(P)+\tfrac12\log 2)$ for the active contributions. The script checks $\gamma<1,\ \gamma\log 2/2<\Phi$. Inactive contributions used here are nonpositive. Write $L_p(\Delta)$ for the inactive cost of W5 in units of $\log p$, using the new profile at 2 or 3. At 5 the isolated bound is $\theta\Delta$.

### V4. Sum and cutoffs

Put
$$
 \alpha=\min\{g_2-1/12,(3g_3-1/4)/(3+q)\}-10^{-7},\qquad
 \beta=\alpha+1/12 .
$$
At each $p\mid N$ with $m=v_p(N)$, ask the two marks together for
$m\beta+q\alpha\mathbf1_{m\text{ odd}}$ in units of $\log p$. The local estimates V5–V8 of §5.1 supply this for ordinary active primes, since $g_2>\beta,\ g_3>\beta+q\alpha/3$. Other places contribute at least zero except for the following allowed costs, which include any active shortfall.

* Family 0 has $C_2=2L_2(3/2),\ C_3=2L_3(1),\ C_5=5\theta/6$.
* Family 1 has $C_5=\theta$. At 3 put
$$
 C_3=L_3(1/2)+\max\{L_3(1/2),2\beta-g_2,3\beta+q\alpha-2g_3\}.
$$
For $m\ge3$ the rate $g_3$ covers the further slope and the odd surcharge is largest already at 3. At 2 put
$$
 C_2=\max\{2L_2(3/2),\,2\beta+2L_2(1/2),\,3\beta+q\alpha,\,
 4\beta-2g_*,\,5\beta+q\alpha-3g_*\}.
$$
Here the last two terms cover all $m\ge4$ by parity and $g_*>\beta$.

Both comparisons and V2 give
$$
 \alpha\log(Nk^q)<2\Phi+.003+\tfrac1{12}\log4+\sum_{p=2,3,5}C_p\log p
 < h\alpha\log2 .
$$
The last inequality uses rational enclosures in `verify/span/margins.py` with the W5 integral, logarithm bounds and the lower bound for $\gamma$ in `verify/span/input/`. Each line of this table applies separately. All three constraints on family 0 must hold simultaneously.

| family | $q$ | $h$ | upper bound on the middle expression divided by $\alpha\log2$ |
|---:|---:|---:|---:|
|0|0|121|120.63|
|0|2|123|122.67|
|0|3|135|134.50|
|1|3|121|120.27|

This proves Proposition 8. The finite test of §5.2 uses the integral caps inclusive.

## 5.1 Local estimates

Use W3–W5 and L1–L4, in particular the coefficient identity of L1. Normalize $v(p)=1$. A defect at most $\Delta$ means an error coefficient of valuation at least $-\Delta$ in an integral chart. At positive contact a twelfth root near $t\in\mu_{12}$ gives the corresponding flag in the original chart. The carrier of a contact can vary with the place. At a fixed place the chosen flags are defined over $\mathbb Q(\sqrt3)$, and the chart and flag work at each embedding inducing it. This uses through its proof the argument in [EMW, §15.4] (paragraph "Active places"): any two embeddings inducing $v$ differ by a local Galois automorphism, which preserves the valuation and the maximal unramified extension of $F_0$; that argument is not a numbered statement and is repeated here.

### V5. Primes at least 5

At $p>5$ apply L2, since $abD$ is a unit. Either both defects vanish or $m=v_p(N)\ge2$, giving one active $c=m,d'=m-1$ and the other defect zero.

At 5 with $D=5$, both $E_0$ and $ab$ are squares of units in $\mathbb Q_5$ by their residues. Orient the nonunit ratio by inversion if necessary. Its twelfth root then has valuation $1/6$, with defect at most $5/6$ by L1 since the ratio is rational over $\mathbb Q_5$. The other ratio is a unit and its twelfth roots are unramified. For $5\mid N$ let $T$ have the valuation of $Y$. Then $v(Y-1/T)=-1$. The product identity gives $v(Y/T-1)=m$, hence one flag with $c=m,d'=m-1$.

At 5 with $D=1$ or 4, the distance 5 from another squarefull number forces $5\nmid N$. Here $v(ab)=1$. The $T_\pm$ are units with defect at most $1/2$ by L1. The radical in $Y$ is unramified if a unit and has zero defect otherwise, since then $v(E_0)\ge2$. Both ratios and their twelfth roots have defect at most $1/2$, the twelfth-power derivative being a unit.

### V6. At 3

Here $D$ is a unit in both families. In family 0, $3\nmid N$, so L4 with $w=1/2$ gives two defects at most 1. In family 1, $ab$ is a unit. Thus $T_\pm$ are unramified already over $\mathbb Q_3$. The radical in $Y$ is either unramified over $\mathbb Q_3$ or of valuation at least 1, since $N+a,N+b$ are squarefull. Consequently both unit ratios are within valuation at least 1 of their prime-to-3 representatives, and belong to the maximal unramified extension of $\mathbb Q_3(\sqrt3)$. L4 with $w=1$ gives defect at most $1/2$.

If $m=v_3(N)\ge2$, the branch terms are units as well, so all radicals are unramified over $\mathbb Q_3$. The two $T$'s have unit difference. Exactly one ratio satisfies $v(R-1)=m$. Taking a twelfth root by the logarithm as in L4 gives $c=m-1,d'=m-3/2$. The other mark retains the inactive bound. For $m=2$ the derivative ratio is $1/2$, and for $m\ge3$ it is at least $2/3$.

### V7. At 2 with odd $N$

Both defects are at most $3/2$. Indeed when $D=1,5$ both $ab$ and $E_0$ are even, as needed for L3. When $D=4$, the branch terms are successive multiples of four and L3 applies to $Y$. Now $T_\pm=(3\pm\sqrt5)/2$, units in an unramified extension of $\mathbb Q_2$, as is seen from $t^2-3t+1$. Their scalar lifts have Gauss distance of valuation at least 1 from the odd-order representatives. The quotient and binomial estimates of L3 still apply.

### V8. At 2 with even $N$

Only the row $s=4,r=0$ occurs. Put $m=v_2(N)\ge2$. Then
$$
 Y=2N+9+2\sqrt{(N+4)(N+5)},\quad T_\pm=9\pm4\sqrt5 .
$$
These are units. The $T$'s have difference of valuation 3. The two depths $w_\pm=v(R_\pm-1)$ therefore sum to $m+2$ and are both $(m+2)/2$ if $m<4$. For $m\ge4$ they are $3,m-1$, in either order.

If $m=2$, then $v(E_0)\ge3$. A lift of $2\sqrt{E_0}$ has Gauss valuation at least $5/2$ and error valuation at least $3/2$. For valuation 3 factor out one extra 2 and apply L3 to $2\sqrt{E_0/4}$, and for larger valuation use L1 directly. Thus a quotient lift $V$ differs from 1 by Gauss valuation at least 2 and has error valuation at least $3/2$. For $Z^{12}=R$ choose a twelfth root of unity $t$ with the residue of $Z$. Then $v(Z-t)\ge1/2$, since below this depth the degree-four term in the binomial expansion would uniquely dominate, giving depth less than 2. With $U=t+[(Z-t)^\flat]$ using the scalar lift of $t$, the twelfth power differs from 1 by Gauss valuation at least 2. Thus L1 gives defect at most $1/2$ for each mark.

If $m\ge3$, then $v(E_0)=2$. Its radical is unramified over $F_0=\mathbb Q_2(\sqrt3)$ by the odd unit argument of L3. The ratios are therefore unramified over $F_0$.

For $m=3$, each depth is $5/2$. Choose a closest $t\in\mu_{12}$ to $Z$ and put $c=v(Z-t)$. Exactly four roots of unity reduce to the same residue and the other eight have distance of valuation zero. Among those four the other three have distances from $t$ of valuations $1/2,1/2,1$. Summing the valuations of the twelve factors of $Z^{12}-1$, we get at most 2 for $c\le1/2$, at least 3 for $c\ge1$, and $2c+1$ in between. Thus $c=3/4$. Use the scalar lift of $R$ and again $U=t+[(Z-t)^\flat]$. In $U^{12}-1$ the Gauss valuation is at least
$\min(2+c,1+2c,4c)=5/2$. This gives zero defect for both marks.

Finally suppose $w\ge3$ is one of the two depths. For $w>3$ a twelfth root congruent to 1 to depth $w-2$ exists by the 2-adic logarithm and exponential. For $w=3$ take one square root $u$ by logarithm to depth 2, then take a square root $1+2t$ by solving $t^2+t=(u-1)/4$ in an unramified extension. Its derivative is a unit. The remaining cube root congruent to 1 modulo 2 exists by Hensel's lemma. In either case all the twelfth roots differ by unramified roots of unity over $F_0$. We obtain contact at least $c=w-2$, a positive integer. The active parameter $s'$ of L1 is unramified of valuation at least $c$. Write $s'=\pi^{2c}v$ with integral unramified $v$. The even-power expansion of [EMW, §15.4], equation (15.10), gives derivative valuation at least $c$, since the second summand has valuation at least $(2c-1)/2+1$. Thus take $d'=c$. For $m\ge4$ the two contacts sum to at least $m-2$.

## 5.2 Finite exclusion at spread five

### V9. Partition

The six rows in V1 prescribe a central squarefull number $N$ and the offsets $a,b$ to the other two. Write $N=k^3j^2$ with $k\ge1$ squarefree and $j\ge1$. This follows by removing one cube for each prime of odd exponent. For $N\le g$ include every $N$ by hand in the last test. For $N>g$ require $\gcd(N,g)=1$. With the prime-to-three condition of V1, the full list of necessary conditions for the lattice stage is as follows. The C++ programs of §3.4 write $b,D$ for $k,g$ respectively. The auxiliary $l$ specifies where $N+g$ may have a simple prime. We relax at 2 for odd $g$. There is no relaxation of $N$.

| $g$ | $l$ | upper bound $U$ on $N$ | extra tests on $k$ |
|---:|---:|---|---|
|2|1|least of $2^{121}$, $2^{123}/k^2$, $2^{135}/k^3$|$k\equiv3\bmod4$, $3\nmid k$|
|3|2|same|$k\equiv1\bmod4$|
|4|1|$2^{121}/k^3$|none|
|5|2|$2^{121}/k^3$|none|

The first two residue conditions follow because $N$ is odd, hence $N\equiv k\bmod4$. Use the floor of the upper bound everywhere. Since $k^3\le N$, the first two cases have $k<2^{23}$, the others $k<2^{21}$.

### V10. Small squarefree parts

For $1\le k<2^{17}$ use the two quadratic lattices of Lemma 4. Its proof requires only the coprime pair with $N>g$, $N+g$ squarefull away from $l$, and $l=2$ when $N+g$ is even, all true here. With $B=gk,\ M=N+g$ it gives the norm and integral multilinear form tests there. For $g=3$ we have $4\mid M$, $B\equiv3\bmod4$, so only $\tau=2$ is necessary. For $g=5$ allow all parity cases, irrespective of the ultimate residue of $N$.

Use S2–S4 for lattice enumeration and pruning. In those formulas the central cube is now $k^3$ and the upper bound is from V9. The C++ sources are produced by `verify/span/widen.py` from the programs of §3.4 (`verify/span/input/pairs.cpp`, `alternate.cpp`) by textual substitutions. Every substitution checks its context for uniqueness. These are the changes relevant to completeness.

* Both code paths force the entire short range through lattices. Both set the parameter denoted by $b_0$ to $k$ and use V9. For $k<4096$ the third bound of the minimum is redundant because $2^{135}/k^3>2^{123}/k^2$. At and above this threshold one program shifts a quotient and its remainder by 15 bits separately, the other performs twelve further binary divisions from $2^{123}$. The intermediate quotients fit since $k^3\ge2^{36}$ there.
* In the second enumerator the lower end of the reduced-index loop is now $\max(1,2X/\tau)$. This includes every required index by S2. The interpolation sums use wider temporaries. Both programs enforce checked narrowings and arithmetic traps. Root arguments are below $2^{123}$, since the cap plus $g$ is at most $2^{121}+5$. The enlarged trial square, cube and fifth powers fit in signed 128 bits. The first program corrects floating seeds with integer inequalities and the other uses binary trials.
* Each block ends with its limits, counts as in S4 and zero direct counts. `verify/span/lattice.py` checks every footer, records the sorted union of labels $(g,k,N)$, and keeps the two algorithms' counts separately. Rerunning both is essential. Matching counts alone would give no proof of coverage.

### V11. Large squarefree parts

For $k\ge2^{17}$ the third bound in the first two rows implies $Nk^2\le2^{118}$ and $N\le2^{84}$. Thus only the bound $Nk^3\le2^h$, $h=135$ or $121$, is needed. Here $N\pm5$ is positive and smaller than $2^{85}$.

`verify/span/rough.cpp` sieves square divisors, tests the squarefree parameter and computes $j\le\lfloor\sqrt{2^h}\rfloor/k^3$. The exact square-root constants are checked in `verify/span/direct.py`. For $g=2,3,4$ the loop uses odd $j$. For $g=5$ it uses all $j$ coprime to 5, testing the actual residue of $N$. For 4 the two possible residues 1 and 3 select offsets $(-1,4),(4,5)$ respectively. For 5 the residues 3 and 0 select $(1,5),(4,5)$. The first two rows of V9 select $(-3,2),(-2,3)$. The test rejects a simple prime in either neighbor. Odd-prime divisibility uses an inverse modulo $2^{128}$ checked by multiplication. As in S1, the residue of $n p^{-1}$ is $\le\lfloor(2^{128}-1)/p\rfloor$ exactly for divisibility, in which case it equals the quotient. Floating root seeds receive exact integer corrections.

`verify/span/stepwise.cpp` uses trial square divisors, binary long division for $2^{135}/k^3$, an unsieved loop over $j$, and the six position rows indexed by $g,N\bmod4$. For each prime it evaluates the residue of $N$ from two digits in base $2^{44}$ and shifts by each offset. The upper digit is below $2^{40}$ and the prime below 155001. After previous prime factors are removed the divisibility test remains equivalent. Each actual division uses the current remainder. Residual roots use binary trials.

Both algorithms remove full powers of successive primes and reject exponent one. They may stop at different times on each number. Once the next prime has fifth power larger than the remainder, at most four prime factors counted with multiplicity remain. A squarefull remainder must then be a square or a cube, and each such remainder is squarefull. The prime tables exceed the necessary threshold. Both programs use undefined-behavior traps, with intentional unsigned modular arithmetic in the first. `verify/span/direct.py` requires a complete footer and no surviving triple on every block.

### V12. Endpoints and obstructions

`verify/span/verify.py` checks adjacency and endpoints of each of the four sweeps. It compares both lists of labels, and separately the counts of direct inputs for each gap. For each position row take all labels of its gap together with $1\le N\le g$. Keep those with $A=N-i>0$ and $A\bmod4=r$. Deduplicate the pairs $(A,s)$. For each pair except $(4,4)$, `verify/span/tests.txt` supplies $A,s,z,p$ with $z\in\{A,A+s,A+5\}$ and $p\mid z,\ p^2\nmid z$. The recursive certificates in `verify/span/primes.txt` prove primality starting at 2, using complete factorization of $p-1$ and a single unit of order $p-1$ modulo every prime divisor of $p$. Indeed the order forces each such divisor to be at least $p$.

Independent reconstruction computes the cuts using jumps in reciprocal frequency and a separate log series. In W5 each anchored expression is concave in the defect, since the minimum of affine functions is concave and each second reading adds the minimum of zero and another concave function. Its minimum is at an endpoint. The second evaluation uses only those endpoints. It also rebuilds the eligible triples and factors all three entries independently of the certificates. `verify/span/stress.py` compares an overlapping small range with direct generation, restores the excluded endpoint $N=4,g=5$ to both direct programs as a positive control, and requires corrupted files and optimized interpreter calls to fail.

# 6. Verification

All programs are in `verify/` of the archive. They need Python 3.12 with SymPy and joblib (python-flint only for the optional certificate generators) and a C++20 `clang++` with the undefined-behaviour sanitizer in trap mode. Set `PY` to that interpreter. Every Python program starts by refusing to run under `python -O`, every printed success line follows assertions that can fail, and the C++ programs are compiled with traps on signed overflow and undefined behaviour. The wrapper `verify/run.py` runs one step inside its folder and removes only joblib progress lines, temporary paths and wall-clock times from the output, so that a rerun can be compared with the archived log line by line.

**Table 4.** Replayed steps. Each was rerun from a fresh unzip of the archive; the logs are in `logs/`. Times are for an Apple M5 Max with 4 worker processes.

| Log (time) | Arguments of `"$PY" run.py` (in `verify/`) | What it checks |
|---|---|---|
| `height` (0.0 s) | `minimum input/cutoff.py` | M5–M6 integrals and the 30 cutoff rows, rational arithmetic |
| `height_independent` (0.0 s) | `minimum input/independent_height.py` | the same by jumps of the reciprocal profile and another log series |
| `height_stress` (0.3 s) | `minimum input/height_stress.py` | mutated rows and -O runs must fail |
| `minimum_verify` (0.0 s) | `minimum verify.py` | T2 rows, coverage, 343 obstructions, Pratt certificates |
| `minimum_pairs` (30.3 s) | `minimum sweep.py pairs` | first lattice/direct search of §3.4, all counts reproduced |
| `minimum_second` (96.7 s) | `minimum second.py` | second, independent search of §3.4; candidate lists equal |
| `minimum_stress` (7.5 s) | `minimum stress.py` | direct generation on small caps, corrupted certificates |
| `diameter_bounds` (0.0 s) | `diameter bounds.py` | W5 loss integrals at 2 and 3 |
| `diameter_pairs` (60.1 s) | `diameter replay.py pairs` | first search for W7 (upper neighbours) |
| `diameter_alternate` (76.8 s) | `diameter replay.py alternate` | second search for W7 |
| `diameter_check` (0.1 s) | `diameter checkpairs.py` | 54 obstructions, 22 certificates, both label lists |
| `diameter_stress` (1.7 s) | `diameter stress.py` | corrupted tables, reconstruction, small lists |
| `span_margins` (0.1 s) | `span margins.py` | V3–V4 profiles and the four cutoffs |
| `span_rough` (70.8 s) | `span direct.py rough` | V11 direct search, first program |
| `span_stepwise` (1.7 min) | `span direct.py stepwise` | V11 direct search, second program |
| `span_verify` (0.0 s) | `span verify.py` | V12 coverage, 59 obstructions, 33 certificates |
| `span_independent` (0.8 s) | `span independent.py` | second integration, independent factorization |
| `span_stress` (2.5 s) | `span stress.py` | damaged tables, positive controls at 4, 8, 9 |

The last line of each output other than a checksum (`sha256`) line, copied from `logs/`; lines longer than 84 characters are cut here and given in full in the logs:

```
height: Cutoff rows 30 maximum bits 104
height_independent: Independent jump integral and 30 cutoff rows agree
height_stress: Height tests rejected 8 mutations and three optimized runs
minimum_verify: Unique equality case 1 25 49 among the common lists
minimum_pairs: pairs totals 11674206 171463018 502473497 5318791723 4838976 25060...
minimum_second: Sets agree on every row
minimum_stress: alternate 32 small rows, 3 splits, 137 labeled pairs, 1 positive ...
diameter_bounds: Integrated losses rounded to seven places 0.286425 0.0639575 0.2...
diameter_pairs: pairs counts 37328690 347119111 1000924671 9069119232 0 0 457 dis...
diameter_alternate: alternate counts 3331714 329338461 657784313 17737982114 1053...
diameter_check: 70 matched labels. Triple tests and prime certificates beyond 2 5...
diameter_stress: Small upper-neighbor lists agree 16
span_margins: All four bounds and six positions checked
span_rough: rough totals 640531685 43253790 0 seconds <t>
span_stepwise: stepwise totals 640531685 16154330 0 seconds <t>
span_verify: Labels, exclusions, prime certificates beyond 2, direct tests by gap...
span_independent: Independent factorization of 75 labels and 60 eligible triples....
span_stress: Both enlarged controls recover 4,8,9
```

**What the programs check.** `minimum/input/cutoff.py` and `minimum/input/independent_height.py` evaluate the integrals of M5 and the table of M6 in rational arithmetic, by two different integration schemes, and assert every cutoff row; `height_stress.py` rejects 8 mutated rows. `minimum/verify.py` checks the step-24 rows of T2, the coverage of every row by the two searches, the obstruction list and the Pratt certificates. `minimum/sweep.py pairs` and `minimum/second.py` compile and run the two independent C++ searches of §3.4 and assert that every block reproduces the archived counts and candidate list; `minimum/stress.py` compares both with direct generation of $u^2v^3$ and $lu^2v^3$ on small caps, corrupts certificates and coverage, and refactors every survivor. The `diameter/` and `span/` programs do the same for §4 and §5: `bounds.py` and `margins.py` evaluate the cutoff inequalities of W5–W6 and V3–V4 in rational arithmetic, `span/independent.py` recomputes them by a second integration and refactors every eligible triple without the certificates, `replay.py` and `direct.py` run the searches, and `checkpairs.py` and `span/verify.py` check obstructions, certificates and coverage.

**The two long searches.** The lattice searches of V10 (`span/lattice.py pairs` and `span/lattice.py alternate`) take about 11 and 17 minutes (662 s and 989 s) with 16 worker processes on an Apple M5 Max and are not part of the routine replay; their outputs are archived as `span/pairs.counts`, `span/pairs.hits`, `span/alternate.counts` and `span/alternate.hits`, and a rerun recomputes every block and asserts equality with these files. The times above are from the first full runs of the identical programs (15 December 2026). Both searches were rerun from a copy of this archive's `verify/` tree on 23 December 2026 with 8 worker processes on a shared machine (20 and 33 minutes; the first search resumed the blocks completed by an interrupted start with the identical executable); each reproduced every archived block count and 42,560,854 lattice pairs, and exited 0. The logs are in `logs_full/`. Both found the 75 labels in `span/pairs.hits` and `span/alternate.hits`, which `span/verify.py` and `span/independent.py` check in the routine replay.

**What the programs do not check.** They do not check (H): the statements of [AS] and [EMW] in Table 2 enter only as hypotheses of the paper proofs in Sections 3–5. They do not check the deductions on paper (the choice of points, the local estimates M4, L1–L4, V5–V8 and the stability arguments); they evaluate the resulting inequalities exactly and carry out the finite exclusions. The candidate lists are necessary-condition lists: a label on a list is not a squarefull triple, and each one other than $1,25,49$ and $4,8,9$ is excluded by a prime certificate.

# 7. Scope and limits

- **Conditional.** Theorems 1 and 2 and Propositions 3, 6 and 8 assume (H), the statements of the unrefereed preprints [AS] and [EMW] listed in Table 2. If any of these statements fails, the theorems are unproved; the finite computations (Computational results 5, 7 and 9) remain valid as statements about the ranges searched.
- **How the inputs were checked.** We read each cited statement in the 14 December 2026 source at commit `d8a83e95f2784780115951f4e26343f0de305676` and checked that its hypotheses hold for our points (nonreality, field of definition, metrics, equal heights of the selected marks). We did not check the proofs in [AS] or [EMW].
- **Paper proofs.** The height comparisons, local estimates and reductions in Sections 3–5 are proved on paper. They were checked by AI referees and by the author's adversarial pass, not by a human expert, and they are not formalized in Lean. The finite parts and every numerical inequality are checked by the programs.
- **Not covered.** Longer progressions, other spacings and the asymptotic growth of $n_{k+2}-n_k$ (the strong form of Erdős problem #364 [Blo364]) are not addressed. Theorem 2 gives the exact minimum of $n_{k+2}-n_k$ over the squarefull numbers $n_1<n_2<\cdots$, namely $5$, attained only at $4,8,9$; it says nothing about growth.

# 8. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# Appendix A. The statements of (H), quoted

The following texts are quoted from the LaTeX sources of [AS] and [EMW] at commit `d8a83e95f2784780115951f4e26343f0de305676` of `openai/math` (Apache License 2.0), with macros expanded; equation and statement numbers are those of the compiled preprints. Symbols are as defined in the source; the setting needed to read each statement is quoted with it. We reproduce the statements only; their proofs are in the sources and are not checked here.

**A.1 [AS, (10.1)] and stability ([AS, §10.1]).** “Write $\mathbf a=(a_g)_g$. The mass of a line $L$ is
$$M(L)=\sum_{v:\,\alpha_v=L} n_v w_v+\frac1e\sum_g\int_{\{\Lambda_g=L\}}a_g\,dR,\qquad dR=\frac{du}{u^2}. \qquad (10.1)$$
We call the data stable if every $M(L)$ is at most half the total, allowing equality.”

**A.2 [AS, Theorem 10.2] (Independent orders).** “Let $E/\mathbb Q$ be finite Galois and totally imaginary. Use the data of Definition 10.1 with conjugation-compatible determinant-one Hermitian metrics. Assume stability for the masses in Equation (10.1). For every family $\mathbf b$ as in Equation (10.3), with real values allowed, and every partition into classes as above,
$$\sum_v n_v\big(G_v^E-w_v h(\alpha_v)\big)\le \frac1e\sum_g\int a_g h(\Lambda_g)\,dR+\frac1{2e} A_{*,\mathbf b}(\mathbf a). \qquad (10.5)\text{”}$$
Here $G_v^E$ is the local gain (10.2) of [AS, Definition 10.1], $\mathbf b$ are envelopes $b_g\ge a_g$ invariant under the group $\mathcal G^+$ generated by products of two complex conjugations ([AS, (10.3)]), and $A_{*,\mathbf b}$ is the archimedean form built from the form $A_\Gamma$ of [AS, §8.1] with the cross terms replaced as in [AS, (10.4)].

**A.3 [AS, Lemma 10.3] (Relative change of coefficients).** Setting ([AS, §10.2]): “At a fixed $v\mid p$, suppose the flag $\alpha_v$ is defined over a subfield $F\subset E$. Write $m=[F:\mathbb Q]$, $\Sigma=\mathrm{Hom}_{\mathbb Q}(F,E)$ and $d=[E:F]$. [...] Assume that the order and evaluated line depend only on the restriction to $F$,
$$a_g=a_\sigma,\qquad g\Lambda_g=P_\sigma,\qquad \sigma=g|_F. \qquad (10.6)\text{”}$$
Statement: “For a flag over $F$ and evaluated data satisfying Equation (10.6), the pivot sum over $S_F$ is well defined and
$$\frac{V_v^E}{d}-V_v^F=\frac{C_v(\mathbf a)}{d}-C_v^F(\mathbf a_F)=\frac12\sum_{\sigma\in\Sigma}(\delta_v-\delta_{v,\sigma})\int a_\sigma^2\,dR. \qquad (10.8)$$
In particular $G_v^E=G_v^F$.” Here $G_v^F$ is defined in [AS, (10.7)].

**A.4 [AS, Lemma 2.4] (Isolated layers).** “At a marked frequency $z=p^s u$ suppose
$$P(z)=[\alpha_v+t\beta_v],\qquad \nu(t)\ge c\ge0,\qquad \nu(\partial t)\ge d,\qquad d\le c.$$
Put $x=zw_v$. For orders one and two the respective contributions to $D_v^0$, expressed against $dR(z)$, are at least
$$I_1(x)=\min\{x/2,c-x/2\},\qquad I_2(x)=\min\{x,d,2c-x\}.$$
For the isolated slot the exact values are these formulas with $c=\nu(t)$ and $d=\min\{\nu(t),\nu(\partial t)\}$, allowing $c=d=+\infty$ for $t=0$.”

**A.5 [AS, §6.2] (Components of the coefficient ring).** “Thus the Chinese remainder theorem splits $A\otimes_{\mathbb Z_p}W(k_w)$ into copies of $A$. We obtain
$$S=\prod_{c=(w,\rho)} S_c,\qquad S_c=A[X]/(P_{\pi_w,\rho}(X)),$$
where the polynomial is the Eisenstein polynomial with coefficients transported via $\rho$. In this component $X$ represents $\pi_w$. [...] The component selected by $\theta_\tau$ is exactly $c(\tau)=(g^{-1}v,\mathrm{Fr}^{-s}\bar g)$.”

**A.6 [EMW, Lemma 2.7] (Infinitesimal calculation).** “The ring $A_K$ is a domain with $A_K/\pi A_K=S$. Every element has a unique expansion $a=\sum_{i\ge0}\pi^i[a_i]$ with $a_i\in S$. There is a surjective $\mathcal O_K$-algebra homomorphism $\theta_K:A_K\to\mathcal O_C$, $\theta_K([x])=x^\sharp$, $\ker\theta_K=(\xi_K)$. The function $G$ is a valuation, called the Gauss valuation. Writing $\theta=\theta_K$, we have $\nu(\theta a)\ge G(a)$, $G(\xi_K)=\nu(\pi)$ and $G|_{\mathcal O_K}=\nu$. For each finite extension $J/K$ in $C$ there is an $\mathcal O_K$-algebra map $\phi:A_K\to A_J$, called the comparison map. It preserves brackets, satisfies $\theta_J\phi=\theta_K$ and is compatible with towers, including changes of uniformizer. For an unramified extension it is an isomorphism preserving $G$. In general, for some $w\in A_J$ we have $\phi(\xi_K)=w\xi_J$, $\nu(\theta_J w)=\nu(\mathfrak D_{J/K})$. The map $\theta$ induces a surjection $\mathcal D_K=A_K[1/p]/(\xi_K^2)\to C$ with square-zero kernel. The inclusion $\overline{\mathbb Q}_p\subset C$ lifts uniquely to a $\mathbb Q_p$-algebra embedding in $\mathcal D_K$, compatibly with $\phi$. The natural map $A_K/(\xi_K^2)\to\mathcal D_K$ is injective.”

**A.7 [EMW, Lemma 15.6] (Field of the point) and (15.4).** Setting ([EMW, (15.3)]): $x=N/D>1$, $z^6-z^{-6}=2ix$, $y=z^6=ix+\eta$, $\eta^2=1-x^2$; $F=\mathbb Q(\sqrt3)$, $\zeta=\exp(\pi i/6)$, $P_0=\begin{pmatrix}1&\zeta\\1&\zeta^{-1}\end{pmatrix}$, $L(t)=(t,1)P_0$. Statement: “For any conjugate $P'_0$ of $P_0$, the projective transformation $[L(t)]\mapsto[(\zeta^jt^{\pm1},1)P'_0]$ is defined over $F$ for either sign and each integer $j$. For $z$ as in (15.3), the field $E=F([L(z)])$ is Galois over $\mathbb Q$ and totally imaginary. Its degree $k$ over $F$ is even, divides 24 and is at most 12. The $k$ images of $[L(z)]$ over $F$ are distinct.” In its proof the moduli of the split ratios are given as “$M^{\pm1}$, $M=\exp(2h)$, $h=\frac1{12}\log(x+\sqrt{x^2-1})$ (15.4)”, and “As $M>1$, the point is nonreal at every embedding.”

**A.8 [EMW, Definition 15.7] (Split height) and (15.5).** “For a nonzero row $u$ over a number field containing $F$, take the sup norm at the finite places and $\|uP_0^{-1}\|_2$ at infinity with the convention of Definition 15.5. The split height of $[u]$ is the sum of the log norms, each weighted by the local degree divided by the field degree. [...] For $t\in\mu_{12}$ the split height of $[L(t)]$ is $l=\frac12\log2$ [...]. For $[L(z)]$ the split height is
$$h_{\rm sp}=h+\tfrac12\log(1+\exp(-4h))+\tfrac1{12}\log\frac{D}{\gcd(2,D)}. \qquad (15.5)\text{”}$$

**A.9 [EMW, Lemma 15.8] (Wedge estimate).** Setting ([EMW, §15.3]): “Take a totally imaginary $E\supset F$ Galois over $\mathbb Q$, with $k=[E:F]\ge2$, and a point $[L(z)]$ defined over $E$ whose split ratios have moduli $M^{\pm1}$ with $M>1$ at every embedding. Count all $k$ conjugates over $F$ with multiplicity. Write $h_{\rm sp}$ for its split height. At every active place assume that $\alpha_v$ is a primitive $\mathcal O_F$-row representing some $[L(t)]$, $t\in\mu_{12}$.” Condition (3.3) of [EMW] reads “$\lambda=r\,(\alpha_v+s\beta_v)$, $\nu_v(s)\ge c_v$”. Statement: “Suppose (3.3) holds at every finite place for a representative $\lambda\in E^2$ of $[L(z)]$. For every $F$-line $\ell$,
$$\sum_{v\ \mathrm{active},\ F\alpha_v=\ell} n_vc_v\le h_{\rm sp}+l.$$
If $C\ge0$ and $c_v\le w_v\le Cc_v$ at all finite places, then $\rho\ge\tfrac12\sum_v n_vc_v-C(h_{\rm sp}+l)$, with the sum over finite places.”

**A.10 [EMW, (15.9)–(15.11)].** For the point of (15.3), at the primes with $m=v_p(N)\ge2$ (“active”), “the local data to be verified are”

| | $p>3$ | $p=3$ | $p=2$ |
|---|---|---|---|
| $c$ | $m$ | $m-1$ | $m-1$ |
| $d'$ | $m-1$ | $m-3/2$ | $m-1$ |

(15.9), established in [EMW, §15.4]. The even-power expansion: with $s=\pi^ju$, $u$ integral and unramified, $s^\flat=(\pi^\flat)^ju^\flat$,
$$\theta\Big(\frac{s-[s^\flat]}{\xi}\Big)=\pi^j\theta\Big(\frac{u-[u^\flat]}{\xi}\Big)+j\pi^{j-1}u. \qquad (15.10)$$
At inactive places, with $r_p=v_p(N^2-D^2)$, $\kappa=v_p(D)$, the defect $\Delta$ of $z_0$ is bounded by: $p>3$, $p\nmid D$: $\frac12\mathbf 1_{r_p=1}$; $p=3$, $3\nmid D$, $3\nmid N$: $(3/2-r_3/2)_+$; $p=3$, $3\parallel N$: $1/2$; $p=2$, $2\nmid D$, $N$ odd: $1$; $p=2$, $2\parallel N$: $1/2$; $p>3$, $p\mid D$: $(1-\kappa/6)_+$; $p=3$, $3\mid D$: $(3/2-\kappa/6)_+$; $p=2$, $2\mid D$: $(1-(\kappa-1)/6)_+$ (15.11).

**A.11 [EMW, Definition 15.11] and [EMW, Lemma 15.12] (Transfer of first-order bounds).** “For an integral algebraic element $a$ of $\mathbb C_p$, an integral lift is $Z\in A_{F_0}$ with $\theta Z=a$. Write $a=Z+\xi u$ modulo $\xi^2$ in $\mathcal D_{F_0}$ using the canonical algebraic lift on the left. For $\Delta\ge0$ say that $a$ has defect at most $\Delta$ if $V(\theta u)\ge-\Delta$ for some integral lift $Z$.” Lemma: “A defect bound is independent of the integral lift. For a common bound $\Delta\ge0$, it is preserved by sums, products and inversion of units. More generally, let $Z,Z'$ be integral lifts of $a$ with $G(Z),G(Z')\ge d'+g_0$. If the first-order coefficient relative to $Z$ has valuation at least $d'$, so does the coefficient relative to $Z'$. In particular, an integral $a$ unramified over $F_0$ has first-order coefficient of valuation at least $V(a)-g_0$ relative to $[a^\flat]$.”

# References

- **[AS]** OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf>. Not peer reviewed. (Theorem 10.2, Definition 10.1, (10.1)–(10.8), Lemma 10.3, Lemma 2.4, §6.2, (2.3), (2.4); the proof of Theorem 10.9 is followed in M3.)
- **[BBC24]** P. Bajpai, M. A. Bennett and T. H. Chan, *Arithmetic progressions in squarefull numbers*, Int. J. Number Theory 20 (2024), 19–45, <https://doi.org/10.1142/S1793042124500027>; read as arXiv:2302.03113v1 (2023). (Theorem 1.1; §7, p. 25.)
- **[Blo364]** T. F. Bloom, *Erdős Problem #364*, <https://www.erdosproblems.com/364>, accessed 23 December 2026.
- **[Cha23]** T. H. Chan, *Arithmetic progressions among \mbox{power}ful numbers*, J. Integer Seq. 26 (2023), Article 23.1.1, <https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf>. (Conjecture 4, Theorem 7.)
- **[Daw26]** dawncx0825, *Erdős 364: no three consecutive \mbox{power}ful numbers*, Lean 4 repository, commit `d1344db5b7ea267daa381975388b9969ba17aa5e` (15 December 2026), <https://github.com/dawncx0825/JSP-000300-Lean>; formal-conjectures issue #11183 and pull request #11188, <https://github.com/google-deepmind/formal-conjectures/issues/11183>, <https://github.com/google-deepmind/formal-conjectures/pull/11188>, accessed 23 December 2026. Not peer reviewed.
- **[EMW]** OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in \mbox{power}ful progressions*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf>. Not peer reviewed. (Theorems 1.1, 1.2, 3.5, 15.4, Definition 3.6, Lemma 2.7, Lemma 15.6, (15.3)–(15.5), Definition 15.7, Lemma 15.8, (3.3), (15.9)–(15.11), Definition 15.11, Lemma 15.12, §§16.1–16.2, Proposition 16.1.)
- **[FC364]** Google DeepMind, *Formal Conjectures*, `FormalConjectures/ErdosProblems/364.lean` at commit `3bc39c3ca064f803f3c959ece04039846e6b3b33`, <https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/364.lean>.
- **[Le26]** H. Le, *Power gaps between triples of \mbox{power}ful numbers*, GitHub repository, commit `fee9a634439529469da018e02df8761f6bd011a9`, <https://github.com/hieu-lee/erdos-364>, accessed 23 December 2026. Not peer reviewed.
- **[OMA26]** lefttosolve2, *open-math-agents*, GitHub repository, commit `19afb3464a` (16 December 2026), files `proofs/Erdos364.*` and `proofs/Erdos938.*`, <https://github.com/lefttosolve2/open-math-agents>, accessed 23 December 2026. Not peer reviewed.
- **[Smi26]** E. Sinclair Smith, *Erdős 364: a polynomial lower bound for the span of three \mbox{power}ful numbers*, GitHub repository, commit `22546afc0fa970dec142281f95996ceddbf97451`, <https://github.com/evnsnclr/erdos-364-strong-palomar>, accessed 23 December 2026. Not peer reviewed.
- **[Xin26]** xingmengqaq, *Three \mbox{power}ful numbers cannot cluster at subpower distances*, Lean 4 repository, commit `9074fa61012fc4b48a218d641fef6ef1ed2d803d` (12 December 2026), <https://github.com/xingmengqaq/erdos-powerful-numbers>, accessed 23 December 2026. Not peer reviewed.
