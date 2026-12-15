---
title: "The maximal orthogonality defect of $5$-dimensional HKZ-reduced bases is $328125/32768$ (computer-assisted)"
author:
  - "Aditya Reddy Pullagurla"
  - "Independent researcher, Sydney, Australia · ORCID 0009-0005-2870-4637"
date: "5 December 2026 · Zenodo preprint, DOI: to be assigned (not peer reviewed)"
geometry: margin=2.5cm
fontsize: 11pt
header-includes: |
  \renewcommand{\arraystretch}{1.6}
---

## Abstract

Let $D_n$ be the supremum of the squared orthogonality defect $\Delta(B) = \prod_i \|\mathbf{b}_i\|^2/\det(\Lambda(B))^2$ over $n$-dimensional Hermite–Korkine–Zolotarev (HKZ) reduced bases. We prove
$$D_5 = \frac{328125}{32768} = \frac{3 \cdot 5^6 \cdot 7}{2^{15}} = 10.013580322265625, \qquad \sqrt{D_5} = \frac{125\sqrt{42}}{256} \approx 3.1644241691,$$
and that the maximising lattice is unique up to similarity. The upper bound uses the known values $D_2 = 4/3$, $D_3 = 25/12$ (Porter, Dable-Heath and Ling, 2024) and $D_4 = 4375/1024$ (Li, arXiv:2608.22943v2, a preprint). The previous bounds were $8 = \gamma_5^5 \le D_5 \le 78175/5184 \le 15.080055$ (Porter, Dable-Heath and Ling, 2024, Theorem 3); the dual root lattice $D_5^*$ gives $625/64 = 9.765625$.

Method. The extremal basis joins the $4$-dimensional maximiser found by Zhixing Li (arXiv:2608.22943v2, Theorem 1.2) to an $A_3$ tail through one interior Gram–Schmidt coefficient $\mu_{5,4} = -1/3$. For the upper bound we follow Li's $4$-dimensional method (compactification, rational box covering, local maximality at sharp vertices; Lemmas 4.1–4.4 of arXiv:2608.22943v2) and add: an exact elimination of $d_5$, rational multiplier identities that prove local maximality on explicit boxes around the eight optimal bases, and a closed-form lower bound for $d_5$ from the $3$-dimensional suffix.

Verification. The lower bound is proved in Lean 4 (v4.34.1, Mathlib; no `sorry`, no `native_decide`, standard axioms only) and checked by two exact rational programs. The upper bound uses a binary certificate of $15{,}586{,}392$ bytes: a partition of the compact parameter region into $2{,}383{,}620$ boxes, each closed by one of the lemmas proved here. A C++20 verifier, written separately from the prover from the certificate format specification and sharing no code with it, replays every box with integer and outward-rounded fixed-point arithmetic (no floating point) in $9$ s on an Apple M5 Max. A second, pure-Python program checks all local-maximality identities and boxes in exact rational arithmetic, and replays a sample of $4{,}731$ certificate boxes. The analytic lemmas are proved in the text and not formalised.

For $n = 6, 7, 8$ we derive upper bounds from $D_5$ and give explicit bases for lower bounds:
$$\frac{7551193}{262144} \le D_6 \le \frac{18484375}{524288}, \qquad \frac{339803685}{3670016} \le D_7 \le \frac{3345671875}{18874368},$$
$$\frac{84611117565}{244056064} \le D_8 \le \frac{645714671875}{603979776}.$$
This is a preprint and has not been peer reviewed.

## 1. Statement

Let $B = (\mathbf{b}_1, \dots, \mathbf{b}_n)$ be a basis of a lattice $\Lambda = \Lambda(B) \subset \mathbb{R}^n$ with Gram–Schmidt vectors $\mathbf{b}_i^* = \mathbf{b}_i - \sum_{j<i}\mu_{i,j}\mathbf{b}_j^*$, squared Gram–Schmidt norms $d_i = \|\mathbf{b}_i^*\|^2$, and projections $\pi_i$ onto $\operatorname{span}(\mathbf{b}_1, \dots, \mathbf{b}_{i-1})^\perp$. Following Li (arXiv:2608.22943v2, Definition 2.1), $B$ is *HKZ-reduced* if $|\mu_{i,j}| \le 1/2$ for all $j < i$ and $\|\mathbf{b}_i^*\| = \lambda_1(\pi_i(\Lambda))$ for all $i$. We use the squared conventions of Li and of Porter–Dable-Heath–Ling:
$$\Delta(B) = \frac{\prod_{i=1}^n \|\mathbf{b}_i\|^2}{\det(\Lambda)^2} = \prod_{i=1}^n \frac{\|\mathbf{b}_i\|^2}{d_i}, \qquad D_n = \sup\{\Delta(B) : B \text{ HKZ-reduced}, \dim B = n\},$$
and $\gamma_n$ is the Hermite constant ($\gamma_n^n = \sup \lambda_1(\Lambda)^{2n}/\det(\Lambda)^2$). Decimal upper bounds are rounded up, decimal lower bounds down, and values marked $\approx$ are rounded to nearest.

**Theorem 1.** $D_5 = 328125/32768$, and the supremum is attained. After scaling to $d_1 = 1$, applying an orthogonal map, and changing signs $\mathbf{b}_i \mapsto \pm\mathbf{b}_i$ so that $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-1/2, 0]$, a $5$-dimensional HKZ-reduced basis $B$ has $\Delta(B) = 328125/32768$ if and only if $B$ is one of the eight bases $p^*(\eta_3, \eta_4, \eta_5)$, $\eta_i \in \{\pm 1\}$, of Section 3. These eight bases span the same lattice. Hence the maximising lattice is unique up to similarity.

Theorem 1 combines a lower bound (Theorem 2, Section 3) with an upper bound (Section 5). The upper bound assumes $D_2 = 4/3$, $D_3 = 25/12$ (Porter–Dable-Heath–Ling 2024, Theorem 2) and $D_4 = 4375/1024$ (Li, arXiv:2608.22943v2, Theorem 1.2, not yet peer reviewed). The upper bound is computer-assisted: Lemmas 1–5 and Proposition 3 (Section 4) are proved in the text, and a finite certificate applies them to a partition of a compact region (Section 5).

**Corollary 1** (Section 6). For $n \ge 6$,
$$D_n \le \frac{328125}{32768}\,\gamma_{n-5}^{\,n-5}\prod_{i=6}^{n}\Big(\frac{i}{4} + \frac{97}{48}\Big),$$
so $D_6 \le 18484375/524288 \le 35.256148$, $D_7 \le 3345671875/18874368 \le 177.260075$ and $D_8 \le 645714671875/603979776 \le 1069.099824$.

**Computational result 1** (Section 6). There are HKZ-reduced bases, given exactly in the attached files and checked by two exact programs, with
$$\Delta = \frac{7551193}{262144} \ge 28.805515 \ (n=6), \qquad \Delta = \frac{339803685}{3670016} \ge 92.589156 \ (n=7),$$
$$\Delta = \frac{84611117565}{244056064} \ge 346.687216 \ (n=8).$$
These are lower bounds for $D_6, D_7, D_8$; each exceeds $\gamma_n^n$ ($64/3$, $64$, $256$).

## 2. Prior work

| Bound on $D_5$ | Value | Source |
|---|---|---|
| Lower, from $\|\mathbf{b}_i\| \ge \lambda_1$ | $\gamma_5^5 = 8$ | classical |
| Lower, dual root lattice $D_5^*$ | $625/64 = 9.765625$ | exhaustive exact enumeration (this work) |
| Lower, Li's block construction $F_5(4)$ | $105/16 = 6.5625$ | Li, arXiv:2608.22943v2, Prop. 3.4 |
| Upper, Lagarias–Lenstra–Schnorr | $105/2 = 52.5$ | LLS 1990, Thm. 2.3 with $\gamma_5^5 = 8$ |
| Upper, Porter–Dable-Heath–Ling | $78175/5184 \le 15.080055$ | PDL 2024, Thm. 3 |
| **This paper** | $328125/32768 = 10.013580322265625$ | Theorem 1 |

Porter, Dable-Heath and Ling (2024, Theorem 2) proved $D_1 = 1$, $D_2 = 4/3$, $D_3 = 25/12$. In §4 of the published version they conjectured $D_4 = \gamma_4^4 = 4$, and in §4 of the arXiv version (v1) that $D_n = \gamma_n^n$ for all $n \ge 4$. Li (arXiv:2608.22943v2, Theorem 1.2) proved instead $D_4 = 4375/1024$, with a unique maximising lattice. Theorem 1 and Computational result 1 show that $D_n > \gamma_n^n$ also for $n = 5, \dots, 8$. Li's proof uses a compactification, a rational covering by $338{,}564$ boxes, and local maximality at a sharp vertex (Lemmas 4.1–4.4); our upper-bound proof follows that plan in one more dimension. Li (Theorem 1.1) also proved $\log D_n = 2n\log n - n\log\log n + O(n)$ and gave explicit lower bounds $F_n(r)$ (Proposition 3.4). Wen and Chang (2019, Theorem 4) evaluate the Lagarias–Lenstra–Schnorr bound with exact $\gamma_n$ for $n \le 8$.

Search statement. On 3 December 2026 we searched arXiv (queries for "orthogonality defect" with HKZ, Korkine–Zolotarev and KZ-reduced, and for author Zhixing Li), OpenAlex (keyword search and the works citing Li 2026, Porter–Dable-Heath–Ling 2024, Lagarias–Lenstra–Schnorr 1990, Wen–Chang 2019 and 2022, Hanrot–Stehlé 2008, Schnorr 1987 and 1994), Zenodo (the same keywords and "2608.22943"), and the web. Li's later preprint arXiv:2611.30885v1 determines the Rankin number $\gamma_{5,2}$ and does not treat $D_5$; we read only its abstract. We found no earlier determination of $D_5$ and no bound on $D_5$ sharper than those in the table; this is not a claim of priority.

## 3. The extremal basis (lower bound)

**Theorem 2.** There is a $5$-dimensional HKZ-reduced basis $B_5^*$ with $\Delta(B_5^*) = 328125/32768$. Hence $D_5 \ge 328125/32768 > 625/64 > 8$.

The basis $B_5^* = p^*(-1,-1,-1)$ has squared Gram–Schmidt norms and coefficients
$$(d_1, \dots, d_5) = \Big(1, \tfrac45, \tfrac45, \tfrac35, \tfrac{8}{15}\Big), \qquad \mu_{i,j} = -\tfrac12 \ \ (j < i,\ (i,j) \ne (5,4)), \qquad \mu_{5,4} = -\tfrac13.$$
Its first four vectors form Li's $4$-dimensional maximiser ($d = (1, \frac45, \frac45, \frac35)$, all $|\mu_{i,j}| = \frac12$). The value $\mu_{5,4} = -\frac13$ turns the $2$-dimensional $A_2$ tail $\pi_3(\Lambda_4)$ into a $3$-dimensional $A_3$ tail with $d_3 : d_4 : d_5 = 1 : \frac34 : \frac23$, so $d_5$ reaches the bound $d_5 \ge \frac23 d_3$. One has $\|\mathbf{b}_1\|^2 = 1$, $\|\mathbf{b}_2\|^2 = \frac{21}{20}$, $\|\mathbf{b}_3\|^2 = \|\mathbf{b}_4\|^2 = \|\mathbf{b}_5\|^2 = \frac54$, so
$$\Delta(B_5^*) = \frac{525/256}{128/625} = \frac{4375}{1024}\cdot\frac{75}{32} = \frac{328125}{32768}.$$
Scaled by $60$, the Gram matrix is integral:
$$G = \begin{pmatrix} 60 & -30 & -30 & -30 & -30 \\ -30 & 63 & -9 & -9 & -9 \\ -30 & -9 & 75 & 3 & 3 \\ -30 & -9 & 3 & 75 & 27 \\ -30 & -9 & 3 & 27 & 75 \end{pmatrix}, \qquad \det G = 159{,}252{,}480, \qquad \frac{60 \cdot 63 \cdot 75^3}{\det G} = \frac{328125}{32768}.$$
The lattice has Hermite invariant $\lambda_1^{10}/\det^2 = 625/128 < 8$ and kissing number $10$.

*Proof.* Size reduction is immediate. The conditions $\|\mathbf{b}_k^*\| = \lambda_1(\pi_k(\Lambda))$ are the integer inequalities $Q_k(\mathbf{z}) := \|\pi_k(\sum_{i \ge k} z_i \mathbf{b}_i)\|^2 \ge d_k$ for nonzero $\mathbf{z} \in \mathbb{Z}^{6-k}$, and only finitely many $\mathbf{z}$ can violate them (Fincke–Pohst bounds). Two exact programs enumerate all of them (Section 7). Besides the trivial vectors, equality $Q_k(\mathbf{z}) = d_k$ holds for $4, 2, 5, 1, 0$ antipodal pairs $\pm\mathbf{z}$ at $k = 1, \dots, 5$, e.g. $\pm(1,1,1,0,0)$ at $k = 1$ and $\pm(0,1)$ at $k = 4$. The same statement is proved in Lean 4 (Section 7). $\square$

*The eight optimal bases.* Since $\mathbf{b}_1^* = \mathbf{b}_1$, the unimodular shears $\mathbf{b}_i \mapsto \mathbf{b}_i + \frac{\eta_i + 1}{2}\mathbf{b}_1$ ($i = 3, 4, 5$, $\eta_i \in \{\pm 1\}$) change only $\mu_{i,1}$, to $\eta_i/2$. They give eight HKZ-reduced bases $p^*(\eta_3, \eta_4, \eta_5)$ of the same lattice, with the same $d_i$ and the same $\Delta$.

## 4. Lemmas for the upper bound

Write $T_5 = 328125/32768$, $D_4^* = 4375/1024$, and for a basis with $d_1 = 1$
$$B_4 = (d_2, d_3, d_4, \mu_{2,1}, \mu_{3,1}, \mu_{3,2}, \mu_{4,1}, \mu_{4,2}, \mu_{4,3}) \in \mathbb{R}^9, \qquad \boldsymbol{\mu}_5 = (\mu_{5,1}, \dots, \mu_{5,4}),$$
$N_i = \|\mathbf{b}_i\|^2 = d_i + \sum_{j<i}\mu_{i,j}^2 d_j$ and $N_5^{(0)} = N_5 - d_5$. Then $\Delta(B_5) = \Delta(B_4)\,(1 + N_5^{(0)}/d_5)$; at every optimal basis $N_5^{(0)}/d_5 = 43/32$.

**Normalisation and unbounded tails.** Sign changes $\mathbf{b}_i \mapsto \pm\mathbf{b}_i$ preserve HKZ-reducedness, every $d_i$ and $\Delta$, so we may assume $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-\frac12, 0]$. The classical inequalities $d_{i+1} \ge \frac34 d_i$, $d_{i+2} \ge \frac23 d_i$, $d_{i+3} \ge \frac12 d_i$ (Korkine–Zolotareff 1873, as cited in Li, Eq. (4.1)) give $d_2 \ge \frac34$, $d_3 \ge \frac23$, $d_4 \ge \frac12$. Outside $(d_2, d_3, d_4) \in [\frac34, 2] \times [\frac23, 2] \times [\frac12, 2]$, writing $\Delta(B_5) = \prod_{i=2}^5 F_i$ with $F_i = N_i/d_i$:

- if $d_2 \ge 2$: $F_2 \le \frac98$, $F_3 \le \frac32$, $F_4 \le \frac{53}{24}$, $F_5 \le \frac{59}{24}$, so $\Delta \le \frac{9381}{1024} = 9.1611328125$;
- if $d_2 < 2 \le d_3$: $\Delta(B_2) \le D_2 = \frac43$, $F_3 < \frac{11}{8}$, $F_4 \le \frac{53}{24}$, $F_5 < \frac{109}{48}$, so $\Delta < \frac{63547}{6912} \le 9.193722$;
- if $d_2, d_3 < 2 \le d_4$: $\Delta(B_3) \le D_3 = \frac{25}{12}$, $F_4 < \frac{13}{8}$, $F_5 < \frac{13}{6}$, so $\Delta < \frac{4225}{576} \le 7.335070$.

Each bound follows from $|\mu_{i,j}| \le \frac12$, the inequalities above, and $D_2, D_3$ (Porter–Dable-Heath–Ling 2024, Theorem 2); the term-by-term estimates are in the technical report `paper/technical_report.md` (§5.1). All three values are below $T_5$. Inside the compact region, splitting the signs of $\mu_{3,1}, \mu_{4,1}, \mu_{4,2}$ gives $8$ root boxes with endpoints on the grid $\frac{1}{Q}\mathbb{Z}$, $Q = 15 \cdot 2^{18} = 3{,}932{,}160$.

**Lemma 1 (elimination of $d_5$).** Let $B_5$ be HKZ-reduced with $d_1 = 1$.

1. For fixed $(B_4, \boldsymbol{\mu}_5)$, $\Delta(B_5)$ is decreasing in $d_5$. Each condition $Q_k(\mathbf{z}) \ge d_k$ with $z_5 \ne 0$ is equivalent to $d_5 \ge L_{k,\mathbf{z}} := (d_k - R_{k,\mathbf{z}})/z_5^2$, where $R_{k,\mathbf{z}} = \sum_{m=k}^{4} d_m c_m^2$ and $c_m = z_m + \sum_{i>m} z_i\mu_{i,m}$. The other conditions do not involve $d_5$. Hence any valid lower bound $d_5 \ge \ell > 0$ gives $\Delta(B_5) \le \Delta(B_4)(1 + N_5^{(0)}/\ell)$.
2. If $|z_5| \ge 2$ then $L_{k,\mathbf{z}} \le d_k/4 < \max(\frac12 d_2, \frac23 d_3, \frac34 d_4) \le d_5$. So only $z_5 = 1$ matters.
3. On a box where $\Delta(B_4) \le \bar\Delta_4 < T_5$, put $T_{\rm eff} = T_5/\bar\Delta_4 - 1 > 0$. For $z_5 = 1$ the function $N_5^{(0)} - T_{\rm eff}L_{k,\mathbf{z}}$ is affine in $(d_2, d_3, d_4)$, with coefficients that are bounded on the box. If its upper bound on the box is negative, then $\Delta(B_5) < T_5$ on the box.

*Proof.* (1) $Q_k(\mathbf{z}) = R_{k,\mathbf{z}} + z_5^2 d_5$. (2) $R_{k,\mathbf{z}} \ge 0$ and $z_5^2 \ge 4$; for $k = 1$ use $\frac14 < \frac49 \le \frac23 d_3$, and for $k \ge 2$ compare $d_k/4$ with the matching term of the maximum. (3) A negative value gives $L_{k,\mathbf{z}} > N_5^{(0)}/T_{\rm eff} \ge 0$, so $\Delta(B_5) \le \bar\Delta_4(1 + N_5^{(0)}/L_{k,\mathbf{z}}) < \bar\Delta_4(1 + T_{\rm eff}) = T_5$. $\square$

**Lemma 2.** $\psi(t) = \log(1+t)/t$ ($\psi(0) = 1$) is decreasing on $(-1, \infty)$, and for $t \in [-\alpha, \beta]$ with $0 \le \alpha < 1$ and $\beta \ge 0$, $\frac{2}{2+\beta} \le \psi(t) \le \frac{2-\alpha}{2(1-\alpha)}$.

*Proof.* $\psi(t) = \int_0^1 (1+st)^{-1}ds$. For $t \ge 0$, $h(t) = \log(1+t) - \frac{2t}{2+t}$ has $h(0) = 0$, $h' = \frac{t^2}{(1+t)(2+t)^2} \ge 0$. For $u = -t \in [0,1)$, $k(u) = \frac{u(2-u)}{2(1-u)} + \log(1-u)$ has $k(0) = 0$, $k' = \frac{u^2}{2(1-u)^2} \ge 0$. $\square$

**Local maximality.** Fix $(\eta_3, \eta_4) \in \{\pm1\}^2$ and $s_{53} \in \{\pm 1\}$ (the sign of $\mu_{5,3}$ near $\pm\frac12$). Let $d_i^*$ be the optimal values, $\delta d_i = d_i - d_i^*$, $\delta\mu_{5,4} = \mu_{5,4} + \frac13$, $p_i = \psi(\delta d_i/d_i^*)$, and let
$$\begin{gathered} x_{21} = \mu_{2,1} + \tfrac12,\quad x_{31} = \tfrac12 - \eta_3\mu_{3,1},\quad x_{32} = \mu_{3,2} + \tfrac12,\quad x_{41} = \tfrac12 - \eta_4\mu_{4,1}, \\ x_{42} = \mu_{4,2} + \tfrac12,\quad x_{43} = \mu_{4,3} + \tfrac12,\quad x_{53} = \tfrac12 - s_{53}\mu_{5,3} \end{gathered}$$
be the (nonnegative) distances to the active faces. From $\log u \le u - 1$, $\mu_{5,1}^2 \le \frac14$ and $\mu_{5,2}^2 \le \frac14$,
$$\log\frac{\Delta(B_4)}{D_4^*} \le \mathcal{U}_4 := \sum_{i=2}^4\Big(\frac{N_i - N_i^*}{N_i^*} - p_i\frac{\delta d_i}{d_i^*}\Big), \qquad \log\frac{\Delta(B_5)}{T_5} \le \mathcal{U}_5 := \mathcal{U}_4 + \frac{N_{5,\rm cap} - N_5^*}{N_5^*} - p_5\frac{\delta d_5}{d_5^*},$$
with $N_{5,\rm cap} = d_5 + \frac14 + \frac14 d_2 + d_3\mu_{5,3}^2 + d_4\mu_{5,4}^2$. The active HKZ conditions at the optimum give the nonnegative polynomials
$$\begin{aligned}
g_0 &= Q_1(1-s_3, 1, 1, 0, 0) - 1, & g_1 &= Q_1(1-s_4, 1, 0, 1, 0) - 1, & g_2 &= Q_2(1, 1, 1, 0) - d_2,\\
g_3 &= Q_3(s_{53}', 1, 1) - d_3, & g_4 &= Q_4(0, 1) - d_4, & g_{\rm aux} &= Q_3(0, 1, 0) - d_3,
\end{aligned}$$
where $s_i = (\eta_i + 1)/2$ and $s_{53}' = (1 - s_{53})/2$. None of them involves $\mu_{5,1}$ or $\mu_{5,2}$.

**Proposition 3 (local maximality on boxes).**

(a) There are multipliers $\ell_0, \ell_1, \ell_2$, affine in $(p_2, p_3, p_4)$, a constant $w = \frac{3}{10}$, and six coefficients $\tilde\gamma^{(4)}$, all of degree at most $1$ in each variable, such that
$$\mathcal{U}_4 + \ell_0 g_0 + \ell_1 g_1 + \ell_2 g_2 + w\,g_{\rm aux} + \tilde\gamma^{(4)}_{21}x_{21} + \tilde\gamma^{(4)}_{31}x_{31} + d_2\tilde\gamma^{(4)}_{32}x_{32} + \tilde\gamma^{(4)}_{41}x_{41} + d_2\tilde\gamma^{(4)}_{42}x_{42} + d_3\tilde\gamma^{(4)}_{43}x_{43} \equiv 0$$
as a polynomial identity, for all four $(\eta_3, \eta_4)$. Here $\ell_0 = \frac54 p_3 - \frac{5}{12}p_4 - \frac45 + w$, $\ell_1 = p_2 - \frac14 p_3 + \frac{17}{12}p_4 - \frac{164}{105} - w$, $\ell_2 = -p_2 + \frac14 p_3 + \frac14 p_4 + \frac{16}{21}$. On a box where all nine multipliers are positive at every vertex (with $p_i$ ranging over the Lemma 2 intervals), every HKZ-reduced $B_4$ satisfies $\Delta(B_4) \le D_4^*$.

(b) Likewise there are multipliers $\lambda_0, \dots, \lambda_4$ (e.g. $\lambda_3 = \frac{15}{16}(\frac23 - \delta\mu_{5,4})p_5$, $\lambda_4 = \frac{15}{16}(\frac43 + \delta\mu_{5,4})p_5 - \frac45$) and seven coefficients $\tilde\gamma$ with
$$\mathcal{U}_5 + \sum_{a=0}^4 \lambda_a g_a + \tilde\gamma_{21}x_{21} + \tilde\gamma_{31}x_{31} + d_2\tilde\gamma_{32}x_{32} + \tilde\gamma_{41}x_{41} + d_2\tilde\gamma_{42}x_{42} + d_3\tilde\gamma_{43}x_{43} + d_3\tilde\gamma_{53}x_{53} \equiv 0$$
for all eight $(\eta_3, \eta_4, s_{53})$. On a $14$-dimensional box (with $\mu_{5,1}, \mu_{5,2} \in [-\frac12, \frac12]$ free) where all twelve multipliers are positive at every vertex, every HKZ-reduced $B_5$ has $\Delta(B_5) \le T_5$, with equality only if $s_{53} = -1$ and $B_5 = p^*(\eta_3, \eta_4, \pm 1)$.

(c) Let $\mathcal{B}_{13}$ be a box in $(B_4, \boldsymbol{\mu}_5)$ around an optimal basis, with $\mu_{5,4} \in [-\frac13 - \varepsilon_{54}^-, -\frac13 + \varepsilon_{54}^+]$, and fix $\varepsilon^\pm_{d_5} > 0$. Suppose (G1) part (a) applies to its $B_4$-projection; (G2) part (b) applies to $\mathcal{B}_{13} \times [d_5^* - \varepsilon^-_{d_5}, d_5^* + \varepsilon^+_{d_5}]$; (G3) $\frac13\underline{d}_3(1 - (\varepsilon_{43} + \varepsilon_{53})^2) + \underline{d}_4(\frac49 - \max(\varepsilon_{54}^\pm)^2) \ge d_5^* - \varepsilon^-_{d_5}$; (G4) $\bar N_5^{(0)}/(d_5^* + \varepsilon^+_{d_5}) < \frac{43}{32}$, where $\bar N_5^{(0)} = \frac14 + \frac14\bar d_2 + \frac14\bar d_3 + (\frac13 + \varepsilon_{54}^-)^2\bar d_4$. Then every HKZ-reduced $B_5$ with $(B_4, \boldsymbol{\mu}_5) \in \mathcal{B}_{13}$ and any $d_5 > 0$ has $\Delta(B_5) \le T_5$, with equality only at $p^*(\eta_3, \eta_4, \pm1)$ ($s_{53} = -1$).

(d) Let $\mathcal{B}_9^{\rm abs}(\eta_3, \eta_4)$ be the box $d_2, d_3 \in [\frac{187}{240}, \frac{197}{240}]$, $d_4 \in [\frac{139}{240}, \frac{149}{240}]$, $x_{21}, x_{31}, x_{41} \in [0, \frac14]$, $x_{32}, x_{42}, x_{43} \in [0, \frac{1}{16}]$. Every HKZ-reduced $B_5$ with $B_4 \in \mathcal{B}_9^{\rm abs}$, any $\boldsymbol{\mu}_5$ and any $d_5 > 0$ has $\Delta(B_5) \le T_5$, with equality only at $p^*(\eta_3, \eta_4, \pm 1)$.

*Proof.* (a), (b): Write $d_m c_m^2 - d_m^* c_m^{*2} = c_m^{*2}\delta d_m + d_m(c_m + c_m^*)(c_m - c_m^*)$. The secant Jacobian of $(g_0, \dots, g_4)$ in $(\delta d_2, \delta d_3, \delta d_4, \delta d_5, \delta\mu_{5,4})$ is then block lower-triangular, with a constant $3 \times 3$ block of determinant $-\frac54$ and a $2 \times 2$ block of determinant $-2d_4$. Solving gives the multipliers; all of them are listed in `exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, and both identities are checked coefficient by coefficient over $\mathbb{Q}$ by two programs (Section 7). A function of degree at most $1$ in each variable attains its minimum over a box at a vertex. If all multipliers are positive, the identity gives $\mathcal{U}_5 = -\sum \lambda_a g_a - \sum \tilde\gamma\,x \le 0$, so $\Delta(B_5) \le T_5$. Equality forces all $x = 0$, all $g_a = 0$ and $|\mu_{5,1}| = |\mu_{5,2}| = \frac12$. The triangular structure then gives $\delta d_2 = \delta d_3 = \delta d_4 = 0$; $g_3 - g_4 = \frac65\delta\mu_{5,4}$ gives $\delta\mu_{5,4} = 0$; and $g_4 = 0$ gives $\delta d_5 = 0$. Of the $32$ remaining sign patterns of $(\eta_3, \eta_4, \mu_{5,1}, \mu_{5,2}, \mu_{5,3})$, the $8$ with $\mu_{5,2} = \mu_{5,3} = -\frac12$ are the bases $p^*$. The other $24$ violate HKZ: each has a vector $\mathbf{z}$ with $Q_1(\mathbf{z}) = \frac45 < 1$, e.g. $\mathbf{z} = (\mu_{3,1} + \mu_{5,1}, 0, -1, 0, -1)$ when $(\mu_{5,2}, \mu_{5,3}) = (\frac12, -\frac12)$.

(c): If $d_5 < d_5^* - \varepsilon^-_{d_5}$, the combination $\frac13 g_3 + \frac23 g_4 \ge 0$, in which the linear $\delta\mu_{5,4}$ terms cancel, contradicts (G3). If $d_5$ lies in the middle interval, apply (b). If $d_5 > d_5^* + \varepsilon^+_{d_5}$, then by (G1), (G4) and Lemma 1, $\Delta(B_5) < D_4^*(1 + \frac{43}{32}) = T_5$.

(d): Split $(\mu_{5,3}, \mu_{5,4})$ into the patch $([-\frac12, -\frac14] \cup [\frac14, \frac12]) \times [-\frac{5}{12}, -\frac14]$, where (c) applies with $\varepsilon^\pm_{d_5} = \frac{1}{16}$, and its complement. On the complement, $\Delta(B_4) \le D_4^*$ by (a), and an exact bisection into $2$-dimensional boxes shows $N_5^{(0)} - \frac{43}{32}L < 0$ on every box, for one of the bounds $L$ of Lemma 1(3) or $L = \frac23 d_3$. Two programs do this with different subdivisions ($97$ and $51$ boxes, depth $\le 13$). $\square$

The four certified boxes are listed below; the certificate uses $\mathcal{B}_9^{\rm abs}$, WideD and Iso, and no leaf uses WideC. The column $\rho$ gives the upper ends of $(x_{21}, x_{31}, x_{41})$, $(x_{32}, x_{42})$, $x_{43}$ and $x_{53}$, in that order. The vertex minima of the multipliers in (a) and (b) are exact rationals, printed rounded down.

| Box | $d_2, d_3$ | $d_4$ | $\rho$ | $\mu_{5,4}$ | $\varepsilon^\mp_{d_5}$ | min (a) | min (b) |
|----|------|------|----------|------|----|----|----|
| $\mathcal{B}_9^{\rm abs}$ | $[\frac{187}{240}, \frac{197}{240}]$ | $[\frac{139}{240}, \frac{149}{240}]$ | $(\frac14, \frac{1}{16}, \frac{1}{16}, \frac14)$ | $[-\frac{5}{12}, -\frac14]$ | $\frac{1}{16}, \frac{1}{16}$ | $0.241056$ | $0.031604$ |
| WideD | $[\frac{91}{120}, \frac{101}{120}]$ | $[\frac{67}{120}, \frac{77}{120}]$ | $(\frac14, \frac{1}{16}, \frac18, \frac18)$ | $[-\frac{19}{48}, -\frac{13}{48}]$ | $\frac{1}{16}, \frac{1}{16}$ | $0.219697$ | $0.033586$ |
| WideC | $[\frac{123}{160}, \frac{133}{160}]$ | $[\frac{91}{160}, \frac{101}{160}]$ | $(\frac14, \frac{1}{16}, \frac18, \frac14)$ | $[-\frac{19}{48}, -\frac{13}{48}]$ | $\frac{1}{12}, \frac{1}{20}$ | $0.230445$ | $0.032840$ |
| Iso | $[\frac34, \frac{17}{20}]$ | $[\frac{11}{20}, \frac{13}{20}]$ | $(\frac{1}{20}, \frac{1}{20}, \frac{1}{20}, \frac{1}{20})$ | $[-\frac{23}{60}, -\frac{17}{60}]$ | $\frac{1}{12}, \frac18$ | $0.209458$ | $0.057670$ |

**Lemma 4 (lower bound from the $3$-dimensional suffix).** Let $(d_3, d_4, d_5)$ be the squared Gram–Schmidt norms of an HKZ-reduced $3$-dimensional basis and $a = |\mu_{4,3}|$. Let $h(d_4, R)$ be $\frac34 d_4$ for $R \le d_4$, $R - \frac{R^2}{4d_4}$ for $d_4 < R < 2d_4$, and $d_4$ for $R \ge 2d_4$. Set $H_1 = h(d_4, d_3(1 - (\frac12 - a)^2))$. Set $H_3 = \frac34 d_4$ if $d_4 \ge d_3(1 - \frac{(1-a)^2}{4})$, and otherwise $H_3 = \min\big(d_3(1 - \frac{(1-a)^2}{4}) - \frac14 d_4,\ h(d_4, d_3(1 - (1 - a - u_2)^2))\big)$ with $u_2 = \sqrt{1 - d_4/d_3}$. Then $d_5 \ge M_3 := \min(H_1, H_3)$. On a box, $d_5 \ge \min(A, B, C)$, where $A, B, C$ are obtained by substituting box endpoints (technical report, Lemma 3).

*Proof.* After sign changes, $\mu_{4,3} = -a$, $\mu_{5,4} = -b$ with $b \in [0, \frac12]$, and $\mu_{5,3} = c$. The conditions $Q_4(0,1) \ge d_4$ and $Q_3(\mathbf{z}) \ge d_3$ for $\mathbf{z} = (0,0,1), (0,1,1), (1,1,1)$ give $d_5 \ge \max(P(c) - b^2d_4,\ R(c) - (1-b)^2d_4)$ with $P(c) = \max(d_4, d_3(1-c^2))$ and $R(c) = d_3(1 - \psi_a(c)^2)$, where $\psi_a(c) = |c - a|$ for $c \ge 0$ and $1 - a + c$ for $c \le 0$. Minimising over $b$ at the crossing point, clamped to $[0, \frac12]$, gives $h$. Minimising over $c$: on $[a, \frac12]$ the minimum is at $c = \frac12$ ($H_1$); for $0 \le t \le a$ the value at $+t$ is at least the value at $-t$; for $c = -u \le 0$ the function decreases on $[0, \frac{1-a}{2}]$, is a concave quadratic on $[\frac{1-a}{2}, u_2]$ and increases afterwards, so the minimum is at an endpoint ($H_3$). Monotonicity of $h$ in $(d_4, R)$ and of $H_1, H_3$ in $(d_3, a)$ gives the box version. $\square$

**Lemma 5 (box rules).** On a box with $\underline{d}_k > 0$ and $s_{ij} = \mu_{i,j}^2 \in [\underline{s}_{ij}, \bar s_{ij}]$, write $\Delta_{\bar s}(d_2, d_3, d_4) = (1 + \frac{\bar s_{21}}{d_2})(1 + \frac{\bar s_{31} + d_2\bar s_{32}}{d_3})(1 + \frac{\bar s_{41} + d_2\bar s_{42} + d_3\bar s_{43}}{d_4})$.

(a) $\Delta(B_5)$ is bounded by three expressions: one from Lemma 1(1), using the largest of $\frac12\underline{d}_2$, $\frac23\underline{d}_3$, $\frac34\underline{d}_4$, the Lemma 4 bound and $(1 - \bar s_{54})\underline{d}_4$ as lower bound for $d_5$; one using $\Delta(\pi_3 B_5) \le D_3$; and one using $\Delta(\pi_2 B_5) \le D_4$. Each is bounded on the box by its values at box vertices, by separate convexity or monotonicity in each variable; the exact forms and the case analysis are in Lemma 4(a) of the technical report.

(b) For $z_5 \ge 1$ with $\underline{d}_k(1 - \overline{c_k^2}) - \sum_{m>k}\bar d_m\overline{c_m^2} > 0$, the bound $\Delta(B_5) \le \Delta_{\bar s}(d_2, d_3, d_4)\big(1 + z_5^2(\bar s_{51} + d_2\bar s_{52} + d_3\bar s_{53} + d_4\bar s_{54})/(d_k(1 - \overline{c_k^2}) - \sum_{m>k} d_m\overline{c_m^2})\big)$ is separately convex in $d_2, d_3, d_4$, so its maximum is at one of the $8$ corners.

(c) Eliminating $b = -\mu_{5,4}$ with two vectors ($z_4 = 0, z_5 = 1$ and $z_4 = z_5 = 1$) gives $d_5 \ge \max(P - \bar d_4 b^2, R - \bar d_4(1-b)^2)$, and the resulting bound on $\Delta(B_5)$ is quasiconvex in $b$, so it is maximised at the crossing point or at $\bar b$.

(d) Near the optimum, $\Delta_4 N_5^{(0)} - (T_5 - \Delta_4)d_5 \le H_\eta$, an explicit Lagrangian built from four valid lower bounds for $d_5$ (with weights $\frac{32}{903}, \frac{52}{903}, \frac{14}{43}, \frac{25}{43}$, summing to $1$) and two HKZ conditions $h_{1,\eta} \ge 0$ (level $1$) and $h_{2,\eta} \ge 0$ (level $2$) with weights $\frac{4375}{1024}, \frac{39375}{16384}$; all terms are written out in Lemma 4(d) of the technical report. A negative mean-value (Baumann) upper bound for $H_\eta$ on a box proves $\Delta(B_5) < T_5$ there.

*Proof.* Positive Laurent polynomials in one variable are convex on $(0, \infty)$, and so are products of two positive monotone convex functions with the same monotonicity. In (b), each term has the form $x^r/(\alpha x - \beta)$ or $x^r/(\gamma - \delta x)$ with $r \in \{-1, 0, 1, 2, 3\}$, which is convex by partial fractions or by the product rule. In (c), the sublevel sets $\{b : S + \bar d_4 b^2 \le \lambda(R - \bar d_4(1-b)^2)\}$ are intervals. (d) follows from $T_5 - \Delta_4 > 0$, the lower bounds for $d_5$ and the mean value theorem. The full case analysis is Lemma 4 of the technical report; the rule-by-rule soundness notes are in `exact_d5_cpp/CERT_FORMAT.md` §3.2. $\square$

## 5. The certificate and the proof of Theorem 1

The compact region is covered by a binary tree stored in `exact_d5_cpp/cert_d5_exact/`: `manifest.txt`, `root_tree.bin` and $152$ shards, $15{,}586{,}392$ bytes of binary data. The format is specified in `exact_d5_cpp/CERT_FORMAT.md`. Internal nodes bisect a coordinate at the integer midpoint of a grid interval ($9$-dimensional splits in $B_4$, then $13$-dimensional splits after adding $\boldsymbol{\mu}_5 \in [-\frac12, \frac12]^3 \times [-\frac12, 0]$), so the children cover the parent with no gap. The tree has $4{,}776{,}505$ nodes and $2{,}383{,}620$ leaves; each leaf names one rule:

| Leaf rule | Count | Reason the leaf is closed |
|---|---:|---|
| infeasible | $350{,}393$ | an integer vector violates HKZ on the whole box (exact integer test) |
| $9$-dimensional bound | $20{,}219$ | Lemma 4 + Lemma 5(a), value $< T_5$ |
| $13$-dimensional bound | $1{,}018{,}012$ | Lemma 4 + Lemma 5(a), value $< T_5$ |
| affine cut | $137{,}285$ | Lemma 1(3) |
| convex corner bound | $412{,}415$ | Lemma 5(b) |
| $\mu_{5,4}$ elimination | $393{,}798$ | Lemma 5(c) |
| Lagrangian | $50{,}631$ | Lemma 5(d) |
| inside $\mathcal{B}_9^{\rm abs}$ | $80$ | Proposition 3(d) |
| inside WideD or Iso | $787$ | Proposition 3(c) |

The tree was produced by the prover `exact_d5_cpp/prove_d5_exact.cpp`. In direct mode it proves the bound in $12$ s with $834{,}814$ leaves; it writes the certificate with its search heuristics switched off.

*Proof of Theorem 1.* Theorem 2 gives $D_5 \ge T_5$. Let $B_5$ be HKZ-reduced, normalised as in Section 4. If $(d_2, d_3, d_4)$ lies outside the compact region, $\Delta(B_5) \le \frac{63547}{6912} < T_5$. Otherwise $(B_4, \boldsymbol{\mu}_5)$ lies in some leaf. On the $2{,}382{,}753$ leaves of the first seven kinds, either no HKZ basis exists or $\Delta(B_5) < T_5$. On the $867$ remaining leaves, $\Delta(B_5) \le T_5$, with equality only at the bases $p^*(\eta_3, \eta_4, \eta_5)$. These eight bases differ from $B_5^*$ by unimodular shears, so they span the same lattice. Undoing the normalisation (scaling, an orthogonal map, sign changes) shows that every maximising lattice is similar to $\Lambda(B_5^*)$. $\square$

## 6. Dimensions $6$ to $8$

*Proof of Corollary 1.* This follows Porter–Dable-Heath–Ling (2024, proof of Theorem 3), splitting after the first $5$ vectors instead of $3$. Let $B$ be HKZ-reduced of dimension $n \ge 6$. Its first $5$ vectors form an HKZ-reduced basis, so their factor is at most $T_5$. Let $\Lambda_6 = \pi_6(\Lambda)$. The inequalities $d_k \le \frac43 d_{k+1}$ and $d_k \le \frac32 d_{k+2}$ give $\sum_{j \le 5} d_j \le (3 + \frac94 + 2 + \frac32 + \frac43)d_6 = \frac{121}{12}d_6$. For $i \ge 6$, Lagarias–Lenstra–Schnorr (1990, Theorem 2.1) and $d_6 = \lambda_1(\Lambda_6)^2 \le \lambda_{i-5}(\Lambda_6)^2$ give
$$\|\mathbf{b}_i\|^2 \le \frac{i-2}{4}\lambda_{i-5}(\Lambda_6)^2 + \frac14\cdot\frac{121}{12}d_6 \le \Big(\frac i4 + \frac{97}{48}\Big)\lambda_{i-5}(\Lambda_6)^2.$$
Minkowski's second theorem, $\prod_{k \le n-5}\lambda_k(\Lambda_6)^2 \le \gamma_{n-5}^{n-5}\det(\Lambda_6)^2$, finishes the proof. The three values use $\gamma_1^1 = 1$, $\gamma_2^2 = \frac43$, $\gamma_3^3 = 2$. $\square$

| $n$ | lower bound (this paper) | Corollary 1 | Porter–Dable-Heath–Ling, Thm. 3 |
|-:|---------------|---------------|---------------|
| 6 | $7551193/262144 \ge 28.805515$ | $18484375/524288 \le 35.256148$ | $5081375/82944 \le 61.262720$ |
| 7 | $339803685/3670016 \ge 92.589156$ | $3345671875/18874368 \le 177.260075$ | $360777625/995328 \le 362.471090$ |
| 8 | $84611117565/244056064 \ge 346.687216$ | $645714671875/603979776 \le 1069.099824$ | $27779877125/11943936 \le 2325.856161$ |

**Proposition 6 (coupling).** Let $P$ be an HKZ-reduced basis of dimension $r$ with all $d_i(P) \le 1$, and $S$ an HKZ-reduced basis of dimension $s$ with $d_1(S) = 1$ and vectors $\mathbf{u}_j$. Put $P$ and $S$ in orthogonal subspaces and set every cross coefficient $\mu_{r+j,i} = -\frac12$. The result $P \ltimes S$ is HKZ-reduced and
$$\Delta(P \ltimes S) = \Delta(P)\,\Delta(S)\prod_{j=1}^{s}\Big(1 + \frac{\sum_{i \le r} d_i(P)}{4\|\mathbf{u}_j\|^2}\Big).$$

*Proof.* Size reduction is clear. At levels $k > r$ the projected lattice is a projection of $\Lambda(S)$. At levels $k \le r$, a vector with zero $S$-part satisfies the condition because $P$ is HKZ-reduced, and any other vector has $\|\pi_k(\mathbf{v})\|^2 \ge \|\pi_{r+1}(\mathbf{v})\|^2 \ge 1 \ge d_k(P)$. The formula follows from $\|\mathbf{b}_{r+j}\|^2 = \|\mathbf{u}_j\|^2 + \frac14\sum_i d_i(P)$. $\square$

This generalises Li's coupled basis $B_{r,s}$ (arXiv:2608.22943v2, Proposition 3.3). It recovers $D_5^* = A_1 \ltimes D_4$ with $\Delta = 625/64$, and gives $A_1 \ltimes E_6$ with $\Delta = 15625/192$ ($n = 7$) and $A_1 \ltimes E_7$ with $\Delta = 78125/256$ ($n = 8$).

*Computational result 1.* The witnesses for $n = 6, 7, 8$ were found by numerical search (floating point, not part of any proof) and then written exactly. The $n = 6$ basis has $d = (1, \frac{21}{25}, \frac45, \frac{16}{25}, \frac{16}{25}, \frac{12}{25})$ and all $|\mu_{i,j}| = \frac12$. The $n = 7$ basis appends a row with one interior coefficient $\mu_{7,6} = -\frac13$ and $d_7 = \frac{7}{15}$. The $n = 8$ basis appends a row with all coefficients $\pm\frac12$ and $d_8 = \frac{133}{300}$. All $12$ bases in `theory/family_d6_d8_witnesses.json` are checked by the two exact programs of Section 7.

*A family that stops.* Take $d_1 = 1$, $d_2 = \frac45$, $d_{2+t} = \frac45\cdot\frac{t+1}{2t}$, $\mu_{2,1} = -\frac12$, $\mu_{2+s,1} = \frac12$, $\mu_{2+s,2} = -\frac12$ and $\mu_{2+s,2+t} = -\frac{1}{t+1}$ ($t < s$). This family has $\Delta = \frac{21}{16(n-1)}(\frac{25}{8})^{n-2}$. For $n = 4, 5$ it gives Li's basis and ours. It is HKZ-reduced for $4 \le n \le 11$, checked by both programs. For $n \ge 12$ it is not: $\|\mathbf{b}_n - \mathbf{b}_{n-1}\|^2 = \frac{4(n-1)}{5(n-3)} < 1 = d_1$.

## 7. How to verify

Unzip the package and run the commands below from its top folder. You need a C++20 compiler and Python 3 (standard library only). Runtimes are from a run on an Apple M5 Max (18 cores, Apple Clang 21, Python 3.9.6) in a fresh folder unzipped from the package; the logs of that run are in `logs/`.

1. Certificate replay (independent C++20 verifier; replays all $4{,}776{,}505$ nodes):

        c++ -std=c++20 -O3 -pthread -o vc \
            exact_d5_verify/verify_cert_cleanroom.cpp
        ./vc exact_d5_cpp/cert_d5_exact

   Expected: exit code $0$, `Target : 328125/32768`, `Encoded nodes : 4776505`, `Total leaves : 2383620`; $9$ s. The verifier reads the target value from `manifest.txt`, so check that the printed `Target` line is $328125/32768$. Built with `-fsanitize=address,undefined` it gives the same result in $25$ s.
2. Exact rational checks (Python, `fractions.Fraction` only):

        python3 exact_d5_verify/verify_rules_and_local_py.py
        python3 exact_d5_theory/certify_wide_local_box.py

   The first program checks the eight optimal bases, the three tails, the identities of Proposition 3 for all copies and sign patterns, the $32$ sign corners, the four boxes of Section 4 and the complement in Proposition 3(d). It also checks the size, structure and SHA-256 of all $154$ certificate files, and replays $4{,}731$ leaves exactly: all $168$ root leaves, all $867$ local leaves and a sample of every other leaf rule. The second program is the box certifier used to produce the boxes. Both end with exit code $0$, in $15$ s and under $1$ s.
3. Prover self-replay: `c++ -std=c++20 -O3 -pthread exact_d5_cpp/prove_d5_exact.cpp -o prove`, then `./prove --threads 18 --verify-cert exact_d5_cpp/cert_d5_exact` ($3$ s) and `./prove --threads 18 --local-amp --prove 328125/32768` ($12$ s).
4. Lower bound and witnesses: `python3 verify_py/verify_hkz.py --beat 625/64 theory/witness_d5_exact.json`, and `--suite` on `theory/controls_and_tampers.json`, `theory/family_d6_d8_witnesses.json` and `theory/family_a_n4_to_n12.json`. The C++20 program `verify_cpp/verify_hkz.cpp` does the same with its own big-integer arithmetic. Each run takes under $1$ s.
5. Lean 4: in `lean/`, run `lake build`, then `lake env lean --run scripts/AuditAxioms.lean HKZ5`. Expected: the build succeeds, and the axioms used are `Classical.choice`, `Quot.sound` and `propext`. With Mathlib already built this takes $23$ s and $32$ s; fetching and building Mathlib the first time takes much longer.

What the programs check. Every verdict line comes from an assertion that can fail. We altered inputs to test the verifiers: $8$ alterations of the certificate for the C++20 verifier (a flipped byte, a truncated or extended shard, a lowered target, a moved box, a forged leaf, local boxes switched off) and $6$ for the Python verifier. Each was rejected. The C++20 verifier was written separately from the prover, from the format specification `CERT_FORMAT.md`; it shares no code with the prover and uses a finer fixed-point scale ($2^{44}$ against $2^{30}$). Program output uses the numbering of the supporting notes: Theorems 1–4 of `exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md` are Proposition 3(a)–(d) here, and Lemmas 3 and 4 of the technical report are Lemmas 4 and 5 here. The programs do not check the proofs of Lemmas 1–5 and Proposition 3; they check the identities and the finite inequalities those proofs reduce to. The Python verifier replays only a sample of the leaves; the full replay is done by the C++20 verifier and by the prover.

Lean. The Lean files (`lean/HKZ5/`, Lean v4.34.1, Mathlib commit `d13f23b7`) prove the theorem

        HKZ5.exists_hkz_basis_5d_literal

With all definitions unfolded to Mathlib's, it states that there is a linearly independent family $b$ of five vectors in $\mathbb{R}^5$ such that: its Gram–Schmidt coefficients satisfy $|\mu_{i,j}| \le \frac12$; for every $k$ and every integer combination whose projection orthogonal to $b_0, \dots, b_{k-1}$ is nonzero, that projection has squared norm at least $\|b_k^*\|^2$, where $b^*$ is Mathlib's `gramSchmidt`; $\prod\|b_i\|^2/\prod\|b_i^*\|^2 = 328125/32768$; and $328125/32768 > 625/64 > 8$. This is Theorem 2 only. The finite HKZ check is done by `decide +kernel` on a predicate with a proved soundness theorem. Four altered witnesses are rejected inside Lean.

## 8. Scope and limits

- Only Theorem 2 (the lower bound) is formalised. The upper bound rests on Lemmas 1–5 and Proposition 3, proved in this paper with full details in `paper/technical_report.md` and `exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md`, and on the certificate. They have not been checked by specialists, and they are not formalised.
- The upper bound uses $D_2 = \frac43$ and $D_3 = \frac{25}{12}$ (Porter–Dable-Heath–Ling 2024, Theorem 2) and $D_4 = \frac{4375}{1024}$ (Li, arXiv:2608.22943v2, Theorem 1.2, an arXiv preprint). We do not re-prove them, although Proposition 3(a) re-proves $\Delta(B_4) \le D_4^*$ on the local boxes. Corollary 1 also uses Lagarias–Lenstra–Schnorr (1990) and the values $\gamma_k^k$, $k \le 3$.
- We did not read Korkine–Zolotareff (1873), Schnorr (1987, 1994) or Conway–Sloane (1999); facts from them are cited as stated in papers we read. We read only the abstract of arXiv:2611.30885.
- The values of $D_6, D_7, D_8$ remain open; Section 6 gives only bounds.
- The numerical search code in `search/` (floating point) found the candidates. It is included for completeness and is not part of any proof.

## 9. AI disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

## References

1. Zhixing Li. *Orthogonality defects of HKZ-reduced bases.* arXiv:2608.22943v2 (2026).
2. Zhixing Li. *The exact value of the Rankin number $\gamma_{5,2}$.* arXiv:2611.30885v1 (2026).
3. C. Porter, E. Dable-Heath, C. Ling. *A new bound for the orthogonality defect of HKZ reduced lattices.* Research in Number Theory 10 (2024), 65. doi:10.1007/s40993-024-00554-1; arXiv:2208.11092v1.
4. J. C. Lagarias, H. W. Lenstra Jr., C. P. Schnorr. *Korkin–Zolotarev bases and successive minima of a lattice and its reciprocal lattice.* Combinatorica 10 (1990), 333–348. doi:10.1007/BF02128669.
5. J. Wen, X.-W. Chang. *On the KZ reduction.* IEEE Trans. Inf. Theory 65 (2019), 1921–1935. doi:10.1109/TIT.2018.2868945; arXiv:1702.08152v2.
6. J. Wen, X.-W. Chang. *Sharper bounds on four lattice constants.* Designs, Codes and Cryptography 90 (2022). doi:10.1007/s10623-022-01048-w; arXiv:2204.08021v1.
7. G. Hanrot, D. Stehlé. *Worst-case Hermite–Korkine–Zolotarev reduced lattice bases.* arXiv:0801.3331v2 (2008).
8. A. Korkine, G. Zolotareff. *Sur les formes quadratiques.* Math. Ann. 6 (1873), 366–389. doi:10.1007/BF01442795. (Not read; cited as in [1, 4].)
9. C. P. Schnorr. *A hierarchy of polynomial time lattice basis reduction algorithms.* Theoret. Comput. Sci. 53 (1987), 201–224. doi:10.1016/0304-3975(87)90064-8. (Not read; cited as in [4, 7].)
10. C. P. Schnorr. *Block reduced lattice bases and successive minima.* Combin. Probab. Comput. 3 (1994), 507–522. doi:10.1017/S0963548300001371. (Not read; cited as in [7].)
11. J. H. Conway, N. J. A. Sloane. *Sphere Packings, Lattices and Groups*, 3rd ed. Springer, 1999. doi:10.1007/978-1-4757-6568-7. (Not read; cited as in [1, 5].)
