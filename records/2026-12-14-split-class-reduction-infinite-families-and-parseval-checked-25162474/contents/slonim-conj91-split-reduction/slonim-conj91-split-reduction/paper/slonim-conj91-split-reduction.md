---
title: "Split-Class Reduction, Infinite Families, and Parseval-Checked Verification ($3 \\le m \\le 13$) for Conjecture 9.1 of Slonim (2026) on $A_{m(m+1)/2}$ (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-14 · doi:10.5281/zenodo.25162474 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage[hyphens]{url}
  - \usepackage{booktabs}
  - \usepackage{array}
  - \usepackage{fvextra}
  - \fvset{breaklines=true,fontsize=\footnotesize}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \emergencystretch=1.5em
---

# Abstract

For an integer $m \ge 3$, let $N_m := \binom{m+1}{2}$, let $\rho_m := (m, m-1, \dots, 1) \vdash N_m$ be the $m$-th staircase partition, and let $S^{\rho_m}|_{A_{N_m}} \cong U^+ \oplus U^-$ be the splitting of the staircase Specht module upon restriction to the alternating group $A_{N_m}$. Conjecture 9.1 of Slonim (arXiv:2612.02906v2, Section 9.2) asserts that for every $m \ge 3$, each of the three tensor products $(U^+)^{\otimes 2}$, $(U^-)^{\otimes 2}$, and $U^+ \otimes U^-$ contains every nontrivial irreducible complex representation of $A_{N_m}$; Slonim noted computational evidence for $3 \le m \le 10$. We establish four results toward Conjecture 9.1 without proving it for all $m$. First, assembling known split-class character identities for alternating groups (Bessenrodt--Kleshchev, Bessenrodt--Behns, Pak--Panova--Vallejo, Pak--Panova, Bessenrodt, Homma, and Bessenrodt--Bowman), we record exact closed-form multiplicity formulas for $(U^+)^{\otimes 2}$, $(U^-)^{\otimes 2}$, and $U^+ \otimes U^-$ on every irreducible character of $A_{N_m}$ across all $m \ge 3$, including the trivial-character parity law $\varepsilon_m = (-1)^{(N_m - \lceil m/2 \rceil)/2} = -1 \iff m \equiv 2 \pmod 4$ (Theorem 1), and deduce that Conjecture 9.1 holds for the $A_{N_m}$-constituent(s) above a nontrivial partition $\nu \vdash N_m$ if and only if the Kronecker coefficient satisfies $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$, where $h(\rho_m)$ is the partition of principal hook lengths of $\rho_m$ (Corollary 2). Second, combining the cyclic polytabloid framework of Slonim (arXiv:2612.02906v2) with elementary lower bounds on $g(\rho_m, \rho_m, \nu)$ (Theorem 5) and combinatorial upper bounds on $|\chi^\nu(h(\rho_m))|$ (Theorem 6), we prove Conjecture 9.1 unconditionally for all $m \ge 3$ on all nontrivial $\nu \vdash N_m$ with $|\chi^\nu(h(\rho_m))| \le 1$ (covering the interior $\nu_1 + \ell(\nu) \le 2m - 1$, high Durfee size $d(\nu) > \lceil m/2 \rceil$, the staircase irreps $U^\pm$ themselves via $g(\rho_m, \rho_m, \rho_m) \ge 5$, small excess $\min(N_m - \nu_1, N_m - \ell(\nu)) \le 12$, and all nontrivial partitions for $3 \le m \le 6$ purely analytically), on all nontrivial hook partitions $(N_m - b, 1^b)$ (combining an analytic proof for $m \ge 58$ with exact verification for $3 \le m \le 57$ and base block $58 \le m \le 71$), and on all nontrivial partitions with $\ell(\nu) \le 4$ or $\nu_1 \le 4$ (Theorem 7), together with a Hook-Plus-Inner-Schur Factorization inequality (Lemma 8). Third, using exact Maya-diagram Murnaghan--Nakayama generation (checked by character orthogonality $\sum_\nu \chi^\nu(h(\rho_m))^2 = z(h(\rho_m))$ and independently cross-checked entry-by-entry across all 5,748,577 signed nonzero values in `verify/stress.py`), we verify Conjecture 9.1 exhaustively for every nontrivial irreducible representation across all $3 \le m \le 13$ (up to $A_{91}$, $p(91) =$ 64,112,359 partitions at $m = 13$, certifying all 390,442 cumulative shapes with $|\chi^\nu(h(\rho_m))| \ge 2$ across $3 \le m \le 13$, including 299,426 at $m = 13$; Computational result 9). Fourth, we delimit the cases not covered by our results ($m \ge 14$) and prove that a representation-theoretic hook-wrapping containment `(B)` for all $m \ge 7$ would imply Conjecture 9.1 for all $m \ge 3$ (Proposition 10), accompanied by exact finite checks of `(B)` ($m = 3, 4, 5$) and a stronger strict outer-hook containment `(C)` on 75 pairs for $6 \le n \le 10$ (Computational observation 11). All computations use exact integer and rational arithmetic in pure Python (zero floating-point operations in any mathematical computation), with 19 live adversarial mutation tests in `verify/stress.py`. The main proofs are on paper and are not formalized in a proof assistant. Preprint, not peer reviewed.

# 1. Introduction and prior work

Motivated by Thompson's conjecture and Passman's problem on non-abelian finite simple groups, Heide, Saxl, Tiep, and Zalesski [HSTZ13] (doi:10.1112/plms/pds062, arXiv:1209.1768v1, Theorem 1.2) proved that for every finite simple group of Lie type outside an explicit family of unitary groups, the tensor square of the Steinberg character contains every irreducible complex character. In [HSTZ13, Remark 1.3(3)], they reported Eamonn O'Brien's verification for the sporadic simple groups and the alternating groups of degree at most $17$ and expressed their belief that every alternating group $A_n$ ($n \ge 5$) admits an irreducible character whose tensor square contains every irreducible character of $A_n$.

For symmetric groups $S_n$, Pak, Panova, and Vallejo [PPV16] (doi:10.1016/j.aim.2015.11.002, arXiv:1304.0738v2, Conjectures 1.1 and 1.2) recorded the tensor square conjecture ($n \ge 3$, $n \neq 4, 9$) and Jan Saxl's March 2012 conjecture for triangular numbers $N_m := \binom{m+1}{2}$: that the tensor square $(S^{\rho_m})^{\otimes 2}$ of the staircase Specht module $S^{\rho_m}$, where $\rho_m := (m, m-1, \dots, 1) \vdash N_m$, contains every irreducible representation $S^\nu$ of $S_{N_m}$, i.e., $g(\rho_m, \rho_m, \nu) > 0$ for all $\nu \vdash N_m$. Prior partial progress toward Saxl's conjecture and split alternating-group Kronecker products included Bessenrodt and Kleshchev [BK99] (doi:10.2140/pjm.1999.190.201, Lemmas 5.3--5.4), Bessenrodt and Behns [BB04] (doi:10.1016/j.jalgebra.2004.03.028, Corollary 3.2 and its proof, determining the self-constituent $A_n$ multiplicities and proving $g(\lambda, \lambda, \lambda) \equiv 1 \pmod 4$ for every self-conjugate $\lambda = \lambda'$), the character-nonvanishing criterion $\chi^\nu(h(\mu)) \neq 0 \implies g(\mu, \mu, \nu) > 0$ of Pak, Panova, and Vallejo [PPV16, Lemma 1.3 and Section 9], the dominance-order theorem of Ikenmeyer [Ike15] (doi:10.1016/j.disc.2015.04.027, arXiv:1410.6549v2, Theorem 2.1), the quantitative lower bound $g(\mu, \mu, \nu) \ge |\chi^\nu(h(\mu))|$ of Pak and Panova [PP17] (doi:10.1016/j.jcta.2016.10.004, arXiv:1410.7087v3, Theorem 1.1 and Section 3), Bessenrodt's critical-class and spin-character study [Bes18] (doi:10.5802/alco.18, arXiv:1704.00707v1, Section 2, Lemma 2.3, Proposition 3.1, Remark 4.5 tabulating $\#\{\nu \vdash N_m : \chi^\nu(h(\rho_m)) \neq 0\}$ for $2 \le m \le 11$, and the Section 4 discussion following Remark 4.10 in arXiv:1704.00707v1 / Remark 4.11 in the published version), Homma's explicit unsplit alternating-group multiplicity formula [Hom22] (doi:10.15488/11891, Lemma 17.1), and Bessenrodt and Bowman's staircase parity calculation [BB23] (arXiv:2202.03066v3, Theorem 6.1 and Corollary 6.2).

In September 2026, OpenAI released an unrefereed preprint [OAI26] proving Saxl's conjecture for all $m \ge 1$ via a cyclic submodule $W_m \subseteq (S^{\rho_m})^{\otimes 2}$ generated by a single tensor of polytabloids. In December 2026, Slonim [Slo26] (arXiv:2612.02906v2) gave a self-contained representation-theoretic exposition of [OAI26] in the language of tabloids and Specht modules (Theorem 1.1, Main Lemma 1.2, and Lemmas 4.1--4.4). In Section 9.2 of [Slo26], Slonim examined the restriction $S^{\rho_m}|_{A_{N_m}} \cong U^+ \oplus U^-$ ($m \ge 3$) to the alternating group $A_{N_m}$, observed that the trivial representation $1_{A_{N_m}}$ occurs only in $U^+ \otimes U^-$ when $m \equiv 2 \pmod 4$ and only in $(U^\pm)^{\otimes 2}$ otherwise, noted computational evidence for $3 \le m \le 10$, and formulated Conjecture 9.1:

> **Conjecture 9.1 of [Slo26, Section 9.2].** *Let $m \ge 3$, and let $S^{\rho_m}|_{A_{N_m}} \cong U^+ \oplus U^-$. Then, each of $(U^+)^{\otimes 2}$, $U^+ \otimes U^-$, and $(U^-)^{\otimes 2}$ contains every nontrivial irreducible $A_{N_m}$-module.*

Separately, the original [HSTZ13, Remark 1.3(3)] question for $A_n$ ($n \ge 5$) was addressed via *non-self-conjugate* Specht module restrictions $\operatorname{Res}_{A_n}^{S_n}(S^{\mu_n})$ ($\mu_n \neq \mu_n'$) in our earlier Zenodo preprint [Pul26] (doi:10.5281/zenodo.25149199, 2026-12-13) and in a Lean 4 repository by C. H. Lee (`chlee-0/hstz-alternating-groups`, October 2026). Neither of those works addresses the split self-conjugate staircase representations $U^\pm$ or Conjecture 9.1 of [Slo26], where the index-2 splitting produces an exact competition between the symmetric-group Kronecker coefficient $g(\rho_m, \rho_m, \nu)$ and the split-class character value $|\chi^\nu(h(\rho_m))|$.

**Methods credited.** The individual pieces of Theorem 1 are already established in the alternating-group character literature: the split character formula (recalled in [PPV16, Section 9] and [Bes18, Section 2], after [JK81, Section 2.5]), the staircase parity calculation [BB23, Theorem 6.1 and Corollary 6.2], the unsplit multiplicity formulas [Hom22, Lemma 17.1] (combining the detecting-class difference $m_{\mu+} - m_{\mu-} = \chi^\nu(h(\mu))$ of [PP17, Section 3]—which holds for all $\nu$, including $\chi^\nu(h(\mu)) = 0$—and [Bes18, Lemma 2.3(2), assuming $\chi^\nu(h(\mu)) \neq 0$, and the Section 4 discussion following Remark 4.10 in arXiv:1704.00707v1 / Remark 4.11 in the published version] with the sum $m_{\mu+} + m_{\mu-} = g(\mu, \mu, \nu)$ obtained from [PP17, eq. (3.1)] by odd conjugation and the real/complex-conjugate swap of [PPV16, Section 9]), the split equal-multiplicity identities [BK99, Lemmas 5.3--5.4] and [PPV16, Section 9], and the self-constituent multiplicities in the proof of [BB04, Corollary 3.2]. Here Theorem 1 and Corollary 2 assemble these four cases uniformly for $\rho_m$ into the strict-inequality criterion $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ for Conjecture 9.1. Lemma 4 is the classical four-row skew-Schur positivity criterion $s_{\nu/\eta}(1^4) > 0 \iff \nu'_j - \eta'_j \le 4$ for all $j$, included with its short tableau proof for completeness. In Theorem 6(1), our elementary hook-packing bound $r \le \lfloor N / L \rfloor$ is a weaker special case of the exact minimum-weight bound $|\lambda| \ge \Delta(r, L)$ of Fan, Yang, and Yu [FYY13, Theorem 3.1] (doi:10.37236/2991). Our lower bounds on $g(\rho_m, \rho_m, \nu)$ in Sections 3.2, 3.4, 3.5, and 4 directly use the cyclic polytabloid submodule $W_m$ and its embedding and cut-quotient lemmas from Slonim [Slo26, Theorem 1.1, Main Lemma 1.2, Section 4, Lemmas 4.1--4.4, and eq. (4.1)] (which in turn rests on [OAI26] and the Catalan Kronecker identity of Brown, van Willigenburg, and Zabrocki [BWZ10], Corollary 4.1 in *Pacific J. Math.*; Corollary 5.1 in arXiv:0809.3469v1; doi:10.2140/pjm.2010.248.31).

**Prior-work search statement.** While the four-case split-class multiplicity formulas of Theorem 1 are already covered case-by-case by [BK99, Lemmas 5.3--5.4], [BB04, Corollary 3.2], [PPV16, Section 9], [PP17, Section 3], [Bes18, Lemma 2.3(2)], [Hom22, Lemma 17.1], and [BB23, Corollary 6.2], our prior-work search found no earlier work combining them into the strict-inequality reduction for Conjecture 9.1 of [Slo26], proving Conjecture 9.1 on the unconditional infinite families of Theorem 7, verifying Conjecture 9.1 exhaustively beyond $m = 10$ (here $3 \le m \le 13$), or establishing the conditional hook-wrapping reduction in Proposition 10. On 2026-12-14, we searched arXiv (phrase and boolean queries, plus Slonim's November 2026 preprint arXiv:2611.11593v1), OpenAlex (work records and citation counts, confirming 0 indexed citations of arXiv:2612.02906v2), Semantic Scholar (2024--2026 citing works of [Bes18], [HSTZ13], [PPV16], [PP17], [Ike15], and Pak--Panova--Yeliussizov 2019), Zenodo (DataCite and REST API quoted searches), GitHub (repositories and `google-deepmind/formal-conjectures` pull requests), and the web. The dated search log (`PRIOR_WORK_SWEEP_2026-12-14.md`) is archived with this preprint (noting that the live online API queries were executed externally on 2026-12-14 and are not offline-reproducible). This is not a claim of priority.

# 2. Results

All representations and characters are finite-dimensional over $\mathbb{C}$. For a partition $\nu = (\nu_1, \dots, \nu_\ell) \vdash n$, write $\ell(\nu) := \ell$ for its length, $\nu'$ for its conjugate (transpose), $d(\nu) := \max\{i \ge 1 : \nu_i \ge i\}$ for its Durfee size (with $d(\varnothing) = 0$), and $H_i(\nu) := \nu_i + \nu'_i - 2i + 1$ ($1 \le i \le d(\nu)$) for its principal hook lengths, ordered $H_1(\nu) > \dots > H_{d(\nu)}(\nu) > 0$; set $H_i(\nu) := 0$ for $i > d(\nu)$, and write $h(\nu) := (H_1(\nu), \dots, H_{d(\nu)}(\nu))$ when $\nu = \nu'$. Let $S^\nu$ denote the Specht module of $S_n$, $\chi^\nu$ its character, and $g(\alpha, \beta, \gamma) := \langle \chi^\alpha \chi^\beta, \chi^\gamma \rangle_{S_n}$ the Kronecker coefficient. Write $z(\mu)$ for the centralizer order in $S_n$ of a permutation of cycle type $\mu \vdash n$.

For an integer $m \ge 1$, set $N_m := \binom{m+1}{2}$, $\rho_m := (m, m-1, \dots, 1) \vdash N_m$, $d_m := d(\rho_m) = \lceil m/2 \rceil$, and
$$
h(\rho_m) = (h_1, h_2, \dots, h_{d_m}) := (2m - 1,\; 2m - 5,\; \dots,\; 2m - 4d_m + 3).
$$
Since $h(\rho_m)$ consists of distinct odd parts, $z(h(\rho_m)) = \prod_{j=1}^{d_m} (2m - 4j + 3)$, and for $m \ge 2$, the $S_{N_m}$-conjugacy class $C_{h(\rho_m)}$ splits in $A_{N_m}$ into two conjugacy classes $C_{h(\rho_m)}^+$ and $C_{h(\rho_m)}^-$ of size $N_m! / (2 z(h(\rho_m)))$ each. For $m \ge 3$, $S^{\rho_m}|_{A_{N_m}} \cong U^+ \oplus U^-$ splits into two non-isomorphic $S_{N_m}$-conjugate irreducible $A_{N_m}$-modules; we denote their characters by $U^+$ and $U^-$ as well. Call a partition $\nu \vdash N_m$ *nontrivial* if $\nu \notin \{(N_m), (1^{N_m})\}$ (for $m \ge 3$, $N_m \ge 6$, so the trivial representation $1_{A_{N_m}} = \chi^{(N_m)}|_{A_{N_m}} = \chi^{(1^{N_m})}|_{A_{N_m}}$ corresponds precisely to the conjugate pair $\{(N_m), (1^{N_m})\}$).

**Theorem 1 (Exact split-class multiplicity formulas on $A_{N_m}$; assembling [BK99, Lemmas 5.3--5.4], [BB04, Corollary 3.2], [PPV16, Section 9], [PP17, Section 3], [Bes18, Lemma 2.3(2)], [Hom22, Lemma 17.1], and [BB23, Corollary 6.2]).** Let $m \ge 3$, $n := N_m$, and define
$$
\varepsilon_m := (-1)^{(N_m - d_m)/2} = \chi^{\rho_m}(h(\rho_m)) = \begin{cases} -1 & \text{if } m \equiv 2 \pmod 4, \\ +1 & \text{if } m \not\equiv 2 \pmod 4. \end{cases}
$$
For any partition $\nu \vdash n$, write $g(\nu) := g(\rho_m, \rho_m, \nu)$ and $c(\nu) := \chi^\nu(h(\rho_m))$. Then the multiplicities of every irreducible character of $A_n$ in $(U^+)^2$, $(U^-)^2$, and $U^+ U^-$ are given by the following four exhaustive cases:

1. *Trivial character $1_{A_n}$ ($\nu \in \{(n), (1^n)\}$, $g = 1$, $c = 1$):*
   $$
   \langle (U^+)^2, 1_{A_n} \rangle_{A_n} = \langle (U^-)^2, 1_{A_n} \rangle_{A_n} = \frac{1 + \varepsilon_m}{2} = \mathbf{1}[m \not\equiv 2 \pmod 4],
   $$
   $$
   \langle U^+ U^-, 1_{A_n} \rangle_{A_n} = \frac{1 - \varepsilon_m}{2} = \mathbf{1}[m \equiv 2 \pmod 4].
   $$
2. *Unsplit irreducible character $\theta_\nu := \chi^\nu|_{A_n}$ ($\nu \neq \nu'$, $\nu \notin \{(n), (1^n)\}$):*
   $$
   \langle (U^+)^2, \theta_\nu \rangle_{A_n} = \langle (U^-)^2, \theta_\nu \rangle_{A_n} = \frac{g(\nu) + \varepsilon_m c(\nu)}{2}, \qquad
   \langle U^+ U^-, \theta_\nu \rangle_{A_n} = \frac{g(\nu) - \varepsilon_m c(\nu)}{2}.
   $$
3. *Split irreducible characters $\chi^{\lambda, \sigma}$ ($\sigma \in \{+, -\}$) for self-conjugate $\lambda = \lambda' \neq \rho_m$:*
   $$
   \langle (U^+)^2, \chi^{\lambda, \sigma} \rangle_{A_n} = \langle (U^-)^2, \chi^{\lambda, \sigma} \rangle_{A_n} = \frac{g(\lambda) + \varepsilon_m c(\lambda)}{4}, \qquad
   \langle U^+ U^-, \chi^{\lambda, \sigma} \rangle_{A_n} = \frac{g(\lambda) - \varepsilon_m c(\lambda)}{4}.
   $$
   In particular, $2 \mid c(\lambda)$ for every self-conjugate $\lambda \neq \rho_m$, and $c(\lambda) = 0$ implies $4 \mid g(\lambda)$.
4. *Staircase constituents $U^+, U^-$ ($\lambda = \rho_m$, $c(\rho_m) = \varepsilon_m$):*
   $$
   \langle (U^+)^2, U^+ \rangle_{A_n} = \langle (U^-)^2, U^- \rangle_{A_n} = \frac{g(\rho_m) + 2\varepsilon_m + 1}{4},
   $$
   $$
   \langle (U^+)^2, U^- \rangle_{A_n} = \langle (U^-)^2, U^+ \rangle_{A_n} = \frac{g(\rho_m) - 2\varepsilon_m + 1}{4},
   $$
   $$
   \langle U^+ U^-, U^+ \rangle_{A_n} = \langle U^+ U^-, U^- \rangle_{A_n} = \frac{g(\rho_m) - 1}{4}.
   $$
   In particular, $g(\rho_m) \equiv 1 \pmod 4$ (recovering [BB04, Corollary 3.2] for $\rho_m$).

**Corollary 2 (Exact equivalence for Conjecture 9.1).** For every $m \ge 3$ and every nontrivial partition $\nu \vdash N_m$ ($\nu \notin \{(N_m), (1^{N_m})\}$), every irreducible $A_{N_m}$-constituent of $S^\nu|_{A_{N_m}}$ occurs with positive multiplicity in all three products $(U^+)^{\otimes 2}$, $(U^-)^{\otimes 2}$, and $U^+ \otimes U^-$ if and only if
$$
g(\rho_m, \rho_m, \nu) > \bigl|\chi^\nu(h(\rho_m))\bigr|.
$$
In particular, Conjecture 9.1 of [Slo26, Section 9.2] holds at a given $m \ge 3$ if and only if $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ for every nontrivial $\nu \vdash N_m$.

**Remark (Boundary case $m = 2$).** At $m = 2$, $A_{N_2} = A_3 \cong C_3$ and $\rho_2 = (2, 1)$ satisfies $\varepsilon_2 = -1$ and $g(\rho_2, \rho_2, \rho_2) = 1 = |\chi^{\rho_2}((3))|$. Theorem 1(4) still evaluates correctly to $(U^+)^2 = U^-$, $(U^-)^2 = U^+$, and $U^+ U^- = 1_{A_3}$, so the extension of Conjecture 9.1 to $m = 2$ fails (verified in `verify/verify.py` and `verify/stress.py`).

To apply Corollary 2, we import the following cyclic-submodule structure from Slonim [Slo26]. Let $c(V, S^\nu) := \dim \operatorname{Hom}_{S_n}(S^\nu, V)$ denote the multiplicity of $S^\nu$ in an $S_n$-module $V$, let $c_{\eta, \beta}^\nu$ denote the Littlewood--Richardson coefficient, let $K_{\alpha, \beta}$ denote the Kostka number, and let $s_\nu$, $e_k$, $h_k$, $p_k$ denote the Schur, elementary, complete homogeneous, and power-sum symmetric functions.

**Theorem 3 (Cited cyclic polytabloid inequalities from Slonim [Slo26]).** For every integer $m \ge 1$, there exists a cyclic $\mathbb{C}[S_{N_m}]$-submodule $W_m \subseteq (S^{\rho_m})^{\otimes 2}$ such that $c(W_m, S^\nu) \le g(\rho_m, \rho_m, \nu)$ for all $\nu \vdash N_m$, and:

1. *(Theorem 1.1 and Main Lemma 1.2 of [Slo26]):* $c(W_m, S^\nu) \ge 1$ for every $\nu \vdash N_m$.
2. *(Lemma 4.1 of [Slo26]):* $M^{\rho_m} \otimes \varepsilon \hookrightarrow W_m$, where $\varepsilon$ is the sign representation; equivalently, $c(W_m, S^\nu) \ge K_{\nu', \rho_m} = \langle s_\nu, e_1 e_2 \cdots e_m \rangle$.
3. *(Lemma 4.2, Section 4, Lemma 4.3, and eq. (4.1) of [Slo26], using [BWZ10]):* For $m \ge 2$ and $1 \le s < m$, there is an $S_{N_m}$-module surjection ([Slo26, Lemma 4.2])
   $$
   W_m \twoheadrightarrow \operatorname{Ind}_{S_{N_{m-s}} \times S_{N_m - N_{m-s}}}^{S_{N_m}}(W_{m-s} \otimes Y_{m,s}),
   $$
   where $Y_{m,1} \cong S^{(m)}$ ([Slo26, Section 4]), and for $m \ge 3$, $Y_{m,2} = S^{(m, m-1)} \otimes S^{(m, m-1)}$ ([Slo26, Lemma 4.3]), which decomposes via [BWZ10] (Corollary 4.1 in *Pacific J. Math.*; Corollary 5.1 in arXiv:0809.3469v1) as $Y_{m,2} \cong \bigoplus_{\beta \vdash 2m-1,\, \ell(\beta) \le 4} S^\beta$ ([Slo26, eq. (4.1)]). Consequently, for every $\nu \vdash N_m$,
   $$
   c(W_m, S^\nu) \ge \sum_{\substack{\eta \vdash N_{m-1} \\ \nu/\eta \text{ horiz.\ strip}}} c(W_{m-1}, S^\eta) \qquad (m \ge 2),
   $$
   and
   $$
   c(W_m, S^\nu) \ge \sum_{\eta \vdash N_{m-2}} c(W_{m-2}, S^\eta) \sum_{\substack{\beta \vdash 2m-1 \\ \ell(\beta) \le 4}} c_{\eta, \beta}^\nu \qquad (m \ge 3).
   $$
4. *(Lemma 4.4 of [Slo26]):* For any partition $\lambda$ and integers $q \ge 1$, $K \ge 0$ with $\lambda_1 + \dots + \lambda_q \ge K$, there exist partitions $\eta \subseteq \lambda$ and $\beta \vdash K$ with $|\eta| = |\lambda| - K$, $\ell(\beta) \le q$, and $c_{\eta, \beta}^\lambda > 0$.

We next recall a classical skew-Schur positivity lemma and develop the lower bounds on $g(\rho_m, \rho_m, \nu)$ and upper bounds on $|\chi^\nu(h(\rho_m))|$ needed to prove Conjecture 9.1 on infinite families.

**Lemma 4 (Classical column-height $\le 4$ skew-Schur positivity).** Let $\eta \subseteq \nu$ be partitions such that every column of the skew diagram $\nu/\eta$ has height at most $4$ (equivalently, $\nu'_j - \eta'_j \le 4$ for all $j \ge 1$, or equivalently $\nu_{i+4} \le \eta_i \le \nu_i$ for all $i \ge 1$). Then
$$
\sum_{\substack{\beta \vdash |\nu/\eta| \\ \ell(\beta) \le 4}} c_{\eta, \beta}^\nu \ge 1.
$$

**Theorem 5 (Universal lower bounds for $g(\rho_m, \rho_m, \rho_m)$ and outside the interior).** For every integer $m \ge 3$:

1. $g(\rho_m, \rho_m, \rho_m) \ge 5$.
2. For every nontrivial partition $\nu \vdash N_m$ ($\nu \notin \{(N_m), (1^{N_m})\}$) satisfying $\nu_1 + \ell(\nu) \ge 2m$, we have $g(\rho_m, \rho_m, \nu) \ge 2$.

**Theorem 6 (Combinatorial upper bounds on $|\chi^\nu(h(\rho_m))|$).** For every integer $m \ge 1$ and every partition $\nu \vdash N_m$, let $R_m(\nu)$ denote the number of decreasing-length rim-hook removal sequences $\nu = \nu^{(0)} \supset \nu^{(1)} \supset \dots \supset \nu^{(d_m)} = \varnothing$ in which each skew shape $\nu^{(j-1)}/\nu^{(j)}$ is a rim hook of length $h_j = 2m - 4j + 3$ (equivalently, rim-hook tableaux of shape $\nu$ and increasing content $(h_{d_m}, h_{d_m - 1}, \dots, h_1)$), so that $|\chi^\nu(h(\rho_m))| \le R_m(\nu)$ by applying the Murnaghan--Nakayama rule in decreasing hook-length order. Define $H(0) = H(1) = H(2) := 1$ and, for $m \ge 3$,
$$
H(m) := \prod_{j=1}^{d_m - 1} \left\lfloor \frac{N_{m - 2j + 2}}{2m - 4j + 3} \right\rfloor.
$$
Then:

1. *(Hook-Packing Bound)* Any partition $\lambda \vdash N$ has at most $\lfloor N / L \rfloor$ cells of hook length $L$ ($L \ge 1$). Consequently, $|\chi^\nu(h(\rho_m))| \le R_m(\nu) \le H(m)$ for all $m \ge 1$. Moreover, $H(m)$ is weakly increasing in $m$, with $H(m) = 1$ for $0 \le m \le 6$, $H(7) = H(8) = 2$, $H(9) = H(10) = 4$, $H(11) = H(12) = 12$, and $H(13) = 36$.
2. *(Principal-Hook and Inner-Hook Restrictions)* For all $m \ge 1$ and $\nu \vdash N_m$,
   $$
   R_m(\nu) \le \prod_{j=1}^{d_m - 1} \min\!\left(2\,\#\{i \ge 1 : H_i(\nu) \ge h_j\},\; \left\lfloor \frac{N_{m - 2j + 2}}{h_j} \right\rfloor\right).
   $$
   In particular, setting $H_2(\nu) := 0$ when $d(\nu) = 1$:
   - if $H_2(\nu) < h_{d_m}$, then $|\chi^\nu(h(\rho_m))| \le R_m(\nu) \le 2^{d_m - 1}$;
   - if $H_2(\nu) \ge h_{d_m}$, let $m' := \max\{k \in \{1, \dots, m\} : k \equiv m \pmod 2,\; 2k - 1 \le H_2(\nu)\}$; then
     $$
     \bigl|\chi^\nu(h(\rho_m))\bigr| \le 2^{(m - m')/2} \min\!\left(H(m'),\; \left\lfloor \sqrt{z(h(\rho_{m'}))} \right\rfloor\right).
     $$
3. *(Small-Excess Bound)* Let $r := \min(N_m - \nu_1,\; N_m - \ell(\nu))$. Then $|\chi^\nu(h(\rho_m))| \le H(\lfloor (r + 1)/2 \rfloor)$. In particular, if $r \le 12$, then $|\chi^\nu(h(\rho_m))| \le H(6) = 1$.

**Theorem 7 (Unconditional infinite families for Conjecture 9.1).** For every integer $m \ge 3$, Conjecture 9.1 of [Slo26, Section 9.2] holds on every irreducible $A_{N_m}$-constituent of $S^\nu|_{A_{N_m}}$ for every nontrivial partition $\nu \vdash N_m$ belonging to any of the following families:

1. *Every nontrivial $\nu \vdash N_m$ with $|\chi^\nu(h(\rho_m))| \le 1$.* In particular, Conjecture 9.1 holds unconditionally for:
   - the entire interior region $\nu_1 + \ell(\nu) \le 2m - 1$ (including all partitions with $\nu_1 \le m - 1$ and $\ell(\nu) \le m - 1$);
   - all high-Durfee partitions with $d(\nu) > \lceil m/2 \rceil$;
   - both staircase constituents $U^+$ and $U^-$ themselves ($\nu = \rho_m$);
   - all nontrivial small-excess partitions with $N_m - \nu_1 \le 12$ or $N_m - \ell(\nu) \le 12$;
   - all nontrivial partitions of $N_m$ for $m \in \{3, 4, 5, 6\}$ (purely analytically, without computer search).
2. *All nontrivial hook partitions $\nu = (N_m - b, 1^b)$ ($1 \le b \le N_m - 2$).* (Computer-assisted via exact integer verification of 32,395 nontrivial hooks for $3 \le m \le 57$ and the 14-case base block $58 \le m \le 71$ in `verify/verify.py`, combined with a pure-integer inductive proof for all $m \ge 58$.)
3. *All nontrivial partitions with $\ell(\nu) \le 4$ or $\nu_1 \le 4$.*

**Lemma 8 (Hook-Plus-Inner-Schur Factorization).** Let $m \ge 3$ and let $\nu \vdash N_m$ have $a := \nu_1$, $b := \ell(\nu) - 1$, and inner partition $\bar\nu := (\nu_2 - 1, \dots, \nu_{b+1} - 1)$ (trailing zeros omitted). For every integer $k$ with $1 \le k \le m - 1$ satisfying
$$
\bar\nu_1 \le k, \qquad \ell(\bar\nu) \le \min\bigl(m - k - 1,\; b - (m - k)\bigr), \qquad a \ge k,
$$
we have
$$
g(\rho_m, \rho_m, \nu) \ge \langle s_\nu,\; e_1 \cdots e_k h_{k+1} \cdots h_m \rangle \ge s_{\bar\nu}\!\left(1^{m - k - 1}\right) \binom{m - 1}{k + b - N_k},
$$
where $s_\varnothing(1^q) := 1$ for $q \ge 0$ and $\binom{m-1}{t} := 0$ for $t \notin \{0, \dots, m - 1\}$.

**Computational result 9 (Exhaustive verification for $3 \le m \le 13$).** Combining Corollary 2, Theorem 7(1), Theorem 3, Lemma 4, the hook binomial bound (2) of Section 3.4, and the exact Maya-diagram Murnaghan--Nakayama computation in `verify/verify.py` (checked at each $m$ by character orthogonality $\sum_\nu \chi^\nu(h(\rho_m))^2 = z(h(\rho_m))$ and cross-checked entry-by-entry across all 5,748,577 signed nonzero entries by an independent row-length rim-hook generator in `verify/stress.py`), Conjecture 9.1 of [Slo26, Section 9.2] holds for every nontrivial irreducible complex representation of $A_{N_m}$ across all $3 \le m \le 13$ (up to $A_{91}$, covering $p(91) =$ 64,112,359 partitions at $m = 13$ and certifying all 390,442 cumulative partitions with $|\chi^\nu(h(\rho_m))| \ge 2$ across $3 \le m \le 13$, including 299,426 at $m = 13$, with zero exceptions; Table 1).

**Proposition 10 (Uncovered boundary for $m \ge 14$, super-exponential growth, and conditional hook-wrapping reduction).**

1. *(Uncovered boundary)* By Theorem 7 and Computational result 9, every case of Conjecture 9.1 of [Slo26] not covered by our results has $m \ge 14$ and a nontrivial partition $\nu \vdash N_m$ satisfying all of
   $$
   2 \le d(\nu) \le \lceil m/2 \rceil, \quad \nu_1 \ge 5, \quad \ell(\nu) \ge 5, \quad \min(N_m - \nu_1,\; N_m - \ell(\nu)) \ge 13, \quad \bigl|\chi^\nu(h(\rho_m))\bigr| \ge 2.
   $$
   Moreover, as $m \to \infty$, the maximum character value satisfies
   $$
   \max_{\nu \vdash N_m} \bigl|\chi^\nu(h(\rho_m))\bigr| \ge \sqrt{\frac{z(h(\rho_m))}{p(N_m)}} = \exp\!\left(\frac{1}{4} m \log m + O(m)\right).
   $$
2. *(Conditional hook-wrapping reduction)* For $L \ge 2$, let $V_L := S^{(L-1, 1)}$ be the $(L-1)$-dimensional standard representation of $S_L$ and set $\Lambda^\bullet(V_L) := \bigoplus_{r=0}^{L-1} \Lambda^r(V_L) \cong \bigoplus_{r=0}^{L-1} S^{(L-r, 1^r)}$ (equivalently the basic spin character square $\langle L \rangle^2$ for odd $L \ge 5$; [Bes18, Proposition 3.1]). If for every integer $m \ge 7$, the $S_{N_m}$-module containment
   $$
   (S^{\rho_m})^{\otimes 2} \;\supseteq\; \operatorname{Ind}_{S_{N_{m-2}} \times S_{2m-1}}^{S_{N_m}}\!\Bigl((S^{\rho_{m-2}})^{\otimes 2} \boxtimes \Lambda^\bullet(V_{2m-1})\Bigr) \tag{B}
   $$
   holds, then Conjecture 9.1 of [Slo26, Section 9.2] holds for all $m \ge 3$.

**Computational observation 11 (Finite evidence for `(B)` and strict outer-hook containment `(C)`).** Exact character-table verification in `verify/verify.py` confirms:

1. Containment `(B)`, together with its finer $\operatorname{Sym}^2 / \Lambda^2$ decomposition matching the splitting of $\Lambda^\bullet(V_{2m-1}) \subseteq (S^{(m, 1^{m-1})})^{\otimes 2}$, holds for all partitions at $m = 3, 4, 5$ ($11, 42, 176$ partitions, respectively).
2. For any partition $\lambda \vdash n$, write $h_\lambda := (\lambda_1, 1^{\ell(\lambda) - 1})$ for its outer hook of length $L_\lambda := \lambda_1 + \ell(\lambda) - 1$ and $\bar\lambda := (\lambda_2 - 1, \dots, \lambda_{\ell(\lambda)} - 1)$ (trailing zeros omitted) for its inner partition. The stronger strict outer-hook containment
   $$
   S^\lambda \otimes S^\mu \;\supseteq\; \operatorname{Ind}_{S_{n-L} \times S_L}^{S_n}\!\Bigl((S^{\bar\lambda} \otimes S^{\bar\mu}) \boxtimes (S^{h_\lambda} \otimes S^{h_\mu})\Bigr) \tag{C}
   $$
   holds across all 75 unordered symmetric and asymmetric pairs $\{\lambda, \mu\}$ of partitions of $6 \le n \le 10$ with equal outer-hook length $L_\lambda = L_\mu = L < n$ satisfying the strictness condition $\lambda_1 > \lambda_2$, $\lambda'_1 > \lambda'_2$, $\mu_1 > \mu_2$, and $\mu'_1 > \mu'_2$. In `verify/stress.py`, non-strict partitions $(2, 2)$ ($n = 4$) and $(3, 2)$ ($n = 5$) fail `(C)` at $(3, 1)$ (difference $-2$) and $(4, 1)$ (difference $-1$), respectively.

# 3. Proofs

Throughout this section, partitions are padded with trailing zeros where convenient. For $\alpha, \beta \vdash n$, $\alpha \unrhd \beta$ denotes dominance order ($\sum_{i=1}^k \alpha_i \ge \sum_{i=1}^k \beta_i$ for all $k \ge 1$). Conjugation reverses dominance, $\chi^{\lambda'} = \operatorname{sgn} \cdot \chi^\lambda$, and hence $g(\alpha, \beta, \gamma) = g(\alpha, \beta', \gamma')$; when $\alpha = \alpha'$ (such as $\alpha = \rho_m$), $g(\alpha, \alpha, \nu) = g(\alpha, \alpha, \nu')$ for all $\nu \vdash n$.

## 3.1 Proof of Theorem 1 and Corollary 2

**Proof of Theorem 1.** First verify the character value and parity law for $\varepsilon_m$. For any self-conjugate partition $\lambda = \lambda' \vdash n$ of Durfee size $d := d(\lambda)$, the first principal hook length $h_1(\lambda) = 2\lambda_1 - 1$ is strictly larger than every other hook length of $\lambda$, so removing a rim hook of length $h_1(\lambda)$ from $\lambda$ can be done in a unique way (removing the southeast rim $\lambda / \bar\lambda$, which spans rows $1$ through $\lambda'_1 = \lambda_1$ and therefore has leg length $\lambda_1 - 1 = (h_1(\lambda) - 1)/2$), leaving the self-conjugate inner partition $\bar\lambda$ of Durfee size $d - 1$. Inducting on $d$ gives a unique decreasing-length rim-hook removal sequence for $\lambda$ with lengths $h(\lambda)$ (equivalently, a unique rim-hook tableau of shape $\lambda$ and increasing content $(h_d(\lambda), \dots, h_1(\lambda))$), so by the Murnaghan--Nakayama rule,
$$
e_\lambda := \chi^\lambda(h(\lambda)) = \prod_{j=1}^d (-1)^{(h_j(\lambda) - 1)/2} = (-1)^{(\sum_{j=1}^d h_j(\lambda) - d)/2} = (-1)^{(n - d)/2}.
$$
For $\lambda = \rho_m$, $(\rho_m)_i = m + 1 - i \ge i \iff 2i \le m + 1$, so $d_m = \lceil m/2 \rceil$ and $h_j(\rho_m) = 2(m + 1 - j) - 2j + 1 = 2m - 4j + 3$. If $m = 2k + 1$ is odd, then $d_m = k + 1$ and $(N_m - d_m)/2 = ((2k+1)(k+1) - (k+1))/2 = k(k+1)$ is even, so $\varepsilon_m = +1$. If $m = 2k$ is even, then $d_m = k$ and $(N_m - d_m)/2 = (k(2k+1) - k)/2 = k^2$, which is odd if and only if $k$ is odd, i.e., $m \equiv 2 \pmod 4$. Thus $\varepsilon_m = -1$ if $m \equiv 2 \pmod 4$ and $\varepsilon_m = +1$ otherwise.

Now let $m \ge 3$ and $n = N_m \ge 6$. By the classification and split character formula for $A_n$ ([Bes18, Section 2] and [PPV16, Section 9], recalling [JK81, Section 2.5]):

- For each unordered conjugate pair $\{\nu, \nu'\}$ with $\nu \neq \nu'$, $\theta_\nu := \chi^\nu|_{A_n} = \chi^{\nu'}|_{A_n}$ is an irreducible character of $A_n$; for $\nu \in \{(n), (1^n)\}$, $\theta_{(n)} = 1_{A_n}$.
- For each self-conjugate $\lambda = \lambda' \vdash n$, $\chi^\lambda|_{A_n} = \chi^{\lambda, +} + \chi^{\lambda, -}$ splits into two distinct irreducible characters of $A_n$ given by
  $$
  \chi^{\lambda, \pm} = \frac{1}{2}\chi^\lambda|_{A_n} \pm \delta_\lambda,
  $$
  where the class function $\delta_\lambda$ vanishes outside the two split classes $C_{h(\lambda)}^\pm$ and takes the values $+\alpha_\lambda$ on $C_{h(\lambda)}^+$ and $-\alpha_\lambda$ on $C_{h(\lambda)}^-$, with $\alpha_\lambda := \frac{1}{2}\sqrt{e_\lambda z(h(\lambda))}$ (fixing a choice of square root).

In particular, $\alpha_\lambda^2 = \frac{1}{4} e_\lambda z(h(\lambda))$ and $|\alpha_\lambda|^2 = \alpha_\lambda \overline{\alpha_\lambda} = \frac{1}{4} z(h(\lambda))$. Setting $U^\pm := \chi^{\rho_m, \pm}$, because $\delta_{\rho_m}$ is supported solely on $C_{h(\rho_m)}^\pm$ where $\chi^{\rho_m}$ takes the value $\varepsilon_m$, we have $\chi^{\rho_m}|_{A_n} \cdot \delta_{\rho_m} = \varepsilon_m \delta_{\rho_m}$ and $\delta_{\rho_m}^2 = \frac{1}{4}\varepsilon_m z(h(\rho_m)) \mathbf{1}_{C_{h(\rho_m)}}$, where $\mathbf{1}_{C_{h(\rho_m)}}$ is the indicator function of $C_{h(\rho_m)}^+ \cup C_{h(\rho_m)}^-$. Expanding $(U^\pm)^2$ and $U^+ U^-$ yields the exact class-function identities on $A_n$:
$$
(U^\pm)^2 = \frac{1}{4}(\chi^{\rho_m}|_{A_n})^2 \pm \varepsilon_m \delta_{\rho_m} + \delta_{\rho_m}^2, \qquad
U^+ U^- = \frac{1}{4}(\chi^{\rho_m}|_{A_n})^2 - \delta_{\rho_m}^2.
$$

We evaluate the three basic Hermitian inner products on $A_n$ (using $|A_n| = n!/2$, $|C_{h(\rho_m)}^+| = |C_{h(\rho_m)}^-| = n!/(2 z(h(\rho_m)))$, and real-valuedness of $\chi^\nu$):

1. Because $\rho_m = \rho_m'$, $\chi^{\rho_m} = \operatorname{sgn} \cdot \chi^{\rho_m}$, so $\chi^{\rho_m}(\sigma) = 0$ for every odd permutation $\sigma \in S_n \setminus A_n$. Therefore, for every $\nu \vdash n$,
   $$
   \langle (\chi^{\rho_m}|_{A_n})^2,\; \chi^\nu|_{A_n} \rangle_{A_n} = \frac{1}{|A_n|} \sum_{\sigma \in A_n} \chi^{\rho_m}(\sigma)^2 \chi^\nu(\sigma) = \frac{2}{|S_n|} \sum_{\sigma \in S_n} \chi^{\rho_m}(\sigma)^2 \chi^\nu(\sigma) = 2 g(\nu).
   $$
2. For every $\nu \vdash n$, since $\delta_{\rho_m}^2$ equals $\frac{1}{4}\varepsilon_m z(h(\rho_m))$ on $C_{h(\rho_m)}^+ \cup C_{h(\rho_m)}^-$ (a set of size $n!/z(h(\rho_m))$) and $0$ elsewhere,
   $$
   \langle \delta_{\rho_m}^2,\; \chi^\nu|_{A_n} \rangle_{A_n} = \frac{2}{n!} \cdot \frac{n!}{z(h(\rho_m))} \cdot \frac{1}{4}\varepsilon_m z(h(\rho_m))\, c(\nu) = \frac{1}{2}\varepsilon_m c(\nu).
   $$
3. Because $\delta_{\rho_m}$ takes opposite values $\pm \alpha_{\rho_m}$ on the two equal-sized classes $C_{h(\rho_m)}^\pm$, while any class function $f$ extending to $S_n$ is constant across $C_{h(\rho_m)}^+ \cup C_{h(\rho_m)}^-$, we have $\langle \delta_{\rho_m}, f|_{A_n} \rangle_{A_n} = 0$ and $\langle f|_{A_n}, \delta_{\lambda} \rangle_{A_n} = 0$ for every self-conjugate $\lambda \vdash n$. Furthermore, because the principal hook lengths uniquely determine a self-conjugate partition (recovering $\lambda_j = (h_j + 2j - 1)/2$ for $1 \le j \le d(\lambda)$), we have $h(\lambda) = h(\rho_m)$ if and only if $\lambda = \rho_m$. Thus $\delta_{\rho_m}$ and $\delta_\lambda$ have disjoint supports for $\lambda \neq \rho_m$, while for $\lambda = \rho_m$,
   $$
   \langle \delta_{\rho_m}, \delta_{\rho_m} \rangle_{A_n} = \frac{2}{n!} \cdot \frac{n!}{z(h(\rho_m))} \cdot |\alpha_{\rho_m}|^2 = \frac{2}{z(h(\rho_m))} \cdot \frac{1}{4} z(h(\rho_m)) = \frac{1}{2}.
   $$
   Hence $\langle \delta_{\rho_m}, \delta_\lambda \rangle_{A_n} = \frac{1}{2}\delta_{\lambda, \rho_m}$.

We now take inner products of $(U^\pm)^2$ and $U^+ U^-$ with each irreducible character of $A_n$:

- *Unsplit $\theta_\nu = \chi^\nu|_{A_n}$ ($\nu \neq \nu'$):* Since $\langle \delta_{\rho_m}, \theta_\nu \rangle_{A_n} = 0$,
  $$
  \langle (U^\pm)^2, \theta_\nu \rangle_{A_n} = \frac{1}{4}(2 g(\nu)) + \frac{1}{2}\varepsilon_m c(\nu) = \frac{g(\nu) + \varepsilon_m c(\nu)}{2},
  $$
  $$
  \langle U^+ U^-, \theta_\nu \rangle_{A_n} = \frac{1}{4}(2 g(\nu)) - \frac{1}{2}\varepsilon_m c(\nu) = \frac{g(\nu) - \varepsilon_m c(\nu)}{2}.
  $$
  Specializing to $\nu = (n)$ (where $\theta_{(n)} = 1_{A_n}$, $g((n)) = \langle (\chi^{\rho_m})^2, 1_{S_n} \rangle_{S_n} = 1$, and $c((n)) = 1$) gives Case 1, and all remaining unsplit pairs give Case 2.
- *Self-conjugate $\lambda = \lambda' \neq \rho_m$, $\chi^{\lambda, \sigma} = \frac{1}{2}\chi^\lambda|_{A_n} + \sigma \delta_\lambda$ ($\sigma \in \{+, -\}$):* Because $\delta_\lambda$ is orthogonal to $(\chi^{\rho_m}|_{A_n})^2$, $\delta_{\rho_m}^2$ (both $S_n$-class functions), and $\delta_{\rho_m}$ (disjoint support),
  $$
  \langle (U^\pm)^2, \chi^{\lambda, \sigma} \rangle_{A_n} = \frac{1}{2}\langle (U^\pm)^2, \chi^\lambda|_{A_n} \rangle_{A_n} = \frac{g(\lambda) + \varepsilon_m c(\lambda)}{4},
  $$
  $$
  \langle U^+ U^-, \chi^{\lambda, \sigma} \rangle_{A_n} = \frac{1}{2}\langle U^+ U^-, \chi^\lambda|_{A_n} \rangle_{A_n} = \frac{g(\lambda) - \varepsilon_m c(\lambda)}{4}.
  $$
  Since both multiplicities are integers, their difference $\frac{1}{2}\varepsilon_m c(\lambda)$ is an integer, forcing $2 \mid c(\lambda)$; if $c(\lambda) = 0$, then $g(\lambda)/4 \in \mathbb{Z}$, forcing $4 \mid g(\lambda)$. This proves Case 3.
- *Staircase $\lambda = \rho_m$, $U^\sigma = \frac{1}{2}\chi^{\rho_m}|_{A_n} + \sigma \delta_{\rho_m}$ ($\sigma \in \{+, -\}$):* Here $c(\rho_m) = \varepsilon_m$, so $\varepsilon_m c(\rho_m) = 1$, while $\langle \pm \varepsilon_m \delta_{\rho_m}, \sigma \delta_{\rho_m} \rangle_{A_n} = \pm \sigma \varepsilon_m / 2$. Combining with $\frac{1}{2}\langle \frac{1}{4}(\chi^{\rho_m}|_{A_n})^2 \pm \delta_{\rho_m}^2, \chi^{\rho_m}|_{A_n} \rangle_{A_n} = \frac{g(\rho_m) \pm 1}{4}$ yields
  $$
  \langle (U^\tau)^2, U^\sigma \rangle_{A_n} = \frac{g(\rho_m) + 1}{4} + \tau \sigma \frac{2\varepsilon_m}{4} = \frac{g(\rho_m) + 2\tau\sigma \varepsilon_m + 1}{4} \qquad (\tau, \sigma \in \{+, -\}),
  $$
  and (since $U^+ U^-$ has no $\delta_{\rho_m}$ term)
  $$
  \langle U^+ U^-, U^\sigma \rangle_{A_n} = \frac{g(\rho_m) - 1}{4}.
  $$
  Integrality of $\langle U^+ U^-, U^+ \rangle_{A_n}$ forces $g(\rho_m) \equiv 1 \pmod 4$. This proves Case 4 and completes the proof of Theorem 1. $\square$

**Proof of Corollary 2.** Let $m \ge 3$ and let $\nu \vdash N_m$ be nontrivial ($\nu \notin \{(N_m), (1^{N_m})\}$).

- In Case 2 ($\nu \neq \nu'$), the multiplicities of $\theta_\nu$ in $(U^+)^2$, $(U^-)^2$, and $U^+ U^-$ are all positive if and only if $\min\bigl(\frac{g(\nu) + \varepsilon_m c(\nu)}{2}, \frac{g(\nu) - \varepsilon_m c(\nu)}{2}\bigr) = \frac{g(\nu) - |c(\nu)|}{2} > 0$, i.e., $g(\nu) > |c(\nu)|$.
- In Case 3 ($\nu = \nu' \neq \rho_m$), the multiplicities of both $\chi^{\nu, +}$ and $\chi^{\nu, -}$ in all three products are all positive if and only if $\frac{g(\nu) - |c(\nu)|}{4} > 0$, i.e., $g(\nu) > |c(\nu)|$.
- In Case 4 ($\nu = \rho_m$, $|c(\rho_m)| = 1$), since $\varepsilon_m \in \{\pm 1\}$, the set of values taken across all six multiplicities in Theorem 1(4) is $\{(g(\rho_m) + 3)/4,\; (g(\rho_m) - 1)/4\}$, which are all positive if and only if $g(\rho_m) > 1 = |c(\rho_m)|$ (and because $g(\rho_m) \equiv 1 \pmod 4$, equivalently $g(\rho_m) \ge 5$). $\square$

## 3.2 Proof of Lemma 4 and Theorem 5

**Proof of Lemma 4.** Assume $\eta \subseteq \nu$ (so $\eta_i \le \nu_i$ for all $i \ge 1$ and $\eta'_j \le \nu'_j$ for all $j \ge 1$). First note the equivalence: $\nu'_j - \eta'_j \le 4$ for all $j \ge 1$ holds if and only if for all $i, j \ge 1$, $\nu'_j \ge i + 4 \implies \eta'_j \ge i$, which translates via column-row duality to $j \le \nu_{i+4} \implies j \le \eta_i$, i.e., $\nu_{i+4} \le \eta_i$ for all $i \ge 1$.

Now define a filling $T$ of the skew diagram $\mathrm{sh}(\nu) \setminus \mathrm{sh}(\eta)$ by setting $T(i, j) := i - \eta'_j$ for each cell $(i, j) \in \mathrm{sh}(\nu) \setminus \mathrm{sh}(\eta)$. Since $\eta'_j + 1 \le i \le \nu'_j \le \eta'_j + 4$, every entry lies in $\{1, 2, 3, 4\}$. In any column $j$, $T(i, j) = i - \eta'_j$ strictly increases with $i$. In any row $i$, if $(i, j)$ and $(i, j+1)$ both lie in $\nu/\eta$, then $\eta'_j \ge \eta'_{j+1}$ implies $i - \eta'_j \le i - \eta'_{j+1}$, so rows are weakly increasing. Thus $T$ is a semistandard Young tableau of skew shape $\nu/\eta$ on $\{1, 2, 3, 4\}$, giving $s_{\nu/\eta}(1, 1, 1, 1) \ge 1$ (and for $\nu = \eta$, $s_\varnothing(1, 1, 1, 1) = 1$). Expanding $s_{\nu/\eta}(x_1, x_2, x_3, x_4) = \sum_{\beta \vdash |\nu/\eta|} c_{\eta, \beta}^\nu s_\beta(x_1, x_2, x_3, x_4)$ and noting that $s_\beta(1, 1, 1, 1) = 0$ whenever $\ell(\beta) > 4$, we conclude that $c_{\eta, \beta}^\nu \ge 1$ for at least one $\beta \vdash |\nu/\eta|$ with $\ell(\beta) \le 4$. $\square$

**Proof of Theorem 5.** Let $m \ge 3$.

*Part 1 ($g(\rho_m, \rho_m, \rho_m) \ge 5$).* The skew diagram $\rho_m / \rho_{m-2} = \{(i, j) \in \mathbb{Z}_{\ge 1}^2 : m \le i + j \le m + 1\}$ consists of: row $1$ cells $(1, m-1), (1, m)$; row $i$ cells $(i, m - i), (i, m + 1 - i)$ for $2 \le i \le m - 1$; and row $m$ cell $(m, 1)$, for $2m - 1$ cells in total. Define a filling $T_1$ of $\rho_m / \rho_{m-2}$ by:

- $T_1(1, m-1) = T_1(1, m) = 1$;
- $T_1(i, m - i) = 1$ and $T_1(i, m + 1 - i) = 2$ for $2 \le i \le m - 1$;
- $T_1(m, 1) = 2$.

Rows are weakly increasing (`1, 1` in row $1$; `1, 2` in rows $2, \dots, m - 1$; `2` in row $m$). Every column of height $2$ has entry $1$ above entry $2$: column $1$ contains $(m - 1, 1) \mapsto 1$ above $(m, 1) \mapsto 2$ (using $m - 1 \ge 2$); column $c$ ($2 \le c \le m - 2$) contains $(m - c, c) \mapsto 1$ above $(m + 1 - c, c) \mapsto 2$; and column $m - 1$ contains $(1, m - 1) \mapsto 1$ above $(2, m - 1) \mapsto 2$. Thus $T_1$ is semistandard. Its reverse reading word (top-to-bottom, right-to-left) is $1, 1, (2, 1)^{m-2}, 2$, in which every prefix contains strictly more $1$'s than $2$'s; hence $T_1$ is a Littlewood--Richardson tableau of content $\beta^{(1)} = (m, m - 1)$, showing $c_{\rho_{m-2}, \beta^{(1)}}^{\rho_m} \ge 1$.

Define $T_2$ from $T_1$ by changing the single entry $T_2(m, 1)$ from $2$ to $3$. Row $m$ has length $1$, and column $1$ becomes $1$ above $3$, so $T_2$ remains semistandard. Its reverse reading word is $1, 1, (2, 1)^{m-2}, 3$; since $m \ge 3$, the prefix before the final $3$ contains $m$ copies of $1$ and $m - 2 \ge 1$ copies of $2$, so $T_2$ is a Littlewood--Richardson tableau of content $\beta^{(2)} = (m, m - 2, 1) \neq \beta^{(1)}$, showing $c_{\rho_{m-2}, \beta^{(2)}}^{\rho_m} \ge 1$. Because $\ell(\beta^{(1)}) = 2 \le 4$ and $\ell(\beta^{(2)}) = 3 \le 4$, Theorem 3(3) ($s = 2$) and Theorem 3(1) ($c(W_{m-2}, S^{\rho_{m-2}}) \ge 1$, valid since $m - 2 \ge 1$) give
$$
g(\rho_m, \rho_m, \rho_m) \ge c(W_m, S^{\rho_m}) \ge c(W_{m-2}, S^{\rho_{m-2}}) \bigl(c_{\rho_{m-2}, \beta^{(1)}}^{\rho_m} + c_{\rho_{m-2}, \beta^{(2)}}^{\rho_m}\bigr) \ge 2.
$$
By Theorem 1(4), $g(\rho_m, \rho_m, \rho_m) \equiv 1 \pmod 4$, hence $g(\rho_m, \rho_m, \rho_m) \ge 5$.

*Part 2 ($g(\rho_m, \rho_m, \nu) \ge 2$ for nontrivial $\nu$ with $\nu_1 + \ell(\nu) \ge 2m$).* If $\nu = \rho_m$, Part 1 gives $g(\rho_m) \ge 5 \ge 2$. Assume now $\nu \notin \{(N_m), (1^{N_m}), \rho_m\}$ and $\nu_1 + \ell(\nu) \ge 2m$. By conjugation symmetry $g(\rho_m, \rho_m, \nu) = g(\rho_m, \rho_m, \nu')$, assume without loss of generality that $\nu_1 \ge \ell(\nu)$, so $\nu_1 \ge m$, and since $\nu \neq (N_m)$, $\ell(\nu) \ge 2$. We consider three exhaustive cases.

- *Case 1: $\nu_1 \ge m + 1$ and $\nu$ has at least two distinct positive part sizes.* Write $L := \ell(\nu) \ge 2$ and $g_i := \nu_i - \nu_{i+1} \ge 0$ for $1 \le i \le L$ (with $\nu_{L+1} := 0$). Then $\sum_{i=1}^L g_i = \nu_1 \ge m + 1$, and at least two indices have $g_i \ge 1$. Subpartitions $\eta \vdash N_{m-1}$ such that $\nu/\eta$ is a horizontal strip of size $m$ correspond bijectively to integer tuples $(d_1, \dots, d_L)$ with $0 \le d_i \le g_i$ and $\sum_{i=1}^L d_i = m$ (setting $\eta_i := \nu_i - d_i$). Let $D^{(1)}$ be the greedy tuple filling from index $1$ upward, and let $D^{(2)}$ be the greedy tuple filling from index $L$ downward; both exist since $\sum g_i \ge m + 1 > m$. Let $a \in \{1, \dots, L - 1\}$ be the smallest index with $g_a \ge 1$. Then $D^{(1)}_a = \min(g_a, m) \ge 1$. Meanwhile, the remaining gap sum $R := \sum_{i > a} g_i = \nu_1 - g_a$ satisfies $R \ge 1$ (at least two nonzero gaps), so $D^{(2)}_a = \max(0, m - R)$. Since $R \ge 1$ gives $m - R < m$ and $\nu_1 \ge m + 1$ gives $m - R = g_a - (\nu_1 - m) \le g_a - 1 < g_a$, we have $D^{(2)}_a < \min(g_a, m) = D^{(1)}_a$. Thus $D^{(1)} \neq D^{(2)}$, yielding two distinct $\eta^{(1)}, \eta^{(2)} \vdash N_{m-1}$ with $\nu/\eta^{(r)}$ horizontal strips of size $m$. Theorem 3(3) ($s = 1$) and Theorem 3(1) yield $g(\rho_m, \rho_m, \nu) \ge c(W_m, S^\nu) \ge c(W_{m-1}, S^{\eta^{(1)}}) + c(W_{m-1}, S^{\eta^{(2)}}) \ge 2$.

- *Case 2: $\nu_1 \ge m + 1$ and $\nu$ has one distinct positive part size.* Then $\nu = (w^h)$ with $w = \nu_1 \ge m + 1$ and $h = \ell(\nu) \ge 2$. For $r \in \{m, m + 1\}$, we have $w - r \ge 0$ and $w - (2m - 1 - r) \ge w - (m - 1) \ge 2$, with $w \ge w - (2m - 1 - r) > w - r \ge 0$, so
  $$
  \eta^{(r)} := \bigl(w^{h-2},\; w - (2m - 1 - r),\; w - r\bigr) \vdash N_m - (2m - 1) = N_{m-2}
  $$
  (dropping a trailing zero if $w = m + 1$ and $r = m + 1$) defines two distinct subpartitions $\eta^{(m)} \neq \eta^{(m+1)}$ of $\nu$ (differing in row $h - 1$). Because $\nu / \eta^{(r)}$ occupies only rows $h - 1$ and $h$, every column of $\nu / \eta^{(r)}$ has height at most $2 \le 4$. Applying Lemma 4 to both $\eta^{(m)}$ and $\eta^{(m+1)}$, Theorem 3(3) ($s = 2$) and Theorem 3(1) yield $g(\rho_m, \rho_m, \nu) \ge c(W_m, S^\nu) \ge 2$.

- *Case 3: $\nu_1 = m$ and $\ell(\nu) = m$, with $\nu \neq \rho_m$.* (Since $\nu_1 \ge \ell(\nu)$ and $\nu_1 + \ell(\nu) \ge 2m$, $\nu_1 \le m$ forces $\nu_1 = \ell(\nu) = m$.)
  - At $m = 3$, $\nu_2 + \nu_3 = 3$ with $3 \ge \nu_2 \ge \nu_3 \ge 1$ forces $\nu = (3, 2, 1) = \rho_3$, so this case is vacuous.
  - At $m = 4$, $\nu_2 + \nu_3 + \nu_4 = 6$ with $4 \ge \nu_2 \ge \nu_3 \ge \nu_4 \ge 1$ and $\nu \neq \rho_4$ leaves only the conjugate pair $\{(4, 4, 1, 1), (4, 2, 2, 2)\}$. Replacing $\nu$ by $\nu'$ if needed, $\nu = (4, 4, 1, 1)$ contains the two distinct partitions $\beta^{(1)} = (4, 3)$ and $\beta^{(2)} = (4, 2, 1)$ of $2m - 1 = 7$ of length $\le 4$.
  - For $m \ge 5$, because conjugation reverses dominance order and $\rho_m = \rho_m'$, we cannot have both $\nu \unlhd \rho_m$ and $\nu' \unlhd \rho_m$ (else $\rho_m \unlhd \nu \unlhd \rho_m$ forces $\nu = \rho_m$). Replacing $\nu$ by $\nu'$ if needed preserves $\nu_1 = \ell(\nu) = m$ and ensures that $\nu \unlhd \rho_m$ fails. Since $\nu_1 = m = (\rho_m)_1$ and $\sum_{i=1}^m \nu_i = N_m = \sum_{i=1}^m (\rho_m)_i$, there is a minimal index $k \in \{2, \dots, m - 1\}$ with $\sum_{i=1}^k \nu_i > \sum_{i=1}^k (m + 1 - i) = k(2m + 1 - k)/2$. Using $\ell(\nu) = m \ge 5$ (hence $\nu_i \ge 1$ for $1 \le i \le 5$), the sum $S_4 := \sum_{i=1}^4 \nu_i$ satisfies:
    - $k = 2 \implies \nu_1 + \nu_2 \ge 2m \implies S_4 \ge 2m + 2$;
    - $k = 3 \implies \nu_1 + \nu_2 + \nu_3 \ge 3m - 2 \implies S_4 \ge 3m - 1 \ge 2m + 4$;
    - $k = 4 \implies S_4 \ge 4m - 5 \ge 2m + 5$;
    - $5 \le k \le m - 1 \implies S_4 \ge \frac{4}{k}\sum_{i=1}^k \nu_i > 4m + 2 - 2k \ge 4m + 2 - 2(m - 1) = 2m + 4$.

    Thus $S_4 \ge 2m + 2$ in all subcases. Let $\beta^{(1)} \vdash 2m - 1$ be the greedy top-to-bottom subpartition of $\nu$ of length $\le 4$ (filling rows $1, 2, 3, 4$ in order until reaching $2m - 1$ boxes; since $\nu_1 = m < 2m - 1 < S_4$, we have $\beta^{(1)}_1 = m$ and a smallest row index $j \in \{2, 3, 4\}$ with $\beta^{(1)}_j < \nu_j$, while $\beta^{(1)}_i = 0$ for $i > j$). We construct a second distinct partition $\beta^{(2)} \vdash 2m - 1$ with $\beta^{(2)} \subseteq \nu$ and $\ell(\beta^{(2)}) \le 4$:
    - If $j = 2$, then $\beta^{(1)} = (m, m - 1)$ and $\nu_2 = m$, $\nu_3 \ge 1$; set $\beta^{(2)} := (m, m - 2, 1)$ (valid since $m - 2 \ge 3 > 1$).
    - If $j = 3$, then $\beta^{(1)} = (m, \nu_2, b_3)$ with $b_3 = m - 1 - \nu_2 < \nu_3$:
      - if $b_3 = 0$, then $\nu_2 = m - 1 \ge 4$, $\beta^{(1)} = (m, m - 1)$, $\nu_3 \ge 1$; set $\beta^{(2)} := (m, m - 2, 1)$;
      - if $b_3 = 1$, then $\nu_2 = m - 2 \ge 3$, $\nu_3 \ge 2$, $\beta^{(1)} = (m, m - 2, 1)$; set $\beta^{(2)} := (m, m - 3, 2)$ (valid since $m \ge 5 \implies m - 3 \ge 2$);
      - if $b_3 \ge 2$, then $\nu_2 \ge \nu_3 > b_3 > b_3 - 1 \ge 1$ and $\nu_4 \ge 1$; set $\beta^{(2)} := (m, \nu_2, b_3 - 1, 1)$.
    - If $j = 4$, then $\beta^{(1)} = (m, \nu_2, \nu_3, b_4)$ with $\nu_4 - b_4 = S_4 - (2m - 1) \ge 3$, so $\nu_3 - 1 \ge \nu_4 - 1 \ge b_4 + 2 > b_4 + 1 \ge 1$ and $b_4 + 1 < \nu_4$; set $\beta^{(2)} := (m, \nu_2, \nu_3 - 1, b_4 + 1)$.

  In every subcase ($m = 4$ and $m \ge 5$), $\beta^{(1)} \neq \beta^{(2)}$ are partitions of $2m - 1$ contained in $\nu$ of length $\le 4$. Because $\beta^{(r)} \subseteq \nu$, filling each row $i$ of $\nu/\beta^{(r)}$ with $i$ produces a semistandard tableau, so $s_{\nu/\beta^{(r)}} \neq 0$, yielding $\eta^{(r)} \vdash N_{m-2}$ with $c_{\eta^{(r)}, \beta^{(r)}}^\nu = c_{\beta^{(r)}, \eta^{(r)}}^\nu \ge 1$ for $r = 1, 2$ (just as in [Slo26, Proof of Lemma 4.4]). Because $\beta^{(1)} \neq \beta^{(2)}$, the pairs $(\eta^{(1)}, \beta^{(1)})$ and $(\eta^{(2)}, \beta^{(2)})$ are distinct summands in the double sum of Theorem 3(3) ($s = 2$), so Theorem 3(3) and Theorem 3(1) yield $g(\rho_m, \rho_m, \nu) \ge c(W_m, S^\nu) \ge 2$. $\square$

## 3.3 Proof of Theorem 6

**Proof of Theorem 6.**

*Part 1 (Hook-Packing Bound).* Let $\lambda \vdash N$ and $L \ge 1$, and let $(i_1, j_1), \dots, (i_r, j_r) \in \mathrm{sh}(\lambda)$ be all cells of hook length $L$. Because the hook length $h_\lambda(i, j) = (\lambda_i - j) + (\lambda'_j - i) + 1$ strictly decreases along every row and down every column, both the row indices and the column indices are pairwise distinct, and ordering the cells by $i_1 < i_2 < \dots < i_r$ forces $j_1 > j_2 > \dots > j_r$ (otherwise $i_s < i_t$ and $j_s < j_t$ would give $h_\lambda(i_s, j_s) > h_\lambda(i_s, j_t) > h_\lambda(i_t, j_t)$). Let $H_u := \{(i_u, c) \in \lambda : c \ge j_u\} \cup \{(r', j_u) \in \lambda : r' \ge i_u\}$ be the hook of cell $(i_u, j_u)$, so $|H_u| = L$. For any $1 \le s < t \le r$, we have $i_s < i_t$ and $j_s > j_t$; checking row-and-column parts shows $H_s \cap H_t \subseteq \{(i_t, j_s)\}$ (a cell in row $i_t$ and column $j_s$). Because $(i_t, j_s)$ uniquely recovers $(s, t)$, no cell of $\lambda$ lies in three or more hooks $H_u$, and hence
$$
\left|\bigcup_{u=1}^r H_u\right| = \sum_{u=1}^r |H_u| - \sum_{1 \le s < t \le r} \mathbf{1}\bigl[(i_t, j_s) \in \mathrm{sh}(\lambda)\bigr] \ge r L - \binom{r}{2}.
$$
On the other hand, for every $1 \le s < t \le r$, the cell $(i_s, j_t)$ belongs to $\mathrm{sh}(\lambda)$ (since $(i_s, j_s) \in \mathrm{sh}(\lambda)$ and $j_t < j_s$), and $(i_s, j_t) \notin \bigcup_{u=1}^r H_u$ (in row $i_s$ only columns $\ge j_s > j_t$ lie in $H_s$; in column $j_t$ only rows $\ge i_t > i_s$ lie in $H_t$; and $i_u \neq i_s$, $j_u \neq j_t$ for all other $u$). Because these $\binom{r}{2}$ cells $(i_s, j_t)$ are pairwise distinct and disjoint from $\bigcup_{u=1}^r H_u$, we obtain
$$
N = |\mathrm{sh}(\lambda)| \ge \left|\bigcup_{u=1}^r H_u\right| + \binom{r}{2} \ge r L,
$$
so $r \le \lfloor N / L \rfloor$ (a sharper exact minimum-weight bound $|\lambda| \ge \Delta(r, L)$ for partitions with $r$ $L$-hooks was proved earlier by Fan, Yang, and Yu [FYY13, Theorem 3.1], though $r \le \lfloor N / L \rfloor$ suffices here).

Because rim hooks of length $L$ in $\lambda$ are in bijection with cells of hook length $L$, in any decreasing-length rim-hook removal sequence $\nu = \nu^{(0)} \supset \nu^{(1)} \supset \dots \supset \nu^{(d_m)} = \varnothing$ each step $j \in \{1, \dots, d_m - 1\}$ removes a rim hook of length $h_j = 2m - 4j + 3$ from a partition $\nu^{(j-1)} \vdash N_{m - 2j + 2}$ in at most $\lfloor N_{m - 2j + 2} / h_j \rfloor$ ways, while the final step ($j = d_m$, removing $h_{d_m} = N_{m - 2d_m + 2} \in \{1, 3\}$ from a partition of the same size) has at most $1$ choice. Hence $|\chi^\nu(h(\rho_m))| \le R_m(\nu) \le H(m)$. To see that $H(m)$ is weakly increasing for $m \ge 0$, note $H(0) = H(1) = H(2) = H(3) = H(4) = 1$, $H(k) = \lfloor N_k / (2k - 1) \rfloor H(k - 2)$ for $k \ge 3$, and $N_k / (2k - 1) = \frac{k(k+1)}{2(2k-1)}$ is increasing for $k \ge 1$ (since $(k+1)(k+2)(2k-1) - k(k+1)(2k+1) = (k+1)(2k - 2) \ge 0$). Inducting on $k$ shows $H(k-1) \le H(k)$ for all $k \ge 1$. Direct evaluation gives $H(5) = H(6) = 1$, $H(7) = H(8) = 2$, $H(9) = H(10) = 4$, $H(11) = H(12) = 12$, and $H(13) = 36$.

*Part 2 (Principal-Hook and Inner-Hook Restrictions).* Represent any partition $\mu$ of Durfee size $d := d(\mu)$ by its Maya diagram on $\mathbb{Z}$: place a `1`-bit at each position in $\{\mu_i - i : i \ge 1\}$ and a `0`-bit elsewhere. In Frobenius coordinates $a_i := \mu_i - i$ and $b_i := \mu'_i - i$ ($1 \le i \le d$), we have $H_i(\mu) = a_i + b_i + 1$, the `1`-bits at positions $\ge 0$ are precisely $a_1 > \dots > a_d \ge 0$, and the `0`-bits at positions $< 0$ are precisely $-b_1 - 1 < \dots < -b_d - 1 \le -1$. Rim-hook removals of length $L$ from $\mu$ correspond bijectively to pairs $(x, x - L)$ with a `1`-bit at $x$ and a `0`-bit at $x - L$ (moving that `1`-bit left to $x - L$).

Fix $k \ge 1$ and any $L > H_k(\mu)$ (where $H_k(\mu) := 0$ for $k > d$). Suppose a rim hook $(x, x - L)$ avoids both $x \in \{a_1, \dots, a_{\min(k-1, d)}\}$ and $x - L \in \{-b_1 - 1, \dots, -b_{\min(k-1, d)} - 1\}$. If $k \le d$, then every remaining `1`-bit satisfies $x \le a_k$ and every remaining `0`-bit satisfies $x - L \ge -b_k - 1$, giving $L = x - (x - L) \le a_k + b_k + 1 = H_k(\mu)$, a contradiction. If $k > d$, then avoiding all `1`-bits $\ge 0$ and all `0`-bits $< 0$ forces $x \le -1$ and $x - L \ge 0$, contradicting $L \ge 1$. Therefore every rim hook of length $L > H_k(\mu)$ has either $x \in \{a_1, \dots, a_{\min(k-1, d)}\}$ or $x - L \in \{-b_1 - 1, \dots, -b_{\min(k-1, d)} - 1\}$. Since either endpoint uniquely determines the pair $(x, x - L)$, $\mu$ has at most $2 \min(k - 1, d) \le 2(k - 1)$ rim hooks of length $L$.

Now let $\mu \subseteq \nu$ be any intermediate partition reached after removing $h_1, \dots, h_{j-1}$ from $\nu$. Because $\mu \subseteq \nu$, we have $\mu_i \le \nu_i$ and $\mu'_i \le \nu'_i$, hence $H_i(\mu) \le H_i(\nu)$ for every $i \ge 1$. Setting $c_j := \#\{i \ge 1 : H_i(\nu) \ge h_j\}$ and $k := c_j + 1$, we have $h_j > H_k(\nu) \ge H_k(\mu)$, so $\mu$ has at most $2 c_j$ rim hooks of length $h_j$. Combining with Hook-Packing at each step $1 \le j \le d_m - 1$ proves the product bound on $R_m(\nu)$.

For the Inner-Hook specialization, if $H_2(\nu) < h_{d_m}$, then $h_j > H_2(\nu)$ for every $1 \le j \le d_m - 1$, giving $c_j \le 1$ (at most $2$ choices per step) and hence $|\chi^\nu(h(\rho_m))| \le R_m(\nu) \le 2^{d_m - 1}$. If $H_2(\nu) \ge h_{d_m}$, let $m' := \max\{k \in \{1, \dots, m\} : k \equiv m \pmod 2,\; 2k - 1 \le H_2(\nu)\}$; every step above $m'$ (there are $(m - m')/2$ such steps) has $h_j > H_2(\nu)$ and therefore at most $2$ rim-hook removals. Expanding $\chi^\nu(h(\rho_m))$ by Murnaghan--Nakayama after these $(m - m')/2$ steps yields a signed sum of at most $2^{(m - m')/2}$ character values $\chi^{\mu}(h(\rho_{m'}))$ with $\mu \vdash N_{m'}$. Each summand satisfies $|\chi^{\mu}(h(\rho_{m'}))| \le H(m')$ by Part 1 and $|\chi^\mu(h(\rho_{m'}))| \le \lfloor \sqrt{z(h(\rho_{m'}))} \rfloor$ by character orthogonality $\sum_{\mu \vdash N_{m'}} \chi^\mu(h(\rho_{m'}))^2 = z(h(\rho_{m'}))$ (since $\chi^\mu(h(\rho_{m'})) \in \mathbb{Z}$). Applying the triangle inequality gives the stated bound.

*Part 3 (Small-Excess Bound).* By conjugation symmetry, assume $r := N_m - \nu_1$. For any cell $(i, j) \in \mathrm{sh}(\nu)$ with $i \ge 2$, its entire hook lies in rows $\ge 2$, so $h_\nu(i, j) \le \sum_{t \ge 2} \nu_t = r$. Therefore, any rim hook of $\nu$ of length $L > r$ must correspond to a hook root in row $1$, so its top-right cell is $(1, \nu_1)$ (largest `1`-bit $\nu_1 - 1$ in the Maya diagram), leaving at most one possible rim-hook removal of length $L$. Moreover, if $\tilde\nu \subseteq \nu$ is obtained by removing a rim hook, then $\tilde\nu$ still has at most $r$ cells outside row $1$ (since $\tilde\nu_t \le \nu_t$ for all $t \ge 2$). Inductively, every step $j$ with $h_j > r$ has at most $1$ removal. If $r < h_{d_m}$, then every step has at most $1$ removal and $|\chi^\nu(h(\rho_m))| \le 1 = H(\lfloor (r + 1)/2 \rfloor)$. Otherwise, letting $m'$ be the largest integer with $m' \le m$, $m' \equiv m \pmod 2$, and $2m' - 1 \le r$, we have $m' \le \lfloor (r + 1)/2 \rfloor$, and after all steps with $h_j > r$ at most one partition $\tilde\nu \vdash N_{m'}$ survives, giving $|\chi^\nu(h(\rho_m))| \le |\chi^{\tilde\nu}(h(\rho_{m'}))| \le H(m') \le H(\lfloor (r + 1)/2 \rfloor)$ by monotonicity of $H$ in Part 1. For $r \le 12$, $\lfloor (r + 1)/2 \rfloor \le 6$, so $|\chi^\nu(h(\rho_m))| \le H(6) = 1$. $\square$

## 3.4 Proof of Theorem 7

**Proof of Theorem 7.** By Corollary 2, it suffices to prove $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ for every nontrivial $\nu \vdash N_m$ in each of the three families.

*Part 1 ($|\chi^\nu(h(\rho_m))| \le 1$).* If $\chi^\nu(h(\rho_m)) = 0$, Theorem 3(1) gives $g(\rho_m, \rho_m, \nu) \ge 1 > 0$. If $|\chi^\nu(h(\rho_m))| = 1$, then $\nu$ admits a rim-hook removal of length $2m - 1$, so its largest hook length satisfies $\nu_1 + \ell(\nu) - 1 = H_1(\nu) \ge 2m - 1$, i.e., $\nu_1 + \ell(\nu) \ge 2m$; Theorem 5(2) then gives $g(\rho_m, \rho_m, \nu) \ge 2 > 1 = |\chi^\nu(h(\rho_m))|$. This immediately covers:

- the interior $\nu_1 + \ell(\nu) \le 2m - 1$, where $H_1(\nu) < 2m - 1$ forces $\chi^\nu(h(\rho_m)) = 0$;
- high-Durfee partitions $d(\nu) > d_m = \lceil m/2 \rceil$, because moving a single `1`-bit left in the Maya diagram deletes at most one `1`-bit from $\mathbb{Z}_{\ge 0}$, so after $d_m$ rim-hook removals at least $d(\nu) - d_m \ge 1$ `1`-bits remain at positions $\ge 0$, preventing arrival at $\varnothing$ and forcing $\chi^\nu(h(\rho_m)) = 0$;
- $\nu = \rho_m$, where $|\chi^{\rho_m}(h(\rho_m))| = 1 < 5 \le g(\rho_m, \rho_m, \rho_m)$ by Theorem 5(1);
- small-excess partitions $r = \min(N_m - \nu_1, N_m - \ell(\nu)) \le 12$, where $|\chi^\nu(h(\rho_m))| \le 1$ by Theorem 6(3);
- every nontrivial partition for $3 \le m \le 6$, where $|\chi^\nu(h(\rho_m))| \le H(m) = 1$ by Theorem 6(1).

*Part 2 (All nontrivial hooks $\nu = (N_m - b, 1^b)$, $1 \le b \le N_m - 2$).* By conjugation symmetry ($(N_m - b, 1^b)' = (b + 1, 1^{N_m - 1 - b})$), assume $1 \le b \le \lfloor (N_m - 1)/2 \rfloor$.

We first derive an exact family of binomial lower bounds on $g(\rho_m, \rho_m, (N_m - b, 1^b))$. For any $1 \le k \le m$, iterating Theorem 3(3) ($s = 1$) from $m$ down to $k$ yields a surjection $W_m \twoheadrightarrow \operatorname{Ind}_{S_{N_k} \times S_{k+1} \times \cdots \times S_m}^{S_{N_m}}(W_k \otimes S^{(k+1)} \otimes \cdots \otimes S^{(m)})$. Combining with the embedding $M^{\rho_k} \otimes \varepsilon \hookrightarrow W_k$ of Theorem 3(2) and taking Frobenius characteristics (where $\operatorname{ch}(M^{\rho_k} \otimes \varepsilon) = \omega(h_1 \cdots h_k) = e_1 \cdots e_k$) gives, for every $\nu \vdash N_m$ and every $1 \le k \le m$,
$$
g(\rho_m, \rho_m, \nu) \ge c(W_m, S^\nu) \ge \langle s_\nu,\; e_1 \cdots e_k h_{k+1} \cdots h_m \rangle. \tag{1}
$$
Specialize (1) to a hook $\nu = (N_m - b, 1^b)$. Every subpartition $\mu \vdash N_k$ contained in $\nu$ is a nonempty hook $\mu = (N_k - r, 1^r)$ ($0 \le r \le N_k - 1$). Starting from $\mu$ and adding horizontal strips of sizes $k + 1, \dots, m$ inside the hook $\nu$ (by Pieri's rule), each strip of size $i \ge k + 1 \ge 2$ adds either $0$ boxes or $1$ box to column $1$ (below cell $(r + 1, 1)$) and the remaining $i$ or $i - 1 \ge 1$ boxes to row $1$; hence $\langle s_{(N_m - b, 1^b)},\; s_{(N_k - r, 1^r)} h_{k+1} \cdots h_m \rangle = \binom{m - k}{b - r}$ (with $\binom{m-k}{j} = 0$ outside $0 \le j \le m - k$). Meanwhile, $\langle s_{(N_k - r, 1^r)}, e_1 \cdots e_k \rangle = K_{(r + 1, 1^{N_k - r - 1}), \rho_k}$ counts semistandard tableaux of hook shape $(r + 1, 1^{N_k - r - 1})$ with content $(k, k - 1, \dots, 1)$: cell $(1, 1)$ must be $1$, each letter $i \in \{2, \dots, k\}$ appears at most once in column $1$ (and has multiplicity $\ge 1$, so any subset of $\{2, \dots, k\}$ of size $N_k - r - 1$ uniquely determines the filling of column $1$ and row $1$). Thus $K_{(r + 1, 1^{N_k - r - 1}), \rho_k} = \binom{k - 1}{N_k - r - 1}$. Substituting $j = b - r$ and noting that $\binom{k - 1}{N_k - b + j - 1} = 0$ automatically whenever $j < b - N_k + 1$ (negative bottom index) or $j > b$ (bottom index $\ge N_k \ge k > k - 1$), Vandermonde's identity gives, for every $1 \le k \le m$,
$$
\begin{aligned}
g(\rho_m, \rho_m, (N_m - b, 1^b)) &\ge \sum_{j=0}^{m-k} \binom{k - 1}{N_k - b + j - 1} \binom{m - k}{j} \\
&= \sum_{j=0}^{m-k} \binom{k - 1}{k + b - N_k - j} \binom{m - k}{j} = \binom{m - 1}{k + b - N_k}.
\end{aligned} \tag{2}
$$
(At $k = 0$, $h_1 \cdots h_m = e_1 h_2 \cdots h_m$ gives the same bound $\binom{m-1}{b}$ as $k = 1$.)

For $3 \le m \le 57$, `verify/verify.py` evaluates $|\chi^{(N_m - b, 1^b)}(h(\rho_m))|$ exactly (via the hook Murnaghan--Nakayama formula proved below, cross-checked against full Maya generation for $3 \le m \le 10$), sets $b_* := \min(b, N_m - 1 - b)$ (using conjugation symmetry $g(\rho_m, \rho_m, (N_m - b, 1^b)) = g(\rho_m, \rho_m, (b + 1, 1^{N_m - 1 - b}))$), and asserts $\max_{0 \le k \le m} \binom{m - 1}{k + b_* - N_k} > |\chi^{(N_m - b, 1^b)}(h(\rho_m))|$ across all 32,395 nontrivial hooks ($1 \le b \le N_m - 2$).

Now assume $m \ge 58$. If $b \le 12$, then Part 1 (Small-Excess) gives $|\chi| \le 1 < 2 \le g$. Assume $13 \le b \le \lfloor (N_m - 1)/2 \rfloor$, and let $k$ be the unique integer such that $N_{k-1} \le b \le N_k - 1$; since $b \ge 13 > N_4 = 10$, we have $k \ge 5$ (and $N_{k-1} \le (N_m - 1)/2 \implies k \le m - 1$). Set $u := b - N_{k-1} \in [0, k - 1]$ and $v := u + k - 1$. Evaluating (2) at $k$ and $k - 1$ gives $g(\rho_m, \rho_m, (N_m - b, 1^b)) \ge \max\bigl(\binom{m - 1}{u}, \binom{m - 1}{v}\bigr)$ (with $\binom{m-1}{v} = 0$ if $v > m - 1$). Put $t := \min\bigl(k - 1,\; \lceil (m - k)/2 \rceil\bigr)$; note $t \le \lfloor (m - 1)/2 \rfloor$. We claim
$$
\max\!\left(\binom{m - 1}{u},\; \binom{m - 1}{v}\right) \ge \binom{m - 1}{t}. \tag{3}
$$
Indeed, if $v \ge m$, then $u = v - (k - 1) \ge m - k + 1 \ge t$ and $m - 1 - u \ge m - 1 - (k - 1) = m - k \ge t$, so $t \le u \le m - 1 - t$ and $\binom{m-1}{u} \ge \binom{m-1}{t}$. If instead $v \le m - 1$, then $u + (m - 1 - v) = m - k$, so either $u \ge \lceil (m - k)/2 \rceil \ge t$ (with $m - 1 - u = (m - 1 - v) + (k - 1) \ge k - 1 \ge t$, giving $\binom{m-1}{u} \ge \binom{m-1}{t}$) or $m - 1 - v \ge \lceil (m - k)/2 \rceil \ge t$ (with $v = u + k - 1 \ge k - 1 \ge t$, giving $\binom{m-1}{v} \ge \binom{m-1}{t}$). This proves (3).

We split $k$ into two ranges:

- *Subcase 2a: $5 \le k \le (m + 3)/3$.* Note $k \le (m + 3)/3$ implies $k - 1 \le \lceil (m - k)/2 \rceil$ (even at $3k = m + 3$, $\lceil (2k - 3)/2 \rceil = k - 1$), so $t = k - 1$ in (3). To bound $|\chi^{(N_m - b, 1^b)}(h(\rho_m))|$, build $(N_m - b, 1^b)$ from $\varnothing$ by adding the rim hooks of $h(\rho_m)$ in increasing order $h_{d_m} < h_{d_m - 1} < \dots < h_1$. Every intermediate shape must be a hook. The first step places $h_{d_m} \in \{1, 3\}$ as a hook $(h_{d_m} - s, 1^s)$ with $s \in \{0, \dots, h_{d_m} - 1\}$ and sign $(-1)^s$. Each subsequent odd rim hook $L \in h(\rho_m) \setminus \{h_{d_m}\}$ cannot touch the already occupied corner $(1, 1)$ or enter $(2, 2)$, so it either extends row $1$ (leg length $0$, sign $+1$) or extends column $1$ (leg length $L - 1$, even, sign $+1$). Therefore
  $$
  \chi^{(N_m - b, 1^b)}(h(\rho_m)) = \sum_{s=0}^{h_{d_m} - 1} (-1)^s \cdot \#\Bigl\{S' \subseteq h(\rho_m) \setminus \{h_{d_m}\} : s + \sum_{h \in S'} h = b\Bigr\} = N_+(b) - N_-(b),
  $$
  where $N_+(b) \ge 0$ collects even $s$ and $N_-(b) \ge 0$ collects odd $s$ ($N_-(b) = 0$ for odd $m$), so $|\chi^{(N_m - b, 1^b)}(h(\rho_m))| \le \max(N_+(b), N_-(b))$.

  Set $r_{\max} := \lfloor (k + 1)/2 \rfloor \ge 3$. Any integer $w \ge r_{\max} + 1$ satisfies $2w \ge k + 2$, hence $2w^2 - w = 2w(2w - 1)/2 \ge (k + 2)(k + 1)/2 > N_k > b$. We show that every counted subset has size at most $r_{\max}$:
  - For odd $m$ ($s = 0$), every $S' \subseteq \{5, 9, 13, \dots\}$ of size $w$ has $b = \sum_{h \in S'} h \ge \sum_{i=1}^w (4i + 1) = 2w^2 + 3w \ge 2w^2 - w$, forcing $w \le r_{\max}$.
  - For even $m$ ($h_{d_m} = 3$), mapping $(s = 0, S') \mapsto S'$ and $(s = 2, S') \mapsto S' \cup \{3\}$ injects the tuples counted by $N_+(b)$ into subsets $S \subseteq h(\rho_m)$. Letting $w := |S|$, we have $b \ge \sum_{i=1}^w (4i + 3) = 2w^2 + 5w \ge 2w^2 - w$ if $s = 0$, and $b \ge 2 + \sum_{i=1}^{w-1} (4i + 3) = 2w^2 + w - 1 \ge 2w^2 - w$ if $s = 2$ ($w \ge 1$), forcing $w \le r_{\max}$. In $N_-(b)$ ($s = 1$), any $S' \subseteq h(\rho_m) \setminus \{3\}$ of size $w$ has $b \ge 1 + 2w^2 + 5w > 2w^2 - w$, forcing $w \le r_{\max}$.

  Since $r_{\max} \le (k + 1)/2 \le (m + 6)/6 \le m/4 \le d_m / 2$ for $m \ge 58$, the binomial coefficients $\binom{d_m}{j}$ increase for $0 \le j \le r_{\max}$, giving $|\chi^{(N_m - b, 1^b)}(h(\rho_m))| \le \sum_{j=0}^{r_{\max}} \binom{d_m}{j} \le (r_{\max} + 1)\binom{d_m}{r_{\max}}$. On the other hand, since $k \ge 5$, we have $r_{\max} + 1 \le k - 1 \le m/3 < (m - 1)/2$, so $\binom{m - 1}{k - 1} \ge \binom{m - 1}{r_{\max} + 1}$. Using $(m - 2 - i)/(d_m - i) \ge (m - 2)/d_m \ge 2(m - 2)/(m + 1) \ge 3/2$ (valid for $m \ge 11$ and $0 \le i \le r_{\max} - 1 < d_m$), $r_{\max} + 1 \le (m + 12)/6$, and $(3/2)^{r_{\max}} / (r_{\max} + 1) \ge 3/4$ for all $r_{\max} \ge 2$ (equality at $r_{\max} = 2$; stepping $r \to r + 1$ multiplies by $\frac{3}{2} \cdot \frac{r+1}{r+2} \ge \frac{9}{8} > 1$), we obtain
  $$
  \begin{aligned}
  \frac{\binom{m - 1}{k - 1}}{(r_{\max} + 1)\binom{d_m}{r_{\max}}} &\ge \frac{\binom{m - 1}{r_{\max} + 1}}{(r_{\max} + 1)\binom{d_m}{r_{\max}}} = \frac{m - 1}{(r_{\max} + 1)^2} \prod_{i=0}^{r_{\max} - 1} \frac{m - 2 - i}{d_m - i} \\
  &\ge \frac{6(m - 1)}{m + 12} \cdot \frac{(3/2)^{r_{\max}}}{r_{\max} + 1} \ge \frac{18(m - 1)}{4(m + 12)} > 1
  \end{aligned}
  $$
  for all $m \ge 58$ (indeed $18(m - 1) > 4(m + 12) \iff 14m > 66 \iff m \ge 5$). Thus $g > |\chi|$.

- *Subcase 2b: $k > (m + 3)/3$ and $N_{k-1} \le (N_m - 1)/2$.* Define $r_0(m) := \lfloor (m - 2)/7 \rfloor$. Then $m - 2 r_0(m) \ge (5m + 4)/7$. If $k \ge m - 2 r_0(m)$, then $k - 1 \ge (5m - 3)/7$ and
  $$
  2 N_{k-1} - N_m \ge \frac{(5m + 4)(5m - 3)}{49} - \frac{m^2 + m}{2} = \frac{m^2 - 39m - 24}{98} > 0 \qquad (\forall m \ge 40),
  $$
  contradicting $N_{k-1} \le N_m / 2$. Hence $k \le m - 2 r_0(m) - 1$, giving $r_0(m) \le (m - k)/2 \le \lceil (m - k)/2 \rceil$; also $k - 1 > m/3 > (m - 2)/7 \ge r_0(m)$, so $r_0(m) \le t \le \lfloor (m - 1)/2 \rfloor$ and (3) gives $g(\rho_m, \rho_m, (N_m - b, 1^b)) \ge \binom{m - 1}{r_0(m)}$. Meanwhile, every hook has $d(\nu) = 1$, so $H_2(\nu) = 0 < h_{d_m}$, and Theorem 6(2) gives $|\chi^{(N_m - b, 1^b)}(h(\rho_m))| \le 2^{d_m - 1}$.

  We prove $\binom{m - 1}{r_0(m)} > 2^{d_m - 1}$ for all $m \ge 58$ by induction in steps $m \mapsto m + 14$. The 14 base cases $58 \le m \le 71$ are verified in exact integer arithmetic in `verify/verify.py`. Under $m \mapsto m + 14$, we have $r_0(m + 14) = r_0(m) + 2$ and $d_{m + 14} = d_m + 7$, so the right-hand side multiplies by $2^7 = 128$, while using $7(r_0 + 2) \le m + 12 < m + 13$, $7(r_0 + 1) \le m + 5 < m + 12$, and $r_0 \ge (m - 8)/7$ (hence $m - r_0 + 11 \le (6m + 85)/7$), the left-hand side multiplies by
  $$
  \frac{\binom{m + 13}{r_0 + 2}}{\binom{m - 1}{r_0}} = \frac{(m + 13)(m + 12)}{(r_0 + 2)(r_0 + 1)} \prod_{j=0}^{11} \frac{m + j}{m - r_0 + j} > 49 \left(\frac{m + 11}{m - r_0 + 11}\right)^{12} \ge 49 \left(\frac{7(m + 11)}{6m + 85}\right)^{12}.
  $$
  Because $f(m) := \frac{7(m + 11)}{6m + 85}$ has positive derivative $\frac{7 \cdot 19}{(6m + 85)^2} > 0$, for all $m \ge 58$ we have $f(m) \ge f(58) = \frac{483}{433}$, and exact integer arithmetic (verified in `verify/verify.py`) gives $49 \cdot 483^{12} > 128 \cdot 433^{12}$. Hence $\binom{m - 1}{r_0(m)} > 2^{d_m - 1} \ge |\chi|$ for all $m \ge 58$, completing Part 2.

*Part 3 (All nontrivial $\nu \vdash N_m$ with $\ell(\nu) \le 4$ or $\nu_1 \le 4$).* By conjugation symmetry, assume $\ell(\nu) \le 4$. If $\nu_2 \le 1$, then $\nu$ is a nontrivial hook, proved in Part 2. Assume therefore that $\ell(\nu) \le 4$ and $\nu_2 \ge 2$, so $(2, 2) \subseteq \nu$. For each odd integer $L \ge 1$, set $y_L := \sum_{\beta \vdash L,\, \ell(\beta) \le 4} s_\beta$. Note that $\operatorname{ch}(W_1) = s_{(1)} = y_1$ and $\operatorname{ch}(W_2) = s_{(3)} + s_{(2, 1)} + s_{(1^3)} = y_3$ (by Theorem 3(1) for $m = 2$, as every partition of $3$ has length $\le 3 \le 4$ and $(S^{(2,1)})^{\otimes 2}$ is multiplicity-free). Iterating the $s = 2$ surjection of Theorem 3(3) from $m$ down to $1$ (when $m$ is odd) or $2$ (when $m$ is even) shows that $\operatorname{ch}(W_m) - \prod_{j=1}^{d_m} y_{h_j}$ is Schur-positive, hence
$$
g(\rho_m, \rho_m, \nu) \ge c(W_m, S^\nu) \ge \left\langle s_\nu,\; \prod_{j=1}^{d_m} y_{h_j} \right\rangle.
$$
On the other hand, $\chi^\nu(h(\rho_m)) = \langle s_\nu, \prod_{j=1}^{d_m} p_{h_j} \rangle$, where $p_L = \sum_{r=0}^{L-1} (-1)^r s_{(L - r, 1^r)}$. Write $p_L = p_L^{(\le 4)} + p_L^{(> 4)}$, separating hooks of length $\le 4$ from hooks of length $\ge 5$. Because $c_{\alpha, \beta}^\gamma = 0$ whenever $\ell(\gamma) < \max(\ell(\alpha), \ell(\beta))$, any term in $\prod_{j=1}^{d_m} p_{h_j}$ involving a factor of length $\ge 5$ has zero inner product with $s_\nu$ (since $\ell(\nu) \le 4$). Letting $y_L^{\mathrm{hook}} := \sum_{r=0}^{\min(3, L-1)} s_{(L - r, 1^r)}$ and $y_L^{\mathrm{nonhook}} := y_L - y_L^{\mathrm{hook}}$ (both Schur-nonnegative), the nonnegativity of Littlewood--Richardson coefficients gives
$$
\bigl|\chi^\nu(h(\rho_m))\bigr| = \left|\left\langle s_\nu,\; \prod_{j=1}^{d_m} p_{h_j}^{(\le 4)} \right\rangle\right| \le \left\langle s_\nu,\; \prod_{j=1}^{d_m} y_{h_j}^{\mathrm{hook}} \right\rangle \le \left\langle s_\nu,\; y_{2m-1}^{\mathrm{hook}} \prod_{j=2}^{d_m} y_{h_j} \right\rangle,
$$
and subtracting yields
$$
g(\rho_m, \rho_m, \nu) - \bigl|\chi^\nu(h(\rho_m))\bigr| \ge \left\langle s_\nu,\; y_{2m-1}^{\mathrm{nonhook}} \prod_{j=2}^{d_m} y_{h_j} \right\rangle.
$$
Since $m \ge 3$ and $(2, 2) \subseteq \nu$, we have $2m - 5 \ge 1$ and $|\nu \setminus (2, 2)| = N_m - 4 \ge 2m - 5$ (as $N_{m-2} \ge 1$). Adding the first $2m - 5$ cells of $\mathrm{sh}(\nu) \setminus \mathrm{sh}((2, 2))$ in row-major order (left-to-right across row $1$, then row $2$, then row $3$, then row $4$) produces a valid partition $\beta \vdash 2m - 1$ with $(2, 2) \subseteq \beta \subseteq \nu$ and $\ell(\beta) \le \ell(\nu) \le 4$; since $\beta_2 \ge 2$, $s_\beta$ appears in $y_{2m-1}^{\mathrm{nonhook}}$. Because $\beta \subseteq \nu$, $s_{\nu/\beta} \neq 0$, so there exists $\eta \vdash N_{m-2}$ with $\eta \subseteq \nu$ (hence $\ell(\eta) \le 4$) and $c_{\eta, \beta}^\nu \ge 1$. Finally, applying Theorem 3(4) (Lemma 4.4 of [Slo26]) repeatedly with $q = 4$ and $K = h_2, h_3, \dots, h_{d_m}$ (at each step the remaining partition $\tilde\eta$ has $\ell(\tilde\eta) \le 4$, so $\tilde\eta_1 + \tilde\eta_2 + \tilde\eta_3 + \tilde\eta_4 = |\tilde\eta| \ge K$) yields $\langle s_\eta, \prod_{j=2}^{d_m} y_{h_j} \rangle \ge 1$. Thus $g(\rho_m, \rho_m, \nu) - |\chi^\nu(h(\rho_m))| \ge c_{\eta, \beta}^\nu \langle s_\eta, \prod_{j=2}^{d_m} y_{h_j} \rangle \ge 1 > 0$. $\square$

## 3.5 Proof of Lemma 8

**Proof of Lemma 8.** By (1) from Section 3.4, $g(\rho_m, \rho_m, \nu) \ge \langle s_\nu, e_1 \cdots e_k h_{k+1} \cdots h_m \rangle = \sum_{\mu \vdash N_k} K_{\mu', \rho_k} \langle s_{\nu/\mu}, h_{k+1} \cdots h_m \rangle$, where $\langle s_{\nu/\mu}, h_{k+1} \cdots h_m \rangle$ counts semistandard tableaux of skew shape $\nu/\mu$ on the alphabet $\{k + 1, \dots, m\}$ in which each letter $i \in \{k + 1, \dots, m\}$ appears $i$ times. If $k + b - N_k \notin \{0, \dots, m - 1\}$, the right-hand binomial bound is $0$ and the second inequality holds trivially (even when the middle coefficient $\langle s_\nu, e_1 \cdots e_k h_{k+1} \cdots h_m \rangle$ is positive). Assume therefore $0 \le k + b - N_k \le m - 1$.

Fix any semistandard tableau $T$ of shape $\bar\nu$ on $\{k + 2, \dots, m\}$ (there are $s_{\bar\nu}(1^{m - k - 1})$ choices; note $\ell(\bar\nu) \le m - k - 1$ ensures $s_{\bar\nu}(1^{m - k - 1}) \ge 1$, with $s_\varnothing(1^q) = 1$ for $q \ge 0$), and fix any subset $J \subseteq \{k + 1, \dots, m\}$ of size $j \in \{0, \dots, m - k\}$ such that $r_0 := N_k - b + j \in \{1, \dots, k\}$. Set $b' := b - j$ and $\mu := (r_0, 1^{b'}) \vdash N_k$. Because $r_0 \le k \le a$ and $\ell(\bar\nu) \le b - (m - k) \le b' \le b$, we have $\mu \subseteq \nu$, and the skew shape $\nu/\mu$ is the disjoint union of:

- row $1$ cells $(1, r_0 + 1), \dots, (1, a)$;
- the shifted inner diagram $\{(i + 1, c + 1) : (i, c) \in \mathrm{sh}(\bar\nu)\}$ in rows $2, \dots, \ell(\bar\nu) + 1$ and columns $2, \dots, \bar\nu_1 + 1$;
- the bottom $j$ cells $(b' + 2, 1), \dots, (b + 1, 1)$ of column $1$ (strictly below row $\ell(\bar\nu) + 1$, with no cells to their right).

Construct a filling $\widetilde{T}$ of $\nu/\mu$ by placing the elements of $J$ strictly increasing down the bottom $j$ cells of column $1$, placing $T$ in the shifted inner diagram $\bar\nu$, and placing all remaining copies of $k + 1, \dots, m$ in weakly increasing order across row $1$ (cells $(1, r_0 + 1), \dots, (1, a)$). To verify that the remaining multiplicities are nonnegative and $\widetilde{T}$ is semistandard:

- Letter $k + 1$ does not appear in $T$ and appears at most once in $J$, leaving at least $k$ copies of $k + 1$ for row $1$.
- Each letter $i \in \{k + 2, \dots, m\}$ appears at most once per column of $T$ (hence at most $\bar\nu_1$ times in $T$) and at most once in $J$, for at most $\bar\nu_1 + 1 \le k + 1 < i$ uses; hence at least $i - k - 1 \ge 1$ copies remain for row $1$.
- The total number of remaining letters equals $(N_m - N_k) - |\bar\nu| - j = a - r_0$, matching row $1$ of $\nu/\mu$.
- Rows are weakly increasing by construction (rows $2, \dots, \ell(\bar\nu) + 1$ inherit $T$ in columns $\ge 2$, and rows $\ge \ell(\bar\nu) + 2$ have at most one cell). Column $1$ is strictly increasing ($J$), and columns $2, \dots, \bar\nu_1 + 1$ are strictly increasing inside $\bar\nu$ (entries $\ge k + 2$). At any column $c \in \{r_0 + 1, \dots, \bar\nu_1 + 1\}$ meeting both row $1$ and row $2$, since $\bar\nu_1 + 1 \le k + 1 \le r_0 + k$ and at least $k$ copies of $k + 1$ occupy the leftmost cells of row $1$ in $\nu/\mu$, cell $(1, c)$ receives $k + 1 < k + 2 \le \widetilde{T}(2, c)$.

From the pair $(\mu, \widetilde{T})$, both $J$ (the entries in column $1$ below $\mu$) and $T$ (the restriction to $\bar\nu$) are uniquely recovered, so $(T, J) \mapsto (\mu, \widetilde{T})$ is injective. Weighting each valid $(T, J)$ by $K_{\mu', \rho_k} = \binom{k - 1}{r_0 - 1} = \binom{k - 1}{N_k - b + j - 1}$ and noting that $\binom{k - 1}{N_k - b + j - 1} = 0$ for any $j \in \{0, \dots, m - k\}$ with $r_0 \notin \{1, \dots, k\}$, Vandermonde's identity gives
$$
\begin{aligned}
\sum_{\mu \vdash N_k} K_{\mu', \rho_k} \langle s_{\nu/\mu}, h_{k+1} \cdots h_m \rangle &\ge s_{\bar\nu}\!\left(1^{m - k - 1}\right) \sum_{j=0}^{m-k} \binom{k - 1}{N_k - b + j - 1} \binom{m - k}{j} \\
&= s_{\bar\nu}\!\left(1^{m - k - 1}\right) \binom{m - 1}{k + b - N_k}.
\end{aligned}
$$
This completes the proof. $\square$

## 3.6 Proof of Proposition 10

**Proof of Proposition 10.**

*Part 1 (Uncovered boundary and super-exponential character growth).* The uncovered boundary conditions follow immediately from Theorem 7 (which closes $d(\nu) = 1$ [hooks], $d(\nu) > \lceil m/2 \rceil$, $\nu_1 \le 4$ or $\ell(\nu) \le 4$, $\min(N_m - \nu_1, N_m - \ell(\nu)) \le 12$, and $|\chi^\nu(h(\rho_m))| \le 1$) together with Computational result 9 (which closes $3 \le m \le 13$).

For the lower bound on $\max_{\nu \vdash N_m} |\chi^\nu(h(\rho_m))|$, we first record the elementary bound $p(n) < \exp(\pi\sqrt{2n/3})$ for all $n \ge 1$: for any $t > 0$, using $e^x - 1 > x$ ($x > 0$),
$$
p(n) e^{-tn} < \sum_{k=0}^\infty p(k) e^{-tk} = \prod_{j=1}^\infty \frac{1}{1 - e^{-tj}} = \exp\!\left(\sum_{r=1}^\infty \frac{1}{r(e^{tr} - 1)}\right) < \exp\!\left(\frac{1}{t}\sum_{r=1}^\infty \frac{1}{r^2}\right) = \exp\!\left(\frac{\pi^2}{6t}\right),
$$
and setting $t = \pi / \sqrt{6n}$ gives $1 \le p(n) < \exp(\pi \sqrt{2n/3})$. For $n = N_m = m(m+1)/2$, this yields $\log p(N_m) = O(m)$. Meanwhile, writing $h_{d_m} \in \{1, 3\}$, every factor $4r + h_{d_m}$ ($0 \le r \le d_m - 1$) satisfies $\max(1, 4r) \le 4r + h_{d_m} \le 4(r + 1)$, so
$$
4^{d_m - 1} (d_m - 1)! \le z(h(\rho_m)) = \prod_{r=0}^{d_m - 1} (4r + h_{d_m}) \le 4^{d_m} d_m!,
$$
whence $\log z(h(\rho_m)) = \frac{1}{2} m \log m + O(m)$ by Stirling's estimate with $d_m = \lceil m/2 \rceil$. By character orthogonality $\sum_{\nu \vdash N_m} \chi^\nu(h(\rho_m))^2 = z(h(\rho_m))$, averaging over the $p(N_m)$ partitions of $N_m$ gives
$$
\max_{\nu \vdash N_m} \bigl|\chi^\nu(h(\rho_m))\bigr| \ge \sqrt{\frac{z(h(\rho_m))}{p(N_m)}} = \exp\!\left(\frac{1}{4} m \log m + O(m)\right).
$$

*Part 2 (Conditional hook-wrapping reduction).* Assume `(B)` holds for every $m \ge 7$. We prove by induction on $m$ (stepping by $2$) that $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ for every $m \ge 3$ and every nontrivial $\nu \vdash N_m$. The base cases $m \in \{3, 4, 5, 6\}$ hold unconditionally by Theorem 7(1).

For the inductive step, let $m \ge 7$ and assume $g(\rho_{m-2}, \rho_{m-2}, \eta) > |\chi^\eta(h(\rho_{m-2}))|$ for every nontrivial $\eta \vdash N_{m-2}$; note also that for the two trivial partitions $\eta \in \{(N_{m-2}), (1^{N_{m-2}})\}$, we have $g(\rho_{m-2}, \rho_{m-2}, \eta) = 1 = |\chi^\eta(h(\rho_{m-2}))|$. Take any nontrivial $\nu \vdash N_m$. Taking Frobenius characteristics in `(B)` (where $\operatorname{ch}(\Lambda^\bullet(V_{2m-1})) = \sum_{r=0}^{2m-2} s_{(2m-1-r, 1^r)}$) gives
$$
g(\rho_m, \rho_m, \nu) \ge \sum_{\eta \vdash N_{m-2}} g(\rho_{m-2}, \rho_{m-2}, \eta)\, \left\langle s_\nu,\; s_\eta \sum_{r=0}^{2m-2} s_{(2m-1-r, 1^r)} \right\rangle.
$$
Because $p_{2m-1} = \sum_{r=0}^{2m-2} (-1)^r s_{(2m-1-r, 1^r)}$ and $c_{\eta, (2m-1-r, 1^r)}^\nu \ge 0$, the triangle inequality and the Murnaghan--Nakayama rule give, for every $\eta \vdash N_{m-2}$,
$$
\left\langle s_\nu,\; s_\eta \sum_{r=0}^{2m-2} s_{(2m-1-r, 1^r)} \right\rangle \ge \bigl|\langle s_\nu,\; s_\eta p_{2m-1} \rangle\bigr| = \mathbf{1}\bigl[\nu/\eta \text{ is a }(2m-1)\text{-rim hook}\bigr].
$$
Substituting this bound and using the induction hypothesis (with non-strict equality on trivial $\eta$) together with the Murnaghan--Nakayama expansion $\chi^\nu(h(\rho_m)) = \sum_{\nu/\eta \text{ a }(2m-1)\text{-rim hook}} \pm \chi^\eta(h(\rho_{m-2}))$ yields
$$
\begin{aligned}
g(\rho_m, \rho_m, \nu) &\ge \sum_{\nu/\eta \text{ a }(2m-1)\text{-rim hook}} g(\rho_{m-2}, \rho_{m-2}, \eta) \\
&\ge \sum_{\nu/\eta \text{ a }(2m-1)\text{-rim hook}} \bigl|\chi^\eta(h(\rho_{m-2}))\bigr| \ge \bigl|\chi^\nu(h(\rho_m))\bigr|.
\end{aligned}
$$
If at least one $(2m - 1)$-rim-hook removal leaves a nontrivial $\eta \vdash N_{m-2}$, the middle inequality is strict and we are done. If no $(2m - 1)$-rim hook exists in $\nu$, then $\chi^\nu(h(\rho_m)) = 0 < 1 \le g(\rho_m, \rho_m, \nu)$ by Theorem 3(1). Finally, suppose every $(2m - 1)$-rim-hook removal leaves a trivial partition $\eta \in \{(N_{m-2}), (1^{N_{m-2}})\}$. If $\nu$ contained both $(N_{m-2})$ and $(1^{N_{m-2}})$, then $\nu_1 \ge N_{m-2}$ and $\ell(\nu) \ge N_{m-2}$, forcing
$$
N_m = |\nu| \ge \nu_1 + \ell(\nu) - 1 \ge 2 N_{m-2} - 1,
$$
contradicting $2 N_{m-2} - 1 - N_m = (m - 2)(m - 1) - 1 - m(m+1)/2 = (m^2 - 7m + 2)/2 > 0$ for all $m \ge 7$. Thus at most one $(2m - 1)$-rim-hook removal occurs, giving $|\chi^\nu(h(\rho_m))| \le 1$, so $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ by Theorem 7(1). Corollary 2 yields Conjecture 9.1 for all $m \ge 3$. $\square$

**Remark (Sharpness of strictness in `(C)` on $S^{(n-1, 1)}$).** For $k \ge 1$, let $P_k := \operatorname{Ind}_{S_{k-1}}^{S_k}(1)$ be the $k$-dimensional natural permutation module of $S_k$ (so $P_1 = 1_{S_1}$ and $P_k = S^{(k)} \oplus S^{(k-1, 1)}$ for $k \ge 2$). For any partition $\mu \vdash n$ with outer hook $h_\mu = (\mu_1, 1^{\ell(\mu) - 1})$ of length $L < n$ and nonempty inner partition $\bar\mu \vdash n - L$, Frobenius reciprocity on $P_n$ yields $\langle (S^\mu)^{\otimes 2}, P_n \rangle_{S_n} = \langle S^\mu|_{S_{n-1}}, S^\mu|_{S_{n-1}} \rangle = d_{\mathrm{part}}(\mu)$, hence $g(\mu, \mu, (n-1, 1)) = d_{\mathrm{part}}(\mu) - 1$, where $d_{\mathrm{part}}(\mu)$ is the number of distinct positive part sizes of $\mu$ (and likewise $\langle (S^\alpha)^{\otimes 2}, P_k \rangle_{S_k} = d_{\mathrm{part}}(\alpha)$ for every nonempty $\alpha \vdash k$, including $k = 1$). On the right-hand side of `(C)` for $\lambda = \mu$, restricting $P_n$ to $S_{n-L} \times S_L$ splits into two orbits $(P_{n-L} \boxtimes 1_{S_L}) \oplus (1_{S_{n-L}} \boxtimes P_L)$, whose inner product with $(S^{\bar\mu})^{\otimes 2} \boxtimes (S^{h_\mu})^{\otimes 2}$ is $d_{\mathrm{part}}(\bar\mu) + d_{\mathrm{part}}(h_\mu) = d_{\mathrm{part}}(\bar\mu) + 2$ (as $L < n$ implies $\mu_1 \ge 2$ and $\ell(\mu) \ge 2$, so $h_\mu$ has $d_{\mathrm{part}}(h_\mu) = 2$), giving multiplicity $d_{\mathrm{part}}(\bar\mu) + 1$ for $S^{(n-1, 1)}$. Containment `(C)` therefore forces $d_{\mathrm{part}}(\mu) \ge d_{\mathrm{part}}(\bar\mu) + 2$. Passing from $\mu$ to $\bar\mu$ deletes row $1$ (reducing the number of distinct positive part sizes by $1$ if and only if $\mu_1 > \mu_2$) and then decrements every remaining positive part by $1$ (reducing the number of distinct positive part sizes by $1$ if and only if part size $1$ was present, i.e., $\mu'_1 > \mu'_2$, while preserving distinctness among all surviving sizes $\ge 2$). Thus $d_{\mathrm{part}}(\mu) - d_{\mathrm{part}}(\bar\mu) = \mathbf{1}[\mu_1 > \mu_2] + \mathbf{1}[\mu'_1 > \mu'_2] \le 2$, with equality if and only if $\mu_1 > \mu_2$ and $\mu'_1 > \mu'_2$, explaining why non-strict shapes such as $(2, 2)$ and $(3, 2)$ fail `(C)`.

# 4. Verification

All computational results are verified by two pure Python 3.9+ standard-library scripts in `verify/`: `verify/verify.py` (primary verifier) and `verify/stress.py` (stress and mutation suite, which imports `verify.py` to test its functions directly and shares helper routines such as `bits_to_part_int`, `chi_sn`, and `alg_quad` in targeted checks, while implementing independent from-scratch routines for $A_6$ group/polytabloid traces, brute-force Pieri/SSYT, row-length rim-hook removal, and row-length rim-hook addition, plus 19 live adversarial mutation tests). Both scripts use exclusively exact integer and rational (`fractions.Fraction`) arithmetic with zero floating-point operations in any mathematical computation, run cleanly in isolated mode (`-B -I`), and refuse execution under Python's optimization flag (`-O`, raising `RuntimeError("Verification requires assertions. Disable Python optimization (-O).")`). Every summary line is printed only after assertions on the verified mathematical conditions and exact deterministic aggregate counts succeed.

## 4.1 Replay commands, runtimes, and hardware

Unzip the archive into a fresh directory and execute:

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Both scripts were replayed from a fresh unzip on Apple M5 Max (18 CPU cores, arm64) under both Python 3.12.13 and macOS system Python 3.9.6 (`/usr/bin/python3 -B -I`), with `-O` refusal verified on both scripts (archived in `logs/`; runtimes vary by hardware):

- `verify.py`: 6.41 s (Python 3.12.13) / 10.03 s (Python 3.9.6) (single-threaded);
- `stress.py`: 31.02 s (Python 3.12.13) / 53.69 s (Python 3.9.6) (single-threaded).

Expected output lines from `verify.py`:

```text
verified Theorem 1: exact A_3 (boundary fail, 3 irreps), A_6 (7 irreps, all nontrivial pos), A_10 (24 irreps, all nontrivial pos), and m=6/3..100 parity law
verified Theorems 5 & 6: Yamanouchi fillings (m=3..20), square-case betas (75 shapes, m=3..7), and exact H(3..13)
verified Theorem 7 & Lemma 8: nontrivial hook checks (32395 direct checks m=3..57 + 14 base cases m=58..71 & step inequality); hook identity (535) & inner-Schur factorization (144)
verified Computational result 9: Conjecture 9.1 certified for all nontrivial irreps across 3 <= m <= 13 (390442 cumulative shapes with |chi|>=2, Parseval exact)
verified Computational observation 11: Hook-wrapping (B) + Sym^2/Alt^2 verified for m=3,4,5 (partitions [11, 42, 176]); strict (C) verified on 75 pairs (n=6..10)
all verification checks completed with 0 failures (exact integer/rational arithmetic, zero floats).
```

Expected output lines from `stress.py`:

```text
verified independent A_6 (360 perms) conjugacy classes & 16-dim polytabloid trace check
verified independent brute-force Pieri (m=3..5), col<=4 SSYT witnesses (m=3,4), and MN vs Maya (m=3..6)
verified Theorem 1 over Q(sqrt(-231), sqrt(-35)) across 61 A_21 classes (59 S_21 types) for ALL 408 irreps of A_21 (m=6, eps_6=-1, g(rho_6^3)=24891165)
verified independent exact g(rho_m, rho_m, nu) >= lb > |chi| on all 4 (m=7, min margin 2892648) and 48 (m=8, min margin 1875920) |chi|>=2 shapes
verified independent row-length rim-hook generator matches all 5748577 signed nonzero entries across 3 <= m <= 13 (1-to-1 bijection)
verified boundaries (m=2 fail, all 4 residues mod 4, interior/high-Durfee vanishing, non-strict (C) counterexamples, alg_quad)
verified 19/19 adversarial mutation tests caught (M1..M19, exact intended failure reasons, incl. -O refusal, Parseval, swap, decoder collision, (B), hooks, and Pieri)
all stress checks completed: 19 mutations rejected, 0 failures (exact integer/rational arithmetic, zero floats).
```

## 4.2 Summary of Parseval-checked verification ($3 \le m \le 13$)

For each $3 \le m \le 13$, `verify/verify.py` builds the exact set $\mathcal{S}_m := \{\nu \vdash N_m : \chi^\nu(h(\rho_m)) \neq 0\}$ by bottom-up Maya-diagram rim-hook addition (`generate_mn_h_rhom`) in increasing order of parts of $h(\rho_m)$, asserting character orthogonality
$$
\sum_{\nu \in \mathcal{S}_m} \bigl(\chi^\nu(h(\rho_m))\bigr)^2 = z(h(\rho_m)) = \prod_{j=1}^{d_m} (2m - 4j + 3).
$$
Because $\sum_{\nu \vdash N_m} \chi^\nu(h(\rho_m))^2 = z(h(\rho_m))$ over all partitions of $N_m$, conditional on the correctness of the individual signed character values computed by `generate_mn_h_rhom`, this exact integer equality certifies completeness: every partition $\nu \vdash N_m$ outside $\mathcal{S}_m$ has $\chi^\nu(h(\rho_m)) = 0$ (closed by Theorem 7(1)). (Because swapping signed values between two partitions preserves $\sum \chi^2$, `verify/stress.py` independently regenerates all 5,748,577 signed nonzero entries across $3 \le m \le 13$ via a separate row-length rim-hook addition algorithm with zero shared Maya-step code, verifies a strict 1-to-1 signed bijection against `verify.py`'s bitmask decoder `bits_to_part_int`, and includes live Parseval-preserving swap and decoder-collision mutations M18--M19.) Every nontrivial $\nu \in \mathcal{S}_m$ with $|\chi^\nu(h(\rho_m))| = 1$ is closed unconditionally by Theorem 7(1) (the two trivial partitions $(N_m), (1^{N_m}) \in \mathcal{S}_m$, which correspond to $1_{A_{N_m}}$, are excluded from Conjecture 9.1 and governed by Theorem 1(1)). For every $\nu \in \mathcal{S}_m$ with $|\chi^\nu(h(\rho_m))| \ge 2$ (asserted nontrivial), `certify_single_partition_ge2` certifies $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ using only three proved lower bounds:

- `s1`: one-step $s = 1$ horizontal strip count $[x^m] \prod_i (1 + x + \dots + x^{\nu_i - \nu_{i+1}})$ on $\nu$ or $\nu'$ (Theorem 3(3), $s = 1$, and Theorem 3(1));
- `hook`: the exact binomial hook lower bound $\max_k \binom{m-1}{k + b - N_k}$ of (2) (Theorem 7(2));
- `col4`: one-step $s = 2$ column-height $\le 4$ removal count on $\nu$ or $\nu'$ (Lemma 4, Theorem 3(3) at $s = 2$, and Theorem 3(1)).

The counts $\#\{\chi \neq 0\}$ for $3 \le m \le 11$ in Table 1 also agree digit-for-digit with the earlier tabulation of Bessenrodt [Bes18, Remark 4.5].

\noindent\begin{minipage}{\linewidth}
\begin{center}
\small
\begin{tabular}{@{}rlrrrrrl@{}}
\toprule
$m$ & Group & $p(N_m)$ & $\#\{\chi \neq 0\}$ & $z(h(\rho_m))$ & $\max |\chi|$ & $\#\{|\chi| \ge 2\}$ & Certified (\texttt{s1} / \texttt{hook} / \texttt{col4}) \\
\midrule
3 & $A_6$ & 11 & 5 & 5 & 1 & 0 & 0 / 0 / 0 (Thm.\ 7(1)) \\
4 & $A_{10}$ & 42 & 21 & 21 & 1 & 0 & 0 / 0 / 0 (Thm.\ 7(1)) \\
5 & $A_{15}$ & 176 & 45 & 45 & 1 & 0 & 0 / 0 / 0 (Thm.\ 7(1)) \\
6 & $A_{21}$ & 792 & 231 & 231 & 1 & 0 & 0 / 0 / 0 (Thm.\ 7(1)) \\
7 & $A_{28}$ & 3,718 & 573 & 585 & 2 & 4 & 4 / 0 / 0 \\
8 & $A_{36}$ & 17,977 & 3,321 & 3,465 & 2 & 48 & 46 / 0 / 2 \\
9 & $A_{45}$ & 89,134 & 9,321 & 9,945 & 2 & 208 & 205 / 1 / 2 \\
10 & $A_{55}$ & 451,276 & 59,091 & 65,835 & 3 & 2,168 & 2,154 / 3 / 11 \\
11 & $A_{66}$ & 2,323,520 & 183,989 & 208,845 & 4 & 7,994 & 7,974 / 6 / 14 \\
12 & $A_{78}$ & 12,132,164 & 1,252,593 & 1,514,205 & 6 & 80,594 & 80,522 / 14 / 58 \\
13 & $A_{91}$ & 64,112,359 & 4,239,387 & 5,221,125 & 7 & 299,426 & 299,286 / 16 / 124 \\
\bottomrule
\end{tabular}
\end{center}
\medskip
\noindent\emph{Table 1: Exhaustive verification of Conjecture 9.1 of [Slo26] on all nontrivial irreducible representations across $3 \le m \le 13$, covering all 390,442 cumulative partitions with $|\chi^\nu(h(\rho_m))| \ge 2$ across $3 \le m \le 13$ (including 299,426 at $m = 13$; \texttt{logs/verify.log}).}
\end{minipage}

## 4.3 What the programs check and do not check; stress and mutation suite

No external witness files are read; every table, character value, and count is recomputed from scratch at runtime. In addition to Computational result 9 and Computational observation 11, `verify/verify.py` checks:

- Theorem 1's four-case formulas directly against full exact algebraic-number character tables over $\mathbb{Q}(\sqrt{D})$ (with squarefree discriminant reduction and full row and column orthogonality) for $A_3$ ($m = 2$ boundary failure, $\varepsilon_2 = -1$, 3 irreps), $A_6$ ($m = 3$, $\varepsilon_3 = +1$, 7 irreps), and $A_{10}$ ($m = 4$, $\varepsilon_4 = +1$, 24 irreps), plus $\chi^{\rho_6}(h(\rho_6)) = -1$ and the parity formula for $3 \le m \le 100$ (note: full character-table row/column orthogonality in `verify.py` covers $m \le 4$ only, so no $m \ge 3$ with $\varepsilon_m = -1$ undergoes a full $408 \times 408$ table orthogonality check; `stress.py` instead checks Theorem 1 directly on $A_{21}$ over the support of $U^\pm$, below);
- explicit Yamanouchi tableaux $T_1, T_2$ of Theorem 5(1) ($3 \le m \le 20$), the explicit Case 3 pairs $(\beta^{(1)}, \beta^{(2)})$ of Theorem 5(2) (75 shapes across $3 \le m \le 7$), Hook-Packing values $H(3..13)$, Principal-Hook and Inner-Hook upper bounds across all nonzero-$\chi$ shapes for $3 \le m \le 9$;
- all 32,395 nontrivial hooks ($3 \le m \le 57$), the 14 base cases $58 \le m \le 71$ and exact integer step inequality $49 \cdot 483^{12} > 128 \cdot 433^{12}$ of Theorem 7(2), plus 535 exact checks of identity (2) ($3 \le m \le 7$) and 144 checks of Lemma 8 ($3 \le m \le 6$).

`verify/stress.py` imports `verify/verify.py` (sharing helpers such as `chi_sn`, `alg_quad`, and `bits_to_part_int` when directly testing `verify.py`'s outputs) while performing independent from-scratch recomputations for key primitives:

- direct enumeration of all $360$ permutations of $A_6$, partitioning into all $7$ conjugacy classes via $g x g^{-1}$, and exact $16$-dimensional polytabloid trace computation on $S^{(3, 2, 1)}$ over $\mathbb{Q}$ matching the Murnaghan--Nakayama character table;
- brute-force horizontal strip enumeration ($m = 3, 4, 5$), brute-force column-height $\le 4$ enumeration with explicit $\{1, 2, 3, 4\}$-SSYT construction ($m = 3, 4$), and full partition-by-partition Murnaghan--Nakayama (`chi_sn`) vs. Maya cross-checks ($3 \le m \le 6$);
- exact algebraic verification over $\mathbb{Q}(\sqrt{-231}, \sqrt{-35})$ (with discriminant $-231$ on $h(\rho_6) = (11, 7, 3)$ and $-315 = 3^2(-35)$ on $(9, 7, 5)$, using `verify.py`'s `chi_sn` and `alg_quad`) of all four cases of Theorem 1 (and exact complex-conjugate orthogonality $\langle U^a, U^b \rangle_{A_{21}} = \delta_{ab}$) across all $408$ irreducible characters of $A_{21}$ at $m = 6$ ($\varepsilon_6 = -1$, the smallest $m \ge 3$ with non-real $U^\pm$, confirming $g(\rho_6, \rho_6, \rho_6) = 24{,}891{,}165 \equiv 1 \pmod 4$ and $\langle (U^+)^2, U^+ \rangle + 1 = \langle (U^+)^2, U^- \rangle$), evaluated on the $61$ $A_{21}$ conjugacy classes arising from the $59$ even $S_{21}$ cycle types where $\chi^{\rho_6} \neq 0$ (which is exact over all of $A_{21}$ because $U^\pm$ vanishes outside those $61$ classes);
- independent from-scratch Murnaghan--Nakayama evaluation (direct row-length border-strip removal and addition, sharing zero MN or Maya-step code with `verify.py`) generating the candidate $|\chi| \ge 2$ shapes independently and computing exact Kronecker coefficients $g(\rho_m, \rho_m, \nu)$ for all $4$ shapes at $m = 7$ (minimum margin $g - |\chi| = 2{,}892{,}648$) and all $48$ shapes at $m = 8$ (minimum margin $g - |\chi| = 1{,}875{,}920$) with $|\chi^\nu(h(\rho_m))| \ge 2$, verifying $|\chi^\nu(h(\rho_m))| < \mathrm{lb} \le g(\rho_m, \rho_m, \nu)$ for every certified lower bound and $g(\rho_m, \rho_m, \rho_m) \equiv 1 \pmod 4$;
- independent from-scratch row-length rim-hook addition generator reproducing and matching via a strict 1-to-1 signed bijection (consuming each key once against `bits_to_part_int`) all $5{,}748{,}577$ signed nonzero values $\chi^\nu(h(\rho_m))$ across all $3 \le m \le 13$ against `verify.py`'s Maya-bitmask output;
- boundary and negative checks: $m = 2$ failure, all four residues $m \equiv 0, 1, 2, 3 \pmod 4$ ($3 \le m \le 12$), interior and high-Durfee vanishing ($3 \le m \le 6$), non-strict counterexamples $(2, 2)$ and $(3, 2)$ to `(C)`, and non-squarefree discriminants in `alg_quad`;
- 19 live adversarial mutation tests (M1--M19), each asserted to fail with its exact intended error substring: flipped $\varepsilon_m$ sign (M1), duplicated $A_6$ character row (M2), flipped split-class $\sqrt{5}$ sign producing a non-rational remainder (M3), corrupted Principal-Hook and Hook-Packing bounds (M4--M5), forged $|\chi|$ values in `certify_single_partition_ge2` (M6--M7), excluded inputs $m = 2$ and $\rho_5$ (M8--M9), inflated `schur_ones` in Lemma 8 (M10), subprocess `-O` execution on both scripts (M11--M12), dropped partition and unsigned Maya steps caught by Parseval completeness (M13--M14), non-strict $(3, 3)$ substitution in `(B)` (M15), corrupted `exact_hook_chi_table` in `verify_all_hooks` (M16), $1000\times$ inflated `count_horiz_strips` caught independently by the brute-force Pieri check (M17), a Parseval-preserving $m = 13$ signed-entry swap between $(89, 2)$, $(78, 2, 1^{11})$, and their conjugates (M18), and a colliding `bits_to_part_int` decoder transposing shapes with $\ell > \nu_1$ at $m = 11$ (M19), both caught by the strict 1-to-1 signed bijection check.

**What the code does not check.** The verification scripts do not formally check the algebraic paper proofs of Theorems 1, 5, 6, 7, Lemmas 4, 8, Corollary 2, or Proposition 10, do not verify Slonim's Theorem 3 (imported from [Slo26]), do not run a full $408 \times 408$ row/column orthogonality table check on $A_{21}$ (full $A_{N_m}$ orthogonality tables are checked for $m = 2, 3, 4$, while $m = 6$ is checked over the $61$-class support of $U^\pm$), do not compute exact Kronecker coefficients $g(\rho_m, \rho_m, \nu)$ for $m \ge 9$, and do not check Conjecture 9.1 for $m \ge 14$ outside the proved infinite families of Theorem 7.

# 5. Scope and limits

- **Paper-only proofs and peer-review status.** Theorems 1, 5, 6, Lemma 4, Lemma 8, Corollary 2, Proposition 10(2), and the analytic parts of Theorem 7 and Proposition 10(1) are proved on paper and are not formalized in a proof assistant (such as Lean 4); Theorem 7(2) and Proposition 10(1) also incorporate the finite computational checks in `verify/verify.py` (including Computational result 9 for Proposition 10(1)). All paper proofs were reviewed by independent AI referees during pre-release checking and have not been peer reviewed by human specialists.
- **Unresolved range of Conjecture 9.1.** Conjecture 9.1 of [Slo26, Section 9.2] is not proved here for all $m \ge 3$. As stated in Proposition 10(1), the cases not covered by our results lie in $m \ge 14$ on nontrivial partitions $\nu \vdash N_m$ satisfying $2 \le d(\nu) \le \lceil m/2 \rceil$, $\nu_1 \ge 5$, $\ell(\nu) \ge 5$, $\min(N_m - \nu_1, N_m - \ell(\nu)) \ge 13$, and $|\chi^\nu(h(\rho_m))| \ge 2$. Containment `(B)` in Proposition 10(2) is verified in `verify/verify.py` for $m \in \{3, 4, 5\}$ and is not proved here for $m \ge 6$.
- **Imported external result.** Theorems 5, 7, Lemma 8, Computational result 9, and Proposition 10 rely on the cyclic polytabloid submodule inequalities summarized in Theorem 3 from Slonim [Slo26, arXiv:2612.02906v2, Theorem 1.1, Main Lemma 1.2, Section 4, Lemmas 4.1--4.4, eq. (4.1)], which is itself an unrefereed preprint exposition of [OAI26].
- **Unread sources.** The published journal PDFs of [PPV16], [PP17], and [BWZ10] were not read directly; their theorem, lemma, and corollary numbers are verified verbatim in their cited arXiv versions (arXiv:1304.0738v2, arXiv:1410.7087v3, and arXiv:0809.3469v1), while [BB04] was read in the authors' open-access preprint version, [Bes18] was read in both arXiv:1704.00707v1 and doi:10.5802/alco.18, and [BK99], [FYY13], [Hom22], and [BB23] were read directly in their cited PDFs. The textbooks [JK81] and [Sag01] were not read directly and are cited as reported in [Slo26], [PPV16], and [Bes18].
- **Online prior-work search.** The dated search log \nolinkurl{PRIOR_WORK_SWEEP_2026-12-14.md} records live online API queries executed externally on 2026-12-14; those external queries are not offline-reproducible from the archive.
- **Third-party code.** None; all code in `verify/` is original, uses only the Python 3.9+ standard library, and is released under the MIT License (`LICENSE`).

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [BB04] C. Bessenrodt and C. Behns, *On the Durfee size of Kronecker products of characters of the symmetric group and its double covers*, Journal of Algebra **280** (2004), no. 1, 132--144, \nolinkurl{doi:10.1016/j.jalgebra.2004.03.028}.
- [BB23] C. Bessenrodt and C. Bowman, *Splitting Kronecker squares, 2-decomposition numbers, Catalan combinatorics, and the Saxl conjecture*, preprint (2023), \nolinkurl{arXiv:2202.03066v3}.
- [Bes18] C. Bessenrodt, *Critical classes, Kronecker products of spin characters, and the Saxl conjecture*, Algebraic Combinatorics **1** (2018), no. 3, 353--369, \nolinkurl{doi:10.5802/alco.18}, \nolinkurl{arXiv:1704.00707v1}.
- [BK99] C. Bessenrodt and A. Kleshchev, *On Kronecker products of complex representations of the symmetric and alternating groups*, Pacific Journal of Mathematics **190** (1999), no. 2, 201--223, \nolinkurl{doi:10.2140/pjm.1999.190.201}.
- [BWZ10] A. A. H. Brown, S. van Willigenburg, and M. Zabrocki, *Expressions for Catalan Kronecker products*, Pacific Journal of Mathematics **248** (2010), no. 1, 31--48, \nolinkurl{doi:10.2140/pjm.2010.248.31}, \nolinkurl{arXiv:0809.3469v1}.
- [FYY13] A. R. B. Fan, H. R. L. Yang, and R. T. Yu, *On the maximum number of $k$-hooks of partitions of $n$*, Electronic Journal of Combinatorics **20** (2013), no. 2, #P49, \nolinkurl{doi:10.37236/2991}.
- [Hom22] A. Homma, *Multiplicity-free Kronecker products of characters of the alternating groups*, PhD thesis, Leibniz Universität Hannover (2022), \nolinkurl{doi:10.15488/11891}.
- [HSTZ13] G. Heide, J. Saxl, P. H. Tiep, and A. E. Zalesski, *Conjugacy action, induced representations and the Steinberg square for simple groups of Lie type*, Proceedings of the London Mathematical Society (3) **106** (2013), no. 4, 908--930, \nolinkurl{doi:10.1112/plms/pds062}, \nolinkurl{arXiv:1209.1768v1}.
- [Ike15] C. Ikenmeyer, *The Saxl conjecture and the dominance order*, Discrete Mathematics **338** (2015), no. 11, 1970--1975, \nolinkurl{doi:10.1016/j.disc.2015.04.027}, \nolinkurl{arXiv:1410.6549v2}.
- [JK81] G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of Mathematics and its Applications, vol. 16, Addison-Wesley, Reading, MA, 1981 (reprinted Cambridge University Press, 2009), \nolinkurl{doi:10.1017/CBO9781107340732}. (Cited as reported in [Slo26, Section 9.2], [PPV16, Section 9], and [Bes18, Section 2].)
- [OAI26] OpenAI, *A Cyclic Polytabloid Proof of Saxl's Conjecture*, unrefereed preprint (September 24, 2026), released in \url{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf}.
- [PP17] I. Pak and G. Panova, *Bounds on certain classes of Kronecker and $q$-binomial coefficients*, Journal of Combinatorial Theory, Series A **147** (2017), 1--17, \nolinkurl{doi:10.1016/j.jcta.2016.10.004}, \nolinkurl{arXiv:1410.7087v3}.
- [PPV16] I. Pak, G. Panova, and E. Vallejo, *Kronecker products, characters, partitions, and the tensor square conjectures*, Advances in Mathematics **288** (2016), 702--731, \nolinkurl{doi:10.1016/j.aim.2015.11.002}, \nolinkurl{arXiv:1304.0738v2}.
- [Pul26] A. R. Pullagurla, *Universal Tensor Squares for All Alternating Groups $A_n$ ($n \ge 5$), with a Re-Verification of the Sporadic Simple Groups (computer-assisted)*, Zenodo preprint (2026), \nolinkurl{doi:10.5281/zenodo.25149199}.
- [Sag01] B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric Functions*, 2nd ed., Graduate Texts in Mathematics, vol. 203, Springer, New York, 2001, \nolinkurl{doi:10.1007/978-1-4757-6804-6}. (Cited as reported in [Slo26, Section 2].)
- [Slo26] Z. Slonim, *The Saxl conjecture*, preprint (2026), \nolinkurl{arXiv:2612.02906v2}.
