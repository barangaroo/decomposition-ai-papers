---
title: "No spectral subset of $\\mathbb{F}_{13}^3$ has $91$ elements, with Macaulay–apolarity compression for $\\mathbb{F}_p^3$ and structural restrictions at sizes $39$ and $78$"
author:
  - "Aditya Reddy Pullagurla"
  - "decomposition.ai · ORCID 0009-0005-2870-4637"
date: "6 December 2026 · Preprint, not peer reviewed"
geometry: margin=2.5cm
header-includes:
  - '\emergencystretch=3em'
---

# Abstract

We establish four results on Fuglede's spectral set conjecture in three-dimensional prime vector spaces $\mathbb{F}_p^3$, with primary focus on the smallest open odd-prime case $\mathbb{F}_{13}^3$ left after the proof of Fuglede's conjecture in $\mathbb{F}_{11}^3$ by Ferguson and Iosevich (arXiv:2610.30712v1, October 2026):

1. **Unconditional exclusion of $|E| = 91$ in $\mathbb{F}_{13}^3$ (Theorem 1).** No subset $E \subset \mathbb{F}_{13}^3$ of cardinality $91 = 7 \cdot 13$ is spectral. The proof is self-contained and proceeds in five stages: (i) unconditional $5$-blocking and degree-$7$ moment vanishing; (ii) classification of $7$-point planar subsets of $\mathbb{F}_{13}^2$ with at most $5$ directions as $\mu_3$-crosses and elimination of $13$ parallel $\mu_3$-crosses via degree-$7$ moments, yielding $6$-blocking; (iii) line-bound reduction from $6$ to $4$ and unconditional moment vanishing through degree $9$ via weighted projective incidence and Veronese incidence quadratics; (iv) unconditional exclusion of degree-$10$ moment vanishing via an exhaustive $7 \times 7$ barycentric grid check over all $14 \times 14$ affine-orbit pairs of $7$-subsets of $\mathbb{F}_{13}$ coupled with the fourth-moment identity; and (v) final elimination of nonzero degree-$10$ moment polynomials via the exact quadratic plane-profile variance spectrum, planar direction lower bounds at line bound $4$, weighted incidence ($M_E, M_A \ge 78$), fourth-moment concentration ($c_A, c_E \ge 8$), and the exact integer expander-mixing inequality on $\mathrm{PG}(2, 13)$ ($29{,}544^2 = 872{,}847{,}936 > 871{,}989{,}300 = 13 \cdot 8190^2$). As a corollary, no non-tiling spectral subset of $\mathbb{F}_{13}^3$ of any cardinality $13m$ ($2 \le m \le 12$) can have vanishing mixed moments through degree $10$, so every remaining hypothetical spectral non-tile in $\mathbb{F}_{13}^3$ has uniform-normal set lying on a nonzero plane curve of degree at most $10$ ($\operatorname{rank}_{\mathbb{F}_{13}} V_{10}(U_E) < 66$).
2. **All-prime Macaulay–apolarity catalecticant compression (Theorem 2).** For every prime $p \ge 5$ and every finite set $E \subset \mathbb{F}_p^3$ whose mixed moments vanish through degree $D \le p - 3$, nondegeneracy of the trace pairing on $\mathbb{F}_p[x_1, x_2, x_3]/I(E)$ gives the isotropy bound $h_E(r) + h_E(D - r) \le |E|$, while characteristic-$p$ apolarity ($(D + 1)! \not\equiv 0 \pmod p$) forces $\operatorname{in}(I(E))_s \subseteq \ker \mathrm{Cat}_s(F_{D+1})$ for the first non-vanishing homogeneous moment form $F_{D+1}(\xi) = \sum_{x \in E}(\xi \cdot x)^{D+1}$, compressing $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_s(F_{D+1}) \le H_E(s)$. In the central regime $|E| = p(p+1)/2$ with $D = p - 3$ and $r = (p - 3)/2$, we prove via a $3$-variable Macaulay slope-lock lemma that for every prime $p \ge 13$,
   $$\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{(p-3)/2}(F_{p-2}) \;\le\; \frac{3p - 11}{2} \;<\; \frac{p^2 - 1}{8} = \dim_{\mathbb{F}_p} \mathbb{F}_p[\xi_1, \xi_2, \xi_3]_{(p-3)/2},$$
   compressing a quadratic-size catalecticant to linear rank (exact Macaulay maximum $14 < 21$ at $p = 13$, and $p - 1$ for all primes $29 \le p \le 61$ checked).
3. **Unconditional structural restrictions on $|E| = 39$ in $\mathbb{F}_{13}^3$ (Theorem 3).** Every hypothetical spectral pair $(E, A)$ of size $39$ in $\mathbb{F}_{13}^3$ satisfies: (a) neither member lies in $3$ parallel affine planes (via a planar $(13, 3)$-arc direction lower bound of $11$ and the cyclotomic odd-dimension obstruction $[\mathbb{Q}(\zeta_{39}) : \mathbb{Q}(\zeta_{13})] = 2 \nmid 13$); (b) every projective line meets $U_E$ and $U_A$ in at most $8$ points and every affine plane meets $E$ and $A$ in at most $9$ points; (c) if any projective line meets $U_E$ in $8$ points, then up to affine equivalence $E$ is an injective graph over a single centrally symmetric $39$-point planar base $B_{39} = -B_{39}$ with vanishing planar moments through degree $6$; and (d) all mixed moments of $E$ and $A$ through degree $5$ vanish unconditionally.
4. **Unconditional degree-$7$ moment vanishing for $|E| = 78$ in $\mathbb{F}_{13}^3$ (Theorem 4).** Every hypothetical spectral pair $(E, A)$ of size $78 = 6 \cdot 13$ in $\mathbb{F}_{13}^3$ has all mixed moments through degree $7$ equal to zero.

All finite-field enumerations, exact integer checks, and linear algebra computations are verified independently with zero floating-point operations by a pure-Python standard-library verifier (`verifier_v1_py.py`, accompanied by $14$ adversarial mutation tests: $8$ mathematical boundary relaxations and $6$ JSON certificate field corruptions) and a standalone clean-room C++17 verifier (`verifier_v2_cpp.cpp`, compiled with `-O3 -Wall -Wextra -Werror`, accompanied by $10$ adversarial mutation tests). Ten core algebraic and incidence inequalities (including the all-prime Macaulay slope-$3$ integer inequalities and the complete $\mathrm{PG}(2,13)$ expander-mixing polynomial contradiction) are formalized in Core Lean 4 (`lean/Alg2Lean.lean`, Lean `v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`).

---

# 1. Introduction and prior work

Let $p$ be an odd prime. A nonempty subset $E \subset \mathbb{F}_p^d$ is *spectral* if there exists a subset $A \subset \mathbb{F}_p^d$ (a *spectrum* for $E$, with $|A| = |E|$) such that the character matrix $H_{x, a} = \zeta^{x \cdot a}$ ($\zeta = e^{2\pi i/p}$) satisfies $H H^* = |E| I$; equivalently, the characters $\{\chi_a : a \in A\}$ form an orthogonal basis of $L^2(E)$. Fuglede's conjecture [Fuglede 1974] in $\mathbb{F}_p^d$ asks whether $E$ is spectral if and only if $E$ tiles $\mathbb{F}_p^d$ by translation.

In dimension $d = 3$:

- Aten et al. (arXiv:1509.01090v1; *J. Funct. Anal.* 2017, doi:10.1016/j.jfa.2016.10.018) proved that tiling implies spectrality in $\mathbb{F}_p^3$ for every prime $p$, that spectral sets of sizes $1, p, p^2, p^3$ tile, that any non-tiling spectral subset of $\mathbb{F}_p^3$ has cardinality $mp$ with $2 \le m \le p - 1$, and that Fuglede's conjecture holds in $\mathbb{F}_3^3$.
- Fallon, Mayeli, and Villano (arXiv:1902.02936v2; *Proc. Amer. Math. Soc.*, doi:10.1090/proc/14750) proved Fuglede's conjecture in $\mathbb{F}_5^3$ and $\mathbb{F}_7^3$, and excluded $|E| = p(p-1)$ and $|E| = p(p-2)$ for every prime $p$ (Corollaries 3 and 5 in arXiv:1902.02936v2).
- Malikiosis (arXiv:2212.13592v1, Theorem 1.4; *Sampl. Theory Signal Process. Data Anal.* 22, doi:10.1007/s43670-023-00078-2) excluded all cardinalities $p^2 - p\sqrt{p} + \sqrt{p} < |E| < p^2$ for every prime $p$ via Delsarte linear programming and minimal blocking sets, which at $p = 13$ excludes $m \in \{10, 11, 12\}$ ($|E| \in \{130, 143, 156\}$).
- Ferguson and Iosevich (arXiv:2610.30712v1, October 2026) proved Fuglede's conjecture in $\mathbb{F}_2^8$ (Theorem 1.1) and in $\mathbb{F}_{11}^3$ (Theorems 1.3 and 14.1), leaving $\mathbb{F}_{13}^3$ as the smallest open odd-prime three-dimensional case.
- Pullagurla (2026, Zenodo preprint, not peer reviewed, doi:10.5281/zenodo.24829811) excluded $|E| = (p - r)p$ for all primes $p \ge 7$ with $2r^3 \le p^2$ (Theorem 1 and Corollary 4(1) exclude $m = 8$ ($r = 5$) at $p = 13$; Theorem 2, which needs $2r^3 \le p^2$, covers $m \in \{9, \dots, 12\}$), proved a computer-assisted exclusion of $|E| = 26$ ($m = 2$) in $\mathbb{F}_{13}^3$ (Theorem 6, with the explicit caveat that the $5$-to-$7$-uniform-direction subcase rests on a single C implementation and is therefore not independently verified in full), proved the conditional pair-count dichotomy ruling out $m = (p - 1)/2$ via $(p + 1) \mid 12$ and yielding $N_E - 2 c_E = p^2 - 5p - 2$ for $m = (p + 1)/2$ under $(p - 3)$-moment vanishing (Theorem 8), and proved $|U_E \cap L| \le 8$ for $|E| = 39$ in $\mathbb{F}_{13}^3$ conditional on not lying in $3$ parallel planes (Theorem 9).

**Credit to prior methods.** Our proofs build directly on the finite-field harmonic analysis and projective incidence machinery developed by Fallon–Mayeli–Villano (arXiv:1902.02936v2), Ferguson–Iosevich (arXiv:2610.30712v1), and Pullagurla (doi:10.5281/zenodo.24829811), namely: elementary line and plane bounds (arXiv:2610.30712v1, Lemma 8.2), the planar Radon projection and Vandermonde degree bound (arXiv:2610.30712v1, Lemma 8.4), weighted incidence divisibility (arXiv:2610.30712v1, Proposition 8.6), the two-central-cardinalities reduction under $(p-3)$-moment vanishing (arXiv:2610.30712v1, Proposition 13.1), the parallel-cross moment obstruction and barycentric grid uniqueness test (arXiv:2610.30712v1, cardinality-$55$ section), the unitary cyclotomic odd-dimension obstruction for $3$ parallel layers (arXiv:2610.30712v1, cardinality-$33$ section), and the fourth-moment projective incidence identity and conditional Theorems 8–9 of Pullagurla (doi:10.5281/zenodo.24829811). We reprove the fourth-moment and weighted-incidence identities in full in Section 3.1 so that every proof in this document is self-contained.

**Prior-work check.** We searched arXiv, Crossref/web, and Zenodo on 2026-12-06 for prior proofs excluding $|E| = 91$ in $\mathbb{F}_{13}^3$, for applications of Macaulay's Hilbert-function growth theorem (doi:10.1112/plms/s2-26.1.531, 1927) and characteristic-$p$ apolarity catalecticants to finite-field Fuglede moment polynomials, for unconditional $3$-layer exclusion / $K = 8$ uniqueness / degree-$5$ moments at $|E| = 39$, and for unconditional degree-$7$ moments at $|E| = 78$. In particular, arXiv:2610.30712v1 contains zero occurrences of apolarity, catalecticants, or Waring rank and leaves $\mathbb{F}_{13}^3$ open, while doi:10.5281/zenodo.24829811 leaves $|E| = 91$, the $3$-parallel-layer exclusion at $|E| = 39$, and $|E| = 78$ open. We found no earlier proof of Theorem 1, Theorem 2(1)–(3), Theorem 3(1),(3),(4), or Theorem 4; this is not a claim of priority.

**Status of cardinalities in $\mathbb{F}_{13}^3$.** Relative to the peer-reviewed/arXiv literature (arXiv:2212.13592v1, Theorem 1.4, excluding $m \in \{10, 11, 12\}$), Theorem 1 unconditionally eliminates the central cardinality $m = 7$ ($|E| = 91$). Together with the unreviewed Zenodo preprint Pullagurla (doi:10.5281/zenodo.24829811), which excludes $m \in \{8, 9, 10, 11, 12\}$ by hand proof (Theorem 1 with Corollary 4(1), and Theorem 2) and excludes $m = 2$ ($|E| = 26$) by a computer-assisted proof partly resting on a single C implementation (Theorem 6), the remaining open cardinalities in $\mathbb{F}_{13}^3$ are $m \in \{3, 4, 5, 6\}$ ($|E| \in \{39, 52, 65, 78\}$), or $m \in \{2, 3, 4, 5, 6\}$ if restricting to fully dual-verified exclusions.

---

# 2. Notation and main statements

Throughout, let $p \ge 5$ be a prime, let $\mathbb{P} = \mathrm{PG}(2, p)$ be the projective plane of $q := p^2 + p + 1$ one-dimensional subspaces of $\mathbb{F}_p^3$, and fix a nonzero representative for each $\xi \in \mathbb{P}$. For a nonempty subset $E \subset \mathbb{F}_p^3$ of size $|E| = mp$ ($2 \le m \le p - 1$):

- For each normal $\xi \in \mathbb{P}$ and $t \in \mathbb{F}_p$, write $n_{\xi, t}(E) := |\{x \in E : \xi \cdot x = t\}|$ and $V_\xi(E) := \sum_{t \in \mathbb{F}_p} (n_{\xi, t}(E) - m)^2$, with $V_{\mathrm{full}} := m(p - m)p$.
- Let $U_E := \{\xi \in \mathbb{P} : V_\xi(E) = 0\}$ be the set of *uniform* (equidistributed) normals, $\mathcal{E}_E := \mathbb{P} \setminus U_E$ its complement with $M_E := |\mathcal{E}_E|$ and $N_E := |U_E| = q - M_E$, and $C_E := \{\xi \in \mathcal{E}_E : n_{\xi, t}(E) \in \{0, p\} \text{ for all } t \in \mathbb{F}_p\}$ the set of *concentrated* ($m$-parallel-plane) normals with $c_E := |C_E|$.
- Let $D(E) := \{[x_1 - x_2] \in \mathbb{P} : x_1, x_2 \in E,\, x_1 \neq x_2\}$ be the projective direction set of $E$. For a spectral pair $(E, A)$, orthogonality of characters implies $D(A) \subseteq U_E$ and $D(E) \subseteq U_A$.
- For $0 \le d \le p - 1$, define the homogeneous degree-$d$ radial moment polynomial
  $$F_d^E(\xi) := \sum_{x \in E} (\xi \cdot x)^d \in \mathbb{F}_p[\xi_1, \xi_2, \xi_3]_d.$$
  For $1 \le d \le p - 2$, uniformity gives $F_d^E(\xi) = m \sum_{t \in \mathbb{F}_p} t^d = 0$ for every $\xi \in U_E$, so $F_d^E$ vanishes identically on $U_E$ (equivalently, $F_d^E \in I(U_E)_d = \ker V_d(U_E)$, where $V_d(U_E)$ is the degree-$d$ Veronese evaluation matrix on $U_E$). Because $d! \not\equiv 0 \pmod p$ for $0 \le d \le p - 1$, $F_d^E \equiv 0$ if and only if all mixed moments $\sum_{x \in E} x^\alpha = 0$ in $\mathbb{F}_p$ for $|\alpha| = d$.

**Theorem 1 (Unconditional non-spectrality of cardinality $91$ in $\mathbb{F}_{13}^3$, computer-assisted).**
There is no spectral subset $E \subset \mathbb{F}_{13}^3$ of cardinality $|E| = 91$.

**Corollary 1.1 (Unconditional failure of degree-$10$ moment vanishing in $\mathbb{F}_{13}^3$).**
Let $E \subset \mathbb{F}_{13}^3$ be any spectral subset of cardinality $13m$ with $2 \le m \le 12$. Then the mixed moments of $E$ through degree $10$ cannot all vanish in $\mathbb{F}_{13}$; in particular, $\operatorname{rank}_{\mathbb{F}_{13}} V_{10}(U_E) < \binom{12}{2} = 66$, so $U_E$ (and hence $D(A)$ for every spectrum $A$ of $E$) is contained in the zero set of a nonzero homogeneous ternary polynomial of degree at most $10$ over $\mathbb{F}_{13}$.

For any finite set $E \subset \mathbb{F}_p^3$, let $I(E) \subset \mathbb{F}_p[x_1, x_2, x_3]$ be its vanishing ideal, let $W_j := \operatorname{ev}_E(\mathbb{F}_p[x_1, x_2, x_3]_{\le j}) \subseteq \mathbb{F}_p^E$ be the degree-$\le j$ evaluation subspace, let $h_E(j) := \dim_{\mathbb{F}_p} W_j$ be the affine Hilbert function, and let $H_E(j) := h_E(j) - h_E(j - 1) = \dim_{\mathbb{F}_p} (\mathbb{F}_p[x_1, x_2, x_3] / \operatorname{in}(I(E)))_j$ be the graded Hilbert function of the associated graded algebra (with $h_E(-1) := 0$). For a homogeneous polynomial $F \in \mathbb{F}_p[\xi_1, \xi_2, \xi_3]_d$ ($1 \le d \le p - 1$) and $0 \le s \le d$, let $\mathrm{Cat}_s(F) : \mathbb{F}_p[\partial_1, \partial_2, \partial_3]_s \to \mathbb{F}_p[\xi_1, \xi_2, \xi_3]_{d - s}$ denote the degree-$s$ apolarity catalecticant map $Q \mapsto Q(\partial) F$. For integers $r \ge 0$ and $S \ge 1$, let $M_{\mathrm{Mac}}(r, S)$ be the maximum value of $H(r)$ over all standard graded $3$-variable $O$-sequences $(H(0), \dots, H(r))$ satisfying Macaulay's growth bound $H(j+1) \le H(j)^{\langle j \rangle}$ and $\sum_{j=0}^r H(j) \le S$.

**Theorem 2 (All-prime Macaulay–apolarity catalecticant compression).**
Let $p \ge 5$ be a prime and let $E \subset \mathbb{F}_p^3$ be a nonempty finite set whose mixed moments vanish through degree $D$ ($0 \le D \le p - 3$): $\sum_{x \in E} x^\alpha = 0$ in $\mathbb{F}_p$ for all $0 \le |\alpha| \le D$. Then:

1. *(Trace isotropy.)* For every $0 \le r \le D$, $h_E(r) + h_E(D - r) \le |E|$; in particular, $h_E(\lfloor D/2 \rfloor) \le \lfloor |E|/2 \rfloor$.
2. *(Characteristic-$p$ apolarity compression.)* For every $0 \le s \le D + 1$, the degree-$s$ component of the initial ideal satisfies $\operatorname{in}(I(E))_s \subseteq \ker \mathrm{Cat}_s(F_{D+1}^E)$, whence
   $$\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_s(F_{D+1}^E) \;\le\; H_E(s), \qquad \operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{\lfloor D/2 \rfloor}(F_{D+1}^E) \;\le\; M_{\mathrm{Mac}}\!\left(\lfloor D/2 \rfloor,\, \left\lfloor \frac{|E|}{2} \right\rfloor\right).$$
   Moreover, when $D = p - 3$, the $4$-variable homogenized form $\widetilde{F}_{p-1}^E(\xi_0, \xi) := \sum_{x \in E}(\xi_0 + x \cdot \xi)^{p-1} = -\xi_0 F_{p-2}^E(\xi) + F_{p-1}^E(\xi)$ satisfies $I(E)_{\le s}^{\mathrm{hom}} \subseteq \ker \mathrm{Cat}_s(\widetilde{F}_{p-1}^E)$ and $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_s(\widetilde{F}_{p-1}^E) \le h_E(s)$ for all $0 \le s \le p - 1$.
3. *(All-prime quadratic-to-linear collapse in the central regime.)* For every prime $p \ge 13$, if $|E| = p(p + 1)/2$ and $D = p - 3$ (with $r = (p - 3)/2$), then
   $$\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{(p-3)/2}(F_{p-2}^E) \;\le\; H_E\!\left(\frac{p - 3}{2}\right) \;\le\; \frac{3p - 11}{2} \;<\; \frac{p^2 - 1}{8} = \binom{(p + 1)/2}{2},$$
   with codimension at least $\frac{(p - 6)^2 + 7}{8} > 0$.
4. *(Unconditional all-prime Veronese–apolarity dichotomy; extending Pullagurla, doi:10.5281/zenodo.24829811, Theorem 8.)* For every prime $p \ge 7$ with $p \neq 11$ and every spectral pair $(E, A)$ in $\mathbb{F}_p^3$ of size $mp$ ($2 \le m \le p - 1$): either $\operatorname{rank}_{\mathbb{F}_p} V_{p-3}(U_E) < \binom{p-1}{2}$ (so $U_E$ and $D(A)$ lie on a nonzero plane curve of degree at most $p - 3$), or $m = (p + 1)/2$ uniquely with $N_E - 2 c_E = p^2 - 5p - 2$ (Pullagurla, doi:10.5281/zenodo.24829811, Theorem 8) and $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{(p-3)/2}(F_{p-2}^E) \le M_{\mathrm{Mac}}((p-3)/2, \lfloor p(p+1)/4 \rfloor) \le (3p - 11)/2$ (for $p \ge 13$). At $p = 13$, Theorem 1 eliminates the second branch completely.

**Theorem 3 (Unconditional structural restrictions on cardinality $39$ in $\mathbb{F}_{13}^3$, computer-assisted).**
Let $(E, A)$ be a spectral pair in $\mathbb{F}_{13}^3$ of cardinality $|E| = |A| = 39$. Then:

1. Neither $E$ nor $A$ is contained in $3$ parallel affine planes.
2. Every projective line $L \subset \mathrm{PG}(2, 13)$ satisfies $|U_E \cap L| \le 8$ and $|U_A \cap L| \le 8$ (upgrading the conditional bound of Pullagurla, doi:10.5281/zenodo.24829811, Theorem 9, via part (1)), and every affine plane meets $E$ and $A$ in at most $9$ points.
3. If $|U_E \cap L| = 8$ for some projective line $L$, then up to an affine transformation of $\mathbb{F}_{13}^3$, $E$ projects injectively onto a single centrally symmetric $39$-point planar base $B_{39} = -B_{39} \subset \mathbb{F}_{13}^2$ (unique up to $\mathrm{AGL}(2, 13)$) whose planar mixed moments vanish through degree $6$.
4. All mixed moments of $E$ and $A$ through degree $5$ vanish in $\mathbb{F}_{13}$.

**Theorem 4 (Unconditional degree-$7$ moment vanishing for cardinality $78$ in $\mathbb{F}_{13}^3$, computer-assisted).**
Let $(E, A)$ be a spectral pair in $\mathbb{F}_{13}^3$ of cardinality $|E| = |A| = 78$. Then all mixed moments of $E$ and $A$ through degree $7$ vanish in $\mathbb{F}_{13}$.

---

# 3. Proofs

## 3.1. Self-contained projective incidence, fourth-moment, and expander-mixing identities

Let $p \ge 5$ be prime and let $(E, A)$ be a spectral pair in $\mathbb{F}_p^3$ with $|E| = |A| = mp$ ($2 \le m \le p - 1$).

**Lemma 3.1 (Elementary bounds; `arXiv:2610.30712v1`, Lemma 8.2).**

1. Neither $U_E$ nor $U_A$ contains a complete projective line of $\mathbb{P}$; consequently every affine plane meets $E$ and $A$ in at most $p$ points.
2. Every affine line meets $E$ and $A$ in at most $\min(m, p - m)$ points.

*Proof.* (1) If an affine line $\ell$ meets $E$ in $a$ points, the $p + 1$ planes through $\ell$ sum to $mp + pa$; all $p + 1$ being uniform gives $mp + pa = (p + 1)m$, so $pa = m$, impossible for $1 \le m \le p - 1$. A plane with $\ge p + 1$ points of $A$ determines all $p + 1$ parallel directions by pigeonhole, putting a full line inside $D(A) \subseteq U_E$, impossible. (2) For any line $\ell$ of direction $v$, pigeonhole on $x \mapsto v \cdot x$ over $A$ ($|A| = mp > p$) gives a uniform normal $u \in U_E \cap v^\perp$, so $a \le m$, and the remaining $p$ planes have size $\le p$, giving $mp + pa \le m + p^2$, hence $a \le p - m$. $\square$

Let $N$ be the $q \times q$ symmetric point-line incidence matrix of $\mathbb{P}$ defined by $N_{\xi, v} = 1$ if $\xi \cdot v = 0$ and $0$ otherwise. Then $N \mathbf{1} = (p + 1)\mathbf{1}$ and $N^2 = p I + J$, where $J = \mathbf{1}\mathbf{1}^T$. For each $v \in \mathbb{P}$, let $w_A(v) := |\{(a_1, a_2) \in A^2 : a_1 \neq a_2,\, [a_1 - a_2] = v\}|$, so $S_w := \sum_{v \in \mathbb{P}} w_A(v) = mp(mp - 1)$ and $w_A(v) = 0$ for all $v \in \mathcal{E}_E$ (since $D(A) \subseteq U_E$). Write $s_A(\xi) := |\xi^\perp \cap \mathcal{E}_E| = (p + 1) - |\xi^\perp \cap U_E|$.

**Lemma 3.2 (Weighted-incidence, fourth-moment, and $\mathrm{PG}(2, p)$ expander-mixing identities).**

1. $\sum_{\xi \in \mathcal{E}_A} V_\xi(A) = mp(p^2 - m)$, and $\sum_{\xi \in \mathcal{E}_A} s_A(\xi) V_\xi(A) = M_E V_{\mathrm{full}}$.
2. $\sum_{\xi \in \mathcal{E}_A} V_\xi(A)^2 = p \sum_{v \in U_E} w_A(v)^2 + m^2 p^2 (p - 1)(p - m^2) \ge p \frac{S_w^2}{N_E} + m^2 p^2 (p - 1)(p - m^2)$.
3. Let $e := \mathbf{1}_{\mathcal{E}_A}^T N \mathbf{1}_{\mathcal{E}_E} = \sum_{\xi \in \mathcal{E}_A} s_A(\xi) = \sum_{\eta \in \mathcal{E}_E} s_E(\eta)$. Then
   $$\bigl((p + 1) M_A M_E - q e\bigr)^2 \;\le\; p \, M_A (q - M_A) \, M_E (q - M_E).$$

*Proof.* (1) Counting ordered distinct pairs in $A$ with $\xi \cdot a_1 = \xi \cdot a_2$ gives $(N w_A)_\xi = \sum_t n_{\xi, t}(A)(n_{\xi, t}(A) - 1) = V_\xi(A) + m(m - 1)p$. Summing over $\xi \in \mathbb{P}$ gives $\sum_{\xi \in \mathcal{E}_A} V_\xi(A) = (p + 1)S_w - q m(m - 1)p = mp(p^2 - m)$. Applying $N$ to $N w_A = v_A + m(m - 1)p\mathbf{1}$ and using $N^2 = p I + J$ gives $(N v_A)_v = p w_A(v) + V_{\mathrm{full}}$. Summing over $v \in \mathcal{E}_E$ (where $w_A(v) = 0$) gives $M_E V_{\mathrm{full}} = \sum_{v \in \mathcal{E}_E} \sum_{\xi \in v^\perp \cap \mathcal{E}_A} V_\xi(A) = \sum_{\xi \in \mathcal{E}_A} s_A(\xi) V_\xi(A)$.

(2) Putting $c := m(m - 1)p$, $\sum_{\xi \in \mathcal{E}_A} V_\xi(A)^2 = \langle N w_A - c\mathbf{1}, N w_A - c\mathbf{1} \rangle = p \sum_{v \in U_E} w_A(v)^2 + S_w^2 - 2c(p + 1)S_w + q c^2$. Direct expansion gives $S_w^2 - 2c(p + 1)S_w + q c^2 = m^2 p^2 (p - 1)(p - m^2)$. Cauchy–Schwarz over $U_E$ gives $\sum_{v \in U_E} w_A(v)^2 \ge S_w^2 / N_E$.

(3) Write $x = \mathbf{1}_{\mathcal{E}_A} = \frac{M_A}{q}\mathbf{1} + x_0$ and $y = \mathbf{1}_{\mathcal{E}_E} = \frac{M_E}{q}\mathbf{1} + y_0$ with $x_0 \perp \mathbf{1}$ and $y_0 \perp \mathbf{1}$. Then $\|x_0\|^2 = M_A(q - M_A)/q$, $\|y_0\|^2 = M_E(q - M_E)/q$, $e = x^T N y = \frac{(p+1)M_A M_E}{q} + \langle N x_0, y_0 \rangle$, and $\|N x_0\|^2 = x_0^T (pI + J) x_0 = p \|x_0\|^2$. Cauchy–Schwarz yields $(e - \frac{(p+1)M_A M_E}{q})^2 \le p \|x_0\|^2 \|y_0\|^2$; multiplying by $q^2$ gives (3). $\square$

**Lemma 3.3 (Veronese incidence quadratic; cf. arXiv:2610.30712v1, Lemma 8.5).**
Let $U \subseteq \mathbb{P}$ have size $N = |U|$ and meet every projective line $L$ in $b \le n_L \le K$ points. If a nonzero homogeneous polynomial $F \in \mathbb{F}_p[\xi_1, \xi_2, \xi_3]_D$ ($b \le D < K$) vanishes on $U$ and has $k \le D$ distinct $\mathbb{F}_p$-rational linear factors, then
$$N^2 - \bigl((p + 1)(b + D) - p\bigr) N + q b D \;=\; \sum_{L \subset \mathbb{P}} (n_L - b)(n_L - D) \;\le\; k (K - b)(K - D) \;\le\; D (K - b)(K - D).$$

*Proof.* Every projective point lies on $p + 1$ lines and every pair of distinct points on $1$ line, so $\sum_L n_L = (p + 1)N$ and $\sum_L n_L^2 = N^2 + pN$. Expanding $\sum_L (n_L - b)(n_L - D)$ gives the left-hand side. On every nonfactor line of $F$, Bézout's theorem gives $n_L \le D$, so $(n_L - b)(n_L - D) \le 0$; on each of the $k \le D$ factor lines, $(n_L - b)(n_L - D) \le (K - b)(K - D)$. $\square$

**Lemma 3.4 (Planar direction bounds in $\mathbb{F}_{13}^2$, computational).**
Over $\mathbb{F}_{13}^2$, every noncollinear subset $S$ with $|S| = s$ and at most $c_{\max}$ collinear points determines strictly more than $d_{\lim}$ directions for each of the following $8$ parameter triples $(s, d_{\lim}, c_{\max})$:

| Tag | $s$ | $d_{\lim}$ | $c_{\max}$ | Masks checked | Exhaustive DFS nodes (V1 = V2) | Solutions |
|---|---:|---:|---:|---:|---:|---:|
| `m91_s6_d4_c5` | 6 | 4 | 5 | 11 | 47 | 0 |
| `m91_s8_d5_c6` | 8 | 5 | 6 | 55 | 461 | 0 |
| `m91_s11_d9_c4` | 11 | 9 | 4 | 462 | 944,088 | 0 |
| `m91_s13_d10_c4` | 13 | 10 | 4 | 330 | 5,092,859 | 0 |
| `m39_s7_d5_c3` | 7 | 5 | 3 | 55 | 516 | 0 |
| `m39_s10_d8_c3` | 10 | 8 | 3 | 462 | 119,215 | 0 |
| `m39_s13_d10_c3` | 13 | 10 | 3 | 330 | 3,335,959 | 0 |
| `m78_s10_d7_c6` | 10 | 7 | 6 | 330 | 22,367 | 0 |

*Proof.* Any noncollinear subset $S \subset \mathbb{F}_{13}^2$ contains a noncollinear triple, which an affine transformation maps to $T = \{(0,0), (1,0), (0,1)\}$, fixing the three directions $\{0, 12, \infty\} \subset \mathrm{PG}(1, 13)$. Every set of at most $d_{\lim}$ directions containing $D(S)$ is contained in a $d_{\lim}$-subset obtained by adjoining $d_{\lim} - 3$ directions from $\{1, \dots, 11\}$ ($\binom{11}{d_{\lim}-3}$ masks). For each mask, both independent verifiers (`verifier_v1_py.py` and `verifier_v2_cpp.cpp`) exhaustively search all cliques of size $s - 3$ among compatible points subject to the incremental collinearity cap $c_{\max}$, finding $0$ solutions in every case with identical visited node counts. $\square$

---

## 3.2. Proof of Theorem 1 (Unconditional non-spectrality of $|E| = 91$ in $\mathbb{F}_{13}^3$)

Suppose for contradiction that $(E, A)$ is a spectral pair in $\mathbb{F}_{13}^3$ with $|E| = |A| = 91 = 7 \cdot 13$. Here $p = 13$, $q = 183$, $m = 7$, $V_{\mathrm{full}} = 7 \cdot 6 \cdot 13 = 546$, $\sum_{\xi \in \mathcal{E}_A} V_\xi(A) = 91 \cdot 162 = 14{,}742 = 27 \cdot 546$, $S_w = 91 \cdot 90 = 8{,}190$, $p S_w^2 = 871{,}989{,}300$, and $-m^2 p^2 (p - 1)(p - m^2) = 49 \cdot 169 \cdot 12 \cdot 36 = 3{,}577{,}392$. By Lemma 3.1, every plane meets $E$ and $A$ in $\le 13$ points, every affine line in $\le 6$ points, and every projective line meets $U_E$ and $U_A$ in $\le 13$ points.

### Step 1.1: Unconditional $5$-blocking and degree-$7$ moment vanishing

In every parallel family of $13$ affine planes, some plane meets $A$ in $\ge 7$ points. Because every line meets $A$ in $\le 6$ points, this slice is noncollinear: either it contains a $6$-point line plus an external point (determining $\ge 6 + 1 = 7 \ge 5$ directions), or its maximum collinearity is $\le 5$, in which case any noncollinear $6$-point subset determines $\ge 5$ directions by Lemma 3.4 (`m91_s6_d4_c5`). Hence $|U_E \cap L| \ge |D(A) \cap L| \ge 5$ on every projective line $L$, and symmetrically $|U_A \cap L| \ge 5$.

If $F_d^E \neq 0$ for some $1 \le d \le 7$, multiplying by a linear form power yields a nonzero degree-$7$ form vanishing on $U_E$. Lemma 3.3 with $b = 5, D = 7, K = 13$ gives
$$N_E^2 - 155 N_E + 6405 \;\le\; 7(13 - 5)(13 - 7) = 336.$$
For every integer $N$, $4(N^2 - 155 N + 6405) = (2N - 155)^2 + 1595 \ge 1 + 1595 = 1596 = 4 \cdot 399$, so $N_E^2 - 155 N_E + 6405 \ge 399 > 336$ (formally proved in `Alg2Lean.veronese_deg7_m91`), a contradiction. Since $d! \not\equiv 0 \pmod{13}$ for $1 \le d \le 7$, all mixed moments of $E$ and $A$ through degree $7$ vanish.

### Step 1.2: Elimination of $13$ parallel $\mu_3$-crosses and unconditional $6$-blocking

Suppose for contradiction that some projective line $L_0$ satisfies $|D(A) \cap L_0| = 5$. By Lemma 3.4 (`m91_s8_d5_c6`), every $8$-point planar set with line bound $\le 6$ determines $\ge 6$ directions, so every affine plane parallel to $L_0$ meets $A$ in at most $7$ points. Since $|A| = 91 = 13 \cdot 7$, all $13$ parallel planes meet $A$ in exactly $7$ noncollinear points whose directions lie in the same $5$-element set $S_5 = D(A) \cap L_0 \subset \mathrm{PG}(1, 13)$.

Exhaustive search over all normalized $7$-point sets containing $T$ with $|D| \le 5$ (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`, `generate_certs.py`) finds exactly $9$ such sets, every one having directional line-size multiset $((4, 1, 1, 1)^2, (2, 2, 2, 1)^3)$: a center plus $3$ points on each of two $4$-point axes. Applying a single linear map in $\mathrm{GL}(2, 13)$ (which acts $3$-transitively on $\mathrm{PG}(1, 13)$) sends the two $4$-point axes of one slice to directions $0$ and $\infty$ and one cross-direction to $-1 = 12$. Because the $3 \times 3$ cross-slopes $-y_j / x_i$ take only $3$ values in $\mathbb{F}_{13}^\times$, the arm coordinates $\{x_i\}$ and $\{y_j\}$ must be cosets of the unique order-$3$ subgroup $\mu_3 = \{1, 3, 9\} \subset \mathbb{F}_{13}^\times$, fixing $S_5 = \{0, 4, 10, 12, \infty\}$. Exhaustive enumeration of all $7$-point sets containing $(0, 0)$ with all directions in $S_5$ (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`) yields $4{,}648$ sets in total, of which exactly $28$ have maximum collinearity $\le 6$; every one of the $28$ has the same $4$-point axis pair $(0, \infty)$ and exact arm-cube equality $r_x^3 = r_y^3 = R \in (\mathbb{F}_{13}^\times)^3 = \mu_4 = \{1, 5, 8, 12\}$.

Therefore, in a single global coordinate system $(x, y, s) \in \mathbb{F}_{13}^3$, every slice $s \in \mathbb{F}_{13}$ of $A$ has the form
$$A_s = (c_s, d_s) + \bigl(\{(0, 0)\} \cup \{(r_s \omega, 0) : \omega \in \mu_3\} \cup \{(0, t_s \omega) : \omega \in \mu_3\}\bigr), \qquad r_s^3 = t_s^3 = R_s \in \mu_4.$$
Because $\sum_{\omega \in \mu_3} \omega^k$ equals $3$ if $3 \mid k$ and $0$ otherwise, the exact $(a, b)$-moment of slice $A_s$ for $a + b \le 7$ is
$$S_{a, b}(c_s, d_s, R_s) = 7 c_s^a d_s^b + 3 \left[\binom{a}{3} c_s^{a-3} d_s^b + \binom{b}{3} c_s^a d_s^{b-3}\right] R_s + 3 \left[\binom{a}{6} c_s^{a-6} d_s^b + \binom{b}{6} c_s^a d_s^{b-6}\right] R_s^2.$$
For any function $h : \mathbb{F}_{13} \to \mathbb{F}_{13}$, the conditions $\sum_s s^j h(s) = 0$ for $0 \le j \le k$ are equivalent to $\deg(h \bmod (s^{13} - s)) \le 11 - k$. From $S_{1,0} = 7c$ ($j \le 6$) we get $\deg c \le 5$, so $2 \deg c \le 10 < 13$ has no wrap-around modulo $s^{13} - s$; then $S_{2,0} = 7c^2$ ($j \le 5$) gives $\deg(c^2) \le 6$, forcing $\deg c \le 3$, and symmetrically $\deg d \le 3$. Applying an affine shear $(x, y, s) \mapsto (x - \alpha_1 s - \alpha_0,\, y - \beta_1 s - \beta_0,\, s)$ preserves the slices and their $R_s$ values while setting $c(s) = c_3 s^3 + c_2 s^2$ and $d(s) = d_3 s^3 + d_2 s^2$.

Using the $R_s$-cancelling linear combinations of $S_{a,b}$ through degree $7$ — namely $S_{0,2}, S_{1,1}$ ($\deg \le 6$), $S_{2,1}, S_{1,2}, S_{3,0} - S_{0,3}$ ($\deg \le 7$), $S_{2,2}, S_{4,0} - 4 S_{1,3}, S_{0,4} - 4 S_{3,1}$ ($\deg \le 8$), $3 S_{5,0} - 4 S_{2,3}, 3 S_{0,5} - 4 S_{3,2}, S_{4,1} - S_{1,4}$ ($\deg \le 9$), and $3 S_{5,1} - S_{2,4}, 3 S_{1,5} - S_{4,2}, S_{4,2} - 3 S_{1,5}, S_{2,4} - 3 S_{5,1}$ ($\deg \le 10$) — exhaustive evaluation over all $13^4 = 28{,}561$ tuples $(c_3, c_2, d_3, d_2) \in \mathbb{F}_{13}^4$ (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`) leaves the unique solution $(0, 0, 0, 0)$. Hence $c(s) \equiv d(s) \equiv 0$.

With $c_s = d_s = 0$, the moments $S_{6,0} = 3 R_s^2$ ($j = 0$) and $S_{3,0} = 3 R_s$ ($j = 0$) give $\sum_{s \in \mathbb{F}_{13}} R_s^2 = 0$ and $\sum_{s \in \mathbb{F}_{13}} R_s = 0$ in $\mathbb{F}_{13}$. Since $R_s \in \mu_4$, we have $R_s^2 \in \{+1, -1\}$. If $k \in \{0, \dots, 13\}$ slices satisfy $R_s^2 = +1$, then $0 \equiv \sum_s R_s^2 = 2k - 13 \pmod{13}$, forcing $k \in \{0, 13\}$ (`Alg2Lean.pm1_sum_mod13_constant`), so $R_s^2 \equiv r_0^2$ is constant. Hence $R_s \in \{+r_0, -r_0\}$ takes at most two opposite values; applying the same identity to $\sum_s R_s = 0$ forces $R_s$ constant across all $13$ slices. Then all $13$ centered slices are identical, so $A$ contains seven full $13$-point vertical lines, contradicting the line bound $\le 6$.

Consequently, $|U_E \cap L| \ge |D(A) \cap L| \ge 6$ and symmetrically $|U_A \cap L| \ge 6$ for every projective line $L \subset \mathrm{PG}(2, 13)$.

### Step 1.3: Line-bound reduction ($a \le 4$) and unconditional moment vanishing through degree $9$

For any affine line $\ell$ containing $a = |E \cap \ell|$ points, at least $6$ of the $14$ planes through $\ell$ are uniform ($7$ points) and the remaining $\le 8$ have at most $13$ points, so
$$91 + 13a \;\le\; 6 \cdot 7 + 8 \cdot 13 = 146 \implies 13a \le 55 \implies a \le 4.$$
By symmetry, every affine line meets $E$ and $A$ in at most $4$ points.

- **Degree $8$:** If $F_8^E \neq 0$, Lemma 3.3 with $b = 6, D = 8, K = 13$ gives $N_E^2 - 183 N_E + 8784 \le 8(13 - 6)(13 - 8) = 280$. Yet $4(N^2 - 183 N + 8784) = (2N - 183)^2 + 1647 \ge 1648 = 4 \cdot 412$, so $412 \le 280$ (`Alg2Lean.veronese_deg8_m91`), a contradiction. Hence $F_8^E = F_8^A \equiv 0$.
- **Degree $9$:** Suppose $F_9^E \neq 0$, with $k \le 9$ rational line factors. On every nonfactor line $\xi^\perp$, $|\xi^\perp \cap U_E| \le 9$, so $s_A(\xi) = 14 - |\xi^\perp \cap U_E| \ge 5$. On each of the $k \le 9$ factor lines, $s_A(\xi) \ge 1$ (Lemma 3.1(1)) and $V_\xi(A) \le V_{\mathrm{full}} = 546$. By Lemma 3.2(1),
  $$546 M_E = \sum_{\xi \in \mathcal{E}_A} s_A(\xi) V_\xi(A) \;\ge\; 5 \cdot 14{,}742 - 9(5 - 1) \cdot 546 = (135 - 36) \cdot 546 = 99 \cdot 546,$$
  forcing $M_E \ge 99$ and hence $N_E = 183 - M_E \le 84$. Substituting $N_E \le 84$ into Lemma 3.3 for $b = 6, D = 9, K = 13$ gives
  $$390 \;\le\; 390 + (84 - N_E)(113 - N_E) = N_E^2 - 197 N_E + 9882 \;\le\; 9(13 - 6)(13 - 9) = 252$$
  (`Alg2Lean.veronese_deg9_m91`), a contradiction. Hence $F_9^E = F_9^A \equiv 0$, so all mixed moments of $E$ and $A$ through degree $9$ vanish unconditionally.

### Step 1.4: Unconditional exclusion of degree-$10$ moment vanishing ($F_{10}^E \neq 0$ and $F_{10}^A \neq 0$)

Suppose for contradiction that $F_{10}^E \equiv 0$, so all mixed moments of $E$ through degree $10$ vanish.

First we prove $c_E \le 1$. Suppose $E$ lies in $7$ parallel planes in two distinct normal directions. Projecting onto these two coordinates yields integer weights $f(s, t) \in \{0, 1, 2, 3, 4\}$ (by the line bound $a \le 4$) on a $7 \times 7$ grid $S \times T \subset \mathbb{F}_{13}^2$, with every row and column summing to $13$. The $46$ monomials $s^i t^j$ ($0 \le i, j \le 6$, $i + j \le 10$) are linearly independent on $S \times T$ and their orthogonal complement in $\mathbb{F}_{13}^{49}$ is the $3$-dimensional space $f(s, t) \equiv w_S(s) w_T(t)(a s + b t + c_0) \pmod{13}$, where $w_S(s) = (\prod_{s' \in S \setminus \{s\}} (s - s'))^{-1}$ and $w_T(t) = (\prod_{t' \in T \setminus \{t\}} (t - t'))^{-1}$. There are exactly $14$ affine orbits of $7$-subsets of $\mathbb{F}_{13}$. Exhaustive evaluation across all $14 \times 14 = 196$ ordered orbit pairs and all $13^3 - 1 = 2{,}196$ nonzero triples $(a, b, c_0) \in \mathbb{F}_{13}^3$ ($430{,}416$ total grids checked in `verifier_v1_py.py` and `verifier_v2_cpp.cpp`) yields $0$ grids with entries in $\{0, 1, 2, 3, 4\}$ and all row and column sums equal to $13$. Hence $c_E \le 1$.

Next, because moments of $E$ vanish through degree $10$, every plane profile satisfies $n_t \equiv a_\xi t + b_\xi \pmod{13}$ (`arXiv:2610.30712v1`, Proposition 13.1), giving only three profile types: uniform $U$ ($(7^{13})$, $V = 0$, $273$ pairs), concentrated $C$ ($(13^7, 0^6)$, $V = 546$, $546$ pairs), and ramp $R$ ($(1, 2, \dots, 13)$, $V = 182$, $364$ pairs). Writing $u_E = N_E, c_E, r_E$ for their counts with $u_E + c_E + r_E = 183$, double-counting unordered pairs of $E$ gives $273 u_E + 546 c_E + 364 r_E = 14 \binom{91}{2} = 57{,}330$, which simplifies to $u_E = 102 + 2 c_E$ and $r_E = 81 - 3 c_E$. Since $c_E \le 1$, we have $u_E \le 104$ and
$$\sum_{\xi \in \mathcal{E}_E} V_\xi(E)^2 = 546^2 c_E + 182^2 (81 - 3 c_E) = 2{,}683{,}044 + 198{,}744 c_E \;\le\; 2{,}881{,}788.$$
By Lemma 3.2(2) applied to $(E, A)$ with $E$ and $A$ swapped,
$$N_A \;\ge\; \left\lceil \frac{871{,}989{,}300}{3{,}577{,}392 + 2{,}881{,}788} \right\rceil = \left\lceil \frac{871{,}989{,}300}{6{,}459{,}180} \right\rceil = 135.$$
If $F_{10}^A \equiv 0$, the same pair-count and grid bound gives $N_A = u_A \le 104 < 135$, a contradiction. If $F_{10}^A \neq 0$, substituting $N_A \ge 135$ into Lemma 3.3 with $b = 6, D = 10, K = 13$ gives
$$720 \;\le\; 720 + (N_A - 135)(N_A - 76) = N_A^2 - 211 N_A + 10980 \;\le\; 10(13 - 6)(13 - 10) = 210$$
(`Alg2Lean.veronese_deg10_m91`), a contradiction. Thus $F_{10}^E \neq 0$ and symmetrically $F_{10}^A \neq 0$.

### Step 1.5: Final collision via quadratic profiles, fourth-moment concentration, and $\mathrm{PG}(2, 13)$ expander mixing

Because all mixed moments of $E$ and $A$ vanish through degree $9$ (Step 1.3), every plane-occupancy profile $n_t \in \{0, \dots, 13\}$ is congruent modulo $13$ to a polynomial of degree at most $2$ summing to $91$:

- Uniform $U$: $(7^{13})$, $V = 0$;
- Concentrated $C$: $(13^7, 0^6)$, $\max = 13$, $V = 546$;
- Ramp $R$: $(1, 2, \dots, 13)$, $\max = 13$, $V = 182$;
- Quadratic $Q$: exhaustive evaluation of all $12 \cdot 13 = 156$ centered quadratics $a t^2 + c \bmod 13$ (lifting $0 \le j \le z$ zeros to $13$) yields $96$ profiles summing to $91$, with exact $(\max, V)$ spectrum
  $$\{(11, 104), (11, 156), (12, 130), (12, 182), (12, 208), (12, 234), (13, 130), (13, 156), (13, 208), (13, 234), (13, 260)\}.$$
In particular, **every** non-uniform normal $\xi \in \mathcal{E}_A$ has a plane of size at least $11$, with $V_\xi(A) \le 234$ whenever $\max \in \{11, 12\}$ and $V_\xi(A) \le 260$ whenever $\max = 13$ and $\xi \notin C_A$.

Let $n_{13}(A)$ be the number of non-concentrated normals in $\mathcal{E}_A$ having a $13$-point plane. Since every affine line meets $A$ in $\le 4$ points (Step 1.3), Lemma 3.4 gives:

- By `m91_s11_d9_c4`: every $\xi \in \mathcal{E}_A$ has a plane of size $\ge 11$, so $|\xi^\perp \cap U_E| \ge |\xi^\perp \cap D(A)| \ge 10$, hence $s_A(\xi) \le 4$ for every $\xi \in \mathcal{E}_A$.
- By `m91_s13_d10_c4`: every $\xi \in \mathcal{E}_A$ with a $13$-point plane satisfies $|\xi^\perp \cap U_E| \ge 11 > 10$, hence $s_A(\xi) \le 3$ AND $\xi^\perp$ must be a rational linear factor of the nonzero degree-$10$ polynomial $F_{10}^E$. Consequently $c_A + n_{13}(A) \le 10$.

By symmetry, $s_E(\eta) \le 4$ for all $\eta \in \mathcal{E}_E$, $s_E(\eta) \le 3$ on all $c_E + n_{13}(E)$ max-$13$ normals of $E$, and $c_E + n_{13}(E) \le 10$.

Now combine three exact inequalities:

1. **Weighted-incidence lower bound ($M_E, M_A \ge 78$):** Because $F_{10}^E \neq 0$ has at most $10$ rational linear factors, every nonfactor line $\xi^\perp$ satisfies $|\xi^\perp \cap U_E| \le 10$, so $s_A(\xi) \ge 4$. On each of the $\le 10$ factor lines, $s_A(\xi) \ge 1$ and $V_\xi(A) \le 546$. By Lemma 3.2(1),
   $$546 M_E = \sum_{\xi \in \mathcal{E}_A} s_A(\xi) V_\xi(A) \;\ge\; 4 \cdot 14{,}742 - 10(4 - 1) \cdot 546 = (108 - 30) \cdot 546 = 78 \cdot 546,$$
   giving $M_E \ge 78$, and symmetrically $M_A \ge 78$ (so $N_E, N_A \le 105$).

2. **Fourth-moment concentration ($c_A, c_E \ge 8$):** Writing $c = c_A$ and $n = n_{13}(A)$ with $c + n \le 10$, the total variance $14{,}742$ splits as $546 c$ on $C_A$, at most $260 n$ on the $n$ max-$13$ non-concentrated normals (each $\le 260$), and the remainder (at least $14{,}742 - 546c - 260n > 0$) on terms each $\le 234$. By convexity of $t \mapsto t^2$,
   $$\sum_{\xi \in \mathcal{E}_A} V_\xi(A)^2 \;\le\; 546^2 c + 260^2 n + 234\bigl(14{,}742 - 546 c - 260 n\bigr).$$
   For every integer pair $(c, n)$ with $0 \le c \le 7$, $n \ge 0$, and $c + n \le 10$, we have
   $$\bigl(3{,}577{,}392 + 546^2 c + 260^2 n + 234(14{,}742 - 546c - 260n)\bigr) \cdot 105 \;<\; 871{,}989{,}300$$
   (formally proved in `Alg2Lean.m91_fourth_moment_forces_c_ge_8`; the maximum left-hand factor at $c = 7, n = 3$ is $8{,}239{,}764$, since $8{,}239{,}764 \cdot 105 = 865{,}175{,}220 < 871{,}989{,}300$, giving $N_E \ge \lceil 871{,}989{,}300 / 8{,}239{,}764 \rceil = 106$, i.e., $M_E \le 77 < 78$, and every pair with $0 \le c \le 7$, $c + n \le 10$ likewise yields $N_E \ge 106$). Contradiction! Therefore $c_A \ge 8$, and symmetrically $c_E \ge 8$.

3. **Expander-mixing contradiction:** Without loss of generality $78 \le M_A \le M_E$. Since $s_A(\xi) \le 4$ for all $\xi \in \mathcal{E}_A$ and $s_A(\xi) \le 3$ for all $\xi \in C_A$, the incidence count $e = \mathbf{1}_{\mathcal{E}_A}^T N \mathbf{1}_{\mathcal{E}_E}$ satisfies $e \le 4 M_A - c_A \le 4 M_A - 8$. Putting $a := M_A - 78 \ge 0$ and $b := M_E - M_A \ge 0$, we have $d_0 := 14 M_A M_E - 183(4 M_A - 8) = 29{,}544 + 1{,}092 b + 1{,}452 a + 14 ab + 14 a^2 > 0$, so $14 M_A M_E - 183 e \ge d_0 > 0$, and the exact polynomial identity
   $$\begin{aligned}
   d_0^2 - 13 M_A (183 - M_A) M_E (183 - M_E)
   \;=\;& 858{,}636 + 61{,}649{,}406 b + 1{,}298{,}934 b^2 + 80{,}046{,}396 a \\
   &+ 4{,}201{,}863 ab + 30{,}927 ab^2 + 3{,}138{,}999 a^2 + 72{,}285 a^2 b \\
   &+ 183 a^2 b^2 + 41{,}358 a^3 + 366 a^3 b + 183 a^4 \;>\; 0
   \end{aligned}$$
   has strictly positive coefficients in $(a, b)$ (formally proved in `Alg2Lean.m91_expander_mixing_kill`, and independently verified across all $5{,}565$ integer pairs $78 \le M_A \le M_E \le 182$). This contradicts Lemma 3.2(3). Hence no spectral subset of $\mathbb{F}_{13}^3$ of cardinality $91$ exists. $\square$

*Proof of Corollary 1.1.* If all mixed moments of a spectral subset $E \subset \mathbb{F}_{13}^3$ of size $13m$ ($2 \le m \le 12$) vanished through degree $10$, then Proposition 13.1 of arXiv:2610.30712v1 forces $m \in \{6, 7\}$. For $m = 6$, the pair-count obstruction of Pullagurla (doi:10.5281/zenodo.24829811, Theorem 8(1)) reduces $195 u + 468 c + 286(183 - u - c) = 14 \binom{78}{2}$ to $14(u - 2c) = 11 \cdot 12^2$, forcing $14 \mid 12$ (`Alg2Lean.central_lower_size_divisibility`), impossible. For $m = 7$, Theorem 1 excludes $|E| = 91$ unconditionally. Thus some $F_d^E \in I(U_E)_d = \ker V_d(U_E)$ ($1 \le d \le 10$) is nonzero; multiplying by a linear form power gives a nonzero element of $\ker V_{10}(U_E)$, so $\operatorname{rank}_{\mathbb{F}_{13}} V_{10}(U_E) < \binom{12}{2} = 66$. $\square$

---

## 3.3. Proof of Theorem 2 (All-prime Macaulay–apolarity catalecticant compression)

*(1) Trace isotropy.* Consider the standard symmetric bilinear pairing $\langle f, g \rangle_E := \sum_{x \in E} f(x) g(x)$ on the $|E|$-dimensional $\mathbb{F}_p$-vector space $R_E := \mathbb{F}_p[x_1, x_2, x_3]/I(E) \cong \mathbb{F}_p^E$. In the basis of point indicators $\{\mathbf{1}_x : x \in E\}$, its Gram matrix is the identity matrix $I_{|E|}$, so $\langle \cdot, \cdot \rangle_E$ is nondegenerate. If all mixed moments of $E$ through degree $D$ vanish, then for any $f \in W_r$ and $g \in W_{D - r}$ ($0 \le r \le D$), the product $fg$ is represented by a polynomial of degree at most $D$, so $\langle f, g \rangle_E = \sum_{x \in E} f(x) g(x) = 0$. Hence $W_r \subseteq W_{D - r}^\perp$, which by nondegeneracy implies $h_E(r) + h_E(D - r) \le |E|$. Setting $r = \lfloor D/2 \rfloor$ gives $2 h_E(r) \le h_E(r) + h_E(D - r) \le |E|$, so $h_E(\lfloor D/2 \rfloor) \le \lfloor |E|/2 \rfloor$.

*(2) Characteristic-$p$ apolarity compression.* Fix $0 \le s \le D + 1$ and let $P_s \in \operatorname{in}(I(E))_s$ be the leading homogeneous degree-$s$ part of a polynomial $P = P_s + P_{s-1} + \dots + P_0 \in I(E)_{\le s}$. Because $D + 1 \le p - 2 < p$, the factorial ratio $\frac{(D+1)!}{(D+1-s)!}$ is nonzero in $\mathbb{F}_p$. Applying the differential operator $P_s(\partial)$ to $F_{D+1}^E(\xi) = \sum_{x \in E} (\xi \cdot x)^{D+1}$ yields
$$P_s(\partial) F_{D+1}^E(\xi) = \frac{(D+1)!}{(D+1-s)!} \sum_{x \in E} P_s(x) (\xi \cdot x)^{D+1-s}.$$
For every $0 \le j \le s - 1$, each monomial of $P_j(x)(\xi \cdot x)^{D+1-s}$ has $x$-degree $j + (D + 1 - s) \le D$, so its sum over $E$ vanishes identically as a polynomial in $\xi$. Therefore
$$\sum_{x \in E} P_s(x) (\xi \cdot x)^{D+1-s} = \sum_{x \in E} P(x) (\xi \cdot x)^{D+1-s} = 0,$$
proving $\operatorname{in}(I(E))_s \subseteq \ker \mathrm{Cat}_s(F_{D+1}^E)$. Consequently,
$$\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_s(F_{D+1}^E) \;\le\; \binom{s + 2}{2} - \dim_{\mathbb{F}_p} \operatorname{in}(I(E))_s \;=\; H_E(s).$$
Since the associated graded ring $G_E := \bigoplus_{j \ge 0} W_j / W_{j-1} \cong \mathbb{F}_p[x_1, x_2, x_3]/\operatorname{in}(I(E))$ is a standard graded algebra generated in degree $1$ by $3$ elements, Macaulay's theorem ([Macaulay 1927], doi:10.1112/plms/s2-26.1.531, valid over any field of arbitrary characteristic) implies $H_E(j+1) \le H_E(j)^{\langle j \rangle}$ for all $j \ge 1$. Combined with $\sum_{j=0}^r H_E(j) = h_E(r) \le \lfloor |E|/2 \rfloor$ for $r = \lfloor D/2 \rfloor$, this yields $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_r(F_{D+1}^E) \le M_{\mathrm{Mac}}(r, \lfloor |E|/2 \rfloor)$.

When $D = p - 3$, the binomial expansion of $\widetilde{F}_{p-1}^E(\xi_0, \xi) = \sum_{x \in E} (\xi_0 + x \cdot \xi)^{p-1}$ collapses to $\binom{p-1}{p-2}\xi_0 F_{p-2}^E(\xi) + F_{p-1}^E(\xi) = -\xi_0 F_{p-2}^E(\xi) + F_{p-1}^E(\xi)$ because $F_0^E = \dots = F_{p-3}^E \equiv 0$. For every $P \in I(E)_{\le s}$ ($0 \le s \le p - 1$), its homogenization $P^{\mathrm{hom}}(X_0, X_1, X_2, X_3)$ satisfies $P^{\mathrm{hom}}(\partial) \widetilde{F}_{p-1}^E = \frac{(p-1)!}{(p-1-s)!} \sum_{x \in E} P(x)(\xi_0 + x \cdot \xi)^{p-1-s} = 0$, giving $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_s(\widetilde{F}_{p-1}^E) \le \binom{s+3}{3} - \dim I(E)_{\le s} = h_E(s)$.

*(3) All-prime quadratic-to-linear collapse via $3$-variable Macaulay slope lock.* Fix an integer $A \ge 1$ and define $L_A(j) := A(j + 1) - \binom{A}{2} = \sum_{t=0}^{A-1} (j + 1 - t)$ for $j \ge A - 1$. We claim that for any $3$-variable $O$-sequence $(H(j))$, if $H(j) < L_A(j)$ for some $j \ge A - 1$, then $H(j + 1) < L_A(j + 1)$. Indeed, since $H(j) < L_A(j) \le \binom{j+2}{2}$, every binomial term $\binom{k_i}{i}$ in the $j$-th Macaulay representation of $H(j)$ satisfies $k_i \le i + 1$ (since $\binom{j+2}{j} = \binom{j+2}{2} > H(j)$), contributing either $i + 1$ (when $k_i = i + 1$) or $1$ (when $k_i = i$). The number $a$ of terms with $k_i = i + 1$ must satisfy $a \le A - 1$, since $A$ such terms already sum to $L_A(j) > H(j)$. Passing to $H(j)^{\langle j \rangle}$ adds $+1$ to each of the $a$ terms with $k_i = i + 1$ and $+0$ to each term with $k_i = i$, whence $H(j + 1) \le H(j)^{\langle j \rangle} = H(j) + a \le (L_A(j) - 1) + (A - 1) = L_A(j + 1) - 2 < L_A(j + 1)$.

By contrapositive, if $H_E(r) \ge L_A(r)$ for some $r \ge A - 1$, then $H_E(j) \ge L_A(j)$ for all $A - 1 \le j \le r$, and since $L_A(A - 1) = \binom{A+1}{2}$ is maximal, $H_E(j) = \binom{j+2}{2}$ for all $0 \le j \le A - 1$. Setting $A = 3$ ($L_3(j) = 3j$ for $j \ge 2$) and $r = (p - 3)/2 \ge 5$ (for $p \ge 13$), if $H_E(r) \ge 3r = (3p - 9)/2$, then
$$h_E(r) = \sum_{j=0}^r H_E(j) \;\ge\; 1 + 3 + \sum_{j=2}^r 3j = \frac{3 r^2 + 3r + 2}{2} = \frac{3(p - 3)(p - 1) + 8}{8}.$$
For every integer $p \ge 13$, $3(p - 3)(p - 1) + 8 - 2p(p + 1) = (p - 13)(p - 1) + 4 > 0$ (`Alg2Lean.macaulay_slope3_all_primes`), so $h_E(r) > \frac{p(p+1)}{4} \ge \lfloor |E|/2 \rfloor$, contradicting part (1). Therefore
$$\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{(p-3)/2}(F_{p-2}^E) \;\le\; H_E\!\left(\frac{p - 3}{2}\right) \;\le\; 3r - 1 = \frac{3p - 11}{2}.$$
Moreover, $\binom{(p+1)/2}{2} - \frac{3p - 11}{2} = \frac{(p - 6)^2 + 7}{8} > 0$ for all $p \ge 13$ (`Alg2Lean.macaulay_slope3_all_primes`).

*(4) Veronese–apolarity dichotomy.* If $\operatorname{rank}_{\mathbb{F}_p} V_{p-3}(U_E) = \binom{p-1}{2}$, then $I(U_E)_{p-3} = \{0\}$, so $F_d^E \equiv 0$ for all $1 \le d \le p - 3$ (else multiplying by a linear form power yields a nonzero element of $I(U_E)_{p-3}$). By arXiv:2610.30712v1 (Proposition 13.1), $m \in \{(p - 1)/2, (p + 1)/2\}$. As proved in Pullagurla (doi:10.5281/zenodo.24829811, Theorem 8(1)–(2)), pair-counting across the three profiles $U, C, R$ for $m = (p - 1)/2$ yields $(p + 1)(N_E - 2 c_E) = (p - 2)(p - 1)^2$, forcing $(p + 1) \mid 12$ (`Alg2Lean.central_lower_size_divisibility`), which fails for $p = 7$ and all $p \ge 13$; hence $m = (p + 1)/2$ uniquely with $N_E - 2 c_E = p^2 - 5p - 2$. Combining this dichotomy with parts (2)–(3) yields the all-prime catalecticant compression bound $\operatorname{rank}_{\mathbb{F}_p} \mathrm{Cat}_{(p-3)/2}(F_{p-2}^E) \le M_{\mathrm{Mac}}((p-3)/2, \lfloor p(p+1)/4 \rfloor) \le (3p - 11)/2$ for $p \ge 13$. At $p = 13$, Theorem 1 eliminates the $m = 7$ branch. $\square$

### Computational result 3.5 (Exact Macaulay compression table and $\mathbb{F}_{13}$ apolarity witnesses)

Exact dynamic programming (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`) yields the following values for all $16$ primes $5 \le p \le 61$ in the central regime $|E| = p(p+1)/2$, $D = p - 3$, $r = (p - 3)/2$:

| $p$ | $|E|$ | $\lfloor |E|/2 \rfloor$ | $r$ | $\dim \mathrm{Cat}_r$ | Exact $M_{\mathrm{Mac}}$ | Analytic $\frac{3p-11}{2}$ | Codim LB |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 15 | 7 | 1 | 3 | 3 | — | 0 |
| 7 | 28 | 14 | 2 | 6 | 6 | — | 0 |
| 11 | 66 | 33 | 4 | 15 | 13 | — | 2 |
| 13 | 91 | 45 | 5 | 21 | 14 | 14 | 7 |
| 17 | 153 | 76 | 7 | 36 | 17 | 20 | 19 |
| 19 | 190 | 95 | 8 | 45 | 19 | 23 | 26 |
| 23 | 276 | 138 | 10 | 66 | 23 | 29 | 43 |
| 29 | 435 | 217 | 13 | 105 | 28 | 38 | 77 |
| 31 | 496 | 248 | 14 | 120 | 30 | 41 | 90 |
| 37 | 703 | 351 | 17 | 171 | 36 | 50 | 135 |
| 41 | 861 | 430 | 19 | 210 | 40 | 56 | 170 |
| 43 | 946 | 473 | 20 | 231 | 42 | 59 | 189 |
| 47 | 1128 | 564 | 22 | 276 | 46 | 65 | 230 |
| 53 | 1431 | 715 | 25 | 351 | 52 | 74 | 299 |
| 59 | 1770 | 885 | 28 | 435 | 58 | 83 | 377 |
| 61 | 1891 | 945 | 29 | 465 | 60 | 86 | 405 |

Over $\mathbb{F}_{13}$, both verifiers confirm that explicit $11$-line arrangements such as $(4 + 4 + 3)$ concurrent lines at triangle vertices and $(6 + 5)$ concurrent lines have full catalecticant rank $\operatorname{rank}_{\mathbb{F}_{13}} \mathrm{Cat}_5 = 21$ (contrasting with the upper bound $\le 14$ required by Theorem 2(3)), and confirm Theorem 2(2) directly on the $13$-point twisted cubic $E_{\mathrm{rnc}} = \{(t, t^2, t^3) : t \in \mathbb{F}_{13}\}$ ($D = 3$, $H_{E_{\mathrm{rnc}}}(2) = 3$, $\operatorname{rank}_{\mathbb{F}_{13}} \mathrm{Cat}_2(F_4) = 1 \le 3$, with all three ideal leading forms $X^2, XY, XZ - Y^2$ annihilating $F_4$, while the non-ideal operator $Z^2$ does not).

---

## 3.4. Proof of Theorem 3 (Unconditional structural restrictions on $|E| = 39$ in $\mathbb{F}_{13}^3$)

Let $(E, A)$ be a spectral pair in $\mathbb{F}_{13}^3$ of size $|E| = |A| = 39$ ($m = 3$). By Lemma 3.1, every affine plane meets $E$ and $A$ in $\le 13$ points and every affine line in $\le 3$ points.

*(1) Exclusion of $3$ parallel layers.* Suppose $E$ is contained in $3$ parallel affine planes with normal $n_E$. Each layer has $13$ points and maximum collinearity $\le 3$. By Lemma 3.4 (`m39_s13_d10_c3`), every layer determines at least $11$ directions on $L_E := n_E^\perp$, so $K := |U_A \cap L_E| \ge |D(E) \cap L_E| \ge 11$. By Lemma 3.1(1), $K \le 13$. Projecting $A$ along $n_E$ with $\ell := 14 - K \in \{1, 2, 3\}$ nonuniform profiles $g_1, \dots, g_\ell$ on $L_E$, the planar Radon identity (`arXiv:2610.30712v1`, Lemma 8.4) reads $\sum_{i=1}^\ell g_i(y - s_i x) = 3(\ell - 1) + 13 f(x, y)$ with $\deg(g_i \bmod 13) \le \ell - 2 \le 1$. A nonconstant linear profile modulo $13$ has least residues summing to $78 > 39$, impossible. Hence every $g_i$ is constant modulo $13$; since $g_i \in \{0, \dots, 13\}$ is non-uniform and sums to $39$, each $g_i \in \{0, 13\} \equiv 0 \pmod{13}$. Reducing the Radon identity modulo $13$ gives $0 \equiv 3(\ell - 1) \pmod{13}$, which rules out $\ell = 2$ ($3 \not\equiv 0$) and $\ell = 3$ ($6 \not\equiv 0$), forcing $\ell = 1$ ($K = 13$). Then $g_1(y - s_1 x) = 13 f(x, y)$ forces $f(x, y) \in \{0, 1\}$ (injective projection of $A$ along $n_E$) and puts $A$ in $3$ parallel planes with unique normal $n_A \in L_E = n_E^\perp$.

Applying the identical argument to $A$ forces $|U_E \cap n_A^\perp| = 13$ and injective projection of $E$ along $n_A$. Viewing $E \subset V = \mathbb{F}_{13}^3$ and $A \subset V^* = \mathbb{F}_{13}^3$ under the canonical bilinear pairing $x \cdot a$, we have $n_E \in V^*$ and $n_A \in n_E^\perp \subset V$ with $n_E \cdot n_A = 0$. Choosing a pair of dual bases of $V$ and $V^*$ (which preserves the dot product $x \cdot a = x_1 a_1 + x_2 a_2 + x_3 a_3$) sets $n_E = (0, 0, 1) \in V^*$ and $n_A = (0, 1, 0) \in V$, putting both sets into bijective $3$-layer graph form
$$E = \{(x, f_s(x), s) : x \in \mathbb{F}_{13},\, s \in S\}, \qquad A = \{(u, t, g_t(u)) : u \in \mathbb{F}_{13},\, t \in T\}, \qquad |S| = |T| = 3.$$
Following the unitary cyclotomic argument of Ferguson–Iosevich (arXiv:2610.30712v1, cardinality-$33$ layer lemma), the $39 \times 39$ character matrix has $13 \times 13$ blocks $H_{s, t} = D_{t f_s} F D_{s g_t}$ where $F = (\zeta^{x u})$ satisfies $F F^* = 13 I_{13}$ over $K = \mathbb{Q}(\zeta_{13})$. For distinct $s, s' \in S$, block-row orthogonality gives $\sum_{t \in T} U_t = 0$ with $U_t = 13^{-1} H_{s,t} H_{s',t}^* \in U_{13}(K)$. Multiplying on the right by $U_{t_0}^*$ gives $I_{13} + X + Y = 0$ with $X, Y \in U_{13}(K)$, whence $I_{13} = Y Y^* = 2 I_{13} + X + X^*$, so $X^2 + X + I_{13} = 0$. Since $\gcd(3, 13) = 1$, $[\mathbb{Q}(\zeta_{39}) : \mathbb{Q}(\zeta_{13})] = \varphi(39)/\varphi(13) = 24/12 = 2$, so $t^2 + t + 1$ is irreducible over $K$; thus $K^{13}$ becomes a vector space over the quadratic extension $K[t]/(t^2 + t + 1)$, contradicting $2 \nmid 13$.

*(2) Uniform-line and plane bounds.* Suppose $|U_E \cap L| = K \ge 9$ for some projective line $L$. By part (1), neither $E$ nor $A$ lies in $3$ parallel planes, so Pullagurla (doi:10.5281/zenodo.24829811, Theorem 9) already yields $|U_E \cap L| \le 8$; for complete self-containment, both verifiers (`verifier_v1_py.py`, `verifier_v2_cpp.cpp`) independently re-verify every case $K \ge 9$: $K \in \{11, 12, 13, 14\}$ is ruled out by part (1); for $K = 10$ ($\ell = 4$), $\deg(g_i \bmod 13) \le 2$ and exhaustive evaluation over all $13^3 - 13$ nonconstant polynomials of degree $\le 2$ modulo $13$ yields $0$ profiles summing to $39$ with values in $\{0, \dots, 12\}$ (no profile takes value $13$ by part (1), since a $13$-point plane determines $\ge 11$ directions by Lemma 3.4 and puts $A$ in $3$ parallel planes); and for $K = 9$ ($\ell = 5$), $\deg(g_i \bmod 13) \le 3$, leaving $8$ centered cubics summing to $39$, with $0$ Radon solutions across all $\binom{13}{5} = 1{,}287$ $5$-subsets of $\mathbb{F}_{13}$ and all $\lambda \in \mathbb{F}_{13}^\times$. Thus $|U_E \cap L| \le 8$ and $|U_A \cap L| \le 8$ on every line $L$. By Lemma 3.4 (`m39_s10_d8_c3`), every $10$-point planar set with line bound $\le 3$ determines $\ge 9$ directions, so every affine plane meets $E$ and $A$ in at most $9$ points.

*(3) Unique $K = 8$ projection base $B_{39}$.* If $|U_E \cap L| = 8$ ($\ell = 6$), the $6$ nonuniform profiles have $\deg(g_i \bmod 13) \le 4$ and $\max g_i \le 9$. Both independent verifiers (`verifier_v1_py.py` and `verifier_v2_cpp.cpp`) partition all $\binom{14}{6} = 3{,}003$ $6$-subsets of $\mathrm{PG}(1, 13)$ under $\mathrm{PGL}(2, 13)$ into exactly $5$ orbits (of sizes $91, 182, 546, 1{,}092, 1{,}092$; sum $3{,}003$), represented affinely by $(0,1,2,3,4,5)$, $(0,1,2,3,4,6)$, $(0,1,2,3,5,6)$, $(0,1,2,3,5,11)$, and $(0,1,2,4,5,8)$. Exhaustive verification across all $5$ orbits in both V1 and V2 finds:

- $0$ solutions with $\deg(g_i) \le 3$ across all $5$ orbits;
- $0$ solutions with $\deg(g_i) = 4$ and $\max g_i \le 9$ on the last $4$ orbits;
- exactly $12$ solutions on the orbit $(0, 1, 2, 3, 4, 5)$, all $12$ lying in a single $\mathrm{AGL}(2, 13)$ orbit, every one having $f(x, y) \in \{0, 1\}$ (injective projection of $E$), central symmetry $B_{39} = -B_{39}$, and vanishing $(x, y)$-moments through degree $6$ (explicit $39$ coordinates stored in `certs/alg2_certificates.json` and independently verified by V1 and V2).

*(4) Unconditional degree-$5$ moment vanishing.* Suppose a nonzero homogeneous polynomial $F_5$ of degree $5$ vanishes on $D(A) \subseteq U_E$.

- If every projective line meets $D(A)$ in $\ge 3$ points, Lemma 3.3 with $b = 3, D = 5, K = 8$ gives $N^2 - 99 N + 2745 \le 5(8 - 3)(8 - 5) = 75$, contradicting $N^2 - 99 N + 2745 \ge 295 > 75$ (`Alg2Lean.veronese_deg5_m39`).
- Otherwise, some projective line $L_0$ meets $D(A)$ in at most $2$ points. Then every one of the $13$ affine planes parallel to $L_0$ contains at most $3$ collinear points of $A$ (any noncollinear triple yields $3$ directions). Since $|A| = 39 = 13 \cdot 3$, all $13$ planes are $3$-point lines using at most $2$ directions, so by pigeonhole at least $7$ are parallel with a common direction $v$. Projecting these $7$ parallel $3$-point lines along $v$ gives $7$ points in $\mathbb{F}_{13}^3/\langle v \rangle \cong \mathbb{F}_{13}^2$. No $4$ projected points can be collinear, as their preimage would be an affine plane containing $4 \cdot 3 = 12$ points of $A$, contradicting part (2) ($\max \le 9$). By Lemma 3.4 (`m39_s7_d5_c3`), these $7$ projected points determine at least $6$ distinct quotient directions $w_1, \dots, w_6$. For each $w_i$, a pair of parallel $3$-point lines differing along $w_i$ determines at least $3 + 3 - 1 = 5$ cross-directions by Cauchy–Davenport in $\mathbb{F}_{13}$, plus $[v]$, giving $\ge 6 > 5$ zeros of $F_5$ on each of the $6$ distinct projective lines $\langle v, w_i \rangle$. All $6$ lines must divide the degree-$5$ polynomial $F_5$, a contradiction.

Thus $F_d^E \equiv 0$ (and symmetrically $F_d^A \equiv 0$) for $1 \le d \le 5$, giving all mixed moments through degree $5$. $\square$

---

## 3.5. Proof of Theorem 4 (Unconditional degree-$7$ moment vanishing for $|E| = 78$ in $\mathbb{F}_{13}^3$)

Let $(E, A)$ be a spectral pair in $\mathbb{F}_{13}^3$ of size $|E| = |A| = 78$ ($m = 6$). By Lemma 3.1, every affine plane meets $E$ and $A$ in $\le 13$ points and every affine line in $\le 6$ points. Suppose for contradiction that a nonzero homogeneous polynomial $F$ of degree $7$ vanishes on $D(A) \subseteq U_E$.

- **Case 1 ($A$ contains a $6$-point line $\ell$):** The pencil of $14$ affine planes through $\ell$ has total occupancy $78 + 13 \cdot 6 = 156$. At most $7$ of these planes correspond to rational linear factors of $F$ (occupancy $\le 13$ each). On each of the remaining $\ge 7$ nonfactor lines, every parallel $A$-plane determines at most $7$ directions, so by Lemma 3.4 (`m78_s10_d7_c6`) it contains at most $9$ points of $A$. Hence the pencil occupancy is at most $7 \cdot 13 + 7 \cdot 9 = 154 < 156$, a contradiction.
- **Case 2 ($A$ contains no $6$-point line):** Every parallel plane family has a slice of size $\ge 6$, which is noncollinear with maximum collinearity $\le 5$. By Lemma 3.4 (`m91_s6_d4_c5`), every projective line meets $D(A)$ in at least $5$ points. Lemma 3.3 with $b = 5, D = 7, K = 13$ gives $399 \le N^2 - 155 N + 6405 \le 336$ (`Alg2Lean.veronese_deg7_m91`), a contradiction.

Hence $F_d^E \equiv 0$ (and symmetrically $F_d^A \equiv 0$) for all $1 \le d \le 7$, so all mixed moments of $E$ and $A$ through degree $7$ vanish in $\mathbb{F}_{13}$. $\square$

---

# 4. Verification and reproducibility

All computational claims and algebraic inequalities are checked across four independent layers from the package directory by running:

```bash
bash run_all.sh
```

| Layer | File | What it checks | Zero-float / axiom guarantee |
|---|---|---|---|
| Layer 0 (AST audit) | inline in `run_all.sh` | Audits `generate_certs.py`, `verifier_v1_py.py`, and `verifier_v2_cpp.cpp` | `0` float literals, `0` true divisions `/`, `0` float/math imports; `0` `float`/`double`/`cmath`/`sqrt` tokens in C++ |
| Layer 1 (V1 Python) | `generate_certs.py`, `verifier_v1_py.py`, `certs/alg2_certificates.json` | Recomputes all $8$ planar direction non-existence proofs, normalized $7$-pt $|D| \le 5$ classification ($9$ sets), $\mu_3$-cross classification ($28$ sets in $S_5$), $28{,}561$ $R$-free tuples, $7 \times 7$ barycentric grid ($430{,}416$ grids), $96$ centered quadratics summing to $91$, fourth-moment table, $5{,}565$ expander-mixing pairs, $16$-prime Macaulay DP + $O$-sequence witnesses, $\mathbb{F}_{13}$ catalecticant ranks, full $\mathrm{PGL}(2, 13)$ $6$-subset orbit partition ($\sum |O_i| = 3{,}003$) and full $K = 8$ uniqueness of $B_{39}$, strict verification of every field of `certs/alg2_certificates.json`, plus $14$ mutation tests ($8$ math + $6$ JSON) | Pure Python stdlib integer arithmetic; all $14/14$ adversarial tampers fail as required |
| Layer 2 (V2 C++17) | `verifier_v2_cpp.cpp` (`-O3 -Wall -Wextra -Werror`) | Independently recomputes all $8$ planar proofs with `__uint128_t` bitmasks (bit-for-bit identical node counts to V1), normalized $7$-pt $|D| \le 5$ classification ($9$ sets), all Theorem 1–4 enumerations, dynamic $\mathrm{PGL}(2, 13)$ $6$-subset orbit partition ($\sum |O_i| = 3{,}003$) and full $K = 8$ Radon uniqueness of $B_{39}$, plus $10$ mutation tests | `0` compiler warnings under `-Werror`; exact `int64_t` / `__int128`; all $10/10$ adversarial tampers fail as required |
| Layer 3 (Core Lean 4) | `lean/Alg2Lean.lean`, `lean/audit_axioms.lean` | Formally proves $10$ core integer/polynomial theorems (`veronese_deg7_m91`, `pm1_sum_mod13_constant`, `veronese_deg8_m91`, `veronese_deg9_m91`, `veronese_deg10_m91`, `m91_fourth_moment_forces_c_ge_8`, `m91_expander_mixing_kill`, `macaulay_slope3_all_primes`, `central_lower_size_divisibility`, `veronese_deg5_m39`) | Lean `v4.36.0`, zero Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `ofReduceBool`, `0` `trustCompiler`; only standard Lean axioms `[Classical.choice, Quot.sound, propext]` |

**What the verifiers check and do not check.** `verifier_v1_py.py` and `verifier_v2_cpp.cpp` independently verify every finite-field exhaustive enumeration, polynomial identity, matrix rank, Macaulay DP value, $\mathrm{PGL}(2, 13)$ orbit partition, and integer inequality cited in Theorems 1–4. `lean/Alg2Lean.lean` formally verifies the $10$ integer and polynomial inequalities listed above, and does not formalize the finite-field DFS searches, Fourier character orthogonality, or Macaulay's 1927 theorem, which are proved in prose and checked by the two independent exact verifiers. Runtime details (observed on Apple Silicon macOS, Python 3.9, clang C++17, Lean `v4.36.0`) are reported in `SELF_CHECK.md` (total `run_all.sh` wall time `85.70 s`, user `61.96 s` from a clean Lean rebuild; V2 standalone C++17 runtime `0.51 s`; exit code `0`).

---

# 5. Scope and limits

- **Remaining open cardinalities in $\mathbb{F}_{13}^3$:** Theorem 1 excludes $|E| = 91$ ($m = 7$) unconditionally. Cardinalities $|E| \in \{39, 52, 65, 78\}$ ($m \in \{3, 4, 5, 6\}$) remain open (Theorems 3 and 4 establish structural and moment-vanishing restrictions for $|E| = 39$ and $|E| = 78$, not full exclusions); $|E| = 26$ ($m = 2$) is excluded in Pullagurla (doi:10.5281/zenodo.24829811, Theorem 6) with the caveat that one subcase rests on a single C implementation.
- **Unread classical full texts:** Macaulay (1927, doi:10.1112/plms/s2-26.1.531) and Fuglede (1974, doi:10.1016/0022-1236(74)90072-X) are standard references whose classical theorem statements are used without re-reading the original journal printings; arXiv:2610.30712v1, arXiv:2212.13592v1, arXiv:1902.02936v2, arXiv:1509.01090v1, and doi:10.5281/zenodo.24829811 were checked directly.
- **Peer review status:** This document has not been peer reviewed.

---

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# 7. References

1. C. Aten, B. Ayachi, E. Bau, D. FitzPatrick, A. Iosevich, H. Liu, A. Lott, I. MacKinnon, S. Maimon, S. Nan, J. Pakianathan, G. Petridis, C. Rojas Mena, A. Sheikh, T. Tribone, J. Weill, and C. Yu, *Tiling sets and spectral sets over finite fields*, J. Funct. Anal. 273 (2017), no. 8, 2547–2577, doi:10.1016/j.jfa.2016.10.018 (arXiv:1509.01090v1).
2. T. Fallon, A. Mayeli, and D. Villano, *The Fuglede conjecture holds in $\mathbb{F}_p^3$ for $p = 5, 7$*, Proc. Amer. Math. Soc. (published online 2019-11-23), doi:10.1090/proc/14750 (arXiv:1902.02936v2).
3. S. J. Ferguson and J. Iosevich, *Fuglede's conjecture holds in $\mathbb{F}_p^d$ for $p = 2, d = 8$ and $p = 11, d = 3$*, preprint, October 2026 (arXiv:2610.30712v1).
4. B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic problem*, J. Funct. Anal. 16 (1974), 101–121, doi:10.1016/0022-1236(74)90072-X.
5. F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc. London Math. Soc. (2) 26 (1927), 531–555, doi:10.1112/plms/s2-26.1.531.
6. R. D. Malikiosis, *A linear programming approach to Fuglede's conjecture in $\mathbb{Z}_p^3$*, Sampl. Theory Signal Process. Data Anal. 22 (2024; online Dec 2023), doi:10.1007/s43670-023-00078-2 (arXiv:2212.13592v1).
7. A. R. Pullagurla, *No spectral subset of $\mathbb{F}_p^3$ has $(p - r)p$ elements when $r \ge 1$ and $2r^3 \le p^2$ ($p \ge 7$)*, Zenodo preprint (2026-12-06, not peer reviewed), doi:10.5281/zenodo.24829811.
