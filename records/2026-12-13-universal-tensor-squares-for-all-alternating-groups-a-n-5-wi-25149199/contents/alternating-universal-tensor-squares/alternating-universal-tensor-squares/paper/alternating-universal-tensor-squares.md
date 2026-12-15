---
title: "Universal Tensor Squares for All Alternating Groups $A_n$ ($n \\ge 5$), with a Re-Verification of the Sporadic Simple Groups (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-13 · doi:10.5281/zenodo.25149199 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \usepackage{booktabs}
  - \usepackage{array}
  - \usepackage{fvextra}
  - \fvset{breaklines=true,fontsize=\footnotesize}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \emergencystretch=1.5em
---

# Abstract

We prove that for every integer $n \ge 5$, the alternating group $A_n$ possesses an explicit irreducible complex character $\chi_n = \operatorname{Res}_{A_n}^{S_n}(\chi^{\mu_n})$, obtained by restricting a non-self-conjugate Specht module $S^{\mu_n}$ ($\mu_n \neq \mu_n^t$), whose tensor square $\chi_n^2$ contains every irreducible complex character of $A_n$ as a constituent (Theorem 1). We also provide an independent, exact cyclotomic re-verification, from verbatim GAP `CTblLib` v1.3.11 character tables, of Eamonn O'Brien's computation (recorded in Heide, Saxl, Tiep, and Zalesski, 2013, Remark 1.3(3)) that all 26 sporadic simple groups possess universal irreducible characters, together with the Tits group ${}^2F_4(2)'$ (Remark 1.3(1)), exhibiting rational-valued orthogonal witnesses in all 27 groups (Computational result 3). Combining Theorem 1 with this re-verification and the Steinberg-square theorem of Heide, Saxl, Tiep, and Zalesski (2013, arXiv:1209.1768v1, Theorem 1.2, Remark 1.3(1)--(2), and Lemma 5.3) for simple groups of Lie type yields the full description for non-abelian finite simple groups: a non-abelian finite simple group $G$ possesses a universal tensor square if and only if $G$ is not isomorphic to $\mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ (Corollary 2). For $n \ge 46$, our proof adapts the marked-letter triangle quotient, Pauli-conjugated odd-path contractions, and output-separated Balance packing of OpenAI's September 24, 2026 symmetric-group construction to the non-self-conjugate diagram $\mu_n = (L(M, r)_1 + \epsilon, L(M, r)_2, \dots)$, eliminating the parity gap $N_M \equiv n \pmod 2$ and importing only the cyclic staircase support theorem (`OAI.Saxl.cyclic_saxl_conjecture`, audited locally under Lean `v4.34.1` and `leanchecker`) in the proof of Theorem 1. The finite degrees $5 \le n \le 45$ (41 degrees, 540,623 partitions), the intermediate 256-state capacity dichotomy ($11 \le M \le 21$, 43,520 states), the boundary closure ($46 \le n \le 66$, 84 survivors), and the 27 sporadic/Tits character tables are checked by Python and C++17 programs using exact integer, rational, and cyclotomic arithmetic (zero floating-point operations in any mathematical computation). The main algebraic proofs for $n \ge 46$ are on paper and are not formalized in a proof assistant. Preprint, not peer reviewed.

# 1. Introduction and prior work

Motivated by John Thompson's conjecture that every non-abelian finite simple group possesses a conjugacy class whose square covers the group, Heide, Saxl, Tiep, and Zalesski [HSTZ13] (doi:10.1112/plms/pds062, arXiv:1209.1768v1) asked which non-abelian finite simple groups $G$ possess an irreducible complex character $\chi \in \operatorname{Irr}(G)$ whose tensor square $\chi^2$ contains every $\psi \in \operatorname{Irr}(G)$ as a constituent. Call such a character *universal* (or say that $\chi^2$ is a *universal tensor square*).

For simple groups of Lie type, Heide, Saxl, Tiep, and Zalesski proved [HSTZ13, Theorem 1.2, Remark 1.3(1)--(2), and Lemma 5.3] that the square $\operatorname{St}^2$ of the Steinberg character contains every irreducible complex character of $G$, except when $G = \mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ (which includes $G_2(2)' \cong \mathrm{PSU}_3(3)$). In that exceptional unitary family, $\operatorname{St}^2$ misses only the unique irreducible character $\phi_{\min}$ of degree $(q^n - q)/(q+1)$, and [HSTZ13, Lemma 5.3] shows that no $\tau \in \operatorname{Irr}(G)$ has $\tau^2$ or $\tau\bar{\tau}$ containing both $1_G$ and $\phi_{\min}$. Remark 1.3(1) of [HSTZ13] also records that the derived subgroups $\mathrm{Sp}_4(2)' \cong A_6$, ${}^2G_2(3)' \cong \mathrm{PSL}_2(8)$, and the Tits group ${}^2F_4(2)'$ satisfy the Steinberg-square property. In Remark 1.3(3), [HSTZ13] reported Eamonn O'Brien's computation verifying that all 26 sporadic simple groups and the alternating simple groups $A_n$ for $5 \le n \le 17$ (stated in [HSTZ13, Remark 1.3(3)] as the alternating groups of degree at most $17$) possess universal irreducible characters, and stated: *"We believe that this is true for the alternating groups in general."*

The analogous tensor square conjecture for symmetric groups $S_n$ ($n \ge 3$, $n \neq 4, 9$) was formulated by Pak, Panova, and Vallejo [PPV16] (arXiv:1304.0738v2, Conjecture 1.1; Section 9 recalls character restrictions to $A_n$), who also recorded Jan Saxl's staircase conjecture (Conjecture 1.2, attributed to a March 2012 lecture by Saxl) for staircase partitions $\rho_m = (m, m-1, \dots, 1)$ of triangular numbers $N_m = m(m+1)/2$ ($m \ge 1$). Subsequent partial progress on $S_n$ and $A_n$ includes dominance-order comparability [Ike15] (arXiv:1410.6549v2, Theorem 2.1), fourth powers via the semigroup property [LS17] (arXiv:1511.02387v2, Theorems 1.4--1.6), spin-character double hooks [Bes18] (arXiv:1704.00707v1, Corollary 4.9 and Remark 4.10), 2-height-zero and framed-staircase characters [BBS21] (arXiv:1903.07717v3, Theorems 5.2, 5.5, and 5.10), tensor cubes of staircases [HR23] (arXiv:2206.13769v2, Theorem 1), symmetric and exterior square refinements [BB23] (arXiv:2202.03066v3, Conjectures 10.2 and 10.3), and quantitative tensor-power covering bounds for $S_n$ [Sel24] (arXiv:2004.05283v4, Theorems 1.3 and 1.5; Remark 1.10 notes the extension to $A_n$ by Liebeck, Shalev, and Tiep [LST21], doi:10.1090/tran/8395, cited here as in [Sel24, Remark 1.10]).

On September 15, 2026, Monteiro and Stasinski [MS26] (arXiv:2609.17319v1, Section 1) proved that the tensor square of a single irreducible character of $\mathrm{GL}_n(q)$ contains every irreducible character trivial on the centre (Theorem 3.4) and noted: *"As far as simple groups are concerned, this leaves only the alternating groups, for which the question is open and is related to the Saxl conjecture..."* On October 6, 2026 (initial repository commit \nolinkurl{adc7f1241b42e322a6451854ab7e4b4c146bf78a}; audited here at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, December 12, 2026), OpenAI released two unrefereed preprints dated September 24, 2026 in the `openai/math` repository [OAI26a, OAI26b] together with Lean 4 formalizations: [OAI26b] proves Saxl's conjecture (Theorem 1.1) and the stronger cyclic staircase support theorem (Theorem 3.1; formalized as the internal theorem \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture}), and [OAI26a] proves universal tensor squares for symmetric groups $S_n$ for all positive $n \notin \{2, 4, 9\}$ (Theorem 1.1) and for unipotent characters of $\mathrm{GL}_n(\mathbb{F}_q)$ (Corollary 1.2) using self-conjugate diagrams $L(M, r)$, while citing [HSTZ13, Remark 1.3(3)] in Section 1.1 as the analogous question for alternating groups without proving or claiming $A_n$. On December 3, 2026, Slonim [Slo26] (arXiv:2612.02906v2, Section 9.2) presented an exposition of [OAI26b], recalled the alternating-group question of [HSTZ13, Remark 1.3(3)], observed that for $m \ge 3$ restricting $S^{\rho_m}$ to $A_{N_m}$ splits as $U^+ \oplus U^-$ with $(U^\pm)^{\otimes 2}$ missing the trivial character when $m \equiv 2 \pmod 4$, formulated Conjecture 9.1 for nontrivial irreducibles ($m \ge 3$), and asked: *"Can a choice of polytabloids give a cyclic submodule inside the square of a single irreducible $A_n$-module that contains every irreducible of $A_n$?"*

**Methods credited.** Our construction for $n \ge 46$ follows the cyclic-polytabloid, marked-letter triangle quotient, Pauli-conjugated odd-path contraction, and output-separated Balance framework of OpenAI's symmetric-group preprints [OAI26a, OAI26b]. The central structural change is replacing the self-conjugate $S_n$ diagram $L(M, r)$ by the non-self-conjugate diagram $\mu_n = (L(M, r)_1 + \epsilon, L(M, r)_2, \dots)$ with $\epsilon \in \{1, 2\}$. Because $A_n$ universality for $\operatorname{Res}_{A_n}^{S_n}(\chi^{\mu_n})$ requires only $g(\mu_n, \mu_n, \lambda) + g(\mu_n, \mu_n, \lambda^t) > 0$, we retain full transpose symmetry on the target $\lambda$ while dropping self-conjugacy of $\mu_n$. Dropping self-conjugacy eliminates the parity restriction $N_M \equiv n \pmod 2$ of [OAI26a], cutting the excess parameter from $r \le 3M/2 + 2$ to $r \le \lfloor M/2 \rfloor$. As a consequence, our proof does not need the short even-row or three-row components (`bal:even-rows`, `bal:odd-strip`, `prop:three-row`) or the 19-case capacity allocation engine of [OAI26a]. Every adapted lemma is proved from scratch in Section 3; the sole non-classical external theorem imported in the proof of Theorem 1 is the cyclic staircase support theorem (Theorem 9, corresponding to [OAI26b, Theorem 3.1] and `OAI.Saxl.cyclic_saxl_conjecture`).

**Prior-work search statement.** We found no earlier proof of universal tensor squares for all alternating simple groups $A_n$ ($n \ge 5$). On 2026-12-13, we ran an automated multi-database literature search script and supplemented failed or rate-limited channels with live online API queries across arXiv (phrase and boolean queries, plus all 2026 preprints of 19 representation-theory and algebraic-combinatorics researchers), OpenAlex (including the 50 newest unique citers of [HSTZ13] spanning 2015--2026---covering all 27 from 2024--2026 out of 55 total OpenAlex citers---and 2025--2026 works of Tiep and Zalesski), Crossref, Zenodo/DataCite, the Palomar Registry (2,673 results across 1,984 projects), Hexagon Math, GitHub (`openai/math`, `google-deepmind/formal-conjectures`, `mathcommunity/oai-math-revised`, `Argus-AiTeam/argus-mathematics`, `Foundation-0`), and the web. The full dated log (`PRIOR_WORK_SWEEP_2026-12-13.md`, noting explicitly that the live online API supplements were externally checked on 2026-12-13 and are not offline-reproducible from this archive) is included with this record. This is not a claim of priority.

# 2. Results

All representations and characters are finite-dimensional over $\mathbb{C}$. For a partition $\lambda \vdash n$, $\lambda^t$ denotes its conjugate (transpose), $S^\lambda$ its Specht module, $\chi^\lambda$ its irreducible character of $S_n$, and $g(\alpha, \beta, \gamma) = \langle \chi^\alpha \chi^\beta, \chi^\gamma \rangle_{S_n}$ the Kronecker coefficient. Write $N_m = m(m+1)/2$ for the $m$th triangular number and $\rho_m = (m, m-1, \dots, 1) \vdash N_m$ for the $m$th staircase partition.

**Theorem 1 (Universal tensor squares for all alternating groups $A_n$, $n \ge 5$).** For every integer $n \ge 5$, there exists an explicit non-self-conjugate partition $\mu_n \vdash n$ ($\mu_n \neq \mu_n^t$) such that the restricted character $\chi_n = \operatorname{Res}_{A_n}^{S_n}(\chi^{\mu_n})$ is an irreducible complex character of $A_n$ whose tensor square $\chi_n^2$ contains every irreducible complex character $\psi \in \operatorname{Irr}(A_n)$ with positive multiplicity:
$$
\langle \chi_n^2, \psi \rangle_{A_n} \ge 1 \qquad \text{for every } \psi \in \operatorname{Irr}(A_n).
$$
Specifically:

1. For every $n \ge 46$, let $M = \max\{m \ge 1 : N_m < n\} \ge 9$, write $n - N_M = 2r + \epsilon$ uniquely with $\epsilon \in \{1, 2\}$ and $0 \le r \le \lfloor M/2 \rfloor$, and let $L(M, r) \vdash N_M + 2r$ be the self-conjugate diagram of Lemma 6. Then the theorem holds for $\mu_n = (L(M, r)_1 + \epsilon, L(M, r)_2, \dots)$.
2. For every $5 \le n \le 45$, the theorem holds for $\mu_6^{\mathrm{fin}} = (4, 2)$ and, for $n \neq 6$, for $\mu_n^{\mathrm{fin}} = (m + d, m - 1, m - 2, \dots, 1)$ where $m = \max\{k \ge 1 : N_k < n\}$ and $d = n - N_m$ (Computational result 4).

**Remark (Boundary degrees $n = 3, 4$ and Slonim's cyclic-submodule question).** For the abelian group $A_3 \cong C_3$, every irreducible character is linear and none is universal. For the non-simple group $A_4$, the unique 3-dimensional irreducible character $\chi = \operatorname{Res}_{A_4}^{S_4}(\chi^{(3,1)})$ is universal, with $\chi^2 = 1 + \omega + \omega^2 + 2\chi$, while the three 1-dimensional characters fail (both verified in `stress.py`). Regarding Slonim's question [Slo26, Section 9.2], when $n = N_M + 2$ ($M \ge 9$, i.e. $r = 0$, $\epsilon = 2$), the Remark following Proposition 13 shows that the odd transposition swapping the two extra singleton positions fixes the polytabloid generator $w_{\mu_n}$, so the single cyclic $A_n$-submodule $\mathbb{C}[A_n] w_{\mu_n} \subseteq (S^{\mu_n}|_{A_n})^{\otimes 2}$ already contains every irreducible $A_n$-module. For $r > 0$, our proof combines the cyclic Band module $W_{\mu_n}$ with the column-aligned Balance subspace inside $(S^{\mu_n})^{\otimes 2}$, rather than proving single-cyclic-submodule coverage for all $n$.

**Corollary 2 (Universal tensor squares for non-abelian finite simple groups).** Combining Theorem 1 with the Lie-type and Tits-group classification [HSTZ13, Theorem 1.2, Remark 1.3(1)--(2), and Lemma 5.3] and our independent re-verification of the 26 sporadic simple groups and ${}^2F_4(2)'$ in Computational result 3 (confirming [HSTZ13, Remark 1.3(3)]), a non-abelian finite simple group $G$ possesses an irreducible complex character $\chi \in \operatorname{Irr}(G)$ such that $\langle \chi^2, \psi \rangle_G \ge 1$ for every $\psi \in \operatorname{Irr}(G)$ if and only if $G$ is not isomorphic to $\mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ (which includes $G_2(2)' \cong \mathrm{PSU}_3(3)$). In the excluded unitary family, $\operatorname{St}^2$ contains every irreducible character of $G$ except the unique irreducible character $\phi_{\min}$ of degree $(q^n - q)/(q+1)$, and no $\chi \in \operatorname{Irr}(G)$ has $\chi^2$ containing both $1_G$ and $\phi_{\min}$.

**Computational result 3 (Independent exact cyclotomic re-verification for all 26 sporadic simple groups and ${}^2F_4(2)'$).** Independently re-verifying Eamonn O'Brien's sporadic-group check recorded in [HSTZ13, Remark 1.3(3)] and the Tits-group case of [HSTZ13, Remark 1.3(1)] against the seven verbatim ordinary character table files of GAP `CTblLib` v1.3.11 [Bre25] (SHA-256 verified), every one of the 26 sporadic simple groups and the Tits group ${}^2F_4(2)'$ possesses an explicit rational-valued, orthogonal (Frobenius--Schur indicator $\nu_2(\chi_G) = +1$) irreducible character $\chi_G \in \operatorname{Irr}(G)$, listed in Table 2, satisfying $\langle \chi_G^2, \psi \rangle_G \ge 1$ for every $\psi \in \operatorname{Irr}(G)$. All 27 tables pass exact order, degree-sum, simplicity-kernel, and full row and column orthogonality checks (67,576 pairs each), and all 1,418 diagonal norms and 1,476 witness multiplicities agree identically across two independent exact cyclotomic arithmetic implementations sharing raw table block extraction from the verbatim `.tbl` files (`verify/verify_sporadics.py`, zero floating-point operations in any mathematical computation, 9 adversarial mutations rejected).

**Computational result 4 (Exact finite-degree witnesses for $5 \le n \le 45$ and overlap $46 \le n \le 55$).** For every integer $n \in \{5, \dots, 45\}$ (41 degrees, 540,623 partitions; listed in Table 1) and every overlap degree $n \in \{46, \dots, 55\}$ (10 degrees, 2,444,230 partitions), the non-self-conjugate partition $\mu_n^{\mathrm{fin}}$ satisfies $g(\mu_n^{\mathrm{fin}}, \mu_n^{\mathrm{fin}}, \nu) \not\equiv 0 \pmod{P_1}$ or $g(\mu_n^{\mathrm{fin}}, \mu_n^{\mathrm{fin}}, \nu^t) \not\equiv 0 \pmod{P_1}$ ($P_1 = 10^9 + 7$) for every $\nu \vdash n$ (`verify/verify.py` and `verify/an_witness_search.cpp`). Independently, the analytic witness $\mu_n$ of Theorem 1(1) also passes this exact mod-$P_1$ check for all 10 overlap degrees $n \in \{46, \dots, 55\}$ (`verify/stress.py`).

# 3. Proofs

Throughout Section 3, partitions are padded with trailing zeros when convenient. For a target partition $\lambda \vdash n$, write its row lengths as $w = (w_1, w_2, \dots) = \lambda$, its column heights as $h = (h_1, h_2, \dots) = \lambda^t$, and their prefix sums as
$$
W_j = \sum_{a=1}^{j} w_a, \qquad H_i = \sum_{a=1}^{i} h_a.
$$
For partitions $\alpha, \beta$ of the same integer, $\alpha \unrhd \beta$ denotes dominance order ($\sum_{i \le k} \alpha_i \ge \sum_{i \le k} \beta_i$ for all $k \ge 1$). Conjugation reverses dominance, every Specht module $S^\lambda$ is self-dual over $\mathbb{C}$, and $S^\lambda \otimes \operatorname{sgn} \cong S^{\lambda^t}$ [Jam78, FH91, Sag01].

## 3.1 Clifford reduction and canonical non-self-conjugate candidate

**Lemma 5 (Clifford reduction for non-self-conjugate restrictions to $A_n$).** Let $n \ge 5$ and let $\mu \vdash n$ satisfy $\mu \neq \mu^t$. Then $\chi := \operatorname{Res}_{A_n}^{S_n}(\chi^\mu)$ is an irreducible complex character of $A_n$, and $\langle \chi^2, \psi \rangle_{A_n} \ge 1$ for every $\psi \in \operatorname{Irr}(A_n)$ if and only if
$$
g(\mu, \mu, \lambda) + g(\mu, \mu, \lambda^t) > 0 \qquad \text{for every } \lambda \vdash n.
$$

**Proof.** Because $[S_n : A_n] = 2$, Clifford theory for index-2 subgroups [JK81, FH91] (recalled in [PPV16, Section 9]) states that $\operatorname{Ind}_{A_n}^{S_n}(\operatorname{Res}_{A_n}^{S_n}(\chi^\alpha)) = \chi^\alpha + \chi^{\alpha^t}$ for every $\alpha \vdash n$. By Frobenius reciprocity,
$$
\langle \chi, \chi \rangle_{A_n} = \langle \chi^\mu, \chi^\mu + \chi^{\mu^t} \rangle_{S_n} = 1 + \delta_{\mu, \mu^t} = 1,
$$
so $\chi \in \operatorname{Irr}(A_n)$. Every irreducible character $\psi \in \operatorname{Irr}(A_n)$ is of one of two types:

1. $\psi = \operatorname{Res}_{A_n}^{S_n}(\chi^\nu)$ for a conjugate pair $\{\nu, \nu^t\}$ with $\nu \neq \nu^t$. Since $\operatorname{Ind}_{A_n}^{S_n}(\psi) = \chi^\nu + \chi^{\nu^t}$ and $\chi^2 = \operatorname{Res}_{A_n}^{S_n}((\chi^\mu)^2)$, Frobenius reciprocity gives
   $$
   \langle \chi^2, \psi \rangle_{A_n} = \langle (\chi^\mu)^2, \chi^\nu + \chi^{\nu^t} \rangle_{S_n} = g(\mu, \mu, \nu) + g(\mu, \mu, \nu^t).
   $$
2. $\psi = \chi^{\lambda, +}$ or $\psi = \chi^{\lambda, -}$, where $\lambda = \lambda^t$ and $\operatorname{Res}_{A_n}^{S_n}(\chi^\lambda) = \chi^{\lambda, +} + \chi^{\lambda, -}$ splits into two $S_n$-conjugate irreducible characters of $A_n$. By Frobenius reciprocity, $\operatorname{Ind}_{A_n}^{S_n}(\chi^{\lambda, \pm}) = \chi^\lambda$, so for **both** signs $\pm$ independently,
   $$
   \langle \chi^2, \chi^{\lambda, \pm} \rangle_{A_n} = \langle (\chi^\mu)^2, \chi^\lambda \rangle_{S_n} = g(\mu, \mu, \lambda) = \frac{1}{2}\bigl(g(\mu, \mu, \lambda) + g(\mu, \mu, \lambda^t)\bigr).
   $$
   (In other words, $\chi^2$ extends to the class function $(\chi^\mu)^2$ of $S_n$ and hence is invariant under $S_n$-conjugation, taking equal multiplicities on $\chi^{\lambda, +}$ and $\chi^{\lambda, -}$.)

Since every $\lambda \vdash n$ arises in case (1) or (2), all multiplicities $\langle \chi^2, \psi \rangle_{A_n}$ are positive if and only if $g(\mu, \mu, \lambda) + g(\mu, \mu, \lambda^t) > 0$ for every $\lambda \vdash n$. $\square$

**Remark (Why self-conjugate halves fail systematically).** For a self-conjugate partition $\lambda = \lambda^t$ with principal diagonal hook lengths $h(\lambda) = (h_1, \dots, h_r)$ and sign $\varepsilon_\lambda = (-1)^{(n-r)/2}$, the split halves $\chi^{\lambda, \pm}$ are non-real when $\varepsilon_\lambda = -1$, forcing $\langle (\chi^{\lambda, \pm})^2, 1_{A_n} \rangle_{A_n} = 0$. Even when $\varepsilon_\lambda = +1$, direct computation across $n = 5..15$ (`stress.py`, Section 4.1) confirms that the number of universal self-conjugate halves is zero at $n \in \{5, 7, 8, 9, 12, 13\}$ (counts $\{5:0, 6:2, 7:0, 8:0, 9:0, 10:4, 11:2, 12:0, 13:0, 14:6, 15:4\}$). By contrast, Lemma 5 reduces $A_n$ universality of a non-self-conjugate restriction to finding at least one of $S^\lambda$ or $S^{\lambda^t}$ in $S^\mu \otimes S^\mu$, preserving full target-transpose symmetry without requiring $\mu = \mu^t$.

**Lemma 6 (Canonical parameter decomposition and candidate diagram $\mu_n$).** For every integer $n \ge 46$, let $M = \max\{m \ge 1 : N_m < n\}$. Then $M \ge 9$, and there exist unique integers $\epsilon \in \{1, 2\}$ and $r \ge 0$ such that
$$
n = N_M + 2r + \epsilon, \qquad 0 \le r \le \left\lfloor \frac{M + 1 - \epsilon}{2} \right\rfloor \le \left\lfloor \frac{M}{2} \right\rfloor.
$$
Set $K = 2M - 1$. Define $L = L(M, r) \vdash (N_M + 2r)$ by $L(M, 0) = \rho_M$, and for $r \ge 1$, setting $b = \lfloor r/2 \rfloor$ and $s = 1 + (r \bmod 2) \in \{1, 2\}$ (so $r = 2b + s - 1$), by
$$
L(M, r) = \bigl(M + b + s - 1,\; M - 1 + b,\; M - 2,\; M - 3,\; \dots,\; 3,\; 2^{b+1},\; 1^s\bigr).
$$
Then $L(M, r)$ is a self-conjugate partition of $N_M + 2r$, and
$$
\mu_n := \bigl(L(M, r)_1 + \epsilon,\; L(M, r)_2,\; L(M, r)_3,\; \dots\bigr)
$$
is a valid non-self-conjugate partition of $n$ with column lengths $\mu_n^t = (L(M, r), 1^\epsilon)$.

**Proof.** Since $N_9 = 45 < 46 \le n$, maximality of $M$ gives $M \ge 9$ and $N_M < n \le N_{M+1} = N_M + M + 1$, so $1 \le n - N_M \le M + 1$. Taking $\epsilon = 1$ when $n - N_M$ is odd and $\epsilon = 2$ when $n - N_M$ is even determines $\epsilon \in \{1, 2\}$ and $r = (n - N_M - \epsilon)/2$ uniquely, with $2r + \epsilon \le M + 1$, hence $r \le \lfloor (M + 1 - \epsilon)/2 \rfloor \le \lfloor M/2 \rfloor$.

For $r = 0$, $L = \rho_M$ is self-conjugate of size $N_M$. For $r \ge 1$, since $s \ge 1$, $b \ge 0$, and $M \ge 9$, the parts satisfy $M + b + s - 1 > M - 1 + b > M - 2 \ge 7 > 3 > 2 > 1$, so $L$ is a valid partition. Relative to $\rho_M = (M, M-1, M-2, \dots, 3, 2, 1)$, the increments to the first two parts sum to $(b + s - 1) + b = 2b + s - 1 = r$, and replacing $(2, 1)$ by $(2^{b+1}, 1^s)$ adds $2b + (s - 1) = r$, giving $|L| = N_M + 2r$. Counting parts of $L$ of size at least $j$ yields $M + b + s - 1$ for $j = 1$, $M - 1 + b$ for $j = 2$, $M + 1 - j$ for $3 \le j \le M - 2$ (the first two parts plus $M - 1 - j$ middle parts), $2$ for $M - 1 \le j \le M - 1 + b$ (the first two parts; $b + 1$ such indices), and $1$ for $M + b \le j \le M + b + s - 1$ ($s$ such indices). These match $L$ identically, so $L = L^t$.

Finally, adding $\epsilon$ cells to the first row of $L$ strictly increases its first part, preserving weak decrease and raising the total to $N_M + 2r + \epsilon = n$. Since $L = L^t$, the conjugate of $\mu_n$ appends $\epsilon$ height-$1$ columns to $L^t = L$, giving $\mu_n^t = (L, 1^\epsilon)$. In particular $(\mu_n)_1 = L_1 + \epsilon > L_1 = (\mu_n^t)_1$, so $\mu_n \neq \mu_n^t$. $\square$

## 3.2 Representation-theoretic toolkit and cyclic staircase input

We record the elementary Specht, Young, Littlewood--Richardson, and induction tools used in Sections 3.3--3.8, together with the sole imported non-classical theorem (Theorem 9).

Let $B$ be a finite set of positions and let $E$ be a complex vector space with ordered basis $e_1, \dots, e_D$. For an ordered block $A = (b_1, \dots, b_k)$ ($k \le D$) of distinct elements of $B$, define the column-alternating tensor
$$
v_A := \sum_{\pi \in S_k} \operatorname{sgn}(\pi)\, e_{\pi(1)} \otimes \cdots \otimes e_{\pi(k)} \in E^{\otimes A},
$$
with factor $e_{\pi(i)}$ placed at position $b_i$. For a set partition $\mathcal{A}$ of $B$ into ordered blocks, put $v_{\mathcal{A}} := \bigotimes_{A \in \mathcal{A}} v_A \in E^{\otimes B}$. Reordering positions within a block only changes $v_{\mathcal{A}}$ by a sign. The symmetric group $S_B$ acts on $E^{\otimes B}$ by permuting tensor factors; all regroupings of factors across disjoint position sets are canonical tensor identifications and introduce no signs.

**Lemma 7 (Alternating-block Specht realization and dual-polytabloid test).**

1. If the block sizes of $\mathcal{A}$ are the column lengths of a partition $\theta \vdash |B|$ (so $\theta$ has at most $D$ rows), then $\mathbb{C}[S_B] v_{\mathcal{A}} \cong S^\theta$.
2. Let $z \in E^{\otimes B}$ and $\theta \vdash |B|$ with at most $D$ rows. Then $S^\theta$ occurs in $\mathbb{C}[S_B] z$ if and only if $z$ has a nonzero evaluation pairing $\langle z, t \rangle \neq 0$ with a dual block tensor $t \in (E^*)^{\otimes B}$ whose block sizes are the column lengths of $\theta$, for some placement of the blocks on $B$ and some common ordered basis of $E^*$. For any fixed placement where such a basis exists, the pairing is nonzero for a generic ordered basis of $E^*$; finitely many separately nonzero pairings can be made simultaneously nonzero in one common generic ordered basis.

**Proof.** (1) Arrange the blocks of $\mathcal{A}$ as the columns of a tableau $T$ of shape $\theta$. Map each row tabloid $\{T'\}$ to the basis word in $E^{\otimes B}$ assigning letter $e_i$ to every position in row $i$ of $T'$. This $S_B$-equivariant map sends the standard polytabloid $e_T$ [Jam78, FH91, Sag01] to $v_{\mathcal{A}}$, which is nonzero because the initial row word (letter $e_i$ in row $i$) occurs with coefficient $1$ (only the identity permutation in the column stabilizer preserves it). Irreducibility of $S^\theta$ gives $\mathbb{C}[S_B] v_{\mathcal{A}} \cong S^\theta$.

(2) Given a dual block tensor $t$ of shape $\theta$ with $\langle z, t \rangle \neq 0$, part (1) shows that $\mathcal{T} = \mathbb{C}[S_B] t \subseteq (E^*)^{\otimes B}$ is isomorphic to $S^\theta$. The $S_B$-equivariant evaluation map $\Phi : \mathbb{C}[S_B] z \to \mathcal{T}^*$, $\Phi(x)(y) = \langle x, y \rangle$, is nonzero on $z$ because $\Phi(z)(t) = \langle z, t \rangle \neq 0$. Since $\mathcal{T}^* \cong S^\theta$ is irreducible, $\Phi$ is surjective, and semisimplicity gives $S^\theta \subset \mathbb{C}[S_B] z$. Conversely, by Schur--Weyl duality [FH91, Mac95], the $\theta$-isotypic component of $E^{\otimes B}$ is $S^\theta \otimes \mathbb{S}_\theta(E)$, and the $(S_B \times \mathrm{GL}(E^*))$-translates of a single nonzero dual block tensor $t$ span the dual isotypic component $(S^\theta)^* \otimes \mathbb{S}_\theta(E^*)$ because both factors are irreducible. Hence if $S^\theta$ occurs in $\mathbb{C}[S_B] z$, some basis and placement give $\langle z, t \rangle \neq 0$. Fixing a reference basis $(f_1, \dots, f_D)$ of $E^*$ and a block placement, any ordered basis takes the form $f'_i = \sum_{j=1}^D g_{ij} f_j$ with $g = (g_{ij}) \in \mathrm{GL}_D(\mathbb{C})$. Because the coordinates of $t(g)$ are polynomial in the entries of $g$, the contraction $P(g) := \langle z, t(g) \rangle \in \mathbb{C}[g_{ij}]$ is a polynomial in the $D^2$ matrix entries, and is not the zero polynomial once some $g \in \mathrm{GL}_D(\mathbb{C})$ gives $P(g) \neq 0$. Given finitely many separately nonzero pairings $P_1, \dots, P_m \in \mathbb{C}[g_{ij}] \setminus \{0\}$, the product $Q(g) := \det(g) \prod_{r=1}^m P_r(g)$ is a nonzero element of the integral domain $\mathbb{C}[g_{ij}]$, hence takes a nonzero value at some $g \in \mathbb{C}^{D^2}$; since $\det(g) \neq 0$, this matrix lies in $\mathrm{GL}_D(\mathbb{C})$ and makes all $P_r(g)$ simultaneously nonzero. $\square$

For outer tensor products $\boxtimes$ on disjoint position sets, write $c^{\gamma}_{\alpha, \beta}$ for the Littlewood--Richardson coefficient, i.e., the multiplicity of $S^\gamma$ in $\operatorname{Ind}_{S_{|\alpha|} \times S_{|\beta|}}^{S_{|\gamma|}}(S^\alpha \boxtimes S^\beta)$ [Jam78, Mac95, Sag01]. For positive integers $t, j$, let $\operatorname{pack}(t, j)$ denote the multiset of $j$ positive integers summing to $t$ and differing by at most $1$ (omitting zeros if $t < j$).

**Lemma 8 (Young prefix support, horizontal LR addition, and coordinate-sector induction).**

1. *(Young prefix support.)* Let $A$ be a finite multiset of positive integers summing to $n$, and let $\lambda_A$ be its decreasing rearrangement. Then $S^\nu$ occurs in $\operatorname{Ind}_{\prod_{a \in A} S_a}^{S_n} \mathbf{1}$ if and only if the column heights $h_1 \ge h_2 \ge \cdots$ of $\nu \vdash n$ satisfy
   $$
   \sum_{j=1}^{k} h_j \le P_A(k) := \sum_{a \in A} \min(k, a) \qquad \text{for all } k \ge 1.
   $$
   Moreover, $S^{\lambda_A}$ occurs with multiplicity $1$, and the induced trivial module for $\operatorname{pack}(t, j)$ has support equal to $\mathcal{H}_j(t) := \{\nu \vdash t : \ell(\nu) \le j\}$.
2. *(Horizontal addition.)* If $c^\gamma_{\alpha, \beta} > 0$ and $c^{\gamma'}_{\alpha', \beta'} > 0$, then $c^{\gamma + \gamma'}_{\alpha + \alpha',\, \beta + \beta'} > 0$, where addition of partitions is rowwise.
3. *(Coordinate-sector induction.)* Let a finite group $G$ act transitively on a finite set $\Omega$, and suppose a $G$-module decomposes as $T = \bigoplus_{A \in \Omega} T_A$ with $g T_A = T_{gA}$ for all $g \in G$ and $A \in \Omega$. Fix $D \in \Omega$ with stabilizer $H = \operatorname{Stab}_G(D)$, let $z \in T_D$, and set $A_0 = \mathbb{C}[H] z \subseteq T_D$. Then $\Phi : \mathbb{C}[G] \otimes_{\mathbb{C}[H]} A_0 \to \mathbb{C}[G] z$, $g \otimes a \mapsto ga$, is an isomorphism of $G$-modules; hence $\mathbb{C}[G] z \cong \operatorname{Ind}_H^G A_0$.

**Proof.** (1) By Young's rule [Jam78, Sag01], the constituents of $\operatorname{Ind}_{\prod_{a \in A} S_a}^{S_n} \mathbf{1}$ are precisely the $S^\nu$ with $\nu \unrhd \lambda_A$, and $S^{\lambda_A}$ has multiplicity $1$. Reversing dominance under conjugation gives $\nu \unrhd \lambda_A \iff \lambda_A^t \unrhd \nu^t$; since the $k$th prefix sum of $\lambda_A^t$ equals $\sum_{a \in A} \min(k, a) = P_A(k)$, this is the stated inequality. For $A = \operatorname{pack}(t, j)$, write $t = jq + r$ with $0 \le r < j$, so $A$ has $r$ parts equal to $q + 1$ and $j - r$ parts equal to $q$ (omitting zeros if $q = 0$). For $k \le q$, every part of $A$ is at least $k$, giving $P_A(k) = jk \le t$, whereas for $k \ge q + 1$, every part of $A$ is at most $k$, giving $P_A(k) = t \le jk$; hence $P_A(k) = \min(jk, t)$ for all $k \ge 1$. If $\ell(\nu) \le j$, then every column height satisfies $h_a \le j$, so $\sum_{a=1}^k h_a \le \min(jk, t) = P_A(k)$ for all $k \ge 1$. Conversely, if $\ell(\nu) > j$, then $t \ge \ell(\nu) \ge j + 1$, so $h_1 = \ell(\nu) > j = \min(j, t) = P_A(1)$, failing the $k = 1$ prefix inequality.

(2) By the Littlewood--Richardson rule [Mac95, Sag01], choose Littlewood--Richardson tableaux $T$ of shape $\gamma/\alpha$ with content $\beta$ and $T'$ of shape $\gamma'/\alpha'$ with content $\beta'$. Following Gutschwager [Gut11, Lemma 3.1] (arXiv:0904.4778v3), form a filling $S$ of shape $(\gamma + \gamma')/(\alpha + \alpha')$ and content $\beta + \beta'$ by taking in each row $j \ge 1$ the multiset union of the entries in row $j$ of $T$ and row $j$ of $T'$, arranged in weakly increasing order from left to right. To check strict increase down columns, pad row $j$ of $T$, $T'$, and $S$ with $\alpha_j$, $\alpha'_j$, and $\alpha_j + \alpha'_j$ zeros in the inner boxes, yielding multisets $\tilde{T}_j$, $\tilde{T}'_j$, and $\tilde{S}_j = \tilde{T}_j \cup \tilde{T}'_j$. A row-weakly-increasing filling of a skew diagram is strictly increasing down columns if and only if for every $j > 1$ and every integer $k \ge 1$, the number of entries $\le k$ in row $j$ is at most the number of entries $< k$ in row $j - 1$. Adding this inequality for $\tilde{T}$ and $\tilde{T}'$ shows that $\tilde{S}$ satisfies it as well, so $S$ is semistandard. Finally, ordering copies of each letter in row $j$ of $S$ with those from $T$ before those from $T'$ partitions the reverse row reading word of $S$ into two disjoint subsequences equal to the reverse row reading words of $T$ and $T'$. Every prefix of the reading word of $S$ therefore splits into a prefix of the reading word of $T$ and a prefix of the reading word of $T'$, each having a weakly decreasing letter-multiplicity vector; their sum is weakly decreasing, so $S$ is a Littlewood--Richardson tableau and $c^{\gamma + \gamma'}_{\alpha + \alpha', \beta + \beta'} \ge 1$.

(3) The map $\Phi$ is well-defined, $G$-equivariant, and surjective onto $\mathbb{C}[G] z$. For each $A \in \Omega$, choose $g_A \in G$ with $g_A D = A$, and let $\pi_A : T \to T_A$ be the sector projection. Because $g_A A_0 \subseteq T_A$ and the sectors $T_A$ are direct, $\Psi(y) := \sum_{A \in \Omega} g_A \otimes g_A^{-1} \pi_A(y)$ is independent of the choice of coset representatives $g_A$ and satisfies $\Phi \circ \Psi = \mathrm{id}$ and $\Psi \circ \Phi = \mathrm{id}$. $\square$

We also use two standard consequences of the Littlewood--Richardson rule [Mac95, Sag01]: Pieri's rule ($c^\gamma_{\alpha, (t)} > 0$ if and only if $\gamma/\alpha$ is a horizontal $t$-strip, with at most one box in each column), and rectangle complement duality (if $\alpha \subseteq (w^j)$ and $\beta_i = w - \alpha_{j+1-i}$, then $c^{(w^j)}_{\alpha, \beta} = 1$).

For $m \ge 1$, let $B_m = \{(i, j) \in \mathbb{Z}_{\ge 1}^2 : i + j \le m + 1\}$ be the cell set of the staircase $\rho_m$ (size $N_m$). Let $R_m$ and $C_m$ be the row and column set partitions of $B_m$ ordered by increasing $j$ and increasing $i$, respectively, in the alphabet $e_1, \dots, e_m$, and define the cyclic $S_{B_m}$-module
$$
w_m := v_{R_m} \otimes v_{C_m}, \qquad W_m := \mathbb{C}[S_{B_m}] w_m \subseteq S^{\rho_m} \otimes S^{\rho_m}
$$
under the diagonal position action of $S_{B_m}$.

**Theorem 9 (Cyclic staircase support; imported from [OAI26b, Theorem 3.1]).** For every integer $m \ge 1$ and every partition $\alpha \vdash N_m$, the Specht module $S^\alpha$ occurs as a constituent of the cyclic module $W_m$.

**Remark on provenance and exact Lean-to-paper correspondence of Theorem 9.** Theorem 9 is the sole non-classical external theorem imported in the proof of Theorem 1. In the Apache-2.0 repository `openai/math` (commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}), it is Theorem 3.1 of the unrefereed preprint [OAI26b] (the first theorem in Section 3, \nolinkurl{build/sections/dominance.tex}, label \nolinkurl{thm:cyclic-saxl} under section-numbered theorems) and is formally proved in Lean 4 as \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture} (\nolinkurl{OAI/RepresentationTheory/Saxl/Main.lean:82}). We verify directly that the Lean statement matches our module $W_m = \mathbb{C}[S_{B_m}](v_{R_m} \otimes v_{C_m})$ definition by definition (every `Model.lean` primitive listed below matches \nolinkurl{ComparatorChallenges/Saxl.lean} verbatim):

- `staircase m` (`Model.lean:97`) defines the 0-indexed cell set $\{(i, j) \in \mathbb{N}^2 : i + j < m\}$ of cardinality $N_m$, matching $B_m$ after shifting indices by $+1$.
- `WordSpace n d` and `wordRep n d` (`Model.lean:14, 17`) define $(\mathbb{C}^d)^{\otimes n}$ with the position-permuting action $g e_a = e_{a \circ g^{-1}}$.
- `stairTableau m` (defined via `canonicalTableau` on `staircase m`, \nolinkurl{StaircaseTensor.lean:85}) fixes a bijection $\operatorname{Fin} N_m \simeq B_m$. Its `rowWord` (`Model.lean:50`) assigns row index $i$ to cell $(i, j)$ and its `columnGroup` (`Model.lean:55`) stabilizes column index $j$, so `polytabloid` applied to `stairTableau m` (`Model.lean:68`) alternates $\{0, \dots, m - 1 - j\}$ along each column $j$---matching $v_{C_m}$ up to 0/1 shift and fixed cell numbering.
- `staircaseSwap m` (\nolinkurl{StaircaseTensor.lean:75}) transposes $(i, j) \mapsto (j, i)$, and `stairRowTableau m` (\nolinkurl{StaircaseTensor.lean:88}) composes `stairTableau m` with `staircaseSwap m`. Its `rowWord` assigns column index $j$ and its `columnGroup` stabilizes row index $i$, so `polytabloid` applied to `stairRowTableau m` alternates $\{0, \dots, m - 1 - i\}$ along each row $i$---matching $v_{R_m}$.
- `staircaseWord m` (\nolinkurl{StaircaseTensor.lean:91}) applies the $S_{N_m}$-equivariant position-regrouping isomorphism \nolinkurl{wordTensorIntertwiner} (\nolinkurl{StaircaseTensor.lean:38}, line 62) to the tensor product of the two polytabloids for `stairRowTableau m` and `stairTableau m`, matching $w_m = v_{R_m} \otimes v_{C_m}$.
- `staircaseCyclic m` (\nolinkurl{StaircaseTensor.lean:94}), defined as the `cyclic` span of `staircaseWord m` in `wordRep`, is identically our cyclic module $W_m = \mathbb{C}[S_{B_m}] w_m$, embedded injectively into the tensor square of `spechtRep` on `stairTableau m` via `staircaseToTensor m` (\nolinkurl{CyclicTensor.lean:114}).
- `CyclicSaxlConjecture` (\nolinkurl{CyclicTensor.lean:140}, proved by \nolinkurl{cyclic_saxl_conjecture} at `Main.lean:82`) asserts for every $m \ge 1$ and every `YoungDiagram` $\mu$ with $|\mu| = N_m$ the existence of a nonzero \nolinkurl{Representation.IntertwiningMap} from `spechtRep` of `canonicalTableau` on $\mu$ (isomorphic to $S^\mu$ via Lemma 7(1)) into the representation of `staircaseCyclic m`, i.e., $S^\mu$ occurs in $W_m$.

As documented in Section 4.3 and `lean_audit/`, we built all 38 transitive \nolinkurl{OAI.RepresentationTheory.Saxl.*} modules locally under Lean `v4.34.1`, verified `#print axioms` (standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`), and replayed all 38 modules through `leanchecker`. We note explicitly that \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture} is an internal proved theorem outside \nolinkurl{ComparatorChallenges/Saxl.lean} (which specifies the weaker corollary \nolinkurl{OAI.Saxl.saxl_conjecture}, `Main.lean:88`, built on the exact same `Model.lean` definitions).

## 3.3 Marked-letter triangle quotient, odd-path contractions, and attachment support

Fix $n \ge 46$ and its canonical parameters $(M, r, \epsilon)$, self-conjugate base $L = L(M, r)$, and non-self-conjugate candidate $\mu_n = (L_1 + \epsilon, L_2, \dots)$ from Lemma 6. Let $B(L)$ be the set of cells of $L$ (indexed from $1$) and put
$$
B' := B(L) \sqcup \{\star_1, \dots, \star_\epsilon\}, \qquad |B'| = n.
$$
Let $R'$ consist of the row blocks of $B(L)$ (ordered by increasing $j$) together with the $\epsilon$ singleton blocks $\{\star_1\}, \dots, \{\star_\epsilon\}$, and let $C'$ consist of the column blocks of $B(L)$ (ordered by increasing $i$) together with the same $\epsilon$ singleton blocks $\{\star_1\}, \dots, \{\star_\epsilon\}$. Set $\ell = L_1$. Because $L = L^t$, both $R'$ and $C'$ have block-length multiset $(L, 1^\epsilon) = \mu_n^t$. By Lemma 7(1), both
$$
v_{R'} = v_{R(L)} \otimes e_1^{\otimes \epsilon}, \qquad v_{C'} = v_{C(L)} \otimes e_1^{\otimes \epsilon}
$$
generate copies of $S^{\mu_n}$ inside $E^{\otimes B'}$ ($E = \mathbb{C}^\ell$). Define the cyclic diagonal $S_{B'}$-submodule
$$
w_{\mu_n} := v_{R'} \otimes v_{C'}, \qquad W_{\mu_n} := \mathbb{C}[S_{B'}] w_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}.
$$
Let $D := \{(i, j) \in B(L) : i + j \le M - 1\} = B_{M-2}$ (size $N_{M-2}$), $F := B(L) \setminus D$ (size $K + 2r$), and $F' := F \sqcup \{\star_1, \dots, \star_\epsilon\}$ (size $K + 2r + \epsilon$).

**Lemma 10 (Marked-letter triangle quotient for non-self-conjugate $\mu_n$).** There is a surjective $S_{B'}$-equivariant map
$$
W_{\mu_n} \twoheadrightarrow \operatorname{Ind}_{S_D \times S_{F'}}^{S_{B'}}\bigl(W_{M-2} \boxtimes U_{F'}\bigr),
$$
where $W_{M-2}$ is the cyclic staircase module of Theorem 9 and $U_{F'} := \mathbb{C}[S_{F'}] u_{F'}$ is generated by $u_{F'} = u_F \otimes (e_1 \otimes e_1)^{\otimes \epsilon}$, with $u_F$ the product of the row and column block alternations on $F$ using initial lists of the unmarked alphabet on each remaining block. Consequently, if $\mu' \subseteq \lambda$ is a partition of $|F'| = K + 2r + \epsilon$ such that $S^{\mu'}$ occurs in $U_{F'}$, then $S^\lambda$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$.

**Proof.** Define the marked subset $\mathcal{M} \subset \{1, \dots, \ell\}$ of size $M - 2$ by $\mathcal{M} = \{3, 4, \dots, M\}$ when $r = 0$, and $\mathcal{M} = \{3, 4, \dots, M - 1\} \cup \{M + b\}$ when $r \ge 1$ (which equals $\{3, \dots, M\}$ if $b = 0$), and put $\mathcal{U} := \{1, \dots, \ell\} \setminus \mathcal{M}$. In every case $1, 2 \in \mathcal{U}$, so $\mathcal{U}$ in its inherited order begins $(1, 2, \dots)$. Count the marked letters $t_i := |\{1, \dots, L_i\} \cap \mathcal{M}|$ in each block $1 \le i \le \ell$:

- For $r = 0$, $L_i = M + 1 - i$, giving $t_i = \max(M - 1 - i, 0)$ marked letters.
- For $r \ge 1$: $L_1 = M + b + s - 1 \ge M + b$ gives $t_1 = M - 2$; $L_2 = M - 1 + b < M + b$ gives $t_2 = M - 3$; $L_i = M + 1 - i \in \{3, \dots, M - 2\}$ for $3 \le i \le M - 2$ gives $t_i = M - 1 - i$; and $L_i \le 2$ for $i \ge M - 1$ gives $t_i = 0$.
- Each extra singleton block $\{\star_k\}$ ($1 \le k \le \epsilon$) has length $1$ and carries only the unmarked letter $1 \in \mathcal{U}$, so its marked count is $t_{\star_k} = 0$.

Because intersecting any initial interval $\{1, \dots, L_i\}$ with a subset of $\{1, \dots, \ell\}$ yields an initial prefix of that subset in its inherited order, every block of $R'$ and $C'$ intersects both $\mathcal{M}$ and $\mathcal{U}$ in an initial prefix of their respective inherited orders.

Identify $E^{\otimes B'} \otimes E^{\otimes B'} \cong (E \otimes E)^{\otimes B'}$ and let $P_{\mathcal{M}}$ be the $S_{B'}$-equivariant coordinate projection retaining precisely those pair-letter words whose two letters at every position have the same marking status (both in $\mathcal{M}$, or both in $\mathcal{U}$). Consider any basis pair word appearing with nonzero coefficient in $P_{\mathcal{M}}(w_{\mu_n})$, and let $A \subseteq B'$ be its set of positions carrying marked letters (the same set in both layers by definition of $P_{\mathcal{M}}$). Because $t_{\star_k} = 0$ for all $k$, no $\star_k$ belongs to $A$, so $A \subseteq B(L)$. On $B(L)$, row $i$ of $v_{R(L)}$ uses $\{1, \dots, L_i\}$ bijectively and therefore places exactly $t_i$ cells of $A$ in row $i$; symmetrically, column $j$ of $v_{C(L)}$ places exactly $t_j$ cells of $A$ in column $j$. Write $c_{j, k}(A) := |\{i \le k : (i, j) \in A\}|$ for the number of cells of $A$ in column $j$ and rows $1, \dots, k$. Trivially $c_{j, k}(A) \le \min(k, t_j)$ (at most $k$ rows exist in $\{1, \dots, k\}$, and at most $t_j$ cells of $A$ lie in column $j$). For every $1 \le k \le M - 2$, counting cells of $A$ in rows $1, \dots, k$ by rows gives
$$
\sum_{j=1}^{\ell} c_{j, k}(A) = \sum_{i=1}^{k} t_i = \sum_{i=1}^{k} (M - 1 - i) = k(M - 1) - \frac{k(k + 1)}{2}.
$$
On the other hand, since $t_j = M - 1 - j$ for $1 \le j \le M - 2$ and $t_j = 0$ for $j \ge M - 1$, splitting the upper-bound sum at $M - 1 - j \ge k$ (namely $1 \le j \le M - 1 - k$) and $M - 1 - j < k$ (namely $M - k \le j \le M - 2$) gives
$$
\sum_{j=1}^{\ell} \min(k, t_j) = k(M - 1 - k) + \sum_{a=1}^{k-1} a = k(M - 1) - \frac{k(k + 1)}{2} = \sum_{j=1}^{\ell} c_{j, k}(A).
$$
Since every difference $\min(k, t_j) - c_{j, k}(A)$ is nonnegative, $c_{j, k}(A) = \min(k, t_j)$ for all $1 \le j \le \ell$ and all $1 \le k \le M - 2$. For each $1 \le j \le M - 2$, setting $k = t_j = M - 1 - j \in \{1, \dots, M - 2\}$ gives $c_{j, t_j}(A) = t_j$, forcing all $t_j$ cells of $A$ in column $j$ to occupy $\{(1, j), \dots, (M - 1 - j, j)\}$. For $j \ge M - 1$, $t_j = 0$, so column $j$ contains no cells of $A$. Hence $A = \{(i, j) \in B(L) : i + j \le M - 1\} = B_{M-2} = D$ uniquely.

We now verify the exact factorization and sign cancellation on $D \sqcup F'$. For each $1 \le i \le \ell$, the $i$th row block $R_i = \bigl((i, 1), \dots, (i, L_i)\bigr)$ splits into its initial marked segment $R_i \cap D = \bigl((i, 1), \dots, (i, t_i)\bigr)$ and its unmarked suffix $R_i \cap F = \bigl((i, t_i + 1), \dots, (i, L_i)\bigr)$. Let $m_1 < \cdots < m_{t_i}$ be the elements of $\{1, \dots, L_i\} \cap \mathcal{M}$ and $u_1 < \cdots < u_{L_i - t_i}$ the elements of $\{1, \dots, L_i\} \cap \mathcal{U}$, and let $\tau_i \in S_{L_i}$ be the fixed shuffle permutation defined by $\tau_i(a) = m_a$ ($1 \le a \le t_i$) and $\tau_i(t_i + b) = u_b$ ($1 \le b \le L_i - t_i$). Every permutation $\pi \in S_{L_i}$ placing $\mathcal{M}$ on $R_i \cap D$ and $\mathcal{U}$ on $R_i \cap F$ factors uniquely as $\pi = \tau_i \circ (\alpha \times \beta)$ with $\alpha \in S_{t_i}$ acting on $\{1, \dots, t_i\}$ and $\beta \in S_{L_i - t_i}$ acting on $\{t_i + 1, \dots, L_i\}$, with $\operatorname{sgn}(\pi) = \operatorname{sgn}(\tau_i)\operatorname{sgn}(\alpha)\operatorname{sgn}(\beta)$. Summing over $(\alpha, \beta)$ factors the marked-on-$D$, unmarked-on-$F$ part of $v_{R_i}$ as $\operatorname{sgn}(\tau_i)\, v_{R_i \cap D}^{\mathcal{M}} \otimes v_{R_i \cap F}^{\mathcal{U}}$, where $v_{R_i \cap D}^{\mathcal{M}}$ alternates $(m_1, \dots, m_{t_i})$ on $R_i \cap D$ and $v_{R_i \cap F}^{\mathcal{U}}$ alternates $(u_1, \dots, u_{L_i - t_i})$ on $R_i \cap F$. Because $\tau_i$ depends only on the block length $L_i$ and $\mathcal{M}$, and because $L = L^t$ implies that the $i$th column block $C_i$ has the identical length $L_i$ and identical initial marked segment $C_i \cap D = \bigl((1, i), \dots, (t_i, i)\bigr)$, the column block $C_i$ produces the identical shuffle sign $\operatorname{sgn}(\tau_i)$. Multiplying over $1 \le i \le \ell$, the total shuffle sign in $P_{\mathcal{M}}(v_{R(L)} \otimes v_{C(L)})$ is $\prod_{i=1}^\ell \operatorname{sgn}(\tau_i)^2 = +1$. On the $\epsilon$ singleton positions $\star_1, \dots, \star_\epsilon$, only $e_1 \otimes e_1$ occurs. Relabeling $\mathcal{M}$ order-preservingly by $1, \dots, M - 2$ and $\mathcal{U}$ order-preservingly by $1, 2, \dots$ (fixing $1$ and $2$) yields $P_{\mathcal{M}}(w_{\mu_n}) = w_{M-2} \otimes u_{F'}$, where $u_{F'} = u_F \otimes (e_1 \otimes e_1)^{\otimes \epsilon}$.

Let $V_{\mathrm{mark}}$ and $V_{\mathrm{unmark}}$ be the spans of pair letters with both letters in $\mathcal{M}$ or both in $\mathcal{U}$, respectively. For each subset $A \subseteq B'$ of size $|D|$, set $T_A = V_{\mathrm{mark}}^{\otimes A} \otimes V_{\mathrm{unmark}}^{\otimes (B' \setminus A)}$. These coordinate sectors are direct with $g T_A = T_{gA}$, the stabilizer of $D$ is $S_D \times S_{F'}$, and $P_{\mathcal{M}}(w_{\mu_n}) \in T_D$ generates $W_{M-2} \boxtimes U_{F'}$ under $S_D \times S_{F'}$. Lemma 8(3) gives $P_{\mathcal{M}}(W_{\mu_n}) \cong \operatorname{Ind}_{S_D \times S_{F'}}^{S_{B'}}(W_{M-2} \boxtimes U_{F'})$.

Finally, if $\mu' \subseteq \lambda$ with $|\mu'| = |F'|$ and $S^{\mu'} \subset U_{F'}$, iterated branching gives $S^{\mu'} \subset \operatorname{Res}_{S_{F'}}^{S_{B'}}(S^\lambda)$, so some $\alpha \vdash |D|$ satisfies $c^\lambda_{\alpha, \mu'} > 0$. Because $M - 2 \ge 7 \ge 1$, Theorem 9 supplies $S^\alpha \subset W_{M-2}$, so $S^\lambda$ occurs in $\operatorname{Ind}_{S_D \times S_{F'}}^{S_{B'}}(W_{M-2} \boxtimes U_{F'})$ and therefore in $W_{\mu_n}$ by complete reducibility. $\square$

Next we prove the odd-path contraction lemma (adapting [OAI26b, Section 5] and [OAI26a, Lemma 4.5]), emphasizing the conjugation property $N_1 = Q I Q^{-1} = I$ that makes our singleton extension exact.

**Lemma 11 (Odd-path contraction and Pauli-basis conjugation).** Let $k = 2t + 1$ with $t \ge 0$, and let $P = \mathbb{C}^2 \otimes \mathbb{C}^2$ with basis $e_a \otimes e_c$ ($a, c \in \{1, 2\}$). On positions $1, \dots, k$, define $u \in P^{\otimes k}$ by placing alternating pairs on $(2,3), (4,5), \dots, (k-1, k)$ with singleton letter $1$ at position $1$ in the first layer, and alternating pairs on $(1,2), (3,4), \dots, (k-2, k-1)$ with singleton letter $1$ at position $k$ in the second layer. Identify $P^*$ with $\mathrm{Mat}_2(\mathbb{C})$ via $\langle e_a \otimes e_c, Y \rangle = Y_{ac}$. Then:

1. For any $Y_1, \dots, Y_k \in \mathrm{Mat}_2(\mathbb{C})$,
   $$
   \langle u, Y_1 \otimes \cdots \otimes Y_k \rangle = (-1)^t \bigl[Y_1 \operatorname{adj}(Y_2) Y_3 \operatorname{adj}(Y_4) \cdots \operatorname{adj}(Y_{k-1}) Y_k\bigr]_{11},
   $$
   where $\operatorname{adj}\!\left(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\right) = \left(\begin{smallmatrix} d & -b \\ -c & a \end{smallmatrix}\right) = \operatorname{tr}(Y) I - Y$.
2. For any ordered list of column heights $a_1, \dots, a_c$ with $1 \le a_j \le 4$ and $\sum_{j=1}^c a_j = k$, place the dual columns consecutively along positions $1, \dots, k$. There exists $Q \in \mathrm{GL}_2(\mathbb{C})$ such that in the ordered basis $N_i = Q M_i Q^{-1}$ ($i = 1, 2, 3, 4$) of $P^*$, where
   $$
   M_1 = I, \qquad M_2 = Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad M_3 = T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad M_4 = J = ZT = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix},
   $$
   the resulting dual polytabloid $t_N$ satisfies $\langle u, t_N \rangle \neq 0$, and moreover $N_1 = Q I Q^{-1} = I$ satisfies $[N_1]_{11} = 1$. In particular, $\mathbb{C}[S_k] u$ contains every $S^\theta$ with $\theta \vdash k$ and $\ell(\theta) \le 4$, and finitely many odd paths and ordered column lists can be made simultaneously nonzero in one common generic ordered basis of $P^*$.

**Proof.** (1) The coefficient of an alternating pair in path order is $J_{ab}$, while the singleton blocks fix $a_1 = 1$ and $b_k = 1$. Expanding the $t$ pairs in each layer yields
$$
\langle u, Y_1 \otimes \cdots \otimes Y_k \rangle = \bigl[Y_1 J Y_2^{\mathsf T} J Y_3 \cdots J Y_{k-1}^{\mathsf T} J Y_k\bigr]_{11}.
$$
Direct multiplication confirms $J Y^{\mathsf T} J = -\operatorname{adj}(Y)$ for every $Y \in \mathrm{Mat}_2(\mathbb{C})$, and there are $t$ even positions, giving $(-1)^t$ (and holding trivially for $k = 1$ with $t = 0$).

(2) The matrices $M_1, M_2, M_3, M_4$ form a basis of $\mathrm{Mat}_2(\mathbb{C})$: $M_2, M_3, M_4$ are traceless, invertible ($Z^2 = T^2 = I$, $J^2 = -I$), and pairwise anticommuting, and $\operatorname{adj}(M_1) = M_1$ while $\operatorname{adj}(M_i) = -M_i$ for $i \in \{2, 3, 4\}$. Define $D_q(Y) = Y$ for odd $q$ and $D_q(Y) = \operatorname{adj}(Y)$ for even $q$. For a consecutive segment of length $a \in \{1, 2, 3, 4\}$ starting at position $p$, put
$$
A_{a, p} := \sum_{\pi \in S_a} \operatorname{sgn}(\pi)\, D_p(M_{\pi(1)}) D_{p+1}(M_{\pi(2)}) \cdots D_{p+a-1}(M_{\pi(a)}).
$$
Let $e$ be the number of even positions in $\{p, \dots, p + a - 1\}$, and let $\delta = 1$ if $p$ is even and $\delta = 0$ if $p$ is odd. In any summand $\pi$, let $j$ be the local slot of $M_1 = I$. Moving $I$ from slot $1$ to slot $j$ contributes $(-1)^{j-1}$ to $\operatorname{sgn}(\pi)$ without changing the matrix product, while reordering the remaining pairwise-anticommuting matrices from $\{M_2, \dots, M_a\}$ multiplies by their exact permutation sign; hence $\operatorname{sgn}(\pi) M_{\pi(1)} \cdots M_{\pi(a)} = (-1)^{j-1} M_1 \cdots M_a$. Meanwhile, $D$ negates every matrix except $I$, contributing $(-1)^{e - \varepsilon_j}$ where $\varepsilon_j \equiv \delta + j - 1 \pmod 2$ records whether $p + j - 1$ is even. Thus every summand equals $(-1)^{e - \delta} M_1 \cdots M_a$, giving
$$
A_{a, p} = a!\, (-1)^{e - \delta} M_1 \cdots M_a,
$$
whose values for $a = 1, 2, 3, 4$ are $I$, $\mp 2Z$, $-6J$, and $\mp 24I$, all invertible.

Summing over permutations independently in each consecutive segment factors $\langle u, t_M \rangle = (-1)^t [B]_{11}$, where $B = A_{a_1, p_1} A_{a_2, p_2} \cdots A_{a_c, p_c}$ is invertible. Pick an eigenvector $v \in \mathbb{C}^2$ of $B$ with nonzero eigenvalue $\beta$, and choose $Q \in \mathrm{GL}_2(\mathbb{C})$ with $Qv = e_1$. Since $\operatorname{adj}(Q Y Q^{-1}) = \operatorname{tr}(Y)I - Q Y Q^{-1} = Q \operatorname{adj}(Y) Q^{-1}$, replacing $M_i$ by $N_i = Q M_i Q^{-1}$ replaces $B$ by $Q B Q^{-1}$, giving
$$
\langle u, t_N \rangle = (-1)^t [Q B Q^{-1}]_{11} = (-1)^t \beta \neq 0.
$$
Simultaneously $N_1 = Q I Q^{-1} = I$, so $[N_1]_{11} = 1$. The final statements follow from Lemma 7(2). $\square$

We next prove the two-row attachment support lemma (adapting [OAI26a, Lemmas 4.6 and 4.7]).

**Lemma 12 (One-copy and two-copy attachment support).** Let $b \ge 0$, $\delta \in \{0, 1\}$, $r = 2b + \delta$, and let $E = (b + \delta, b)$ (omitting zero parts, so $|E| = r$). Let $Z_E$ be the cyclic $S_{|E|}$-module generated by the row-column alternating tensor $v_{R(E)} \otimes v_{C(E)}$.

1. *(One extra copy.)* The sign twist $Z_E \otimes \operatorname{sgn}$ contains $S^\alpha$ for every $\alpha \vdash r$ with $\ell(\alpha) \le 4$ such that all row lengths of $\alpha$ are even (when $\delta = 0$) or exactly one row length of $\alpha$ is odd (when $\delta = 1$).
2. *(Two extra copies.)* On two disjoint copies $E_+ \sqcup E_-$ of $E$ in disjoint alphabets $X_+$, $X_-$ (with $z_+$ the row-column alternating tensor on $E_+$ and $z_-$ the layer-swapped tensor on $E_-$), the cyclic $S_{2r}$-module $\mathbb{C}[S_{E_+ \sqcup E_-}](z_+ \otimes z_-)$ contains $S^\eta$ for every partition $\eta \vdash 2r$ whose column heights are all even and whose number of columns is at most $8$.

**Proof.** (1) The case $r = 0$ is immediate, so assume $r \ge 1$. Write $v = v_{R(E)}$ (generating $V_v \cong S^{E^t}$) and $p = v_{C(E)}$ (generating $V_p \cong S^E$), and let $H \le S_r$ be the column stabilizer of $E$ (permuting positions within each short column of $E$). Then $hp = \operatorname{sgn}(h) p$ for all $h \in H$, so signed averaging gives
$$
\sum_{h \in H} \operatorname{sgn}(h)\, h(v \otimes p) = \left(\sum_{h \in H} h v\right) \otimes p =: v_0 \otimes p \in Z_E.
$$
The word assigning letter $j$ to every cell in column $j$ of $E$ is $H$-fixed and appears with coefficient $1$ in $v$, so it appears with coefficient $|H|$ in $v_0$; hence $v_0 \neq 0$.

Choose an $S_r$-isomorphism $\phi : V_v \otimes \operatorname{sgn} \xrightarrow{\sim} V_p$. By Frobenius reciprocity and the diagonal multiplicity $1$ in Lemma 8(1) (as $H$ has block sizes $E^t$ and $V_p \otimes \operatorname{sgn} \cong S^{E^t}$),
$$
\dim \operatorname{Hom}_H(\operatorname{sgn}|_H, \operatorname{Res}_H^{S_r} V_p) = \dim \operatorname{Hom}_{S_r}(\operatorname{Ind}_H^{S_r} \mathbf{1}, V_p \otimes \operatorname{sgn}) = 1.
$$
Since $v_0 \neq 0$ is $H$-fixed, $\phi(v_0 \otimes \zeta) = c p$ for a basis vector $\zeta$ of $\operatorname{sgn}$ and a nonzero scalar $c$. Thus $(\phi \otimes \mathrm{id}) : (V_v \otimes V_p) \otimes \operatorname{sgn} \xrightarrow{\sim} V_p \otimes V_p$ sends $(v_0 \otimes p) \otimes \zeta$ to $c(p \otimes p)$, showing that $Z_E \otimes \operatorname{sgn}$ contains an abstract copy of $\mathbb{C}[S_r](p \otimes p)$.

Regrouping $p \otimes p \in (\mathbb{C}^2 \otimes \mathbb{C}^2)^{\otimes r}$ by positions, each of the $b$ length-$2$ columns of $E$ contributes the symmetric tensor
$$
H_0 = e_{11} \otimes e_{22} + e_{22} \otimes e_{11} - e_{12} \otimes e_{21} - e_{21} \otimes e_{12} \in \operatorname{Sym}^2(\mathbb{C}^4)
$$
(where $e_{ac} = e_a \otimes e_c$), and when $\delta = 1$ the length-$1$ column contributes $v_* = e_{11} \neq 0$. Thus $p \otimes p$ is identified with $H_0^{\otimes b}$ (when $\delta = 0$) or $H_0^{\otimes b} \otimes v_*$ (when $\delta = 1$). In the dual basis $(e_{11}^*, e_{22}^*, e_{12}^*, e_{21}^*)$ of $(\mathbb{C}^4)^*$, define four covectors
$$
f_1 = \frac{1}{\sqrt{2}}(e_{11}^* + e_{22}^*), \quad f_2 = \frac{i}{\sqrt{2}}(e_{11}^* - e_{22}^*), \quad f_3 = \frac{i}{\sqrt{2}}(e_{12}^* + e_{21}^*), \quad f_4 = \frac{1}{\sqrt{2}}(e_{12}^* - e_{21}^*).
$$
Direct evaluation verifies that $(f_1, f_2, f_3, f_4)$ is an orthonormal basis for the symmetric bilinear pairing induced by $H_0$:
$$
\langle H_0, f_p \otimes f_q \rangle = \delta_{pq} \qquad (1 \le p, q \le 4),
$$
and moreover $\langle v_*, f_1 \rangle = \langle e_{11}, f_1 \rangle = 1/\sqrt{2} \neq 0$. Let $m_h := \alpha_h - \alpha_{h+1}$ ($h = 1, 2, 3, 4$, with $\alpha_5 = 0$) be the number of columns of $\alpha$ of height $h$.

- **Case $\delta = 0$:** Every row $\alpha_h$ is even, so every $m_h$ is even, and the columns of $\alpha$ partition into $m$ equal-height pairs $(C_s, C'_s)$ ($1 \le s \le m$) of heights $h_s \le 4$ with $\sum_{s=1}^m h_s = b$. Assign the $b$ copies of $H_0$ to the $b$ disjoint cell pairs $\{(u, C_s), (u, C'_s)\}$ ($1 \le s \le m$, $1 \le u \le h_s$), and let $t_\alpha$ be the dual polytabloid of shape $\alpha$ on those columns in the ordered basis $(f_1, f_2, f_3, f_4)$. Because the $b$ copies of $H_0$ occupy disjoint cell pairs, the contraction factors over column pairs:
  $$
  \begin{aligned}
  \langle H_0^{\otimes b}, t_\alpha \rangle &= \prod_{s=1}^{m} \left(\sum_{\pi, \sigma \in S_{h_s}} \operatorname{sgn}(\pi)\operatorname{sgn}(\sigma) \prod_{u=1}^{h_s} \langle H_0, f_{\pi(u)} \otimes f_{\sigma(u)} \rangle\right) \\
  &= \prod_{s=1}^{m} \left(\sum_{\pi \in S_{h_s}} \operatorname{sgn}(\pi)^2\right) = \prod_{s=1}^{m} h_s! \neq 0.
  \end{aligned}
  $$
- **Case $\delta = 1$:** Exactly one row $\alpha_a$ ($a \in \{1, 2, 3, 4\}$) is odd while $\alpha_j$ is even for $j \neq a$. Hence $m_a = \alpha_a - \alpha_{a+1}$ is odd, $m_{a-1} = \alpha_{a-1} - \alpha_a$ is odd when $a \ge 2$, and every other $m_h$ is even. Partition the columns of $\alpha$ into $m$ equal-height pairs $(C_s, C'_s)$ ($1 \le s \le m$, heights $h_s \le 4$) together with one exceptional pair $(C_0, C'_0)$ of heights $(a, a - 1)$ (where $C'_0$ is empty if $a = 1$), so $(a - 1) + \sum_{s=1}^m h_s = b$. Permute $(f_1, f_2, f_3, f_4)$ into an ordered basis $(\tilde{f}_1, \tilde{f}_2, \tilde{f}_3, \tilde{f}_4)$ with $\tilde{f}_a = f_1$, preserving $\langle H_0, \tilde{f}_p \otimes \tilde{f}_q \rangle = \delta_{pq}$ while setting $\gamma := \langle v_*, \tilde{f}_a \rangle = 1/\sqrt{2} \neq 0$. Place $v_*$ on the bottom cell $(a, C_0)$, place $a - 1$ copies of $H_0$ on $\{(u, C_0), (u, C'_0)\}$ ($1 \le u \le a - 1$), and place the remaining copies of $H_0$ on $\{(u, C_s), (u, C'_s)\}$ ($1 \le s \le m$, $1 \le u \le h_s$). On the exceptional pair $(C_0, C'_0)$, the factor in $\langle H_0^{\otimes b} \otimes v_*, t_\alpha \rangle$ is
  $$
  \sum_{\pi \in S_a} \sum_{\sigma \in S_{a-1}} \operatorname{sgn}(\pi)\operatorname{sgn}(\sigma)\, \langle v_*, \tilde{f}_{\pi(a)} \rangle \prod_{u=1}^{a-1} \langle H_0, \tilde{f}_{\pi(u)} \otimes \tilde{f}_{\sigma(u)} \rangle.
  $$
  A term $(\pi, \sigma)$ is nonzero only when $\pi(u) = \sigma(u) \in \{1, \dots, a - 1\}$ for all $1 \le u \le a - 1$, which uniquely forces $\pi(a) = a$ and $\operatorname{sgn}(\pi) = \operatorname{sgn}(\sigma)$, so $\operatorname{sgn}(\pi)\operatorname{sgn}(\sigma) = +1$. Thus the exceptional factor equals $(a - 1)!\, \gamma = (a - 1)!/\sqrt{2}$, and the total contraction is
  $$
  \langle H_0^{\otimes b} \otimes v_*, t_\alpha \rangle = \frac{(a - 1)!}{\sqrt{2}} \prod_{s=1}^{m} h_s! \neq 0.
  $$

Lemma 7(2) yields $S^\alpha \subset \mathbb{C}[S_r](p \otimes p) \subseteq Z_E \otimes \operatorname{sgn}$.

(2) The case $r = 0$ is trivial. For $r \ge 1$, because $X_+$ and $X_-$ are disjoint alphabets, Lemma 8(3) identifies $\mathbb{C}[S_{E_+ \sqcup E_-}](z_+ \otimes z_-) \cong \operatorname{Ind}_{S_r \times S_r}^{S_{2r}}(Z_E \boxtimes Z_E)$ (interchanging layers on $E_-$ preserves $Z_E$ up to isomorphism). Put $\theta = \eta^t$; then $\theta$ has at most $8$ rows and every row length of $\theta$ is even. Grouping its columns into adjacent pairs writes $\theta$ as a rowwise sum of double columns $\theta = (2^{j_1}) + \cdots + (2^{j_a})$ with $1 \le j_i \le 8$ and $\sum_{i=1}^a j_i = r$. For any $j \le 8$ and $u = \lfloor j/2 \rfloor$, $v = \lceil j/2 \rceil$ (both $\le 4$), Pieri's rule gives $c^{(1^j)}_{(1^u), (1^v)} = 1$, so horizontal addition (Lemma 8(2)) gives $c^{(2^j)}_{(2^u), (2^v)} > 0$.
- If $r$ is even, an even number of the $j_i$ are odd. Alternating $(u, v)$ and $(v, u)$ on the odd $j_i$ and applying Lemma 8(2) gives partitions $\alpha, \beta \vdash r$ with $\ell(\alpha), \ell(\beta) \le 4$, all row lengths even, and $c^\theta_{\alpha, \beta} > 0$.
- If $r$ is odd, reserve one odd height $j = 2k + 1$ ($0 \le k \le 3$) and set $\kappa = (2^k, 1) \vdash j$. Because $\kappa$ is its own rotated complement in the rectangle $(2^{2k+1})$, rectangle complement duality gives $c^{(2^{2k+1})}_{\kappa, \kappa} = 1$. The remaining odd heights come in an even number; alternating their $(u, v)$ splits as above and adding $\kappa$ rowwise to both factors gives $\alpha, \beta \vdash r$ with $\ell(\alpha), \ell(\beta) \le 4$, each having exactly one odd row length, and $c^\theta_{\alpha, \beta} > 0$ by Lemma 8(2).

Part (1) supplies $S^\alpha, S^\beta \subset Z_E \otimes \operatorname{sgn}$. Since induction commutes with twisting by $\operatorname{sgn}$, $S^\theta$ occurs in $\operatorname{Ind}_{S_r \times S_r}^{S_{2r}}(Z_E \boxtimes Z_E) \otimes \operatorname{sgn}$, so $S^\eta = S^{\theta^t}$ occurs in $\mathbb{C}[S_{E_+ \sqcup E_-}](z_+ \otimes z_-)$. $\square$

## 3.4 Singleton-extended Band criterion

We now combine Lemmas 10, 11, and 12 into the singleton-extended Band criterion for the non-self-conjugate diagram $\mu_n$.

**Proposition 13 (Singleton-extended Band criterion for $\mu_n$).** Let $n \ge 46$ with canonical parameters $(M, r, \epsilon)$, $K = 2M - 1$, and candidate $\mu_n = (L(M, r)_1 + \epsilon, L(M, r)_2, \dots)$ from Lemma 6. Let $\lambda \vdash n$ have row lengths $w = (w_1, w_2, \dots)$ and column heights $h = (h_1, h_2, \dots)$.

- **(a) Case $r = 0$:** If $W_4 \ge K + 4\epsilon$, then $S^\lambda$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$. Symmetrically, if $H_4 \ge K + 4\epsilon$, then $S^{\lambda^t}$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$.
- **(b) Case $r \ge 1$:** Suppose integers $1 \le d \le 4$ and $1 \le q \le 8$ satisfy
  $$
  W_d \ge K + \epsilon d, \qquad dq + 7 + d \le K, \qquad \sum_{i=1}^{q} \max\!\left(0, \left\lfloor \frac{h_i - d}{2} \right\rfloor\right) \ge r.
  $$
  Then $q < w_1 - \epsilon$ holds automatically, and $S^\lambda$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$. Symmetrically, if these inequalities hold with $w$ and $h$ interchanged, then $S^{\lambda^t}$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$.

**Proof.** In both cases, the symmetric statement for $\lambda^t$ follows by applying the first statement to $\lambda^t$. Recall from Lemma 10 that it suffices to exhibit a partition $\mu' \subseteq \lambda$ of $|F'| = K + 2r + \epsilon$ such that $S^{\mu'} \subset U_{F'} = \mathbb{C}[S_{F'}](u_F \otimes (e_1 \otimes e_1)^{\otimes \epsilon})$.

**(a) Case $r = 0$.** Here $F = B_M \setminus B_{M-2}$ has size $K = 2M - 1$. Ordering $F$ as the path $p_{2j-1} = (M + 1 - j, j)$ ($1 \le j \le M$) and $p_{2j} = (M - j, j)$ ($1 \le j < M$), the row blocks are the singleton $p_1$ and pairs $(p_2, p_3), \dots, (p_{K-1}, p_K)$, while the column blocks (ordered by increasing row index $i$) are pairs $(p_2, p_1), \dots, (p_{K-1}, p_{K-2})$ and the singleton $p_K$; hence $u_F = (-1)^{M-1} u$ for the odd-path tensor $u$ of Lemma 11. Because $\max(w_i - \epsilon, 0) \ge w_i - \epsilon$ for each $i \in \{1, 2, 3, 4\}$,
$$
\sum_{i=1}^{4} \max(w_i - \epsilon, 0) \ge W_4 - 4\epsilon \ge K.
$$
Greedily selecting $K$ boxes from the weakly decreasing 4-row diagram $(\max(w_1 - \epsilon, 0), \dots, \max(w_4 - \epsilon, 0))$ yields a 4-row partition $\theta \vdash K$ with $\theta_i \le \max(w_i - \epsilon, 0)$ for $1 \le i \le 4$. Since $w_1 \ge \lceil W_4/4 \rceil \ge \lceil (K + 4\epsilon)/4 \rceil > \epsilon$ and $|\theta| = K > 0$, we have $\theta_1 \le w_1 - \epsilon$, so $\mu' := (\theta_1 + \epsilon, \theta_2, \theta_3, \theta_4) \vdash K + \epsilon$ satisfies $\mu' \subseteq \lambda$.

By Lemma 11(2), there is a $Q$-conjugated Pauli basis $(N_1, N_2, N_3, N_4)$ of $P^*$ with $N_1 = Q I Q^{-1} = I$ such that the dual polytabloid $t_\theta$ placed consecutively on $F$ satisfies $\langle u_F, t_\theta \rangle \neq 0$. Extending $t_\theta$ by placing $\epsilon$ height-$1$ dual columns (each carrying the first basis vector $N_1 = I$, with trivial alternation $S_1 = \{1\}$) on the disjoint singleton positions $\star_1, \dots, \star_\epsilon$ forms a dual polytabloid $t_{\mu'} = t_\theta \otimes N_1^{\otimes \epsilon}$ of shape $\mu'$. Its contraction with $u_{F'}$ is
$$
\langle u_{F'}, t_{\mu'} \rangle = \langle u_F, t_\theta \rangle \cdot \bigl(\langle e_1 \otimes e_1, N_1 \rangle\bigr)^\epsilon = \langle u_F, t_\theta \rangle \cdot ([I]_{11})^\epsilon = \langle u_F, t_\theta \rangle \neq 0.
$$
By Lemma 7(2), $S^{\mu'} \subset U_{F'}$, and Lemma 10 gives $S^\lambda \subset W_{\mu_n}$.

**(b) Case $r \ge 1$.** Write $b = \lfloor r/2 \rfloor$, $\delta = s - 1 = r \bmod 2 \in \{0, 1\}$, $\ell = M + b + \delta$, and $E = (b + \delta, b)$. First observe that the hypotheses $W_d \ge K + \epsilon d$ and $dq + 7 + d \le K$ automatically imply $q < w_1 - \epsilon$:
$$
dq \le K - 7 - d < K \le W_d - \epsilon d \le d(w_1 - \epsilon) \implies q < w_1 - \epsilon.
$$
Set $w_{\lim} := w_1 - \epsilon > q$. Choose even integers $e_1 \ge \cdots \ge e_t > 0$ ($1 \le t \le q$) summing to $2r$ with $e_i \le h_i - d$ (by filling the decreasing capacities $\max(0, \lfloor (h_i - d)/2 \rfloor)$ from left to right until their sum reaches $r$ and doubling). For every $1 \le i \le t$, we have $h_i \ge d + e_i \ge d + 2 > d$. Inside columns $1, \dots, w_{\lim}$, the available cells in rows $1, \dots, d$ satisfy
$$
\sum_{j=1}^{w_{\lim}} \min(d, h_j) = \sum_{i=1}^{d} \min(w_i, w_{\lim}) \ge \sum_{i=1}^{d} \max(w_i - \epsilon, 0) \ge W_d - \epsilon d \ge K.
$$
Place $d$ path cells in each of columns $1, \dots, t$ (using $dt \le dq \le K - 7 - d < K$) and greedily fill columns $t + 1, \dots, w_{\lim}$ with at most $\min(d, h_j)$ cells until the path total reaches $K$. This produces a weakly decreasing path diagram $\pi \vdash K$ of width at most $w_{\lim}$, with first $t$ columns of height $d$ and every column of height at most $d$. Elongating the first $t$ columns by $e_1, \dots, e_t$ gives a partition $\mu \vdash K + 2r$ with $\mu_1 \le w_{\lim} = w_1 - \epsilon$, and appending $\epsilon$ height-$1$ columns gives $\mu' = (\mu_1 + \epsilon, \mu_2, \dots) \vdash K + 2r + \epsilon$. Because the column lengths satisfy $(\mu')^t_j \le h_j$ for $1 \le j \le \mu_1$ and $(\mu')^t_j = 1 \le h_j$ for $\mu_1 + 1 \le j \le \mu_1 + \epsilon \le w_1$, we have $\mu' \subseteq \lambda$.

Now decompose $F = B(L) \setminus D$ explicitly into the $K$ path positions $p_1, \dots, p_K$ and two disjoint attachments $E_+, E_-$ of shapes $E$ and $E^t$ [OAI26a, Section 4.2]:
$$
p_1 = (\ell, 1), \quad p_K = (1, \ell), \quad p_{2j} = (M - j, j)\;(1 \le j < M), \quad p_{2j-1} = (M + 1 - j, j)\;(2 \le j < M),
$$
$$
\begin{aligned}
E_+ &= E_+^{(1)} \sqcup E_+^{(2)}, \qquad E_- = E_+^t, \\
E_+^{(1)} &= \{(1, j) : M \le j \le \ell - 1\}, \qquad E_+^{(2)} = \{(2, j) : M \le j \le M + b - 1\}.
\end{aligned}
$$
Listing every row of $F = B(L) \setminus D$ (using $L = (M + b + \delta, M - 1 + b, M - 2, \dots, 3, 2^{b+1}, 1^{\delta+1})$ and $D = \{(i, j) : i + j \le M - 1\}$) gives the exact row blocks of $u_F$:

- Row $1$ (length $b + \delta + 2$): $(p_{K-1}, E_+^{(1)}, p_K)$, where $p_{K-1} = (1, M - 1)$ and $p_K = (1, \ell)$.
- Row $2$ (length $b + 2$): $(p_{K-3}, p_{K-2}, E_+^{(2)})$, where $p_{K-3} = (2, M - 2)$ and $p_{K-2} = (2, M - 1)$.
- Rows $3 \le i \le M - 2$ (length $2$): $\bigl((i, M - i), (i, M + 1 - i)\bigr) = (p_{2(M-i)}, p_{2(M-i)+1})$.
- Row $M - 1$ (length $2$): $\bigl((M - 1, 1), (M - 1, 2)\bigr) = (p_2, p_3)$.
- Rows $M \le i \le M + b - 1$ (length $2$): $\{(i, 1), (i, 2)\} \subset E_-$.
- Row $M + b$ when $\delta = 1$ (length $1$): $\{(M + b, 1)\} \subset E_-$.
- Row $\ell$ (length $1$): $\{(\ell, 1)\} = \{p_1\}$.

By self-conjugacy $L = L^t$ and $D = D^t$, the column blocks of $u_F$ (ordered by increasing row index $i$) are the exact transposes: column $1$ is $(p_2, E_-^{(1)}, p_1)$ (length $b + \delta + 2$), column $2$ is $(p_4, p_3, E_-^{(2)})$ (length $b + 2$), columns $3 \le j \le M - 1$ have length $2$ on $\bigl((M - j, j), (M + 1 - j, j)\bigr) = (p_{2j}, p_{2j-1})$, columns $M \le j \le \ell - 1$ lie inside $E_+$ with length $\le 2$, and column $\ell$ is $\{p_K\}$ (length $1$).

In the relabeled unmarked alphabet $\{1, 2, \dots, b + \delta + 2\}$, put
$$
\begin{aligned}
P &= \operatorname{span}\{e_a \otimes e_c : a, c \le 2\}, \\
X_+ &= \operatorname{span}\{e_a \otimes e_c : a > 2, c \le 2\}, \qquad X_- = \operatorname{span}\{e_a \otimes e_c : a \le 2, c > 2\},
\end{aligned}
$$
and $X = X_+ \oplus X_-$. Note $\dim X = 4(b + \delta) \ge 4b + 2\delta = 2r$. From the exact block list above, every basis pair word $w = \bigotimes_{x \in F} (e_{a_x} \otimes e_{c_x})$ occurring with nonzero coefficient in $u_F$ satisfies three structural support properties:

1. Every interior path cell $x \in \{p_5, \dots, p_{K-4}\}$ lies in a row block of length $2$ and a column block of length $2$, so $a_x, c_x \in \{1, 2\}$ and therefore $e_{a_x} \otimes e_{c_x} \in P$.
2. Every cell $x \in \{p_1, p_2, p_3, p_4\} \sqcup E_-$ lies in a row block of length $\le 2$ (so $a_x \le 2$) and column $1$ or $2$, so $e_{a_x} \otimes e_{c_x} \in P \oplus X_-$.
3. Every cell $x \in \{p_{K-3}, p_{K-2}, p_{K-1}, p_K\} \sqcup E_+$ lies in a column block of length $\le 2$ (so $c_x \le 2$) and row $1$ or $2$, so $e_{a_x} \otimes e_{c_x} \in P \oplus X_+$.

In particular, every pair letter at every cell of $F$ lies in $P \oplus X_+ \oplus X_- = P \oplus X$.

Call the first $t$ columns of $\pi$ *chosen* and the remaining nonempty columns of $\pi$ *unchosen*. The total length of unchosen columns is $K - dt \ge K - dq \ge 7 + d$. Select unchosen columns in order until their cumulative length first reaches at least $4$; since each column has height at most $d$, this prefix has length in $[4, 3 + d]$, leaving a suffix of remaining unchosen columns of length at least $(7 + d) - (3 + d) = 4$. Lay the prefix unchosen columns, then the $t$ chosen columns, then the suffix unchosen columns consecutively along $p_1, \dots, p_K$. Then every path cell assigned to a chosen column lies strictly inside $\{p_5, \dots, p_{K-4}\}$.

By Lemma 11(2), choose a $Q$-conjugated Pauli basis $N_1, N_2, N_3, N_4$ of $P^*$ with $N_1 = Q I Q^{-1} = I$ so that the consecutive path dual polytabloid $t_\pi$ satisfies $\langle u_{\mathrm{path}}, t_\pi \rangle \neq 0$, where $u_{\mathrm{path}}$ is the odd-path tensor of Lemma 11 on $p_1, \dots, p_K$. By Lemma 12(2) and Lemma 7(2), for the even-column diagram $\eta \vdash 2r$ with column heights $e_1, \dots, e_t$ ($t \le q \le 8$), choose an ordered basis $Q_1, \dots, Q_{\dim X}$ of $X^*$ and a placement of its columns on $E_+ \sqcup E_-$ giving a dual polytabloid $t_\eta$ with $\langle z_+ \otimes z_-, t_\eta \rangle \neq 0$ (where $z_+$ is the row-column alternating tensor on $E_+$ in row alphabet $\{3, \dots, b + \delta + 2\}$ and column alphabet $\{1, 2\}$, and $z_-$ is its transpose on $E_-$). Extend every $N_\alpha$ by zero on $X$ and every $Q_\beta$ by zero on $P$, and form one common ordered basis of $(P \oplus X)^*$ beginning
$$
N_1, \dots, N_d, Q_1, \dots, Q_{\dim X}, N_{d+1}, \dots, N_4.
$$
Assemble a dual polytabloid $t_{\mu'}$ of shape $\mu'$ on $F' = F \sqcup \{\star_1, \dots, \star_\epsilon\}$ as follows:

- On each unchosen path column (height $a \le d$), place its assigned path cells with covectors $(N_1, \dots, N_a)$.
- On each chosen column $i$ ($1 \le i \le t$, height $d + e_i$), list its $d$ path cells $S_i^{\mathrm{path}} \subset \{p_5, \dots, p_{K-4}\}$ first, followed by the $e_i$ cells $S_i^{\mathrm{ext}} \subset E_+ \sqcup E_-$ of the $i$th column of $t_\eta$, with covectors $(N_1, \dots, N_d, Q_1, \dots, Q_{e_i})$.
- On the $\epsilon$ disjoint singleton positions $\star_1, \dots, \star_\epsilon$, place the $\epsilon$ appended height-$1$ columns, each carrying the first basis vector $N_1 = I$.

We now prove that no mixed terms survive in $\langle u_{F'}, t_{\mu'} \rangle$ and evaluate the contraction explicitly in three steps:

- **Step A (Block-diagonal column permutations on chosen columns).** Take any basis pair word $w$ occurring in $u_{F'}$ and any tuple of column permutations in $t_{\mu'}$ whose product of evaluations over $F'$ is nonzero. For each chosen column $i \in \{1, \dots, t\}$ with column permutation $\sigma_i \in S_{d + e_i}$, every path cell $x \in S_i^{\mathrm{path}} \subset \{p_5, \dots, p_{K-4}\}$ satisfies $e_{a_x} \otimes e_{c_x} \in P$ by property (1) above. Since every $Q_\beta$ vanishes identically on $P$, $\sigma_i$ must assign all $d$ cells of $S_i^{\mathrm{path}}$ to $\{N_1, \dots, N_d\}$. By bijection, $\sigma_i$ must assign all $e_i$ cells of $S_i^{\mathrm{ext}}$ to $\{Q_1, \dots, Q_{e_i}\}$. Hence $\sigma_i$ factors uniquely as $(\tau_i, \rho_i) \in S_d \times S_{e_i}$ with $\operatorname{sgn}(\sigma_i) = \operatorname{sgn}(\tau_i)\operatorname{sgn}(\rho_i)$ (zero cross-inversions because $S_i^{\mathrm{path}}$ precedes $S_i^{\mathrm{ext}}$ and $N_1, \dots, N_d$ precede $Q_1, \dots, Q_{e_i}$).
- **Step B (Forced subspace separation on every cell of $F$).** Since $\bigsqcup_{i=1}^t S_i^{\mathrm{ext}} = E_+ \sqcup E_-$ and every cell of $S_i^{\mathrm{ext}}$ receives a $Q$-covector (which vanishes on $P$), the surviving word $w$ must carry a letter in $X$ on all of $E_+ \sqcup E_-$. By properties (2) and (3), this forces $e_{a_x} \otimes e_{c_x} \in X_+$ ($a_x > 2, c_x \le 2$) on every $x \in E_+$, and $e_{a_x} \otimes e_{c_x} \in X_-$ ($a_x \le 2, c_x > 2$) on every $x \in E_-$. Conversely, every cell in every unchosen path column and every $S_i^{\mathrm{path}}$ receives an $N$-covector (which vanishes on $X$), forcing $e_{a_x} \otimes e_{c_x} \in P$ ($a_x, c_x \le 2$) on all $K$ path cells $p_1, \dots, p_K$.
- **Step C (Exact factorization of $u_F$ on the separated support).** On the surviving support fixed by Step B, each of the four extended blocks of $u_F$ separates cleanly between $\{1, 2\}$ and $\{> 2\}$: in row $1 = (p_{K-1}, E_+^{(1)}, p_K)$, $\{p_{K-1}, p_K\}$ must take $\{1, 2\}$ and $E_+^{(1)}$ must take $\{3, \dots, b + \delta + 2\}$, factoring the row-$1$ alternation into the alternating pair on $(p_{K-1}, p_K)$ times the row-$1$ alternation on $E_+^{(1)}$ with deterministic shuffle sign $(-1)^{b + \delta}$; row $2 = (p_{K-3}, p_{K-2}, E_+^{(2)})$ factors with shuffle sign $+1$ into the pair on $(p_{K-3}, p_{K-2})$ times the row-$2$ alternation on $E_+^{(2)}$; symmetrically, column $1 = (p_2, E_-^{(1)}, p_1)$ and column $2 = (p_4, p_3, E_-^{(2)})$ factor into the pairs $(p_1, p_2)$, $(p_3, p_4)$ times the column-$1$ and column-$2$ alternations on $E_-$, with fixed signs depending only on $(b, \delta)$. Every unextended block of $u_F$ lies entirely within the path, within $E_+$, or within $E_-$, with each interior column block $(p_{2j}, p_{2j-1})$ ($3 \le j \le M - 1$) reversing the path pair $(p_{2j-1}, p_{2j})$ of Lemma 11 by a fixed sign $(-1)$. Hence the restriction of $u_F$ to the separated support equals $\eta_0\, u_{\mathrm{path}} \otimes z_+ \otimes z_-$ for a single fixed sign $\eta_0 \in \{\pm 1\}$.

Combining Steps A, B, and C with the $\epsilon$ disjoint height-$1$ singleton columns on $\{\star_1, \dots, \star_\epsilon\}$ (where $u_{F'}$ carries $(e_1 \otimes e_1)^{\otimes \epsilon}$ and $t_{\mu'}$ places $N_1 = I$ with trivial alternation $S_1 = \{1\}$) yields
$$
\langle u_{F'}, t_{\mu'} \rangle = \eta_0\, \langle u_{\mathrm{path}}, t_\pi \rangle \cdot \langle z_+ \otimes z_-, t_\eta \rangle \cdot \bigl(\langle e_1 \otimes e_1, N_1 \rangle\bigr)^\epsilon = \eta_0\, \langle u_{\mathrm{path}}, t_\pi \rangle \cdot \langle z_+ \otimes z_-, t_\eta \rangle \neq 0.
$$
Lemma 7(2) yields $S^{\mu'} \subset U_{F'}$, and Lemma 10 gives $S^\lambda \subset W_{\mu_n}$. $\square$

**Remark (Single cyclic $A_n$-submodule for $n = N_M + 2$, $M \ge 9$).** When $r = 0$ and $\epsilon = 2$ (i.e., $n = N_M + 2$ for $M \ge 9$), Proposition 17 below shows that every $\lambda \vdash n$ satisfies $\max(W_4, H_4) \ge K + 8$, so Proposition 13(a) places at least one of $S^\lambda$ or $S^{\lambda^t}$ inside the single cyclic $S_n$-submodule $W_{\mu_n} = \mathbb{C}[S_{B'}] w_{\mu_n}$. Moreover, the transposition $\sigma = (\star_1\;\star_2) \in S_{B'} \setminus A_{B'}$ fixes $w_{\mu_n} = (v_{R_M} \otimes e_1^{\otimes 2}) \otimes (v_{C_M} \otimes e_1^{\otimes 2})$ identically. Therefore $S_{B'} w_{\mu_n} = A_{B'} w_{\mu_n}$, so the single cyclic $A_n$-submodule $\mathbb{C}[A_n] w_{\mu_n} = W_{\mu_n} \subseteq (S^{\mu_n}|_{A_n})^{\otimes 2}$ contains every irreducible $A_n$-module, giving an explicit affirmative instance of the cyclic-submodule question in [Slo26, Section 9.2] for infinitely many degrees $n = N_M + 2$ ($M \ge 9$).

## 3.5 Balance output separation, Pieri shift lemma, and uniform $H_4 \le 2M - 1$ bound

For the complementary Balance test, we work directly in the full square $S^{\mu_n} \otimes S^{\mu_n}$ realized by column-alternating tensors on the same column blocks $\mu_n^t = (L^t, 1^\epsilon)$ in both layers (never assuming $\mu_n = \mu_n^t$). Define the output of a pair of letters $(a, a')$ to be $z(a, a') = a + a' - 1$. For a collection $B$ of column blocks on a position set $D_B$, let $Y_B = \mathbb{C}[S_{D_B}] v_B$. Every pair word appearing in $Y_B \otimes Y_B$ has fixed cardinality $d_B = \sum_{A \in B} |A|$ and fixed output sum $\sigma_B = \sum_{A \in B} |A|^2$, because a block of length $k$ uses $1, \dots, k$ once in each factor and $2(1 + \cdots + k) - k = k^2$. Recall $\mathcal{H}_j(t) = \{\nu \vdash t : \ell(\nu) \le j\}$, and for even $t$ let $\mathcal{O}_4(t) \subset \mathcal{H}_4(t)$ be the set of partitions in $\mathcal{H}_4(t)$ possessing at least one odd-height column.

**Lemma 14 (Balance separation, local components, and the $T > 3x$ Pieri shift lemma).**

1. *(Output-sum separation.)* Partition the column blocks of an arbitrary diagram $\mu \vdash n$ into collections $B_1, \dots, B_v$ on disjoint position sets $D_1, \dots, D_v$ (same blocks in both layers). Let $I_1, \dots, I_v \subset \mathbb{Z}$ be nonempty subsets with $\max I_i < \min I_{i+1}$ for each $i$, and let $W_i$ be the image of $Y_{B_i} \otimes Y_{B_i}$ under the coordinate projection retaining words with all outputs in $I_i$. Then $S^\mu \otimes S^\mu$ contains every irreducible constituent of $\operatorname{Ind}_{S_{d_{B_1}} \times \cdots \times S_{d_{B_v}}}^{S_n}(W_1 \boxtimes \cdots \boxtimes W_v)$.
2. *(Sign-twisted coordinate line.)* Let $X = S^\alpha$ be realized by column-alternating tensors in words of content $\alpha$, and let $a$ be a word of content $\alpha$ with equal-letter position stabilizer $R_a$. Then the coordinate functional $\varepsilon_a|_X$ is nonzero, and under $X^* \otimes \operatorname{sgn} \cong S^{\alpha^t}$ its span is the line of the column-alternating vector on the equal-letter blocks of $a$ (block sizes $\alpha_1, \alpha_2, \dots$).
3. *(Local projected supports.)* (i) $a$ blocks of length $k$, projected to output $\{k\}$, contain the trivial representation $S^{(ak)}$. (ii) Two blocks of neighboring lengths $u, u - 1$ ($u \ge 1$), projected to outputs $[u - 1, u]$, contain $\mathcal{H}_4(2u - 1)$. (iii) Two blocks of lengths $q + 2, q$ ($q \ge 0$), projected to outputs $[q, 2q + 3]$, contain $\mathcal{O}_4(2q + 2)$.
4. *(Pieri shift lemma for even $T > 3x$.)* Let $x \ge 1$ and let $T$ be an even integer with $T > 3x$. Then for every $\eta \in \mathcal{H}_4(T + x)$, there exists $\nu \in \mathcal{O}_4(T)$ such that $\eta / \nu$ is a horizontal $x$-strip. Consequently, $\operatorname{Ind}_{S_T \times S_x}^{S_{T+x}}(\mathcal{O}_4(T) \boxtimes S^{(x)})$ contains every constituent in $\mathcal{H}_4(T + x)$.

**Proof.** (1) On the ambient pair-word space, retain precisely the words whose outputs lie in $\bigcup_i I_i$ and for which the positions with outputs in $I_i$ have cardinality $d_{B_i}$ and output sum $\sigma_{B_i}$ for every $i$. This projection commutes with $S_n$. For any word arising from $\boxtimes_i (Y_{B_i} \otimes Y_{B_i})$ placed on $D_1, \dots, D_v$, the positions in $D_1$ have cardinality $d_{B_1}$ and output sum $\sigma_{B_1}$. If the set $S_1$ of positions with outputs in $I_1$ differed from $D_1$, then $D_1 \setminus S_1$ and $S_1 \setminus D_1$ would have equal positive size while every output on $D_1 \setminus S_1$ strictly exceeds every output on $S_1 \setminus D_1$, contradicting equality of their sums. Hence $S_1 = D_1$, and induction on $i$ yields $S_i = D_i$ for all $i$. Thus the global projection restricts on $\boxtimes_i (Y_{B_i} \otimes Y_{B_i}) \subseteq S^\mu \otimes S^\mu$ to the tensor product of local projections, yielding image $W_1 \boxtimes \cdots \boxtimes W_v$ inside the sector labeled by $(D_1, \dots, D_v)$. Translates by $S_n$ occupy disjoint coordinate sectors, so Lemma 8(3) produces the full induced module as a quotient of $S^\mu \otimes S^\mu$.

(2) On a row-constant word of a tableau of shape $\alpha$, only the identity in the column stabilizer preserves it, so $\varepsilon_a|_X \neq 0$, and translating by $S_n$ gives nonvanishing for every word $a$ of content $\alpha$. Moreover $\varepsilon_a|_X$ is $R_a$-invariant, and $\dim (X^*)^{R_a} = \dim \operatorname{Hom}_{S_n}(\operatorname{Ind}_{R_a}^{S_n} \mathbf{1}, S^\alpha) = 1$ by Lemma 8(1). Twisting by $\operatorname{sgn}$ turns this into the unique line in $S^{\alpha^t}$ on which $R_a$ acts by $\operatorname{sgn}$, which is spanned by the alternating tensor on the equal-letter blocks of $a$.

(3) (i) For $a$ blocks of length $k$ projected to output $\{k\}$, each position carries $(j, k + 1 - j)$ ($1 \le j \le k$). Reversing the order of letters in the second layer shows that every surviving word occurs with the same sign, so its full $S_{ak}$-average is nonzero, supplying $S^{(ak)}$.
(ii) For lengths $u, u - 1$, the content is $(2^{u-1}, 1)$, giving $u - 1$ pairs and one singleton per layer. Arrange the two pairings as a single odd path of length $2u - 1$: in layer 1 label the initial singleton $u$ and the pairs $u - 1, u - 2, \dots, 1$; in layer 2 label the pairs $1, 2, \dots, u - 1$ and the terminal singleton $u$. Every position has output $u$ or $u - 1$, so the pair word survives. By part (2), its restricted coordinate functional in $W^* \subseteq (X \otimes X)^*$ (where the two sign twists cancel) equals a nonzero multiple of the odd-path tensor of Lemma 11, which contains $\mathcal{H}_4(2u - 1)$; self-duality transfers this support to $W$.
(iii) For lengths $q + 2, q$, the content is $(2^q, 1, 1)$ (pair labels $1, \dots, q$, singletons $q + 1, q + 2$). For any $0 \le p \le q$, put $p' = q - p$ and form two disjoint odd paths of lengths $2p + 1$ and $2p' + 1$: on path $1$, layer $1$ places singleton $q + 1$ at position $1$ and pairs $p, p - 1, \dots, 1$ on $(2, 3), \dots, (2p, 2p + 1)$, while layer $2$ places pairs $q - p + 1, \dots, q$ on $(1, 2), \dots, (2p - 1, 2p)$ and terminal singleton $q + 2$ at position $2p + 1$; on path $2$, layer $1$ places singleton $q + 2$ at position $1$ and pairs $q, q - 1, \dots, p + 1$ on $(2, 3), \dots, (2p', 2p' + 1)$, while layer $2$ places pairs $1, 2, \dots, p'$ on $(1, 2), \dots, (2p' - 1, 2p')$ and terminal singleton $q + 1$ at position $2p' + 1$. Checking outputs $z(a, a') = a + a' - 1$ directly: on path $1$, even positions $2j$ give $(p + 1 - j) + (q - p + j) - 1 = q$, interior odd positions $2j + 1$ give $q + 1$, position $1$ gives $2q - p + 1 \in [q + 1, 2q + 1]$ (or $2q + 2$ when $p = 0$), and position $2p + 1$ gives $q + 2$ (for $p \ge 1$); on path $2$, even positions give $q$, interior odd positions give $q + 1$, position $1$ gives $q + 2$ (or $2q + 2$ when $p' = 0$), and position $2p' + 1$ gives $q + p + 1 \in [q + 1, 2q + 1]$ (for $p' \ge 1$). Thus every output lies in $[q, 2q + 2] \subset [q, 2q + 3]$, so the word survives, giving the tensor product of two odd-path tensors in $W^*$ by part (2). Given $\nu \in \mathcal{O}_4(2q + 2)$, since $|\nu|$ is even, $\nu$ has a positive even number of odd-height columns; split its columns into two groups each of odd total size $2p + 1$ and $2(q - p) + 1$. By Lemma 11(2), a common generic ordered basis of $P^*$ makes both path contractions simultaneously nonzero, so their product is nonzero and $S^\nu$ occurs in $W$ by Lemma 7(2).

(4) Let $\eta \in \mathcal{H}_4(T + x)$ have $c_h \ge 0$ columns of height $h \in \{1, 2, 3, 4\}$, so $\eta_1 = c_1 + c_2 + c_3 + c_4$ and $T + x = c_1 + 2c_2 + 3c_3 + 4c_4 \le 4\eta_1$. Because $T > 3x$, we have $4\eta_1 \ge T + x > 4x$, hence $\eta_1 > x$. Removing $a_h$ bottom cells from the rightmost $a_h$ columns of height $h$ (for any integer vector $(a_1, a_2, a_3, a_4)$ with $0 \le a_h \le c_h$ and $a_1 + a_2 + a_3 + a_4 = x$) produces a valid partition $\nu \vdash T$ such that $\eta / \nu$ is a horizontal $x$-strip; in $\nu$, the number of columns of height $1$ is $(c_1 - a_1) + a_2$ and the number of columns of height $3$ is $(c_3 - a_3) + a_4$. Since each term is nonnegative, $\nu$ has zero odd-height columns if and only if $(a_1, a_2, a_3, a_4) = (c_1, 0, c_3, 0)$. Because $\sum_{h=1}^4 c_h = \eta_1 > x$, at least one valid vector $(a_1, a_2, a_3, a_4)$ exists. If $c_1 + c_3 \neq x$, the forbidden vector $(c_1, 0, c_3, 0)$ does not sum to $x$, so any valid vector yields $\nu \in \mathcal{O}_4(T)$. If $c_1 + c_3 = x$, then $c_2 + c_4 = \eta_1 - x \ge 1$ and $c_1 + c_3 = x \ge 1$, so decrementing one positive entry of $(c_1, 0, c_3, 0)$ in $\{1, 3\}$ by $1$ and incrementing one entry in $\{2, 4\}$ with $c_h \ge 1$ by $1$ produces a valid vector distinct from $(c_1, 0, c_3, 0)$, leaving at least two odd-height columns and hence $\nu \in \mathcal{O}_4(T)$. Pieri's rule completes the proof. $\square$

**Proposition 15 (Uniform Balance bound $H_4 \le K = 2M - 1$).** Let $n \ge 46$ with canonical parameters $(M, r, \epsilon)$ ($M \ge 9$, $1 \le r \le \lfloor M/2 \rfloor$, $\epsilon \in \{1, 2\}$), $K = 2M - 1$, and candidate $\mu_n$ from Lemma 6. If a target $\lambda \vdash n$ satisfies $H_4 \le K$, then $S^\lambda$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$. Symmetrically, if $W_4 \le K$, then $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$.

**Proof.** Recall $b = \lfloor r/2 \rfloor$, $s = 1 + (r \bmod 2) \in \{1, 2\}$, $c = 2b + 2$, $T = 2M - 1 + r$, and $q_{\mathrm{big}} = M + b - 1 \ge M - 1$. The column lengths of $\mu_n$ are $(q_{\mathrm{big}} + s,\; q_{\mathrm{big}},\; M - 2, M - 3, \dots, 3,\; 2^{b+1},\; 1^{s + \epsilon})$. Group these column blocks into components with strictly increasing, pairwise disjoint output ranges:

- Singletons ($s + \epsilon \in \{2, 3, 4\}$ blocks of length $1$): output $\{1\}$, supplying $S^{(s+\epsilon)}$ (Lemma 14(3)(i)).
- Twos ($b + 1$ blocks of length $2$): output $\{2\}$, supplying $S^{(c)}$ (Lemma 14(3)(i)).
- Middle lengths $\{3, \dots, M - 2\}$: pair consecutively from the top as $(M - 2, M - 3), (M - 4, M - 5), \dots$; each pair $(u, u - 1)$ uses output $[u - 1, u]$ and supplies $\mathcal{H}_4(2u - 1)$ (Lemma 14(3)(ii)), contributing $\operatorname{pack}(2u - 1, 4)$ via Lemma 8(1). If $M - 4$ is odd, the remaining block of length $3$ uses output $\{3\}$ and supplies $S^{(3)}$.
- Big pair $(q_{\mathrm{big}} + s, q_{\mathrm{big}})$: outputs lie in $[q_{\mathrm{big}}, q_{\mathrm{big}} + 1]$ (when $s = 1$) or $[q_{\mathrm{big}}, 2q_{\mathrm{big}} + 3]$ (when $s = 2$), strictly above $M - 2$.
  - When $s = 1$, Lemma 14(3)(ii) supplies $\mathcal{H}_4(T)$, contributing $\operatorname{pack}(T, 4)$, while the singletons remain as part $1 + \epsilon$.
  - When $s = 2$, $r$ is odd, so $T = 2M - 1 + r$ is even and $T \ge 2(9) - 1 + 1 = 18 > 12 = 3 \cdot 4 \ge 3(2 + \epsilon)$. Applying Lemma 14(1) to the separated components and then reassociating induction to combine the big pair's $\mathcal{O}_4(T)$ (Lemma 14(3)(iii)) with the singletons' $S^{(2 + \epsilon)}$ supplies $\mathcal{H}_4(T + 2 + \epsilon)$ by Lemma 14(4), contributing $\operatorname{pack}(T + 2 + \epsilon, 4)$.

Let $A$ be the resulting multiset of positive integers (summing to $n$). By Lemmas 8(1) and 14(1), $S^{\mu_n} \otimes S^{\mu_n}$ contains every $S^\nu$ satisfying $\sum_{j=1}^k h_j(\nu) \le P_A(k)$ for all $k \ge 1$. We verify four uniform bounds for all $M \ge 9$, $1 \le r \le \lfloor M/2 \rfloor$, and $\epsilon \in \{1, 2\}$:

1. $|A| \ge 2M - 4 = K - 3$: the $p = M - 4$ middle lengths give $2p - (p \bmod 2) \ge 2M - 9$ parts, the big component gives $4$ parts, the twos give $1$ part, and when $s = 1$ the singletons give $1$ additional part, so $|A| \ge (2M - 9) + 4 + 1 = 2M - 4$.
2. $P_A(1) = |A| \ge K - 3$, and since $T \ge 18$, each of the $4$ big-component parts is at least $\lfloor 18/4 \rfloor = 4 \ge 2$, giving $P_A(2) \ge |A| + 4 \ge 2M > K - 2$ and $P_A(3) \ge P_A(2) \ge 2M > K - 1$.
3. $\max A \le M$: big-component parts are at most $\lceil (T + 4)/4 \rceil \le \lceil (2M + 3 + \lfloor M/2 \rfloor)/4 \rceil \le M$ (since $3 + \lfloor M/2 \rfloor \le 2M$ for all $M \ge 2$); middle parts are at most $\max(3, \lceil (2M - 5)/4 \rceil) < M$; the twos part satisfies $c = 2b + 2 \le r + 2 \le \lfloor M/2 \rfloor + 2 \le M$ (for all $M \ge 4$); and any separate singleton part is $1 + \epsilon \le 3 < M$.
4. For every $k \ge 1$, putting $B = \max A \le M$, each $a \in A$ satisfies $\min(k, a) \ge ka / B$ whenever $k \le B$, and $P_A(k) = n$ for $k \ge B$; hence
   $$
   \begin{aligned}
   P_A(k) &\ge \min\!\left(n, \frac{kn}{B}\right) \ge \min\!\left(n, \frac{k N_M}{M}\right) = \min\!\left(n, \frac{k(M + 1)}{2}\right) \\
   &\ge \min\!\left(n, \frac{k(2M - 1)}{4}\right) = \min\!\left(n, \frac{kK}{4}\right).
   \end{aligned}
   $$

Now assume $\lambda \vdash n$ has $H_4 \le K$. Since $N_M - K = (M - 1)(M - 2)/2 > 0$ for $M \ge 9$, $\lambda$ has at least $4$ columns ($h_4 \ge 1$). Therefore $H_1 \le H_4 - 3 \le K - 3 \le P_A(1)$, $H_2 \le H_4 - 2 \le K - 2 \le P_A(2)$, $H_3 \le H_4 - 1 \le K - 1 \le P_A(3)$, and for every $k \ge 4$ weak decrease of column heights gives $H_k \le \min(n, k H_4 / 4) \le \min(n, k K / 4) \le P_A(k)$. Lemma 8(1) implies $S^\lambda \subset S^{\mu_n} \otimes S^{\mu_n}$. Applying the same argument to $\lambda^t$ covers $W_4 \le K$. $\square$

## 3.6 Capacity rectangle bounds and complete closure of $r = 0$

**Lemma 16 (Prefix-rectangle bound, prefix propagation, and floor-excess bound).** Let $n \ge 1$ and let $\lambda \vdash n$ have column heights $h$ and row lengths $w$.

1. *(Integer-sharpened prefix-rectangle bound.)* Let $i, j \ge 1$ and $U, V \in \mathbb{Z}_{\ge 0}$, and suppose $H_i \le U$ and $W_j \le V$. Put $x = \lfloor U / i \rfloor$ and $y = \lfloor V / j \rfloor$. If $x < j$ or $y < i$, then $n \le U + V - 1$. Otherwise,
   $$
   n \le \max\bigl(U + V - 1,\; U + V - ij + (x - j)(y - i)\bigr) \le \max\!\left(U + V - 1,\; \left\lfloor \frac{UV}{ij} \right\rfloor\right).
   $$
2. *(One-step prefix propagation.)* For every $i \ge 1$, $H_{i+1} \le H_i + \lfloor H_i / i \rfloor$, and symmetrically $W_{j+1} \le W_j + \lfloor W_j / j \rfloor$.
3. *(Floor-excess inequality.)* For all integers $m \ge 0$ and $f \ge 1$, $m \le 2 \max(0, \lfloor (m - f)/2 \rfloor) + f + 1$.

**Proof.** (1) Since $n \ge 1$, cell $(1, 1)$ lies in $\lambda$. If cell $(j, i)$ is absent from $\lambda$, then every cell lies in the first $i$ columns or the first $j$ rows, which share cell $(1, 1)$, giving $n \le H_i + W_j - 1 \le U + V - 1$. If cell $(j, i)$ is present, then $h_i \ge j$ and $w_j \ge i$. Since $i h_i \le H_i \le U$ and $j w_j \le W_j \le V$, we have $j \le h_i \le x$ and $i \le w_j \le y$ (impossible when $x < j$ or $y < i$). The first $i$ columns and first $j$ rows overlap in the $ij$ cells $[1, j] \times [1, i]$, while every remaining cell lies inside $[j+1, h_i] \times [i+1, w_j]$, giving
$$
n \le H_i + W_j - ij + (h_i - j)(w_j - i) \le U + V - ij + (x - j)(y - i) \le U + V - ij + \left(\frac{U}{i} - j\right)\!\left(\frac{V}{j} - i\right) = \frac{UV}{ij}.
$$
Because $U, V \in \mathbb{Z}_{\ge 0}$, we have $U + V - ij + (x - j)(y - i) \in \mathbb{Z}$, so taking floors yields the final inequality.
(2) Because $h_{i+1} \le h_i$ and $i h_i \le H_i$, we have $h_{i+1} \le \lfloor H_i / i \rfloor$, giving $H_{i+1} = H_i + h_{i+1} \le H_i + \lfloor H_i / i \rfloor$.
(3) If $m \le f + 1$, the right side is at least $f + 1 \ge m$. If $m \ge f + 2$, then $2 \lfloor (m - f)/2 \rfloor \ge m - f - 1$, so the right side is at least $(m - f - 1) + f + 1 = m$. $\square$

**Proposition 17 (Complete closure of $r = 0$ for all $M \ge 9$).** For every $M \ge 9$, $\epsilon \in \{1, 2\}$, and every partition $\lambda \vdash n = N_M + \epsilon$, either $W_4 \ge K + 4\epsilon$ or $H_4 \ge K + 4\epsilon$ (where $K = 2M - 1$). Consequently, at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $W_{\mu_n} \subseteq S^{\mu_n} \otimes S^{\mu_n}$.

**Proof.** Suppose for contradiction that $W_4 \le S$ and $H_4 \le S$, where $S := K + 4\epsilon - 1 = 2M + 4\epsilon - 2$.

- **Case $(M, \epsilon) = (9, 2)$ ($n = 47$, $S = 24$).** Here $x = \lfloor 24/4 \rfloor = 6$. If cell $(4, 4) \in \lambda$, Lemma 16(1) gives $n \le 24 + 24 - 16 + (6 - 4)(6 - 4) = 36 < 47$. If cell $(4, 4) \notin \lambda$: if $w_1 \le 3$ then $n = H_3 \le H_4 \le 24 < 47$; if $h_1 \le 3$ then $n = W_3 \le W_4 \le 24 < 47$; otherwise $w_1, h_1 \ge 4$, so rows $1..4$ and columns $1..4$ overlap in at least the $7$ cells $\{(1, j), (i, 1) : 1 \le i, j \le 4\}$, yielding $n \le 24 + 24 - 7 = 41 < 47$. Contradiction!
- **All other $(M, \epsilon)$ with $M \ge 9$, $\epsilon \in \{1, 2\}$ (either $M \ge 10$, or $M = 9$ and $\epsilon = 1$).** By Lemma 16(1) at $(4, 4)$, $n \le \max(2S - 1, S^2/16)$. We check both bounds against $n = N_M + \epsilon$:

  1. $2(n - (2S - 1)) = M^2 - 7M + 10 - 14\epsilon$. For $\epsilon = 1$ ($M \ge 9$): $M^2 - 7M - 4 \ge 81 - 63 - 4 = 14 > 0$ (increasing for $M \ge 4$). For $\epsilon = 2$ ($M \ge 10$): $M^2 - 7M - 18 \ge 100 - 70 - 18 = 12 > 0$ (increasing for $M \ge 4$).
  2. $16n - S^2 = 8M(M + 1) + 16\epsilon - (2M + 4\epsilon - 2)^2 = 4M^2 + (16 - 16\epsilon) M - (16\epsilon^2 - 32\epsilon + 4)$. For $\epsilon = 1$ ($M \ge 9$): $4M^2 + 12 > 0$. For $\epsilon = 2$ ($M \ge 10$): $4M^2 - 16M - 4 \ge 400 - 160 - 4 = 236 > 0$ (increasing for $M \ge 3$).

Both bounds strictly contradict $n = N_M + \epsilon$. Proposition 13(a) completes the proof. $\square$

## 3.7 Asymptotic closure ($M \ge 22$) and intermediate 256-state dichotomy ($11 \le M \le 21$)

**Proposition 18 (Asymptotic capacity closure for all $M \ge 22$).** Let $M \ge 22$, $1 \le r \le \lfloor M/2 \rfloor$, $\epsilon \in \{1, 2\}$, $K = 2M - 1$, and $n = N_M + 2r + \epsilon$ (covering all canonical triples $2r + \epsilon \le M + 1$ of Lemma 6, as well as the noncanonical triples with even $M$, $r = M/2$, and $\epsilon = 2$). Then every partition $\lambda \vdash n$ satisfies either the Balance threshold ($\min(H_4, W_4) \le K$) or the Band inequalities of Proposition 13(b) in at least one orientation; in particular, for every canonical triple, at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$ by Propositions 13(b) and 15.

**Proof.** Suppose for contradiction that $\lambda \vdash n$ fails both the numerical Balance threshold $\min(H_4, W_4) \le K$ and the numerical Band inequalities of Proposition 13(b) in both orientations (for the given parameters $(M, r, \epsilon)$, whether canonical or noncanonical). Then $H_4 \ge K + 1 = 2M$ and $W_4 \ge K + 1 = 2M$. Note $r \le M/2$, $\epsilon \le 2$, and $n > N_M$. We split into two exhaustive cases without assuming any monotonicity between $W_f \ge K + \epsilon f$ for different $f$:

- **Case 1: Both $W_4 \ge K + 4\epsilon$ and $H_4 \ge K + 4\epsilon$.** Take $d = 4$ and $q = 8$. Since $M \ge 22$, we have $dq + 7 + d = 43 \le 2M - 1 = K$, so $(4, 8)$ is admissible for the numerical Band inequality of Proposition 13(b) in both orientations. Failure of those inequalities in both orientations together with Lemma 16(3) ($f = 4$) gives
  $$
  H_8 \le 2(r - 1) + 8 \cdot 5 = 2r + 38 \le M + 38, \qquad W_8 \le 2r + 38 \le M + 38.
  $$
  By Lemma 16(1) at $(8, 8)$, $n \le \max(2M + 75,\; (M + 38)^2 / 64)$. Yet for every $M \ge 22$:
  $$
  2\bigl(N_M - (2M + 75)\bigr) = M^2 - 3M - 150 > 0, \qquad 64 N_M - (M + 38)^2 = 31 M^2 - 44 M - 1444 > 0,
  $$
  since at $M = 22$ these quadratics equal $268$ and $12{,}592$ with positive derivatives $2M - 3 = 41$ and $62M - 44 = 1{,}320$, and both leading coefficients are positive. Contradiction.

- **Case 2: At least one of $W_4, H_4$ is at most $K + 4\epsilon - 1 \le 2M + 6$.** Interchanging $\lambda$ and $\lambda^t$ if necessary, assume $W_4 \le 2M + 6$.
  - *Subcase 2a ($H_3 \le K + 3\epsilon - 1 \le 2M + 4$):* Lemma 16(1) at $(3, 4)$ gives $n \le \max(4M + 9,\; (2M + 4)(2M + 6)/12)$. Yet for every $M \ge 22$,
    $$
    \begin{aligned}
    2\bigl(N_M - (4M + 9)\bigr) &= M^2 - 7M - 18 > 0, \\
    12 N_M - (2M + 4)(2M + 6) &= 2M^2 - 14M - 24 > 0
    \end{aligned}
    $$
    (evaluating at $M = 22$ to $312$ and $636$ with positive derivatives $37$ and $74$). Contradiction.
  - *Subcase 2b ($H_3 \ge K + 3\epsilon$):* Test the numerical Band inequality of Proposition 13(b) on $\lambda^t$ with $d = 3$ and $q = 4$. Since $M \ge 22$, $dq + 7 + d = 22 \le 43 \le K$, so $(3, 4)$ is admissible. Failure of that inequality plus Lemma 16(3) ($f = 3$) gives
    $$
    W_4 \le 2(r - 1) + 4 \cdot 4 = 2r + 14 \le M + 14 < 2M = K + 1 \le W_4
    $$
    (as $M - 14 \ge 8 > 0$). Contradiction.

Thus every $\lambda \vdash n$ satisfies either the Balance threshold or the Band inequalities in at least one orientation; on every canonical triple, Propositions 13(b) and 15 imply that at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$. $\square$

**Proposition 19 (Intermediate capacity closure for $11 \le M \le 21$).** Let $11 \le M \le 21$, $1 \le r \le \lfloor M/2 \rfloor$, $\epsilon \in \{1, 2\}$, $K = 2M - 1$, and $n = N_M + 2r + \epsilon$ (covering all 165 canonical triples $2r + \epsilon \le M + 1$ of Lemma 6, plus the $5$ noncanonical triples with even $M \in \{12, 14, 16, 18, 20\}$, $r = M/2$, and $\epsilon = 2$). Then every partition $\lambda \vdash n$ satisfies either the Balance threshold ($\min(H_4, W_4) \le K$) or the Band inequalities of Proposition 13(b) in at least one orientation; in particular, for every canonical triple, at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$ by Propositions 13(b) and 15.

**Proof.** Suppose $\lambda \vdash n$ fails both the numerical Balance threshold $\min(H_4, W_4) \le K$ and the numerical Band inequalities of Proposition 13(b) in both orientations (for the given triple $(M, r, \epsilon)$, whether canonical or noncanonical), so $H_4 \ge K + 1$ and $W_4 \ge K + 1$. Note that when $\epsilon = 2$, the condition $W_f \ge K + \epsilon f$ is **not** monotone in $f$ (for example, the hook $\lambda = (K + 2, 1^{n - K - 2})$ has $W_1 = K + 2$ yet $W_2 = K + 3 < K + 4$). We therefore branch independently over all $2^4 \times 2^4 = 256$ boolean states $(m_W, m_H) \in \{0, 1\}^4 \times \{0, 1\}^4$, where $m_W(f) = \mathbf{1}[W_f \ge K + \epsilon f]$ and $m_H(f) = \mathbf{1}[H_f \ge K + \epsilon f]$ for $f \in \{1, 2, 3, 4\}$, assuming zero monotonicity for either $\epsilon \in \{1, 2\}$.

In any fixed state $(m_W, m_H)$, construct finite sets $\mathcal{D}_H, \mathcal{D}_W$ of valid upper bounds $(i, U)$ meaning $H_i \le U$ (respectively $W_j \le V$):

- Whenever $m_H(f) = 0$, record $(f, K + \epsilon f - 1) \in \mathcal{D}_H$.
- Whenever $m_H(f) = 1$, we have $H_f \ge K + \epsilon f$ (hence $h_1 \ge h_{1,\min} := \lceil (K + \epsilon f)/f \rceil$). For every $1 \le q \le \min(8, \lfloor (K - 7 - f)/f \rfloor, h_{1,\min} - \epsilon)$, $(d, q) = (f, q)$ is admissible for the numerical Band inequality of Proposition 13(b) on $\lambda^t$, so its failure plus Lemma 16(3) records $(q, 2r - 2 + q(f + 1)) \in \mathcal{D}_W$.
- Symmetrically populate $\mathcal{D}_W$ and $\mathcal{D}_H$ from $m_W(f)$.
- By Lemma 16(2), adjoin $(i + 1, U + \lfloor U/i \rfloor)$ to $\mathcal{D}_H$ for every $(i, U) \in \mathcal{D}_H$, and symmetrically for $\mathcal{D}_W$.

A state $(m_W, m_H)$ is impossible if either (i) some $(i, U) \in \mathcal{D}_H$ (or $\mathcal{D}_W$) with $i \ge 4$ satisfies $U < K + 1$ (contradicting $H_i \ge H_4 \ge K + 1$, resp. $W_i \ge W_4 \ge K + 1$), or (ii) some pair $(i, U) \in \mathcal{D}_H$ and $(j, V) \in \mathcal{D}_W$ produces a strict bound $\operatorname{bd}(i, U; j, V) < n$ via Lemma 16(1).

The exact-integer verifier `verify/verify.py` (`verify_intermediate_capacity`) tests all 170 triples $(M, r, \epsilon)$ for $11 \le M \le 21$, $1 \le r \le \lfloor M/2 \rfloor$, $\epsilon \in \{1, 2\}$ (of which 165 are canonical with $2r + \epsilon \le M + 1$, covering all $r \ge 1$ degrees in $67 \le n \le 253$) across all 43,520 boolean states and confirms zero surviving states. On every canonical triple, Propositions 13(b) and 15 therefore place at least one of $S^\lambda$ or $S^{\lambda^t}$ inside $S^{\mu_n} \otimes S^{\mu_n}$. $\square$

## 3.8 Boundary closure ($46 \le n \le 66$) and proof of Theorem 1

**Proposition 20 (Boundary closure for $46 \le n \le 66$).** For every integer $n \in \{46, \dots, 66\}$ (corresponding to $M \in \{9, 10\}$) and every partition $\lambda \vdash n$, at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$.

**Proof.** Partition the $21$ degrees $n \in \{46, \dots, 66\}$ by their canonical parameters $(M, r, \epsilon)$:

1. **$r = 0$ ($4$ degrees: $n \in \{46, 47, 56, 57\}$):** Proved on paper by Proposition 17 (with $n = 47$ additionally verified exhaustively over all $124{,}754$ partitions in `stress.py`).
2. **Closed by the 256-state dichotomy ($11$ degrees: $n \in \{48..51\} \cup \{58..64\}$):** Verified with zero surviving boolean states by `verify/verify.py` (\nolinkurl{verify_boundary_closure}), by the exact proof of Proposition 19.
3. **Remaining $6$ degrees ($n \in \{52, 53, 54, 55, 65, 66\}$):** We enumerate all partitions $\lambda \vdash n$ (up to conjugation, enforcing $w_1 \ge h_1$) via Frobenius diagonal hooks. Removing the first $k$ rows and first $k$ columns leaves a subdiagram $\lambda^{(k)}$ of size $\mathrm{left}$ whose first row $x = w_{k+1} - k \ge 1$ and first column $y = h_{k+1} - k \ge 1$ satisfy $x \le \min(\mathrm{left}, w_k - k)$, $y \le \min(\mathrm{left}, h_k - k, \mathrm{left} + 1 - x)$, and $xy \ge \mathrm{left}$ (hence $y \ge \lceil \mathrm{left}/x \rceil$). Once step $k$ finishes, the prefix lengths $(w_1, \dots, w_k)$ and $(h_1, \dots, h_k)$ are exact and immutable; pruning a branch whenever $k \ge 4$ and $\min(W_4, H_4) \le K$, or whenever $(w_1, \dots, w_k)$ and $(h_1, \dots, h_k)$ already satisfy Proposition 13(b) in either orientation (adding later terms $h_{k+1}, \dots$ only increases the Band capacity sum), never discards an uncovered partition.

Running this exact enumerator in `verify/verify.py` (`verify_boundary_closure`) yields $0$ surviving partitions at $n = 66$, and exactly $2, 17, 11, 53, 1$ surviving partitions at $n = 52, 53, 54, 55, 65$, respectively (84 survivors total). For every one of these 84 partitions, `verify/verify.py` asserts that either $\lambda$ or $\lambda^t$ directly satisfies the exact Young prefix inequalities $\sum_{j=1}^k h_j \le P_A(k)$ ($1 \le k \le \max A$) of Lemma 8(1) for the exact same Balance multiset $A$ constructed in Proposition 15. Hence $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$ in every case. $\square$

**Proof of Theorem 1.** By Lemma 5, it suffices to exhibit a non-self-conjugate partition $\mu_n \vdash n$ such that $g(\mu_n, \mu_n, \lambda) + g(\mu_n, \mu_n, \lambda^t) > 0$ for every $\lambda \vdash n$.

- For $5 \le n \le 45$, Computational result 4 certifies $\mu_n^{\mathrm{fin}} \neq (\mu_n^{\mathrm{fin}})^t$ via exact modulo-$P_1$ Murnaghan--Nakayama arithmetic: since Kronecker coefficients are nonnegative integers, $g(\mu, \mu, \lambda) \not\equiv 0 \pmod{P_1}$ or $g(\mu, \mu, \lambda^t) \not\equiv 0 \pmod{P_1}$ implies $g(\mu, \mu, \lambda) + g(\mu, \mu, \lambda^t) > 0$.
- For every $n \ge 46$, Lemma 6 produces unique $(M, r, \epsilon)$ with $M \ge 9$, $\epsilon \in \{1, 2\}$, $0 \le r \le \lfloor M/2 \rfloor$, and $\mu_n \neq \mu_n^t$. Every $n \ge 46$ falls into exactly one of three ranges:

  - $46 \le n \le 66$ ($M \in \{9, 10\}$): covered by Proposition 20.
  - $67 \le n \le 253$ ($11 \le M \le 21$, since $N_{11} = 66$ and $N_{22} = 253$): covered by Proposition 17 ($r = 0$) and Proposition 19 ($r \ge 1$).
  - $n \ge 254$ ($M \ge 22$): covered by Proposition 17 ($r = 0$) and Proposition 18 ($r \ge 1$).

In every case, at least one of $S^\lambda$ or $S^{\lambda^t}$ occurs in $S^{\mu_n} \otimes S^{\mu_n}$, completing the proof. $\square$

\begin{table}[htbp]
\centering
\scriptsize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{@{}rrl@{\hspace{12pt}}rrl@{}}
\toprule
$n$ & $p(n)$ & Witness $\mu_n^{\mathrm{fin}}$ (mod $P_1$) & $n$ & $p(n)$ & Witness $\mu_n^{\mathrm{fin}}$ (mod $P_1$) \\
\midrule
5 & 7 & $(4,1)$ & 31 & 6,842 & $(10,6,5,4,3,2,1)$ \\
6 & 11 & $(4,2)$ & 32 & 8,349 & $(11,6,5,4,3,2,1)$ \\
7 & 15 & $(4,2,1)$ & 33 & 10,143 & $(12,6,5,4,3,2,1)$ \\
8 & 22 & $(5,2,1)$ & 34 & 12,310 & $(13,6,5,4,3,2,1)$ \\
9 & 30 & $(6,2,1)$ & 35 & 14,883 & $(14,6,5,4,3,2,1)$ \\
10 & 42 & $(7,2,1)$ & 36 & 17,977 & $(15,6,5,4,3,2,1)$ \\
11 & 56 & $(5,3,2,1)$ & 37 & 21,637 & $(9,7,6,5,4,3,2,1)$ \\
12 & 77 & $(6,3,2,1)$ & 38 & 26,015 & $(10,7,6,5,4,3,2,1)$ \\
13 & 101 & $(7,3,2,1)$ & 39 & 31,185 & $(11,7,6,5,4,3,2,1)$ \\
14 & 135 & $(8,3,2,1)$ & 40 & 37,338 & $(12,7,6,5,4,3,2,1)$ \\
15 & 176 & $(9,3,2,1)$ & 41 & 44,583 & $(13,7,6,5,4,3,2,1)$ \\
16 & 231 & $(6,4,3,2,1)$ & 42 & 53,174 & $(14,7,6,5,4,3,2,1)$ \\
17 & 297 & $(7,4,3,2,1)$ & 43 & 63,261 & $(15,7,6,5,4,3,2,1)$ \\
18 & 385 & $(8,4,3,2,1)$ & 44 & 75,175 & $(16,7,6,5,4,3,2,1)$ \\
19 & 490 & $(9,4,3,2,1)$ & 45 & 89,134 & $(17,7,6,5,4,3,2,1)$ \\
20 & 627 & $(10,4,3,2,1)$ & \multicolumn{3}{@{}l}{\textit{Overlap degrees ($n = 46..55$; both $\mu_n^{\mathrm{fin}}$ and analytic $\mu_n$ certified):}} \\
21 & 792 & $(11,4,3,2,1)$ & 46 & 105,558 & $(10,8,7,6,5,4,3,2,1)$ [= $\mu_{46}$] \\
22 & 1,002 & $(7,5,4,3,2,1)$ & 47 & 124,754 & $(11,8,7,6,5,4,3,2,1)$ [= $\mu_{47}$] \\
23 & 1,255 & $(8,5,4,3,2,1)$ & 48 & 147,273 & $(12,8,\dots,1)$; $\mu_{48}=(11,8,\dots,2,1^2)$ \\
24 & 1,575 & $(9,5,4,3,2,1)$ & 49 & 173,525 & $(13,8,\dots,1)$; $\mu_{49}=(12,8,\dots,2,1^2)$ \\
25 & 1,958 & $(10,5,4,3,2,1)$ & 50 & 204,226 & $(14,8,\dots,1)$; $\mu_{50}=(11,9,7,\dots,3,2^2,1)$ \\
26 & 2,436 & $(11,5,4,3,2,1)$ & 51 & 239,943 & $(15,8,\dots,1)$; $\mu_{51}=(12,9,7,\dots,3,2^2,1)$ \\
27 & 3,010 & $(12,5,4,3,2,1)$ & 52 & 281,589 & $(16,8,\dots,1)$; $\mu_{52}=(12,9,7,\dots,3,2^2,1^2)$ \\
28 & 3,718 & $(13,5,4,3,2,1)$ & 53 & 329,931 & $(17,8,\dots,1)$; $\mu_{53}=(13,9,7,\dots,3,2^2,1^2)$ \\
29 & 4,565 & $(8,6,5,4,3,2,1)$ & 54 & 386,155 & $(18,8,\dots,1)$; $\mu_{54}=(12,10,7,\dots,3,2^3,1)$ \\
30 & 5,604 & $(9,6,5,4,3,2,1)$ & 55 & 451,276 & $(19,8,\dots,1)$; $\mu_{55}=(13,10,7,\dots,3,2^3,1)$ \\
\bottomrule
\end{tabular}
\caption{Exact non-self-conjugate universal witnesses certified modulo $P_1 = 10^9 + 7$ for all $41$ core finite degrees $n = 5..45$ ($540{,}623$ partitions) and all $10$ overlap degrees $n = 46..55$ ($2{,}444{,}230$ partitions). Every witness has zero mod-$P_1$ failures (\texttt{primes\_used = 1}).}
\end{table}

## 3.9 Sporadic groups, the Tits group, and proof of Corollary 2

**Proof of Corollary 2.** By the Classification of Finite Simple Groups, every non-abelian finite simple group $G$ belongs to one of four classes:

1. **Alternating groups $A_n$ ($n \ge 5$):** Every $A_n$ ($n \ge 5$) possesses a universal irreducible character by Theorem 1.
2. **Sporadic simple groups (26 groups):** Every sporadic simple group possesses a rational-valued orthogonal universal irreducible character by Computational result 3 (Table 2), independently re-verifying the personal communication of E. O'Brien recorded in [HSTZ13, Remark 1.3(3)].
3. **The Tits group ${}^2F_4(2)'$:** Possesses a universal irreducible character by [HSTZ13, Remark 1.3(1)], independently re-verified in Computational result 3 (Table 2: rational witness $\chi_{18}$ of degree $1300$ and smaller irrational witness $\chi_{12}$ of degree $624$).
4. **Simple groups of Lie type:** By [HSTZ13, Theorem 1.2 and Remark 1.3(1)], every finite simple group of Lie type other than $\mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ possesses a universal tensor square (afforded by the Steinberg character $\operatorname{St}$, including $\mathrm{Sp}_4(2)' \cong A_6$ and ${}^2G_2(3)' \cong \mathrm{PSL}_2(8)$). Conversely, by [HSTZ13, Theorem 1.2, Remark 1.3(2), and Lemma 5.3], when $G = \mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ (which includes $G_2(2)' \cong \mathrm{PSU}_3(3)$), $\operatorname{St}^2$ misses only the unique irreducible character $\phi_{\min}$ of degree $(q^n - q)/(q+1)$, and no $\chi \in \operatorname{Irr}(G)$ has $\chi^2$ containing both $1_G$ and $\phi_{\min}$.

Combining the four classes completes the proof of Corollary 2. $\square$

\begin{table}[htbp]
\centering
\scriptsize
\setlength{\tabcolsep}{2.8pt}
\begin{tabular}{@{}l r r r r c c c@{}}
\toprule
Group & $|G|$ & $k$ & Witness & Degree $\chi_G(1)$ & $\min \langle \chi_G^2, \psi \rangle$ & $\nu_2$ & Rat. \\
\midrule
$M_{11}$ & $7920$ & $10$ & $\chi_{8}$ & $44$ & $1$ & $+1$ & yes \\
$M_{12}$ & $95040$ & $15$ & $\chi_{7}$ & $54$ & $1$ & $+1$ & yes \\
$M_{22}$ & $443520$ & $12$ & $\chi_{6}$ & $99$ & $1$ & $+1$ & yes \\
$M_{23}$ & $10200960$ & $17$ & $\chi_{16}$ & $1035$ & $1$ & $+1$ & yes \\
$M_{24}$ & $244823040$ & $26$ & $\chi_{18}$ & $1771$ & $1$ & $+1$ & yes \\
$J_1$ & $175560$ & $15$ & $\chi_{4}$ & $76$ & $1$ & $+1$ & yes \\
$J_2$ & $604800$ & $21$ & $\chi_{10}$ & $90$ & $1$ & $+1$ & yes \\
$J_3$ & $50232960$ & $21$ & $\chi_{9}$ & $816$ & $1$ & $+1$ & yes \\
$J_4$ & $86775571046077562880$ & $62$ & $\chi_{21}$ & $95288172$ & $1$ & $+1$ & yes \\
$\mathrm{Co}_1$ & $4157776806543360000$ & $101$ & $\chi_{29}$ & $2816856$ & $1$ & $+1$ & yes \\
$\mathrm{Co}_2$ & $42305421312000$ & $60$ & $\chi_{25}$ & $129536$ & $1$ & $+1$ & yes \\
$\mathrm{Co}_3$ & $495766656000$ & $42$ & $\chi_{23}$ & $31625$ & $1$ & $+1$ & yes \\
$\mathrm{Fi}_{22}$ & $64561751654400$ & $65$ & $\chi_{17}$ & $75075$ & $1$ & $+1$ & yes \\
$\mathrm{Fi}_{23}$ & $4089470473293004800$ & $98$ & $\chi_{20}$ & $1951872$ & $1$ & $+1$ & yes \\
$\mathrm{Fi}_{24}'$ & $1255205709190661721292800$ & $108$ & $\chi_{20}$ & $415098112$ & $1$ & $+1$ & yes \\
$\mathrm{HS}$ & $44352000$ & $24$ & $\chi_{10}$ & $770$ & $1$ & $+1$ & yes \\
$\mathrm{McL}$ & $898128000$ & $24$ & $\chi_{9}$ & $1750$ & $1$ & $+1$ & yes \\
$\mathrm{He}$ & $4030387200$ & $33$ & $\chi_{12}$ & $1920$ & $1$ & $+1$ & yes \\
$\mathrm{Ru}$ & $145926144000$ & $36$ & $\chi_{10}$ & $23751$ & $1$ & $+1$ & yes \\
$\mathrm{Suz}$ & $448345497600$ & $43$ & $\chi_{9}$ & $5940$ & $1$ & $+1$ & yes \\
$\mathrm{O'N}$ & $460815505920$ & $30$ & $\chi_{2}$ & $10944$ & $1$ & $+1$ & yes \\
$\mathrm{HN}$ & $273030912000000$ & $54$ & $\chi_{18}$ & $267520$ & $1$ & $+1$ & yes \\
$\mathrm{Ly}$ & $51765179004000000$ & $53$ & $\chi_{12}$ & $3028266$ & $1$ & $+1$ & yes \\
$\mathrm{Th}$ & $90745943887872000$ & $48$ & $\chi_{20}$ & $2572752$ & $1$ & $+1$ & yes \\
$B$ & $4154781481226426191177580544000000$ & $184$ & $\chi_{27}$ & $309720864375$ & $1$ & $+1$ & yes \\
\addlinespace[2pt]
$M$ & \shortstack[r]{$808017424794512875886459904$\\$961710757005754368000000000$} & $194$ & $\chi_{31}$ & $28585990950721640625$ & $1$ & $+1$ & yes \\
\addlinespace[2pt]
${}^2F_4(2)'$ & $17971200$ & $22$ & $\chi_{18}$ & $1300$ & $1$ & $+1$ & yes \\
\bottomrule
\end{tabular}
\caption{Exact rational-valued orthogonal universal irreducible character witnesses for all 26 sporadic simple groups and the Tits group ${}^2F_4(2)'$ in GAP \texttt{CTblLib} v1.3.11 (1-based character index). For every real universal character, $\langle \chi_G^2, 1_G \rangle = 1$, so $\min_{\psi \in \operatorname{Irr}(G)} \langle \chi_G^2, \psi \rangle = 1$. In 24 of the 26 sporadic groups this rational witness also has minimum degree among all universal irreps; for $J_1$, $J_3$, and ${}^2F_4(2)'$, the smaller irrational universal witnesses $\chi_2$ (deg $56$), $\chi_7$ (deg $646$), and $\chi_{12}$ (deg $624$) are also verified across both exact cyclotomic routes.}
\end{table}

\clearpage

# 4. Verification

All programs in `verify/` use Python 3 standard library only (plus a C++17 compiler for `an_witness_search.cpp`), perform zero floating-point operations in any mathematical computation, assert the verified mathematical conditions and exact deterministic summary counts before printing any summary line, and refuse execution under `python3 -O` (`if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")`).

**Commands (from a fresh unzip of the archive):**
```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 verify_sporadics.py
```

**Recorded runtimes and hardware:** On Apple M5 Max (18 CPU cores, arm64) (Python 3.9.6, Apple clang 21.0.0; logs archived in `logs/`): `verify.py` ran in under 7 s (parallelized up to 12 processes for the C++ finite degrees), `stress.py` ran in under 12 s, and `verify_sporadics.py` ran in under 5 s (single thread).

**Expected key output lines (copied verbatim from `logs/`):**
```text
finite witnesses verified: n=5..45 (41 degrees, 540623 partitions) and overlap n=46..55 (10 degrees, 2444230 partitions), all certified mod P1
intermediate capacity verified: 170 (M,r,eps) triples for 11<=M<=21 (165 canonical, 43520 boolean states, 0 failures; 24 r=0 cases for 10<=M<=21)
boundary closure verified: n=46..66 (21 degrees; 4 r=0, 11 256-state; n=47: 0 surviving; n=66: 0 surviving; n in {52,53,54,55,65}: 84/84 covered by exact Young prefix bounds)
balance and asymptotic checks verified: M=9..60 balance (1768 triples, 0 failures), M>=22 (7 exact inequalities), full degree partition n=5..500
all verification checks completed with 0 failures
all stress checks completed: 22 mutations rejected, 0 failures
VERIFIED_ALL_26_SPORADICS_AND_TITS_EXACT_CYCLOTOMIC (27 groups, 67576 orth pairs, 1476 Route-B mults, 9 mutations rejected)
```

## 4.1 Alternating-group verifiers and stress suite

- **\nolinkurl{verify/verify.py} and \nolinkurl{verify/an_witness_search.cpp}:** Compiles \nolinkurl{an_witness_search.cpp} with `-std=c++17`, `-O3`, `-Wall`, `-Wextra`, `-Werror` and certifies every finite witness $\mu_n^{\mathrm{fin}}$ ($n = 5..45$, 41 degrees, 540,623 partitions) and overlap witness ($n = 46..55$, 10 degrees, 2,444,230 partitions) via exact modulo-$P_1$ ($P_1 = 10^9 + 7$, fallback $P_2 = 10^9 + 9$) Murnaghan--Nakayama border-strip dynamic programming; checks Balance packing for $M = 9..60$ (1,768 triples, 0 failures); checks all 7 asymptotic polynomials for $M \ge 22$ (value and derivative positivity at $M = 22$ plus direct check $M = 22..200$); verifies the zero-monotonicity 256-state dichotomy for all 170 triples in $11 \le M \le 21$ (165 canonical, 43,520 states, 0 failures, plus 24 $r = 0$ checks spanning $10 \le M \le 21$, i.e., 22 in $11 \le M \le 21$ and 2 at $M = 10$); and verifies complete boundary closure for all 21 degrees $n = 46..66$ ($4$ $r = 0$ degrees, $11$ 256-state degrees, $0$ survivors at $n = 47, 66$, and 84/84 survivors in $\{52, 53, 54, 55, 65\}$ passing exact Young prefix bounds $P_A(k)$).
- **`verify/stress.py`:** Independent recomputation and adversarial tests:

  1. Recompiles `an_witness_search.cpp` with `-fsanitize=address,undefined` and `-fno-sanitize-recover=all` and cross-checks all $672$ Kronecker residue pairs (modulo $P_1$ and $P_2$) for the canonical finite witness $\mu_n^{\mathrm{fin}}$ (one witness per degree, $n = 5..15$) bitwise against an independent pure-Python exact-integer Murnaghan--Nakayama engine.
  2. Constructs exact character tables of $A_n$ ($n = 5..10$) over class-dependent quadratic fields $\mathbb{Q}(\sqrt{D})$ (for example, $D \in \{-7, -15\}$ for $A_8$) with split conjugacy classes, verifies the full $|\operatorname{Irr}(A_n)| \times |\operatorname{Irr}(A_n)|$ orthogonality matrix, and verifies all $985$ direct $A_n$ tensor-square multiplicities for nonsplit (non-self-conjugate) input characters against every irreducible of $A_n$ (including both split halves $\chi^{\lambda, +}$ and $\chi^{\lambda, -}$ individually) against Lemma 5 (universal non-self-conjugate pair counts $2, 2, 5, 5, 7, 11$).
  3. Directly certifies the analytic witness $\mu_n$ of Theorem 1(1) modulo $P_1$ for all 10 overlap degrees $n = 46..55$ (explicitly asserting `zeros_p1 = 0`, `primes_used = 1`, and exact partition count $p(n)$, with no silent $P_2$ fallback), and directly tests the **oriented** Band criterion (Proposition 13) on $M = 9$ ($n = 46..51$: $885{,}426$ hits) plus $4$ extra-range low-$M$ degrees ($M \in \{6, 7, 8\}$, $n \in \{24, 31, 39, 40\}$: $63{,}550$ hits, outside Proposition 13's $M \ge 9$ hypothesis) together with the **oriented** Balance criteria on $M = 9, r \in \{1, 2\}$ ($n = 48..51$: $14{,}748$ Proposition 15 sufficient-condition $H_4 \le K$ hits and $508{,}028$ full Young-prefix $P_A(k)$ hits), without transposing $\lambda$, against exact mod-$P_1$/$P_2$ Kronecker dumps (across all $10$ dumps, $18$ targets have Kronecker coefficient vanishing modulo both $P_1$ and $P_2$, including $8$ in the Balance degrees $n = 48..51$, confirming orientation is falsifiable, with $0$ violations).
  4. Independently checks unpruned diagonal-hook enumeration against orientation-filtered ($w_1 \ge h_1$) ordinary partition enumeration for $n = 1..35$ ($43{,}035$ orientation-filtered partitions) and runs ordinary partition enumeration on $n = 47$ ($124{,}754$ partitions, $0$ with $\max(W_4, H_4) \le 24$).
  5. Stress-tests paper lemmas: $230$ marked-letter Ryser triples ($M = 4..20$), $33$ Lemma 10 and Proposition 13 geometry calls at $M \in \{9, 10, 11\}$ covering $17$ distinct $(M, r)$ cell decompositions, initial-segment placements, and row/column block-length ($L = L^t$) checks (including $27$ $r \ge 1$ interior block-length-$2$ calls across $14$ distinct $(M, r)$ geometries), direct unseparated exact-integer tensor contractions for $r = 0$ ($M = 3$, exact value $12$) and $r = 1$ ($M = 4$: $576$ terms, value $1$; $M = 5$: $2{,}304$ terms, value $1$ at $d = 1$ and $-16$ at $d = 2$), $10$ constructive $M \in \{9, 10, 11\}$ Band fixtures ($6$ distinct path placements) with exact interior path isolation and Pauli matrix products $[Q B Q^{-1}]_{11} \neq 0$ (cross-checked against the raw permutation sum of Lemma 11(2)), and $42$ $(T, x)$ pairs (even $T = 10..36$, $x \in \{2, 3, 4\}$, $0$ failures) together with $7{,}027$ constructive shift proofs for Lemma 14(4) (even $T = 14..36$, $x \in \{3, 4\}$, satisfying $T > 3x$), explicitly asserting boundary failures outside $T > 3x$ at $(4, 2)$, $(6, 3)$, $(6, 4)$, and $(8, 4)$.
  6. Confirms boundary and excluded cases: $A_3$ ($0$ universal irreps), $A_4$ (unique 3D universal irrep with multiplicities $[1, 1, 1, 2]$), $S_9$ ($0/30$ universal) versus $A_9$ ($7$ non-self-conjugate pairs universal), and self-conjugate split halves failing at $n \in \{5, 7, 8, 9, 12, 13\}$.
  7. Rejects 22/22 adversarial mutations (asserting the intended rejection reason on each: self-conjugate witnesses, non-universal witnesses, malformed partitions, rejection of the $A_9$ witness $(6, 2, 1)$ under the stricter $S_9$ criterion (`--sn`), zeroed self-conjugate and conjugate-pair Kronecker entries, dropped self-conjugate partition $(3, 1, 1)$ violating $p(n)$ completeness, silent second-prime fallback with `zeros_p1 = 1, primes_used = 2`, weakened Balance bounds, dropped Balance part, Balance multiset violating $\max(A) \le M$ while preserving sum and length, missing $+\epsilon d$ Band margin on a $51$-box partition, 256-state rejection at $n = 52$, dropped boundary degree, weakened Young multiset at $n = 55$, false $\epsilon = 2$ monotonicity on hook $(K + 2, 1^{n - K - 2})$, corrupted marked alphabet, corrupted dual flag $N_1 = T$, reversed-orientation Band on $n = 22$, and exterior-slot chosen placement at $p_4$ for $M = 9$), plus `python3 -O` refusals. All three scripts (`verify.py`, `stress.py`, `verify_sporadics.py`) also run cleanly under isolated mode `python3 -I`.

## 4.2 Exact dual-route cyclotomic verification of sporadic groups and ${}^2F_4(2)'$

`verify/verify_sporadics.py` reads seven verbatim, unmodified `.tbl` files from GAP `CTblLib` v1.3.11 (`data/ctbllib/`, copyright Thomas Breuer, `GPL-3.0-or-later`; SHA-256 manifest in `data/ctbllib/PROVENANCE.md`), asserts byte-for-byte SHA-256 digests unconditionally, and verifies every group via **two independent exact cyclotomic arithmetic implementations (sharing raw table block extraction from the verbatim `.tbl` files)**:

- **Route A (Canonical global $\mathbb{Z}$-basis $\mathcal{B}_\infty$ of $\mathbb{Z}[\zeta_\infty]$):** Reduces every root of unity via Chinese Remainder Theorem partial fractions and prime-power cyclotomic identities into the nested tensor-product basis $\mathcal{B}_\infty = \bigcup_N \bigotimes_{p \mid N} \mathcal{B}_p^{(v_p(N))}$, asserting exact vanishing of all non-rational basis coordinates in every inner product. Checks exact group orders, class-size sums, degree-square sums, simplicity kernels ($\ker(\chi_i) = \{1\}$ and $\chi_i(1) > 1$ for all $i \ge 2$), full row and column orthogonality (67,576 pairs each), exact Frobenius--Schur indicator $\nu_2(\chi_G) = +1$ via `powermap[2]`, exact multiplicity positivity $\langle \chi_G^2, \psi \rangle \ge 1$, and exact dimension sum $\sum_\psi \langle \chi_G^2, \psi \rangle \psi(1) = \chi_G(1)^2$.
- **Route B (Univariate polynomial quotient $\mathbb{Z}[x]/(\Phi_n(x))$ + rational Galois expectation):** Constructs all $34$ cyclotomic polynomials $\Phi_n(x)$ occurring in the tables (conductors up to $119$) from scratch by exact monic division, checks $\Phi_n(\zeta_n) = 0$ in $\mathcal{B}_\infty$, re-parses the extracted `.tbl` character-entry strings directly into $\mathbb{Z}[x]/(\Phi_n(x))$ (sharing raw table block extraction with Route A), and recomputes all 1,418 diagonal row norms and all 1,476 witness multiplicities using the exact rational Galois expectation $E(\zeta_N^k) = \mu(d)/\varphi(d) \in \mathbb{Q}$ ($d = N/\gcd(N, k)$) in `fractions.Fraction`, asserting exact equality with Route A.
- **Negative and mutation tests:** Asserts failure of all $27/27$ trivial characters and of the smallest non-universal nontrivial character in all $26$ groups other than $J_1$ (where all $14$ nontrivial irreps are real and universal), rejects 9/9 adversarial mutations (asserting the exact intended failure reason on each: perturbed integer and irrational entries in $M_{11}$ and $M$, halved centralizer in $M_{24}$ still dividing $|M_{24}|$ and rejected by the class-size sum check, corrupted `[GALOIS]` map in $J_3$, non-universal Monster $\chi_2$, valid non-simple direct product $M_{11} \times M_{11}$ passing all table and orthogonality axioms before failing the simplicity kernel check, corrupted SHA-256 digest, and negated $M_{11}$ witness failing the orthogonal $\nu_2 = +1$ indicator check), and refuses `python3 -O`.

## 4.3 Lean 4 audit of the imported external cyclic staircase theorem

On 2026-12-13, we audited the sole non-classical external theorem imported in the proof of Theorem 1, Theorem 9 (\nolinkurl{OAI.Saxl.cyclic_saxl_conjecture}), directly in a clean local mirror of `openai/math` at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1} (Apache License 2.0) under Lean `v4.34.1` (`mathlib4` commit \nolinkurl{d13f23b723b8a846827a245b89c10fc7d3f11612}, external import `Mathlib` only):

- Full build `lake build` \nolinkurl{OAI.RepresentationTheory.Saxl.Main}: exit code $0$ ($8{,}961$ jobs, $226.84$ s on Apple M5 Max).
- Static scan across all $38$ transitive \nolinkurl{OAI.RepresentationTheory.Saxl.*} modules ($7{,}558$ LOC): $0$ occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `partial`, `ofReduceBool`, or `decide +kernel`.
- `#print axioms` (\nolinkurl{lean_audit/check_saxl.lean}, output archived in \nolinkurl{lean_audit/axioms.log}, $15.98$ s): confirms \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture} and seven companion declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- `leanchecker -v` \nolinkurl{OAI.RepresentationTheory.Saxl} (archived in \nolinkurl{lean_audit/leanchecker_saxl_all38.log}, $142.44$ s, exit code $0$): replays all $38/38$ \nolinkurl{OAI.RepresentationTheory.Saxl.*} modules through the Lean `v4.34.1` kernel. (An independent external kernel such as `nanoda_bin` was not available for Lean `v4.34.1`.)

# 5. Scope and limits

- **Paper proofs not formalized in a proof assistant:** Lemmas 5--8, 10--12, 14, 16 and Propositions 13, 15, 17, 18 (together with the paper-side reductions of Propositions 19 and 20) are proved on paper and are not formalized in Lean 4. Because direct unseparated tensor contraction over all $\bigl(\prod_i |R_i \cap F|!\bigr)^2$ block-factorial terms of $u_F$ is only computationally feasible for small $M$, `stress.py` runs direct unseparated contractions at $M \le 5$, while at $M \in \{9, 10, 11\}$ it checks the exact Lemma 10 initial-segment placement and row/column block-length ($L = L^t$) agreement ($33$ calls covering $17$ distinct $(M, r)$ geometries; $27$ $r \ge 1$ interior checks across $14$ distinct geometries), Proposition 13(b) interior path isolation and Pauli matrix products ($10$ fixtures covering $6$ distinct path placements), direct oriented Band ($M = 9$, $n = 46..51$, plus extra-range low-$M$ checks at $M = 6..8$), and direct oriented Balance ($M = 9$, $r \in \{1, 2\}$, $n = 48..51$: $14{,}748$ $H_4 \le K$ sufficient-condition hits and $508{,}028$ full Young-prefix $P_A(k)$ hits) against exact mod-$P_1$/$P_2$ Kronecker dumps. The full unseparated contraction identity for general $M \ge 9$ is proved on paper and is not machine-checked. These paper proofs were checked by independent AI referees during pre-release review and have not been peer reviewed by human specialists.
- **External cyclic staircase input:** The $n \ge 46$ proof imports Theorem 9 (\nolinkurl{OAI.Saxl.cyclic_saxl_conjecture}, [OAI26b, Theorem 3.1], matched definition-by-definition to our $W_m$ in the Remark following Theorem 9 and in `lean_audit/README.md`). Although we built and kernel-replayed its 38 Lean modules locally under Lean `v4.34.1`, the companion preprint [OAI26b] is unrefereed and \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture} is an internal theorem outside \nolinkurl{ComparatorChallenges/Saxl.lean}.
- **Prior-work search reproducibility:** The dated prior-work sweep log (\nolinkurl{PRIOR_WORK_SWEEP_2026-12-13.md}) records both the automated multi-database search output and manual live online API supplements (the 50 newest unique OpenAlex citers of [HSTZ13] spanning 2015--2026 out of 55 total, Crossref, arXiv boolean queries, GitHub REST, Zenodo/DataCite, Palomar Registry, Hexagon Math) executed on 2026-12-13; because live remote APIs evolve and raw JSON payloads are not archived offline, those manual supplements are externally checked on 2026-12-13 rather than offline-reproducible from this archive.
- **Character-table provenance for sporadic groups:** `verify/verify_sporadics.py` verifies the character-table axioms and tensor-square positivity directly from the seven verbatim GAP `CTblLib` v1.3.11 `.tbl` files, but does not reconstruct those character tables from group generators or matrix representations. Their correspondence to the concrete sporadic simple groups relies on the ATLAS [CCNPW85] and subsequent verifications including Breuer, Magaard, and Wilson [BMW26] (doi:10.1016/j.jalgebra.2025.09.034).
- **Classification of Finite Simple Groups and Lie-type input:** Corollary 2 depends on the Classification of Finite Simple Groups and the peer-reviewed Lie-type theorem of Heide, Saxl, Tiep, and Zalesski [HSTZ13, Theorem 1.2, Remark 1.3(1)--(2), and Lemma 5.3].
- **Cases and refinements not addressed:** We do not prove Conjecture 9.1 of [Slo26] concerning the split halves $U^\pm$ of $S^{\rho_m}|_{A_{N_m}}$, nor Bessenrodt--Bowman Conjectures 10.2--10.3 [BB23] separating $\operatorname{Sym}^2$ and $\Lambda^2$, nor single-cyclic-submodule universality for $r > 0$.
- **Unread sources labelled:** Liebeck--Shalev--Tiep [LST21] (doi:10.1090/tran/8395) was not read in full and is cited only for its extension of [Sel24, Theorem 1.5] to $A_n$ as cited in [Sel24, Remark 1.10]. For Bessenrodt [Bes18], the `arXiv:1704.00707v1` preprint was read and its numbering (Corollary 4.9 and Remark 4.10) is cited; the published journal PDF was not read directly. For Gutschwager [Gut11], the `arXiv:0904.4778v3` preprint was read and its numbering (Lemma 3.1) is cited; the published journal PDF was not read directly. For James--Kerber [JK81], Section 2.5 is cited as recalled in [PPV16, Section 9] and [Slo26, Section 9.2].
- **Third-party provenance and licensing:** Original paper and text are CC BY 4.0; original verification code (`verify/`, `lean_audit/check_saxl.lean`) is MIT; the seven verbatim `.tbl` files, `GPL`, and `PackageInfo.g` in `data/ctbllib/` are redistributed unmodified from GAP `CTblLib` v1.3.11 (2025-05-25, Thomas Breuer) under `GPL-3.0-or-later`.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- **[BB23]** C. Bessenrodt and C. Bowman, *Splitting Kronecker squares, 2-decomposition numbers, Catalan combinatorics, and the Saxl conjecture*, Algebraic Combinatorics **6** (2023), no. 4, 863--899. doi:10.5802/alco.294, arXiv:2202.03066v3.
- **[BBS21]** C. Bessenrodt, C. Bowman, and L. Sutton, *Kronecker positivity and 2-modular representation theory*, Transactions of the American Mathematical Society, Series B **8** (2021), 1024--1055. doi:10.1090/btran/70, arXiv:1903.07717v3.
- **[Bes18]** C. Bessenrodt, *Critical classes, Kronecker products of spin characters, and the Saxl conjecture*, Algebraic Combinatorics **1** (2018), no. 3, 353--369. doi:10.5802/alco.18, arXiv:1704.00707v1.
- **[BMW26]** T. Breuer, K. Magaard, and R. A. Wilson, *Verification of the conjugacy classes and ordinary character table of the Monster*, Journal of Algebra **703** (2026), 452--463. doi:10.1016/j.jalgebra.2025.09.034.
- **[Bre25]** T. Breuer, *CTblLib --- The GAP Character Table Library, Version 1.3.11*, GAP package, May 25, 2025. <https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib>
- **[CCNPW85]** J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite Groups: Maximal Subgroups and Ordinary Characters for Simple Groups*, Clarendon Press, Oxford, 1985. ISBN 0-19-853199-0.
- **[FH91]** W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics, vol. 129, Springer-Verlag, New York, 1991. doi:10.1007/978-1-4612-0979-9.
- **[Gut11]** C. Gutschwager, *Generalised stretched Littlewood--Richardson coefficients*, Journal of Combinatorial Theory, Series A **118** (2011), no. 6, 1829--1842. doi:10.1016/j.jcta.2011.02.005, arXiv:0904.4778v3.
- **[HR23]** N. Harman and C. Ryba, *A tensor-cube version of the Saxl conjecture*, Algebraic Combinatorics **6** (2023), no. 2, 507--511. doi:10.5802/alco.267, arXiv:2206.13769v2.
- **[HSTZ13]** G. Heide, J. Saxl, P. H. Tiep, and A. E. Zalesski, *Conjugacy action, induced representations and the Steinberg square for simple groups of Lie type*, Proceedings of the London Mathematical Society (3) **106** (2013), no. 4, 908--930. doi:10.1112/plms/pds062, arXiv:1209.1768v1.
- **[Ike15]** C. Ikenmeyer, *The Saxl conjecture and the dominance order*, Discrete Mathematics **338** (2015), no. 11, 1970--1975. doi:10.1016/j.disc.2015.04.027, arXiv:1410.6549v2.
- **[Jam78]** G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics, vol. 682, Springer-Verlag, Berlin, 1978. doi:10.1007/BFb0067708.
- **[JK81]** G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of Mathematics and its Applications, vol. 16, Addison-Wesley, Reading, MA, 1981 (reissued by Cambridge University Press, 1984). doi:10.1017/CBO9781107340732.
- **[LS17]** S. Luo and M. Sellke, *The Saxl conjecture for fourth powers via the semigroup property*, Journal of Algebraic Combinatorics **45** (2017), no. 1, 33--80. doi:10.1007/s10801-016-0700-z, arXiv:1511.02387v2.
- **[LST21]** M. W. Liebeck, A. Shalev, and P. H. Tiep, *McKay graphs for alternating and classical groups*, Transactions of the American Mathematical Society **374** (2021), no. 8, 5651--5676. doi:10.1090/tran/8395.
- **[Mac95]** I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Mathematical Monographs, Clarendon Press, Oxford, 1995. \nolinkurl{doi:10.1093/oso/9780198534891.001.0001}.
- **[MS26]** N. Monteiro and A. Stasinski, *A tensor square theorem for characters of $\mathrm{GL}_n(q)$*, preprint, September 15, 2026. arXiv:2609.17319v1.
- **[OAI26a]** OpenAI, *Universal Tensor Squares for Symmetric Groups*, OpenAI Math Release preprint, manuscript dated September 24, 2026; GitHub repository `openai/math` (initial release commit \nolinkurl{adc7f1241b42e322a6451854ab7e4b4c146bf78a}, October 6, 2026; audited at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, December 12, 2026). <https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf>
- **[OAI26b]** OpenAI, *A Cyclic Polytabloid Proof of Saxl's Conjecture*, OpenAI Math Release preprint, manuscript dated September 24, 2026; GitHub repository `openai/math` (initial release commit \nolinkurl{adc7f1241b42e322a6451854ab7e4b4c146bf78a}, October 6, 2026; audited at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, December 12, 2026); Lean 4 declaration \nolinkurl{OAI.Saxl.cyclic_saxl_conjecture} in \nolinkurl{lean/OAI/RepresentationTheory/Saxl/Main.lean}. <https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf>
- **[PPV16]** I. Pak, G. Panova, and E. Vallejo, *Kronecker products, characters, partitions, and the tensor square conjectures*, Advances in Mathematics **288** (2016), 702--731. doi:10.1016/j.aim.2015.11.002, arXiv:1304.0738v2.
- **[Sag01]** B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric Functions*, 2nd ed., Graduate Texts in Mathematics, vol. 203, Springer-Verlag, New York, 2001. doi:10.1007/978-1-4757-6804-6.
- **[Sel24]** M. Sellke, *Covering $\mathsf{Irrep}(S_n)$ with tensor products and powers*, Mathematische Annalen **388** (2024), no. 1, 831--865 (published online 2022). doi:10.1007/s00208-022-02532-3, arXiv:2004.05283v4.
- **[Slo26]** Z. Slonim, *The Saxl conjecture*, preprint, December 1, 2026 (version 2, December 3, 2026). arXiv:2612.02906v2.
