---
title: "A 36-term product stabilizer decomposition of eight copies of the qutrit Norrell state, and $\\gamma_N \\le (1+\\log_3 2)/4$"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · doi:10.5281/zenodo.24829791 · Preprint, not peer reviewed"
geometry: margin=2.5cm
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
---

# Abstract

For the qutrit Norrell state $|N\rangle=\frac{1}{\sqrt6}(-|0\rangle+2|1\rangle-|2\rangle)$ we write $|N\rangle^{\otimes8}$ as a linear combination of $36$ tensor products of single-qutrit stabilizer states, and $|N\rangle^{\otimes10}$ as a combination of $92$. By submultiplicativity the stabilizer-rank exponent satisfies
$$\gamma_N\ \le\ \frac{\log_3 36}{8}\ =\ \frac{1+\log_3 2}{4}\ \approx\ 0.40773244 .$$
The previous bounds known to us are $\gamma_N\le\log_3(4)/3\approx0.42061984$ (Labib and Russo, arXiv:2605.28586v1) and $\gamma_N\le\log_3(10)/5\approx0.41918065$ from a ten-term decomposition of $|N\rangle^{\otimes5}$ recorded in the Unitary Foundation `stabrank` repository; the new bound is lower by $0.01144822$ than the latter. The decompositions come from a three-term identity over $\mathbb{Z}[\omega]$, $\omega=e^{2\pi i/3}$, averaged over $\mathbb{F}_3$-phases so that all but a few cross terms cancel; this averaging is related to the linear-code approach suggested by Qassim, Pashayan and Gosset [QPG], and what is new here is the specific $36$- and $92$-term decompositions and the resulting exponent. The proof is by hand; the identities are also checked entry by entry, in exact arithmetic over $\mathbb{Q}(\omega)$, by two separately written verifiers with no shared code (both produced by the same author with AI assistance). As a secondary item we include an exact finite-field computation showing $\chi(|T_3\rangle^{\otimes3})\ge5$ for the qutrit $T$-state; this is weaker than bounds already recorded in `stabrank` ($\ge7$, and the value $8$ at its "attested" tier) and is included only as an independent check by a different method. Preprint, not peer reviewed.

# 1. Introduction and prior work

The stabilizer rank $\chi(|\psi\rangle)$ of an $m$-qudit state is the least $r$ such that $|\psi\rangle=\sum_{j=1}^rc_j|s_j\rangle$ with stabilizer states $|s_j\rangle$ (Bravyi, Smith and Smolin [BSS]). For a single-qudit state $\psi$ of prime dimension $d$, $\chi(\psi^{\otimes(a+b)})\le\chi(\psi^{\otimes a})\chi(\psi^{\otimes b})$, so by Fekete's lemma $\gamma_\psi=\lim_m m^{-1}\log_d\chi(\psi^{\otimes m})=\inf_m m^{-1}\log_d\chi(\psi^{\otimes m})$ exists, and any single decomposition of $\psi^{\otimes m}$ into $r$ stabilizer states gives $\gamma_\psi\le m^{-1}\log_dr$. We also use the product rank $\chi_{\mathrm{prod}}$, in which every $|s_j\rangle$ is a tensor product of single-qudit stabilizer states; $\chi\le\chi_{\mathrm{prod}}$.

For qubits, the best upper bound for the $|T\rangle$ state known to us is $\gamma_T\le0.3963$ (as stated in the abstract of Qassim, Pashayan and Gosset [QPG]); for the face-centre qubit magic state Bevins [Be] proves $3/8$. Liu and Zhou [LZ] prove exponential lower bounds for exact stabilizer rank. For qutrits, the single-qutrit Clifford group has four orbits of the standard magic states studied by Labib and Russo [LR]: the Strange state $|S\rangle$, the Norrell state $|N\rangle$ (from Veitch, Mousavian, Gottesman and Emerson [VMGE], as cited in [LR]), an eigenstate $|H_3\rangle$ of the qutrit Hadamard, and the qutrit $T$-state $|T_3\rangle$ (Howard and Vala [HV]). The bound $\chi(|T_3\rangle^{\otimes2})\le3$, hence $\gamma_{T_3}\le1/2$, is credited to Kocia and Sarovar [KS] in [SR]; [LR] call $\gamma_{T_3}\le1/2$ the prior baseline. Labib and Russo [LR] give, in their abstract, $\gamma_S\le\log_3(2)/2$ and $\gamma_N,\gamma_{H_3}\le\log_3(4)/3\approx0.42061984$, together with $\Omega(m/\log m)$ lower bounds for the $N$ and $H_3$ orbits. The open-source `stabrank` repository of the Unitary Foundation [SR] (a public ledger of bounds, not peer reviewed) records, among others: $\chi(|N\rangle^{\otimes5})\le10$ (machine-checked in Lean 4), giving $\gamma_N\le\log_3(10)/5\approx0.41918065$, its best Norrell exponent; $\chi(|N\rangle^{\otimes6})\le16$; and for $|T_3\rangle^{\otimes3}$ the lower bounds $\ge6$ (pull request #16, merged 8 September 2026), $\ge7$ (pull request #41, "verified" tier) and $\ge8$ ("attested" tier, pull request #62, with an independent rerun in pull request #156), against the upper bound $8$.

**Search statement.** On 4 December 2026 we searched arXiv (abstract and full-text queries "Norrell", "stabilizer rank" with "qutrit"), the works citing arXiv:2605.28586 (Semantic Scholar citation list: arXiv:2612.02236, 2610.17500, 2610.02172; the OpenAlex `cites:` query was rate-limited that day), Zenodo ("stabilizer rank", "Norrell"), the `stabrank` site, its bound files and its pull requests, and the web. We found no decomposition of $|N\rangle^{\otimes m}$ giving an exponent below $\log_3(10)/5$, and no bound $\chi(|N\rangle^{\otimes8})\le36$; this is not a claim of priority. For $|T_3\rangle^{\otimes3}$ we found the stronger lower bounds listed above, so Computational result 3 below is not new.

# 2. Results

Write $|N_0\rangle=(-1,2,-1)^T$ and $|+_0\rangle=(1,1,1)^T$ for unnormalized vectors. The `stabrank` repository [SR] writes the Norrell state as $(|0\rangle+|1\rangle-2|2\rangle)/\sqrt6$; this is $-X|N\rangle$ with $X|j\rangle=|j+1\rangle$, and since $X$ is a Pauli operator and the sign is a global phase, both conventions have the same stabilizer rank and the same product stabilizer rank for every number of copies.

**Theorem 1.** $\chi_{\mathrm{prod}}(|N\rangle^{\otimes8})\le36$ and $\chi_{\mathrm{prod}}(|N\rangle^{\otimes10})\le92$. Consequently
$$\gamma_N\le\gamma_N^{\mathrm{prod}}\le\frac{\log_336}{8}=\frac{1+\log_32}{4}\approx0.40773244,$$
compared with $\log_3(10)/5\approx0.41918065$ [SR] (difference $-0.01144822$) and $\log_3(4)/3\approx0.42061984$ [LR] (difference $-0.01288740$). The $m=10$ decomposition gives $\log_3(92)/10\approx0.41159093$, which is weaker than the $m=8$ bound. The same construction also gives $\chi_{\mathrm{prod}}(|N\rangle^{\otimes4})\le7$ and $\chi_{\mathrm{prod}}(|N\rangle^{\otimes5})\le10$. The corresponding bounds on $\chi$ are known [LR, SR]; the ten-term witness for $|N\rangle^{\otimes5}$ in [SR] uses two-qutrit stabilizer factors, so it bounds $\chi$ but not $\chi_{\mathrm{prod}}$, and the product bound $\chi_{\mathrm{prod}}(|N\rangle^{\otimes5})\le10$ is from this paper.

**Lemma 2 (reduction modulo a prime).** Let $R=\mathbb{Z}[\zeta_9,\sqrt3]$, $r\ge1$, and let $p>r^r$ be a prime with $18\mid p-1$ and $\left(\frac3p\right)=1$. Then there is a ring homomorphism $\varphi:R\to\mathbb{F}_p$, and for every $m$ and every $\psi_0\in R^{3^m}$: if $\varphi(\psi_0)$ is not an $\mathbb{F}_p$-linear combination of at most $r$ vectors $\varphi(s)$, $s$ an unnormalized $m$-qutrit stabilizer state, then $\chi(\psi_0)\ge r+1$.

The idea of deciding exact stabilizer rank by computing ranks modulo a large prime under a Hadamard bound is also used in the `stabrank` repository (pull request #62 describes ranks "mod $2^{31}-1$ under the Hadamard bound"); we state and prove the version we use.

**Computational result 3 (not new; an independent check).** With $|T_0\rangle=(1,\zeta_9,\zeta_9^{-1})^T$, $\zeta_9=e^{2\pi i/9}$: $\chi(|T_3\rangle^{\otimes3})\ge5$. This is weaker than the bounds $\ge7$ and $=8$ recorded in [SR]. The same programs also re-check, for $m=3$, $\chi\ge4$ for $|S\rangle^{\otimes3}$, $|N\rangle^{\otimes3}$, $|H_3\rangle^{\otimes3}$ and $|T_3\rangle^{\otimes3}$, and $\chi\ge3$ at $m=2$ for $N$, $H_3$, $T_3$ (all known [LR, SR]).

# 3. Proofs

## 3.1 Proof of Theorem 1

Use $X|x\rangle=|x+1\rangle$ and $Z|x\rangle=\omega^x|x\rangle$. The unnormalized vectors
$$|s_0\rangle=(0,1,0)^T,\quad|s_1\rangle=(1,\omega^2,1)^T,\quad|s_2\rangle=(1,\omega,1)^T,\quad|+_0\rangle=(1,1,1)^T$$
are stabilizer states: $(\omega^2Z)|s_0\rangle=|s_0\rangle$, $(\omega^2XZ^2)|s_1\rangle=|s_1\rangle$, $(\omega XZ)|s_2\rangle=|s_2\rangle$ and $X|+_0\rangle=|+_0\rangle$. Put $|\tilde p_0\rangle=3|s_0\rangle$, $|\tilde p_1\rangle=(\omega-1)|s_1\rangle$, $|\tilde p_2\rangle=(\omega^2-1)|s_2\rangle$. Using $1+\omega+\omega^2=0$, so that $(\omega-1)\omega^2=2+\omega$ and $(\omega^2-1)\omega=2+\omega^2$, one checks coordinatewise
$$|\tilde p_k\rangle=|N_0\rangle+\omega^k|+_0\rangle\qquad(k\in\{0,1,2\}).\tag{1}$$

*Three copies.* For $k\in\mathbb{F}_3$ let $|\Psi_3(k)\rangle=\frac13\sum_{u\in\mathbb{F}_3}|\tilde p_u\rangle\otimes|\tilde p_u\rangle\otimes|\tilde p_{u+k}\rangle$. Expanding by (1), the term with $|+_0\rangle$ in the positions of a set $S\subseteq\{1,2,3\}$ and $|N_0\rangle$ elsewhere has coefficient $\frac13\sum_u\omega^{|S|u+[3\in S]k}$, which vanishes unless $3\mid|S|$. So
$$|\Psi_3(k)\rangle=|N_0\rangle^{\otimes3}+\omega^k|+_0\rangle^{\otimes3},\qquad\chi_{\mathrm{prod}}(|\Psi_3(k)\rangle)\le3.\tag{2}$$

*Eight copies.* Let $|\Phi_8\rangle=\frac13\sum_{w\in\mathbb{F}_3}|\tilde p_w\rangle\otimes|\tilde p_w\rangle\otimes|\Psi_3(w)\rangle\otimes|\Psi_3(w)\rangle$, a combination of $3\cdot1\cdot1\cdot3\cdot3=27$ product stabilizer states. Each of the four blocks has the form $A_i+\omega^wB_i$, with $(A_i,B_i)=(N_0,+_0)$ for $i=1,2$ and $(N_0^{\otimes3},+_0^{\otimes3})$ for $i=3,4$. Averaging over $w$ keeps exactly the subsets $S\subseteq\{1,2,3,4\}$ of blocks with $3\mid|S|$: $S=\emptyset$ and the four subsets of size $3$. Hence
$$|\Phi_8\rangle=|N_0\rangle^{\otimes8}+|N_0\rangle\otimes|+_0\rangle^{\otimes7}+|+_0\rangle\otimes|N_0\rangle\otimes|+_0\rangle^{\otimes6}+|+_0\rangle^{\otimes2}\otimes|N_0\rangle^{\otimes3}\otimes|+_0\rangle^{\otimes3}+|+_0\rangle^{\otimes5}\otimes|N_0\rangle^{\otimes3}.$$
Each of the last four terms is removed using (1) or (2) with one more product of $|+_0\rangle$'s:
$$|N_0\rangle^{\otimes8}=|\Phi_8\rangle-|\tilde p_0\rangle\otimes|+_0\rangle^{\otimes7}-|+_0\rangle\otimes|\tilde p_1\rangle\otimes|+_0\rangle^{\otimes6}-|+_0\rangle^{\otimes2}\otimes|\Psi_3(2)\rangle\otimes|+_0\rangle^{\otimes3}-|+_0\rangle^{\otimes5}\otimes|\Psi_3(0)\rangle+|+_0\rangle^{\otimes8}.\tag{3}$$
Indeed the four subtracted terms produce the four unwanted terms plus $|+_0\rangle^{\otimes8}$ with total coefficient $1+\omega+\omega^2+1=1$, which the last term cancels. The number of product stabilizer states on the right is $27+1+1+3+3+1=36$, so $\chi_{\mathrm{prod}}(|N\rangle^{\otimes8})\le36$, and
$$\gamma_N\le\gamma_N^{\mathrm{prod}}\le\frac{\log_336}{8}=\frac{2+2\log_32}{8}=\frac{1+\log_32}{4}.$$

*Ten copies.* Replacing one $|\tilde p_w\rangle$ block in $|\Phi_8\rangle$ by a third $|\Psi_3(w)\rangle$ gives $\frac13\sum_w|\tilde p_w\rangle\otimes|\Psi_3(w)\rangle^{\otimes3}$ with $3\cdot3^3=81$ product terms. The four size-3 cross terms are removed with phase twists $(0,1,2,0)$ as above, at cost $1+3+3+3=10$ product terms, and one $|+_0\rangle^{\otimes10}$ term cancels the remainder: $81+10+1=92$.

*Four and five copies.* $\omega|\tilde p_0\rangle\otimes|\Psi_3(0)\rangle-|\tilde p_1\rangle\otimes|\Psi_3(1)\rangle=(\omega-1)|N_0\rangle^{\otimes4}+(\omega-\omega^2)|+_0\rangle^{\otimes4}$ gives $\chi_{\mathrm{prod}}(|N\rangle^{\otimes4})\le3+3+1=7$. Averaging over the code $\{(u,u,v,v,u+v):u,v\in\mathbb{F}_3\}$ gives $\frac19\sum_{u,v}|\tilde p_u\tilde p_u\tilde p_v\tilde p_v\tilde p_{u+v}\rangle-|+_0\rangle^{\otimes5}=|N_0\rangle^{\otimes5}$, so $\chi_{\mathrm{prod}}(|N\rangle^{\otimes5})\le10$.

The explicit term lists for $m=4,5,8,10$ are in `data/norrell_witnesses_exact.json`. $\square$

## 3.2 Proof of Lemma 2

Since $18\mid p-1$, $\mathbb{F}_p^\times$ has an element $z$ of order $9$, a root of $\Phi_9(x)=x^6+x^3+1$; since $(3/p)=1$ there is $s$ with $s^2=3$. The only quadratic subfield of $\mathbb{Q}(\zeta_9)$ is $\mathbb{Q}(\sqrt{-3})$, so $\sqrt3\notin\mathbb{Q}(\zeta_9)$ and $R\cong\mathbb{Z}[x,y]/(\Phi_9(x),y^2-3)$; thus $x\mapsto z$, $y\mapsto s$ defines $\varphi$. Unnormalized $m$-qutrit stabilizer states can be chosen with entries in $\{0,1,\omega,\omega^2\}$ (Hostens, Dehaene and De Moor [HDM]; Gross [G]).

Suppose $\psi_0=\sum_{j=1}^kc_js_j$ with $k\le r$, chosen with $k$ minimal, so the $s_j$ are linearly independent. Choose a $k\times k$ submatrix $B$ of $[s_1,\dots,s_k]$ with $D=\det B\ne0$. Each column of $B$ has Euclidean norm at most $\sqrt k$, so by Hadamard's inequality $|D|\le k^{k/2}$, and $1\le D\bar D=|D|^2\le k^k\le r^r<p$; since $D\bar D$ is a positive integer, $\varphi(D)\varphi(\bar D)\ne0$, so $\varphi(D)\ne0$. By Cramer's rule $Dc_j\in R$ and $D\psi_0=\sum_j(Dc_j)s_j$ in $R^{3^m}$. Applying $\varphi$ and dividing by $\varphi(D)$ writes $\varphi(\psi_0)$ as a combination of $k\le r$ vectors $\varphi(s_j)$. $\square$

## 3.3 Computational result 3: method

The program `verify/verify_lower_bounds_exact.cpp` builds all $12$, $360$ and $30{,}240$ stabilizer states for $m=1,2,3$ (the counts $3^m\prod_{j=1}^m(3^j+1)$ of [HDM, G]), checks for each state a set of $m$ independent commuting Pauli operators fixing it, and checks that the states are pairwise projectively distinct, so the lists are complete. It then works modulo $p$ for primes $p$ with $256<p<2^{31}$, $18\mid p-1$ and $(3/p)=1$ (so Lemma 2 applies with $r=4$). For rank $\le3$ it exhausts all triples. For rank $\le4$ and $|T_0\rangle^{\otimes3}$ it uses a group $G$ of order $324$ of maps of $\mathbb{C}^{27}$ that permute the stabilizer states and fix $|T_0\rangle^{\otimes3}$ up to a scalar: qutrit permutations, local diagonal Clifford shifts, and complex conjugation composed with $|1\rangle\leftrightarrow|2\rangle$ on every qutrit. The group is applied to a hypothetical complex decomposition before reduction modulo $p$, which is valid also for the antilinear generator. Up to $G$ every quadruple has a canonical form indexed by $1{,}454{,}204$ pairs; for each pair, completions are found by a linear-projection hash with an exact $27$-coordinate check of every candidate and a separate exhaustive list for vectors whose first hash coordinate is zero, so no candidate is missed. The separately written program `verify/cleanroom/v2_cleanroom_lower.cpp` (no shared code, but the same symmetry reduction and hence the same $1{,}454{,}204$ pairs) enumerates stabilizer states differently (Lagrangian subspaces of $\mathbb{F}_3^{2m}$ and Pauli projectors), lists all $324$ group elements explicitly and repeats the exhaustion.

# 4. Verification

All programs use exact arithmetic: Python `fractions.Fraction` over $\mathbb{Q}(\omega)$ for the upper bounds, and integers modulo $p$ with 128-bit accumulators for the lower bound. Commands, from the unpacked archive:

```
python3 verify/verify_norrell_exact.py
cmp verify/norrell_witnesses_exact.json data/norrell_witnesses_exact.json
python3 verify/cleanroom/v2_cleanroom_upper.py
clang++ -std=c++20 -O3 -march=native -pthread verify/verify_lower_bounds_exact.cpp -o lb
./lb 1000000009 ; ./lb 1000000297 ; ./lb 2000000089
clang++ -std=c++20 -O3 -march=native -pthread verify/cleanroom/v2_cleanroom_lower.cpp -o lbc
./lbc 1000000513 ; ./lbc 2000000089
```

`verify_norrell_exact.py` rebuilds the decompositions for $m=1,\dots,5,8,10$, checks every one of the $3^m$ amplitudes in $\mathbb{Q}(\omega)$, checks commuting independent Pauli stabilizers for every single-qutrit factor, writes the $m=4,5,8,10$ term lists to `verify/norrell_witnesses_exact.json`, reloads and rechecks them, re-checks the small-copy decompositions of $|S\rangle$, $|H_3\rangle$, $|T_3\rangle$, and runs four corrupted-witness tests that must fail. The `cmp` line confirms that the regenerated file equals the archived certificate. `v2_cleanroom_upper.py`, written separately with no shared code, represents $\omega$ by a $2\times2$ rational matrix, enumerates the 12 single-qutrit stabilizer states itself, checks every factor in the archived JSON against them, checks all four decompositions in all $3^m$ amplitudes, and runs six corruption tests. It also contains a floating-point check that the four magic states lie in distinct Clifford orbits; that part is a sanity check and is not used for any claim. Every success line in these programs is printed after `assert` statements on recomputed values; the C++ programs exit with a non-zero status on any failure.

Fresh runs from the unpacked archive on an Apple M5 Max (Python 3.9.6, Apple clang 21.0.0, the C++ programs using 16 threads) are in `logs/`; the runtimes are listed in `README.md`. The lower-bound programs report `0 hits` for $|T_0\rangle^{\otimes3}$ at rank $\le4$ at every prime, and positive controls (planted rank-3 and rank-4 vectors) are found.

**What the code does not check.** Submultiplicativity and the passage from $\chi_{\mathrm{prod}}(|N\rangle^{\otimes8})\le36$ to $\gamma_N$ (Section 1); Lemma 2; the completeness count of stabilizer states [HDM, G]; and the argument that the symmetry group may be applied before reduction modulo $p$ (Section 3.3).

# 5. Scope and limits

- Theorem 1 is an upper bound. We do not know $\chi(|N\rangle^{\otimes8})$, and we make no claim that $(1+\log_32)/4$ is close to $\gamma_N$; Labib and Russo prove only $\Omega(m/\log m)$ lower bounds for this orbit.
- Computational result 3 is weaker than bounds recorded in [SR] before this work, and is included only as an independent check by a different program.
- Sources not read in full: for [LR], [Be], [LZ], [KS], [QPG], [VMGE], [HV] we read the abstracts and bibliographic records; for [SR] we read the public site, the bound files and the descriptions of pull requests #16, #41, #62, #156, #171 and #194. We cite no theorem numbers from these sources. The [SR] entries are not peer reviewed; we report them at the tier the repository gives them.
- Lemma 2 and the symmetry argument of Section 3.3 are proved on paper only and are not formalized. Theorem 1 is proved by hand and checked by computer; it is not formalized in a proof assistant.
- All code and data in the archive were written by the author with AI assistance; there is no third-party code.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [Be] S. Bevins, A three-eighths upper bound on the stabilizer-rank exponent of face-center magic states, arXiv:2610.17500v1 (2026).
- [BSS] S. Bravyi, G. Smith and J. A. Smolin, Trading classical and quantum computational resources, Phys. Rev. X 6 (2016), 021043. doi:10.1103/PhysRevX.6.021043.
- [G] D. Gross, Hudson's theorem for finite-dimensional quantum systems, J. Math. Phys. 47 (2006), 122107. doi:10.1063/1.2393152.
- [HDM] E. Hostens, J. Dehaene and B. De Moor, Stabilizer states and Clifford operations for systems of arbitrary dimensions and modular arithmetic, Phys. Rev. A 71 (2005), 042315. doi:10.1103/PhysRevA.71.042315.
- [HV] M. Howard and J. Vala, Qudit versions of the qubit $\pi/8$ gate, Phys. Rev. A 86 (2012), 022316. doi:10.1103/PhysRevA.86.022316.
- [KS] L. Kocia and M. Sarovar, Classical simulation of quantum circuits using fewer Gaussian eliminations, Phys. Rev. A 103 (2021), 022603. doi:10.1103/PhysRevA.103.022603.
- [LR] F. Labib and V. Russo, Stabilizer rank bounds for magic-state orbits, arXiv:2605.28586v1 (2026).
- [LZ] Y. Liu and H. Zhou, Exponential lower bounds on exact stabilizer rank of magic states, arXiv:2612.02236v1 (2026).
- [QPG] H. Qassim, H. Pashayan and D. Gosset, Improved upper bounds on the stabilizer rank of magic states, Quantum 5 (2021), 606. doi:10.22331/q-2021-12-20-606.
- [SR] Unitary Foundation, `stabrank`: tools for stabilizer-rank bounds on quantum magic states, `https://github.com/unitaryfoundation/stabrank` and `https://unitaryfoundation.github.io/stabrank` (accessed 4 December 2026).
- [VMGE] V. Veitch, S. A. H. Mousavian, D. Gottesman and J. Emerson, The resource theory of stabilizer quantum computation, New J. Phys. 16 (2014), 013009. doi:10.1088/1367-2630/16/1/013009.
