# Patarin's mirror inequality fails at component size N¹ᐟ⁴ in linear groups; one public permutation gives Nᵗᐟ⁽ᵗ⁺¹⁾ PRF security given large cyclic quotients

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25784799.svg)](https://doi.org/10.5281/zenodo.25784799)

- **Read:** [gln-nonabelian-mirror-quasirandom.pdf](gln-nonabelian-mirror-quasirandom.pdf) · [web page](https://decomposition.ai/papers/gln-nonabelian-mirror-quasirandom/) · [Zenodo record](https://zenodo.org/records/25784799)
- **Cite:** [doi:10.5281/zenodo.25784799](https://doi.org/10.5281/zenodo.25784799) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Cryptography · Pseudorandomness & Mirror Theory
- **Keywords:** mirror theory, finite linear groups, quasirandom groups, pseudorandom function, public permutation, beyond-birthday security, products of random permutations, Peter-Weyl, Lean 4

## Abstract

Let $G$ be a finite group of order $N$. We prove four theorems about non-abelian structure in Patarin's mirror inequality and in pseudorandom functions built from public random permutations, mainly over the finite linear groups $\mathrm{GL}_n(\mathbb F_q)$, $\mathrm{SL}_n(\mathbb F_q)$, $\mathrm{PSL}_n(\mathbb F_q)$ and $\mathrm{Sp}_{2m}(\mathbb F_{2^r})$. Preprint, not peer reviewed; proofs on paper, finite cases checked by computer in exact arithmetic, and 34 supporting statements checked in Lean 4.

**Results.** (1) Abelian subgroups of $\mathrm{GL}_n(\mathbb F_q)$ and $\mathrm{Sp}_{2m}(\mathbb F_q)$ can carry mirror-inequality failures only for components of size up to about $N^{1/8}$ for large $n$ and $m$ (about $N^{1/6}$ in $\mathrm{SL}_2(\mathbb F_q)$); these bounds are known, and the paper gives self-contained proofs. Cosets of the non-abelian ring-affine subgroups $R^\times\ltimes R$, with exact matrix-derangement densities $\sum_{k=0}^m(-1)^k/\prod_{j=1}^k(q^j-1)$, give systems violating the inequality at component size $\xi\asymp N^{1/4}$ in $\mathrm{GL}_{2m}$, $\mathrm{SL}_{2m}$, $\mathrm{PSL}_{2m}$ ($m\ge2$), at $\xi=N^{(m+1)/(2(2m+1))+o(1)}$ in $\mathrm{Sp}_{2m}(\mathbb F_{2^r})$ (for $2^r\ge\max(2m+1,2048)$; twice the exponent of the abelian ceiling there), and at $\xi\asymp N^{1/3}$ in $\mathrm{SL}_2(\mathbb F_q)$ and $\mathrm{PSL}_2(\mathbb F_q)$. (2) If $\alpha_2$ is the fraction of key pairs separating translates of $D_1$ and $D_2$, then $\alpha_2(|D_1|/N)(|D_2|/N)\le 1/D(G)$, where $D(G)$ is the least degree of a nontrivial irreducible representation, with a $t$-way version; with $D(\mathrm{SL}_n(\mathbb F_q))\ge q^{n-1}-1$ ($n\ge3$) this excludes separated domains of constant density on $\mathrm{SL}_n(\mathbb F_q)$, while cyclic quotients such as $\det$ on $\mathrm{GL}_n(\mathbb F_q)$ give them with an exact key fraction. (3) For $t\ge3$, one public permutation $\pi$ called $t$ times with $t+1$ keys, $F_K(x)=K_{\mathrm{out}}\,\pi(K_1\iota_1(x))\cdots\pi(K_t\iota_t(x))$, has adaptive two-sided advantage at most $C_{1,t}q_\pi^tq_c/(\alpha_tN^t)+C_{2,t}q_c^{t+1}/(\alpha_tN^t)+C_{3,t}(q_c^2+q_\pi q_c)/(\alpha_tN^2)$ with explicit constants for $t=3,4,5$; at $q_\pi=q_c=q$ this is $o(1)$ up to $q\asymp N^{t/(t+1)}$, a non-adaptive attack matches it (an instance of a known generic attack), and a $t$-permutation version holds over every finite group. (4) The product $\pi_1(x)\cdots\pi_k(x)$ of $k\ge2$ independent uniform permutations of any finite group has distinguishing advantage at most $\min\{2q^2/(N(N-1)^{k-1}),\,2q/(N-1)^{k-1/2}\}$ for $q\le N/4$; at $q=N$ the advantage tends to $1-1/|G^{\mathrm{ab}}|$ as $k\to\infty$, which is $1-1/(q-1)$ on $\mathrm{GL}_n(\mathbb F_q)$ and $0$ exactly for perfect groups.

**Context.** Note 000108 of anthropics/crypto-notes proved the mirror inequality in every finite group for small components, and showed it sharp over bit strings using planes inside the group; its list of open questions asks about cyclic groups, and records Patarin's suggestion of a separate analysis for non-commutative groups. Earlier single-permutation PRFs over bit strings, compared in Mennink (IACR ToSC 2025, doi:10.46586/tosc.v2025.i3.230-260, Table 1), stop at $q\approx N^{2/3}$ when $q_\pi=q_c$; security near $N^{r/(r+1)}$ used $r$ independent permutations. The generic attack of Guo, Guo, Li and Nan (IACR ePrint 2026/286, Theorems 1 and 5) shows that no construction in their generalized key-alternating model (key space polynomial in $N$) making $t$ permutation calls is secure beyond about $N^{t/(t+1)}$ queries, so the exponent in result (3) is optimal, and our matching attack is an instance of theirs with an explicit constant. Without a key, constructions calling one permutation several times are studied for indifferentiability (ePrint 2026/2940, 2026/3436); result (3) concerns keyed PRFs. Abelian Fourier bounds for products of permutations are due to Eberhard (arXiv:1704.02407) and Bhaumik, Guo, Guo and Jha (arXiv:2609.35421, Theorem 2). This record extends our earlier records on mirror failures in cyclic and abelian groups (doi:10.5281/zenodo.25769629) and on the three-key single-permutation construction with separated-key fraction $\alpha$ (doi:10.5281/zenodo.25766835), whose bound is of order $q^3/N^2$ when $q_\pi=q_c=q$; a related record on products of $t\ge3$ permutations is doi:10.5281/zenodo.25762218. We found no earlier proof of Theorems 1–4 (dated searches, 30 December 2026). This is not a claim of priority.

**Method.** Ring-affine subgroups and subspace-lattice Möbius inversion (Theorem 1); Gowers' spectral method for quasirandom groups and a parabolic restriction argument (Theorem 2); the coefficient-H technique with a non-abelian inclusion–exclusion identity and a greedy placement argument (Theorem 3); Peter–Weyl analysis with Möbius inversion on the partition lattice (Theorem 4).

**Verification.** Two separately written exact-arithmetic Python programs recompute the finite-group certificates, character data, exact adaptive advantages of small cases and the constants; a stress file compares them, checks boundary cases and rejects 25 mutated statements. A Lean 4 file with Mathlib (34 interface theorems, axioms propext, Classical.choice and Quot.sound only) checks the ring-affine group identities, the spectral inequality as an implication from its operator hypotheses, the inclusion–exclusion identity, the exact two-output law of $k$-products, the full-domain invariant and the rational constants. Running time: about one minute for the six Python runs together; under a minute for the Lean file once Mathlib is built.

**Scope and limits.** The analytic estimates are proved on paper only and have not been peer reviewed. Open: whether the $N^{1/4}$ systems in $\mathrm{GL}_{2m}$, $m\ge2$, fail already at $p\asymp\sqrt N$; odd characteristic for $\mathrm{Sp}_{2m}$; the regime $q_\pi=0$, $q_c\asymp N$ in Theorem 3; the range $N/4<q<N$ in Theorem 4. Several cited papers behind paywalls were not read; the proofs do not depend on them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gln-nonabelian-mirror-quasirandom.zip](gln-nonabelian-mirror-quasirandom.zip) | 893,368 | `67f4dcfa41979023006f606739e249b8` |
| [gln-nonabelian-mirror-quasirandom.pdf](gln-nonabelian-mirror-quasirandom.pdf) | 578,687 | `4e4a1079f455a68a509af224afba177d` |

## How to cite

```bibtex
@misc{pullagurla_gln_nonabelian_mirror_quasirandom,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Patarin's mirror inequality fails at component size N¹ᐟ⁴ in linear groups; one public permutation gives Nᵗᐟ⁽ᵗ⁺¹⁾ PRF security given large cyclic quotients},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25784799},
  url          = {https://doi.org/10.5281/zenodo.25784799}
}
```
