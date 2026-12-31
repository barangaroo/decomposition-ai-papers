# Smallest additive bases in powers of abelian groups of squarefree exponent attain the counting bound asymptotically, under a size condition

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25770678.svg)](https://doi.org/10.5281/zenodo.25770678)

- **Read:** [abelian-additive-bases-cartesian-powers.pdf](abelian-additive-bases-cartesian-powers.pdf) · [web page](https://decomposition.ai/papers/abelian-additive-bases-cartesian-powers/) · [Zenodo record](https://zenodo.org/records/25770678)
- **Cite:** [doi:10.5281/zenodo.25770678](https://doi.org/10.5281/zenodo.25770678) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** additive basis, restricted additive basis, finite abelian groups, Cartesian powers, additive combinatorics, g-additive basis, Vandermonde lift, probabilistic method

## Abstract

An additive basis of order $h$ of a finite abelian group $H$ is a set $A\subseteq H$ such that every element of $H$ is a sum of $h$ elements of $A$; counting gives $|A|\ge(h!\,|H|)^{1/h}-(h-1)$. Let $G\cong\prod_{j=1}^s\mathbb{F}_{p_j}^{r_j}$ be a finite abelian group of squarefree exponent, with $q_j=p_j^{r_j}$ ordered so that $q_1<\dots<q_s$, and assume $q_k>q_1\cdots q_{k-1}$ for every $k\ge2$ (true for every elementary abelian $p$-group, every such group with two primes, and e.g. $\mathbb{Z}_{42}$; false for $\mathbb{Z}_{30}$). **Theorem 1**: for every fixed $h\ge2$ the least size of an additive basis of order $h$ of $G^n$ is $(1+o(1))(h!\,|G|^n)^{1/h}$ as $n\to\infty$; the same holds for restricted bases (sums of distinct elements) unless $G$ is an elementary abelian $2$-group and $h=2$, where none exists. **Theorem 2**: $\nu_1(G^n)/|G|^{n/2}\to\sqrt2$ and $\nu_{2^t}(G^n)/(2^{t/2}|G|^{n/2})\to1$ for every $t\ge1$, where $\nu_g$ is the least size of a set whose ordered pair sums represent every element at least $g$ times; on $\mathbb{F}_2^r$ also $\nu_{2^t-1}(G^n)/(\sqrt{2^t-1}\,|G|^{n/2})\to\sqrt{2^t/(2^t-1)}$. Preprint, not peer reviewed.

**Background.** S. Li and C. H. Yip (arXiv:2509.24034v2) asked in Section 5, Open Question (2), whether $\lim_{n\to\infty}\nu_g(G^n)/(\sqrt g\,|G|^{n/2})$ exists for each fixed $g$; they proved the corresponding statement for difference bases for a class of groups, and the double limit as $g\to\infty$. Theorem 2 answers the question for $g=1$ and $g=2^t$ for the groups above, and for $g=2^t-1$ on $\mathbb{F}_2^r$; other $g$ and other groups remain open. For elementary abelian $2$-groups $G=\mathbb{F}_2^r$, Theorem 1(a) and the limits for $g=1$ and $g=2^t$ already follow from Z. Jian's result on binary linear covering codes (GitHub Jz-zzz123/Green-open-problem-40, unreviewed); for these groups the new statements are the restricted bases for $h\ge3$ and the identity $\nu_{2^t-1}=\nu_{2^t}$. Jian also reports earlier radius-two results of Kohlmeyer and Kruer and of JenW1N. Earlier general bounds are $\nu_1(H)\le\frac{4}{\sqrt3}\sqrt{|H|}$ (Kozma and Lev, doi:10.1007/BF01190111) and $\nu_1(H)<2\sqrt{|H|}$ for abelian $H$ of square order or cyclic $H$ (Bertram and Herzog, doi:10.1016/0097-3165(91)90002-X), both as cited by Li and Yip. Outside elementary abelian $2$-groups we found no earlier proof of these theorems (arXiv, OpenAlex and Crossref including works citing arXiv:2509.24034, zbMATH Open, Zenodo, DataCite, GitHub; searched 30 December 2026); this is not a claim of priority.

**Method.** The construction follows the three steps that Jian and the GitHub user Norm90732 (lefttosolve2/open-math-agents, Lean 4) used for binary codes: a random list in which every element of a small group has $Q+1$ disjoint representations, a simultaneous lift by hyperplanes over $\mathbb{F}_Q\subset\mathbb{F}_{Q^\ell}$, and a Vandermonde extension, which is the basic Construction QM of covering-code theory (Davydov, Marcugini, Pambianco and Wu, arXiv:2609.16078v1, Section 3). New here: the first two steps for any prime with an extra abelian factor; replacing repeated list entries inside one Vandermonde block by distinct nonzero field elements with sum zero, so that the output is a set; and a cascade over the primes in the order $q_1<\dots<q_s$, which needs the size condition. The probabilistic step uses McDiarmid's bounded-differences inequality (doi:10.1017/CBO9781107359949.008), proved in the paper.

**Verification.** Two exact integer methods (a number-theoretic transform and direct enumeration) check four finite instances of the construction, with up to $248{,}832$ group elements, and a stress file rejects 23 corrupted inputs. In the archive run `verify/verify_abelian_bases.py` and `verify/stress_abelian_bases.py` (about 3.3 s and 4.6 s on an Apple M5 Max). The programs do not check the asymptotic theorems.

**Scope and limits.** Not covered: groups with elements of order $p^2$ (e.g. $\mathbb{Z}_4$), groups of squarefree exponent violating the size condition (e.g. $\mathbb{Z}_{30}$), and other multiplicities $g$. The $o(1)$ terms are not made explicit. The proofs are written out in full but not formalised in a proof assistant; they were checked by AI referees, not by human peer review. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [abelian-additive-bases-cartesian-powers.pdf](abelian-additive-bases-cartesian-powers.pdf) | 264,406 | `6622b4f3c0396e347587f6a4b09ee648` |
| [abelian-additive-bases-cartesian-powers.zip](abelian-additive-bases-cartesian-powers.zip) | 394,120 | `2cbfef2790edf2a60d127a56dbe4be92` |

## How to cite

```bibtex
@misc{pullagurla_abelian_additive_bases_cartesian_powers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Smallest additive bases in powers of abelian groups of squarefree exponent attain the counting bound asymptotically, under a size condition},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25770678},
  url          = {https://doi.org/10.5281/zenodo.25770678}
}
```
