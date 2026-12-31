# Lee-metric linear covering codes over odd prime fields: for fixed radius R ≥ 2, asymptotic density at most 2ᴿ⁻¹ in every codimension

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25771278.svg)](https://doi.org/10.5281/zenodo.25771278)

- **Read:** [lee-qary-linear-covering-density.pdf](lee-qary-linear-covering-density.pdf) · [web page](https://decomposition.ai/papers/lee-qary-linear-covering-density/) · [Zenodo record](https://zenodo.org/records/25771278)
- **Cite:** [doi:10.5281/zenodo.25771278](https://doi.org/10.5281/zenodo.25771278) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** covering codes, Lee metric, linear codes, covering density, covering radius, saturating sets, projective spaces, Golomb-Welch codes, finite fields

## Abstract

A linear code $C=\ker H\le\mathbb{F}_p^N$ covers at Lee radius $R$ if every syndrome is $He$ with $e$ of Lee weight at most $R$. **Theorem 1:** for every odd prime $p$ and every $R\ge2$, the shortest such codes of codimension $s$ have covering density at most $2^{R-1}+o(1)$ as $s\to\infty$ through all integers, independently of $p$. **Theorem 2:** for $p=5$, $R=2$, two explicit seeds give density at most $242/125=1.936$ in every large codimension and $1058/625=1.6928$ in even codimensions. **Theorem 3:** for $q$-ary Hamming coverings ($q\ge3$) the same construction gives density at most $(q-1)^{R-1}$ in every large codimension, and $(R-1)$-saturating sets in $\mathrm{PG}(s-1,q)$ of size $(1+o(1))(R!\,q^s/(q-1))^{1/R}$. **Theorem 4** is a counting inequality that indicates, heuristically and for the scalars $\pm1$ or $R=2$, why the method loses this factor; it is not a lower bound. Preprint, not peer reviewed.

**Background.** Green asked whether binary linear codes can have covering density tending to $1$ at fixed radius (Problem 40 of his list); Z. Jian proved that they can, in every redundancy class (GitHub manuscript, 13 December 2026), and Norm90732 gave a Lean 4 proof (open-math-agents). For the Lee metric, direct sums of the $1$-perfect Golomb–Welch codes give density $(R+\gamma(p-1))^R/(R!\,p^\gamma)$ at codimension $s\equiv\gamma \pmod R$, which exceeds $2^{R-1}$ unless $R=2$, $\gamma=0$. Difference bases (Li–Yip, arXiv:2509.24034; Kozma–Lev) give Lee radius-$2$ codes of density $2$ in even codimension and at most $32/3$ in every codimension; direct sums of all these blocks stay above $2^{R-1}$ at the worst codimension class for every prime and radius we computed ($p\le29$ listed, $R\le10$). For $p=5$, $R=4$, a direct sum of two codes of Theorem 2 has asymptotic density $7.642$ (below $8$) at $s\equiv0 \pmod 4$, so Theorem 1 is not best possible everywhere. For the ternary Hamming metric, the bound $2^{R-1}$ is below every direct sum of the families listed by Davydov, Giulietti, Marcugini and Pambianco (arXiv:0904.3835) exactly for $R\ge11$ (for example $1024$ against $1114.932$ at $R=11$); for $q\ge4$, and for $q=3$ with $R\le10$, known families are better and we claim no improvement. The results do not address the $q\to\infty$ problems of arXiv:0904.3835 and arXiv:2310.02715. We found no earlier proof of Theorems 1–4 (arXiv, OpenAlex, zbMATH Open, Zenodo, GitHub; searched 29–30 December 2026); this is not a claim of priority.

**Method.** Following Jian: random columns in which every syndrome has many disjoint representations, a simultaneous lift by hyperplanes, and field-extension replication. New: the nonzero columns are grouped into orbits of a group $\Gamma$ of scalars ($\Gamma=\{\pm1\}$ for the Lee metric, since a vector of Lee weight $R$ and support size $R$ has entries $\pm1$; $\Gamma=\mathbb{F}_q^\times$ for the Hamming metric), the lift works in every characteristic, and each orbit is decoded by rescaling.

**Verification.** Two separate exact programs check six stored parity-check matrices (up to $390{,}625$ syndromes each); the seeds of Theorem 2 are checked by two separately written checkers, and the $8\times575$ replication of the even seed is checked on all $390{,}625$ syndromes; a stress file rejects $14$ corrupted inputs; a fourth program recomputes the comparison tables. All run in under 60 seconds.

**Scope and limits.** Theorems 1, 3 and 4 are proved on paper only, checked by AI referees, not formalized and not peer reviewed. All bounds are asymptotic for fixed $q$ and $R$. Whether density $1$ is possible for $q\ge3$, $R\ge2$ remains open. The comparisons are with direct sums of Golomb–Welch codes and difference bases and of named ternary families; the search is not exhaustive, and later ternary families were not all compared.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [lee-qary-linear-covering-density.pdf](lee-qary-linear-covering-density.pdf) | 213,586 | `c2d7d89e57028b3385d7463bc1d6e5be` |
| [lee-qary-linear-covering-density.zip](lee-qary-linear-covering-density.zip) | 350,352 | `626a0e5435d9b22be1a6543acb8a1e4f` |

## How to cite

```bibtex
@misc{pullagurla_lee_qary_linear_covering_density,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Lee-metric linear covering codes over odd prime fields: for fixed radius R ≥ 2, asymptotic density at most 2ᴿ⁻¹ in every codimension},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25771278},
  url          = {https://doi.org/10.5281/zenodo.25771278}
}
```
