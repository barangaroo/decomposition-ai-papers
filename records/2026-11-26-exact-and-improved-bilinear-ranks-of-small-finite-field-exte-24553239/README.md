# Exact and improved bilinear ranks of small finite-field extensions: μ₄(5) = 11, μ₅(6) = 13, μ₂(7) ≥ 19, μ₄(7) ≥ 16, μ₂(8) ≥ 22

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24553239.svg)](https://doi.org/10.5281/zenodo.24553239)

- **Read:** [ff-ranks-small-extensions.pdf](ff-ranks-small-extensions.pdf) · [web page](https://decomposition.ai/papers/ff-ranks-small-extensions/) · [Zenodo record](https://zenodo.org/records/24553239)
- **Cite:** [doi:10.5281/zenodo.24553239](https://doi.org/10.5281/zenodo.24553239) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, finite fields, multiplication in finite fields, semifields, division algebras, linear codes, mutually intersecting codes, AES field, computer-assisted proof, SAT, DRAT

## Abstract

We determine or improve the bilinear rank (tensor rank of multiplication) of five small finite-field extensions. All lower bounds hold for every division algebra of the given dimension (not necessarily associative, commutative or unital).

- Every $5$-dimensional division algebra over $\mathbb{F}_4$ has rank at least $11$, so $\mu_4(5)=11$ (previously $[10,11]$).
- Every $6$-dimensional division algebra over $\mathbb{F}_5$ has rank at least $13$, so $\mu_5(6)=\mu_5^{\mathrm{sym}}(6)=13$ (previously $[12,13]$; the upper bound follows from Randriambololona, Prop. 4.3(b)).
- Every $7$-dimensional division algebra over $\mathbb{F}_2$ has rank at least $19$, so $\mu_2(7)\in[19,22]$ (previously $[18,22]$).
- Every $7$-dimensional division algebra over $\mathbb{F}_4$ has rank at least $16$, so $\mu_4(7)\in[16,17]$ (previously $[15,17]$).
- Every $8$-dimensional division algebra over $\mathbb{F}_2$ has rank at least $22$, so the AES field $\mathbb{F}_{2^8}$ has rank in $[22,24]$ over $\mathbb{F}_2$ (previously $[20,24]$; this improves our bound $\ge 21$, doi:10.5281/zenodo.24528655).

A decomposition of length $R$ gives three $[R,n,\ge n]_q$ codes that are pairwise mutually intersecting, and the third code must avoid the zero set of $\det(G_1\,\mathrm{diag}(w)\,G_2^{\mathsf T})$. We classify the codes, reduce by symmetries, and exclude every case by exhaustive search; over $\mathbb{F}_4$ and $\mathbb{F}_5$ the search over diagonal scalings is pruned by Cauchy–Binet linear constraints. The proofs are computer-assisted. Each decisive computation was done twice with independently written code, with positive controls. For $\mathbb{F}_{2^8}$, $72$ of the $77$ excluded pairs of code classes also have DRAT proofs checked by drat-trim; the other $5$ rest on an independent exact search.

Files: the paper (PDF and LaTeX source) and a zip with data, verifier programs, run scripts and logs.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [ff-ranks-small-extensions.pdf](ff-ranks-small-extensions.pdf) | 160,533 | `d405fbb3ea06595ac76d99acbfd2b088` |
| [ff-ranks-small-extensions-certificates.zip](ff-ranks-small-extensions-certificates.zip) | 5,715,845 | `113a64ffe9a7add926d7d70d96d99131` |

## How to cite

```bibtex
@misc{pullagurla_ff_ranks_small_extensions,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact and improved bilinear ranks of small finite-field extensions: μ₄(5) = 11, μ₅(6) = 13, μ₂(7) ≥ 19, μ₄(7) ≥ 16, μ₂(8) ≥ 22},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24553239},
  url          = {https://doi.org/10.5281/zenodo.24553239}
}
```
