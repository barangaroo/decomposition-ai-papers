# Bilinear rank over ℤ that exceeds the rank over every field, and 2-adic non-liftability of matrix multiplication schemes

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24561144.svg)](https://doi.org/10.5281/zenodo.24561144)

- **Read:** [integer-rank-nonlift-v2-paper.pdf](integer-rank-nonlift-v2-paper.pdf) · [web page](https://decomposition.ai/papers/integer-rank-nonlift/) · [Zenodo record](https://zenodo.org/records/24561144)
- **Cite:** [doi:10.5281/zenodo.24561144](https://doi.org/10.5281/zenodo.24561144) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** bilinear complexity, tensor rank, matrix multiplication, Hensel lifting, integer rank, polynomial multiplication, Eisenstein polynomials, Farkas duality, computer-assisted proof

## Abstract

**Version 2** adds results in degree $5$ and keeps every theorem, certificate and verifier of version 1.

**New in version 2.** For every monic $2$-Eisenstein quintic $g(y)\in\mathbb{Z}[y]$ (all $16$ deformations $(\mathbb{Z}/4)[y]/(y^5-2f(y))$ with $f(0)=1$) we prove $12\le R_R(R[y]/(g))\le 13$ over every commutative ring $R$ that maps to $\mathbb{Z}/4$, in particular over $\mathbb{Z}$, $\mathbb{Z}_2$ and $\mathbb{Z}/4$. By contrast $\mathbb{Q}[y]/(y^5-2)$ has rank $9$, $\mathbb{F}_2[y]/(y^5)$ has rank $11$, and $\mathbb{F}_p[y]/(y^5-2)$ has rank at most $11$ for every prime $p$. The upper bound $13$ over $\mathbb{Z}$ comes from Montgomery's $5$-term Karatsuba-like formula reduced modulo $y^5-2$. We also classify the mod-$4$ liftability of all $1{,}707{,}520$ rank-$11$ decompositions of $\mathbb{F}_2[y]/(y^5)$ across all $32$ deformations, and give the exact ranks $3$, $6$, $9$ of $R[y]/(y^n-2)$ for $n=2,3,4$.

**From version 1.** The multiplication of $\mathbb{Z}[x]/(x^4+1)$ has tensor rank $9$ over $\mathbb{Z}$ (and over $\mathbb{Z}_2$ and $\mathbb{Z}/4$), although its rank is $7$ over $\mathbb{Q}$ and at most $8$ over every finite field; similarly $\mathbb{Z}[\sqrt[3]{2}]$ has rank $6$ over $\mathbb{Z}$ but $5$ over $\mathbb{Q}$ and over every $\mathbb{F}_p$. We also give a criterion, based on infinitesimal rigidity and a single dual vector, under which a decomposition over $\mathbb{F}_2$ does not lift to any ring in which $2\ne 0$ locally, and a weaker version for ramification index $e\le 2$. It applies to the five known orbits of rank-$47$ schemes for $4\times 4$ matrix multiplication over $\mathbb{F}_2$, and, for $e\le 2$, to the $\mathbb{F}_2$ schemes $4\times4\times5$ of rank $60$, $4\times5\times5$ of rank $73$ and $4\times5\times6$ of rank $89$.

All algebra proofs are complete enumerations over $\mathbb{F}_2$ combined with an exact mod-$4$ lifting test certified by Farkas dual vectors.

Files: `integer-rank-nonlift-v2-paper.pdf` (the paper) and `integer-rank-nonlift-v2-certificates.zip` (all version 1 and version 2 programs, schemes, certificates, independent C++20 and Python checkers, a script that reruns everything, reference logs, the LaTeX source and SHA-256 checksums). The code was written with substantial AI assistance; correctness rests on the arguments in the paper and the exact checks. Code in the zip is under the MIT licence; the paper is CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [integer-rank-nonlift-v2-paper.pdf](integer-rank-nonlift-v2-paper.pdf) | 145,581 | `ea94d227c951c0bc2be16a6bc16a1b6e` |
| [integer-rank-nonlift-v2-certificates.zip](integer-rank-nonlift-v2-certificates.zip) | 349,179 | `550031df13c038260250fc63d129fbd6` |

## How to cite

```bibtex
@misc{pullagurla_integer_rank_nonlift,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bilinear rank over ℤ that exceeds the rank over every field, and 2-adic non-liftability of matrix multiplication schemes},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24561144},
  url          = {https://doi.org/10.5281/zenodo.24561144}
}
```
