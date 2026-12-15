# Frobenius-invariant symmetric multiplication in GF(7¹⁰) needs 25 products

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24580684.svg)](https://doi.org/10.5281/zenodo.24580684)

- **Read:** [frobenius-rank-f7-10-paper.pdf](frobenius-rank-f7-10-paper.pdf) · [web page](https://decomposition.ai/papers/frobenius-rank-f7-10/) · [Zenodo record](https://zenodo.org/records/24580684)
- **Cite:** [doi:10.5281/zenodo.24580684](https://doi.org/10.5281/zenodo.24580684) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, multiplication in finite fields, Frobenius, normal basis, symmetric tensor rank, QR-UOV, computer-assisted proof

## Abstract

A bilinear multiplication formula for $\mathbb{F}_{q^n}$ over $\mathbb{F}_q$ is Frobenius-invariant if the Frobenius $z\mapsto z^q$ permutes its rank-one terms. We show that the shortest Frobenius-invariant symmetric formula for $\mathbb{F}_{7^{10}}$ over $\mathbb{F}_7$ has length exactly $25$, whereas ordinary symmetric formulae of length $23$ exist: $\mu_7^{\mathrm{sym},G}(10)=25>23\ge\mu_7^{\mathrm{sym}}(10)$. To our knowledge this is the first strict gap between Frobenius-invariant and ordinary symmetric bilinear complexity; the only strict gap we know of is in the trisymmetric setting (Randriambololona–Rousseau). We also show that every Frobenius-invariant formula of length below $30$, symmetric or not, contains exactly two free Frobenius orbits, so $21\le\mu_7^{G}(10)\le 25$. One half of the lower bound is a counting argument with the Griesmer bound; the other reduces to a finite computation over $\mathbb{F}_{7^5}$, which fails because $3$ is not a square modulo $7$. The field $\mathbb{F}_{7^{10}}$ is the one used by the QR-UOV signature scheme for its parameter sets with $q=7$, $\ell=10$.

Files:

• frobenius-rank-f7-10-paper.pdf — the note (5 pages).

• frobenius-rank-f7-10-certificates.zip — both multiplication formulae, two independent exact checkers (Python standard library; C), their outputs, and the LaTeX source. See README.md.

The searches and code were produced with substantial AI assistance; correctness rests on the arguments in the note and the exact checks. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [frobenius-rank-f7-10-certificates.zip](frobenius-rank-f7-10-certificates.zip) | 124,788 | `4395381cf3cf9a94834ee4eca88deba7` |
| [frobenius-rank-f7-10-paper.pdf](frobenius-rank-f7-10-paper.pdf) | 108,529 | `e875d70bfa3a07484e51cd9eda2afe3b` |

## How to cite

```bibtex
@misc{pullagurla_frobenius_rank_f7_10,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Frobenius-invariant symmetric multiplication in GF(7¹⁰) needs 25 products},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24580684},
  url          = {https://doi.org/10.5281/zenodo.24580684}
}
```
