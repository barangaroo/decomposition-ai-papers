# Lower bounds for the tensor rank of multiplication in GF(2⁸), GF(3⁶) and GF(4⁶)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24528655.svg)](https://doi.org/10.5281/zenodo.24528655)

- **Read:** [finite-field-rank-lower-bounds-paper.pdf](finite-field-rank-lower-bounds-paper.pdf) · [web page](https://decomposition.ai/papers/finite-field-rank-lower-bounds/) · [Zenodo record](https://zenodo.org/records/24528655)
- **Cite:** [doi:10.5281/zenodo.24528655](https://doi.org/10.5281/zenodo.24528655) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, finite field multiplication, AES, linear codes, Golay code, semifields

## Abstract

We prove that every $8$-dimensional division algebra over $\mathbb{F}_2$, in particular the field $\mathbb{F}_{2^8}$ used in AES, has tensor rank (bilinear complexity) at least $21$ over $\mathbb{F}_2$, improving the lower bound $20$; the rank of $\mathbb{F}_{2^8}$ now lies in $[21,24]$. The proof is short and computer-free.

We also show that every $6$-dimensional division algebra over $\mathbb{F}_3$ has rank at least $13$, so $\mu_3(6) \in [13,15]$ (the bound $13$ was previously known only for symmetric and partially symmetric decompositions), and, with computer assistance, that every $6$-dimensional division algebra over $\mathbb{F}_4$ has rank at least $13$, so $\mu_4(6) \in [13,14]$. As a corollary, the cyclic and negacyclic convolutions of length $7$ over $\mathbb{F}_3$ have rank in $[14,16]$.

The proofs combine the classical correspondence between bilinear algorithms and linear codes with a third code coming from the output of the multiplication, together with the extended ternary Golay code and Steiner systems $S(5,6,12)$, and the quaternary $[12,6,6]$ quadratic-residue code. All bounds are for the general (asymmetric) rank over the base field.

Files:

• finite-field-rank-lower-bounds-paper.pdf — the paper (4 pages).

• finite-field-rank-lower-bounds-verifiers.zip — two independently written sets of exact verifiers (Python standard library; one C++ program), their outputs, and the LaTeX source. See README.md.

The proofs were found and the code was written with substantial AI assistance; correctness rests on the arguments in the paper and the exact checks. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [finite-field-rank-lower-bounds-paper.pdf](finite-field-rank-lower-bounds-paper.pdf) | 102,047 | `20b1cd87545a277b2c5f766d56d2c5fb` |
| [finite-field-rank-lower-bounds-verifiers.zip](finite-field-rank-lower-bounds-verifiers.zip) | 140,032 | `67788bbe7e67e1216a9f5a5843f987d4` |

## How to cite

```bibtex
@misc{pullagurla_finite_field_rank_lower_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Lower bounds for the tensor rank of multiplication in GF(2⁸), GF(3⁶) and GF(4⁶)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24528655},
  url          = {https://doi.org/10.5281/zenodo.24528655}
}
```
