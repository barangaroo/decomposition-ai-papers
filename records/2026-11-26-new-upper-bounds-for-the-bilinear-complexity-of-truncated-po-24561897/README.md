# New upper bounds for the bilinear complexity of truncated polynomial multiplication over 𝔽₃

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24561897.svg)](https://doi.org/10.5281/zenodo.24561897)

- **Read:** [f3-truncated-polynomial-ranks-paper.pdf](f3-truncated-polynomial-ranks-paper.pdf) · [web page](https://decomposition.ai/papers/f3-truncated-polynomial-ranks/) · [Zenodo record](https://zenodo.org/records/24561897)
- **Cite:** [doi:10.5281/zenodo.24561897](https://doi.org/10.5281/zenodo.24561897) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, polynomial multiplication, truncated product, finite fields, cyclic convolution, flip graph, computer-assisted proof

## Abstract

Let $T_n$ denote multiplication in $\mathbb{F}_3[x]/(x^n)$: the product of two polynomials with $n$ coefficients, truncated to its lowest $n$ coefficients. We give explicit bilinear algorithms over $\mathbb{F}_3$ with $13$, $16$, $19$, $23$, $28$ and $31$ multiplications for $n=6,\dots,11$.

- Each improves by one or two the best upper bound we could derive from the literature, namely $14$, $17$, $21$, $25$, $29$ and $33$. These are the smaller of the values listed in Wang, arXiv:2603.07280v11, Table 6, and block-split corollaries of published $\mathbb{F}_3$ values (Barbulescu–Detrey–Estibals–Zimmermann 2012; Cenk–Özbudak 2008).
- For $n=6$ the bilinear rank is now known to lie in $\{12,13\}$.
- Since $x^9\mp1=(x\mp1)^9$ over $\mathbb{F}_3$, cyclic and negacyclic convolution of length $9$ need at most $23$ multiplications (previously listed: $27$).

No lower bounds are proved here. We cannot exclude that a better construction exists in a source we did not find.

The algorithms were found by flip-graph search over $\mathbb{F}_3$. Two programs written separately, using only the Python standard library, check every algorithm: one compares all entries of the multiplication tensor, the other runs each algorithm on monomial and random inputs. The archive contains the paper, eight certificates in JSON, the programs, reference logs and SHA-256 checksums; `sh verify/run_all.sh` runs in seconds.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [f3-truncated-polynomial-ranks-certificates.zip](f3-truncated-polynomial-ranks-certificates.zip) | 80,644 | `2c2826d33a615b898979208d2002b024` |
| [f3-truncated-polynomial-ranks-paper.pdf](f3-truncated-polynomial-ranks-paper.pdf) | 66,709 | `74440da75058927ba94b78ba54482598` |

## How to cite

```bibtex
@misc{pullagurla_f3_truncated_polynomial_ranks,
  author       = {Pullagurla, Aditya Reddy},
  title        = {New upper bounds for the bilinear complexity of truncated polynomial multiplication over 𝔽₃},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24561897},
  url          = {https://doi.org/10.5281/zenodo.24561897}
}
```
