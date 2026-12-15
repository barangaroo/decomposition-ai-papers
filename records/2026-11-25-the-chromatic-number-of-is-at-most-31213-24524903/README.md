# The chromatic number of ℝ¹⁰ is at most 31213

**DOI:** [10.5281/zenodo.24524903](https://doi.org/10.5281/zenodo.24524903)  
**Zenodo record:** https://zenodo.org/records/24524903  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-25  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [chi-R10-31213-paper.pdf](chi-R10-31213-paper.pdf) (93,105 bytes, md5 `ae2539115ec8f6f52d4dbd558f3e5e39`)
- [chi-R10-31213-certificate-and-verifier.zip](chi-R10-31213-certificate-and-verifier.zip) (145,628 bytes, md5 `4cc3d20b4dee4b40c3547922a1991870`)

## Description

We give an explicit coloring of 10-dimensional Euclidean space with $31213 = 13 \cdot 7^4$ colors in which no two points at distance 1 receive the same color, proving $\chi(\mathbb{R}^{10}) \le 31213$. This improves the bound $\chi(\mathbb{R}^{10}) \le 45619 = 19 \cdot 7^4$ of Ivanov and Glushkova (arXiv:2609.20436, 2026).

The coloring is a lattice coloring. The lattice is a sheared fibration of a scaled $E_8$ over a planar lattice, and the colors are the cosets of an index-31213 sublattice with non-cyclic quotient $(\mathbb{Z}/7)^3 \times \mathbb{Z}/91$. The cell diameter is bounded through the covering radii of $E_8$ and of the planar base ($\operatorname{diam}^2 \le 0.999897$), and every same-colored cell is separated by more than 1 (at least $1.0000580876$) using explicit nonnegative combinations of lattice vectors. The proof is a finite computation in exact rational arithmetic. The same construction with 16 planar colors gives $\chi(\mathbb{R}^{10}) \le 38416$ with a wider margin (distance at least $1.0066750$). Corollaries: $\chi(\mathbb{R}^{10}, [1, \ell]) \le 31213$ for $\ell = 10001/10000$, and $\chi_{ed}(\mathbb{R}^{10}) \le 312131$.

Files:

• chi-R10-31213-paper.pdf — the note (4 pages).

• chi-R10-31213-certificate-and-verifier.zip — exact certificates for both colorings and a verifier using only the Python standard library (verify/verify_fib.py; under a second); the output of a separately written exact verifier (highd_exact_verify.py) that agrees exactly; the certificate export script; the LaTeX source; and the original candidate files (data/committed/).

The construction was found by an AI-assisted computer search; correctness rests only on the certificates, which can be checked independently. Code in the zip is MIT-licensed. Companion record: $\chi(\mathbb{R}^7) \le 832$, doi:10.5281/zenodo.24523816.
