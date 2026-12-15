# The chromatic number of ℝ⁷ is at most 832

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24523816.svg)](https://doi.org/10.5281/zenodo.24523816)

- **Read:** [chi-R7-832-paper.pdf](chi-R7-832-paper.pdf) · [web page](https://decomposition.ai/papers/chi-r7-832/) · [Zenodo record](https://zenodo.org/records/24523816)
- **Cite:** [doi:10.5281/zenodo.24523816](https://doi.org/10.5281/zenodo.24523816) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number, Hadwiger–Nelson problem, Euclidean space, lattice coloring, Voronoi cell, computer-assisted proof

## Abstract

We give an explicit coloring of 7-dimensional Euclidean space with 832 colors in which no two points at distance 1 receive the same color, proving $\chi(\mathbb{R}^7) \le 832$. This improves the bound $\chi(\mathbb{R}^7) \le 1029$ of Ivanov and Glushkova (arXiv:2609.20436, 2026), which improved $\chi(\mathbb{R}^7) \le 1372$ of Arman, Bondarenko, Prymak and Radchenko (Electron. J. Combin. 31 (2024) #P2.35).

The coloring is a lattice coloring: the Voronoi cells of a deformed $A_7^*$-type lattice with rational basis (denominator 4998) are colored by the cosets of an index-832 sublattice with non-cyclic quotient $(\mathbb{Z}/2)^5 \times \mathbb{Z}/26$. The proof is a finite computation in exact rational arithmetic. The same coloring gives $\chi(\mathbb{R}^7, [1, \ell]) \le 832$ for $\ell = 1001/1000$ and, by a theorem of Didin and Voronov, $\chi_{ed}(\mathbb{R}^7) \le 5825$.

Files:

• chi-R7-832-paper.pdf — the note (4 pages).

• chi-R7-832-certificate-and-verifier.zip — the exact certificate (data/certificate.json) and a verifier using only the Python standard library (verify/verify.py; run "python3 verify/verify.py", about 3–4 minutes). Also included: verify/verify_interval.py for the interval statement; the outputs of four further exact checkers run on the same lattice (two of them, written for dimensions up to six, with small documented speed/seeding patches whose diffs are in protocol/); the export script; and the LaTeX source.

The construction was found by an AI-assisted computer search; correctness rests only on the certificate, which can be checked independently. Code in the zip is MIT-licensed. Companion records: $\chi(\mathbb{R}^5) \le 124$, doi:10.5281/zenodo.24516913; $\chi(\mathbb{R}^6) \le 320$, doi:10.5281/zenodo.24520681.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-R7-832-paper.pdf](chi-R7-832-paper.pdf) | 95,997 | `7a86e7c7a6db469e2c03823a09d5affc` |
| [chi-R7-832-certificate-and-verifier.zip](chi-R7-832-certificate-and-verifier.zip) | 1,496,417 | `787852a9fbaf4d1f7356931b71937010` |

## How to cite

```bibtex
@misc{pullagurla_chi_r7_832,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The chromatic number of ℝ⁷ is at most 832},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24523816},
  url          = {https://doi.org/10.5281/zenodo.24523816}
}
```
