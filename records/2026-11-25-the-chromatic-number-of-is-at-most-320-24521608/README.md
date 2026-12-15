# The chromatic number of ℝ⁶ is at most 320

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1.2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24521608.svg)](https://doi.org/10.5281/zenodo.24521608)

- **Read:** [chi-R6-320-paper.pdf](chi-R6-320-paper.pdf) · [web page](https://decomposition.ai/papers/chi-r6-320/) · [Zenodo record](https://zenodo.org/records/24521608)
- **Cite:** [doi:10.5281/zenodo.24521608](https://doi.org/10.5281/zenodo.24521608) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number, Hadwiger–Nelson problem, Euclidean space, lattice coloring, Voronoi cell, computer-assisted proof

## Abstract

We give an explicit coloring of 6-dimensional Euclidean space with 320 colors in which no two points at distance 1 receive the same color, proving $\chi(\mathbb{R}^6) \le 320$. This improves the bound $\chi(\mathbb{R}^6) \le 343$ of Arman, Bondarenko, Prymak and Radchenko (Electron. J. Combin. 31 (2024) #P2.35).

The coloring is a lattice coloring: the Voronoi cells of a deformed $A_6^*$-type lattice with rational basis (denominator 200) are colored by the cosets of an index-320 sublattice with non-cyclic quotient $(\mathbb{Z}/2)^4 \times \mathbb{Z}/20$. The proof is a finite computation in exact rational arithmetic. The same coloring gives $\chi(\mathbb{R}^6,[1,\ell]) \le 320$ for all $1 \le \ell \le 5031/5000$ (no two points of the same color at any distance in $[1,\ell]$) and, by a theorem of Didin and Voronov, $\chi_{ed}(\mathbb{R}^6) \le 1921$.

Files:

• chi-R6-320-paper.pdf — the note (4 pages).

• chi-R6-320-certificate-and-verifier.zip — the exact certificate (data/certificate.json) and a verifier using only the Python standard library (verify/verify.py; run "python3 verify/verify.py", about 15 seconds). Also included: verify/verify_interval.py for the interval corollary, the independent exact checker tools/check_voronoi_coloring.py, the logs of all checkers run on the same data, the export script, and the LaTeX source.

**Changes in v1.2.** The interval corollary now holds for every $\ell \le 5031/5000$ (v1.1: $\ell = 503/500$) and has a written proof in the note, with the comparison to the 343-coloring (width $\sqrt{7/6}$), which remains best for larger $\ell$. It is now also checked independently by tools/check_voronoi_coloring.py, which recomputes the Voronoi cell and its own separating vectors from the lattice alone; both checks and their logs are in the zip. The theorem, lattice and certificate are unchanged.

The construction was found by an AI-assisted computer search; correctness rests only on the certificate, which can be checked independently. Code in the zip is MIT-licensed. Companion record: $\chi(\mathbb{R}^5) \le 124$, doi:10.5281/zenodo.24516913.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-R6-320-certificate-and-verifier.zip](chi-R6-320-certificate-and-verifier.zip) | 200,404 | `2b89d1b6a34a91c7c9229cd083862acd` |
| [chi-R6-320-paper.pdf](chi-R6-320-paper.pdf) | 93,070 | `2bc5bf7ab0035417e01d13e8dfac3980` |

## How to cite

```bibtex
@misc{pullagurla_chi_r6_320,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The chromatic number of ℝ⁶ is at most 320},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.2},
  doi          = {10.5281/zenodo.24521608},
  url          = {https://doi.org/10.5281/zenodo.24521608}
}
```
