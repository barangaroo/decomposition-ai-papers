# The chromatic number of ℝ⁵ is at most 124

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24521413.svg)](https://doi.org/10.5281/zenodo.24521413)

- **Read:** [chi-R5-124-paper.pdf](chi-R5-124-paper.pdf) · [web page](https://decomposition.ai/papers/chi-r5-124/) · [Zenodo record](https://zenodo.org/records/24521413)
- **Cite:** [doi:10.5281/zenodo.24521413](https://doi.org/10.5281/zenodo.24521413) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number, Hadwiger-Nelson problem, lattice coloring, Voronoi cell, computer-assisted proof, Euclidean space

## Abstract

We give an explicit coloring of 5-dimensional Euclidean space with 124 colors in which no two points at distance 1 receive the same color, proving $\chi(\mathbb{R}^5) \le 124$. This improves the bound $\chi(\mathbb{R}^5) \le 132$ of Ivanov and Glushkova (arXiv:2609.20436, 2026), which improved $\chi(\mathbb{R}^5) \le 140$ of Arman, Bondarenko, Prymak and Radchenko (Electron. J. Combin. 31 (2024) #P2.35).

The coloring is a lattice coloring: the Voronoi cells of a lattice with rational basis (denominator 999) are colored by the cosets of an index-124 sublattice with non-cyclic quotient $\mathbb{Z}/2 \times \mathbb{Z}/62$. The proof is a finite computation in exact rational arithmetic. The same coloring gives $\chi(\mathbb{R}^5,[1,\ell]) \le 124$ for all $1 \le \ell \le 10027/10000$ (no two points of the same color at any distance in $[1,\ell]$) and, by a theorem of Didin and Voronov, $\chi_{ed}(\mathbb{R}^5) \le 621$.

Files: chi-R5-124-paper.pdf is the note (4 pages). chi-R5-124-certificate-and-verifier.zip contains the exact certificate (data/certificate.json) and a verifier using only the Python standard library (verify/verify.py; run "python3 verify/verify.py", about 25 seconds), the same coloring in the certificate format of Ivanov and Glushkova's verifier (github.com/ivaleo/Chromatic), which passes it unmodified, and the LaTeX source.

**Changes in v2.** The zip adds verify/verify_interval.py (standard library, exact) and tools/check_voronoi_coloring.py (an independent exact checker that recomputes the Voronoi cell from the lattice), which both check the interval statement from this record's own data; their outputs are in logs/. The compiled note is now also in the zip, and the note gains one sentence describing these checks. The main theorem and the certificate are unchanged.

The construction was found by an AI-assisted computer search; correctness rests only on the certificate, which can be checked independently. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-R5-124-certificate-and-verifier.zip](chi-R5-124-certificate-and-verifier.zip) | 126,217 | `8181f860e9415f7c9a3c1729566a943f` |
| [chi-R5-124-paper.pdf](chi-R5-124-paper.pdf) | 89,567 | `635740c10c6fabfd250ac16ac14c5a32` |

## How to cite

```bibtex
@misc{pullagurla_chi_r5_124,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The chromatic number of ℝ⁵ is at most 124},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24521413},
  url          = {https://doi.org/10.5281/zenodo.24521413}
}
```
