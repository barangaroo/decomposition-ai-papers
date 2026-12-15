# Colorings of ℝᵈ, d = 4, …, 7, avoiding a forbidden interval of distances

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24526911.svg)](https://doi.org/10.5281/zenodo.24526911)

- **Read:** [forbidden-interval-colorings-4-7-paper.pdf](forbidden-interval-colorings-4-7-paper.pdf) · [web page](https://decomposition.ai/papers/forbidden-interval-colorings-4-7/) · [Zenodo record](https://zenodo.org/records/24526911)
- **Cite:** [doi:10.5281/zenodo.24526911](https://doi.org/10.5281/zenodo.24526911) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Forbidden Intervals
- **Keywords:** chromatic number, forbidden distance interval, Hadwiger–Nelson problem, lattice coloring, Voronoi cell, computer-assisted proof

## Abstract

Let $\chi(\mathbb{R}^d,[1,\ell])$ be the least number of colors needed to color $\mathbb{R}^d$ so that no two points of the same color are at a distance in $[1,\ell]$. We give explicit lattice colorings showing $\chi(\mathbb{R}^d,[1,\ell]) \le k$ for $d=4,5,6,7$ and $\ell \in \{3/2, 2, 3\}$:

$d=4$: $112$, $237$, $750$; $\;d=5$: $405$, $999$, $4352$; $\;d=6$: $1458$, $4050$, $24576$; $\;d=7$: $2\cdot 3^7$, $4^7$, $2\cdot 5^7$ (for $\ell = 3/2, 2, 3$ respectively).

As far as we know, no explicit bounds for these values of $\ell$ have been published in these dimensions; the explicit bounds we found for $d=4,\dots,7$ (Ivanov–Glushkova, arXiv:2609.20436) require $\ell < 1.081$. Each coloring is a Voronoi-cell coloring of a lattice by the cosets of a sublattice, and is checked in exact rational arithmetic by two independently written verifiers that use only the Python standard library.

Files:

• forbidden-interval-colorings-4-7-paper.pdf — the paper (3 pages).

• forbidden-interval-colorings-4-7-certificates-and-verifiers.zip — the certificates (data/), the independent verifier (verify/indep_interval_verify.py) with its separating-vector hints (verify/hints/), the verifier from the search (verify/search_verifiers/verify_chi.py), the outputs of both verifiers (logs/), and the LaTeX source.

The colorings were found by an AI-assisted computer search; correctness rests only on the certificates. Code in the zip is MIT-licensed. Companion record: lattice coverings and packing–coverings, doi:10.5281/zenodo.24526902.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [forbidden-interval-colorings-4-7-certificates-and-verifiers.zip](forbidden-interval-colorings-4-7-certificates-and-verifiers.zip) | 211,034 | `d233d7eb5a7d756458a18ae05ed0bd3e` |
| [forbidden-interval-colorings-4-7-paper.pdf](forbidden-interval-colorings-4-7-paper.pdf) | 84,228 | `50b16c5e31161a051a733aa182c44abe` |

## How to cite

```bibtex
@misc{pullagurla_forbidden_interval_colorings_4_7,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Colorings of ℝᵈ, d = 4, …, 7, avoiding a forbidden interval of distances},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24526911},
  url          = {https://doi.org/10.5281/zenodo.24526911}
}
```
