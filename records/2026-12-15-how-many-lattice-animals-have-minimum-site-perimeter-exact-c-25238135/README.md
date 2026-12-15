# How many lattice animals have minimum site perimeter? Exact counts for every size and their subexponential growth on hexagonal and square grids

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-15 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25238135.svg)](https://doi.org/10.5281/zenodo.25238135)

- **Read:** [min-perimeter-animal-counts.pdf](min-perimeter-animal-counts.pdf) · [web page](https://decomposition.ai/papers/min-perimeter-animal-counts/) · [Zenodo record](https://zenodo.org/records/25238135)
- **Cite:** [doi:10.5281/zenodo.25238135](https://doi.org/10.5281/zenodo.25238135) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Symbolic Combinatorics
- **Keywords:** lattice animals, polyominoes, polyhexes, site perimeter, minimum perimeter, inflation chains, integer partitions, asymptotic enumeration, isoperimetric problem

## Abstract

A lattice animal is a connected set of cells of a planar tiling, counted up to translation; its site perimeter is the number of empty cells adjacent to it. We give exact formulas, valid for every size $n$, for the number of $n$-cell animals of minimum site perimeter on the hexagonal grid (polyhexes) and the square grid (polyominoes). Every hexagonal minimizer is a lattice hexagon with six independent Young-diagram cuts at its corners, so the count is a sum over a coset of a three-dimensional lattice of coefficients of $\prod_j(1-q^j)^{-6}$; these minimizers are also exactly the polyhexes of minimum edge perimeter. On the square grid the minimizers were characterised by Gupta, Levcovitz, Margolis and Stark (doi:10.37236/10055); we show that their corners are four independent checkerboard ideals and count them by two eta quotients, one of which is Andrews' $\varphi_2$. From the formulas we derive the asymptotics of the counts. Barequet and Ben-Shachar proved that, beyond finitely many sizes, inflation maps minimizers of one size bijectively onto those of a larger size (doi:10.37236/10770) and asked whether the counts at the roots of these chains have a growth constant (EuroCG 2020, Section 4.3). They do, and it equals 1: the root counts are asymptotic to $(3\sqrt2/4)p^{-3/2}e^{\pi\sqrt{2p/3}}$ (hexagonal) and $(4\sqrt2/9)p^{-3/2}e^{(2\sqrt2\pi/3)\sqrt p}$ (square), where $p$ indexes the perimeter. We also give the Gaussian limit law of the bounding polygon of a uniformly random minimizer. The proofs are on paper and have been read by AI referees. Preprint, not peer reviewed.

**Prior work.** Kurz counted the minimum-edge-perimeter polyominoes (arXiv:math/0506428) and, in arXiv:2612.18485, the polyhexes of minimum convex-hull area, which are the uncut minimum-perimeter lattice hexagons when such a hexagon exists. Barequet and Ben-Shachar gave counting algorithms (doi:10.1007/s00453-022-01008-9). A public machine-written repository (https://github.com/jhparkerb/polyplets, commit 92c508e) reported, as unproved measurements, the hexagonal corner factor $P(x)$, the two square corner series ($\varphi_2$ and OEIS A201077) and their independence, and stated without proof the hexagonal count as a sum of $P(x)^6$ coefficients over hulls found by computer search (checked for site perimeter up to 30). The proofs, the explicit description of the hulls, the square formula for every size, the site/edge equivalence and the asymptotics are new here. We found no earlier proved formula for every size, asymptotic formula or answer to the growth question (arXiv, OpenAlex, Semantic Scholar, Zenodo, GitHub, OEIS and the web, searched 2026-12-15). This is not a claim of priority.

**Verification.** In `verify/`, five scripts (Python standard library and C) compare the formulas with an exhaustive census of all 239,119,557 polyhexes with at most 14 cells and all 141,787,644 polyominoes with at most 16 cells, with a brute-force count that does not use the corner structure up to 72 hexagonal cells (and at the single size 103) and 57 square cells, and with a second enumeration; they reject 9 deliberate corruptions. These checks reach cut sizes of at most 5 (hexagonal) and 5 (square); they do not check the proofs.

**Scope and limits.** Counts are up to translation. Symmetry classes and finer shape statistics are not treated. The full text of the Algorithmica paper of Barequet and Ben-Shachar was not available to us.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [min-perimeter-animal-counts.pdf](min-perimeter-animal-counts.pdf) | 249,484 | `1fe7f7e10cc61c9a31e2223f493adf89` |
| [min-perimeter-animal-counts.zip](min-perimeter-animal-counts.zip) | 303,808 | `c8ee2ebfa6b5c8ad404c52de49158777` |

## How to cite

```bibtex
@misc{pullagurla_min_perimeter_animal_counts,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How many lattice animals have minimum site perimeter? Exact counts for every size and their subexponential growth on hexagonal and square grids},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25238135},
  url          = {https://doi.org/10.5281/zenodo.25238135}
}
```
