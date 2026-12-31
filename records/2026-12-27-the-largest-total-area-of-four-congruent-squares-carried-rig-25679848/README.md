# The largest total area of four congruent squares carried rigidly around a corner is (3+2√2)/4

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25679848.svg)](https://doi.org/10.5281/zenodo.25679848)

- **Read:** [four-squares-around-a-corner-maximum-area.pdf](four-squares-around-a-corner-maximum-area.pdf) · [web page](https://decomposition.ai/papers/four-squares-around-a-corner-maximum-area/) · [Zenodo record](https://zenodo.org/records/25679848)
- **Cite:** [doi:10.5281/zenodo.25679848](https://doi.org/10.5281/zenodo.25679848) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** moving sofa problem, rigid motion, congruent squares, corridor, discrete geometry, computer-assisted proof

## Abstract

Let $M_n$ be the supremum of the total area of $n$ congruent closed squares with pairwise disjoint interiors that can be moved, as one rigid assembly, around the right-angled corner of an L-shaped corridor of unit width. We prove $M_4=(3+2\sqrt2)/4=1.4571\ldots$, attained, for example, by a staircase of four parallel squares: two adjacent squares on the floor and one raised square on each side. Equivalently, four unit squares in some fixed arrangement can turn the corner of a corridor of width $w$ if and only if $w\ge 4(\sqrt2-1)$. The squares may have arbitrary orientations and need not form a connected set, and the motion may reverse. Computer-assisted: after a half-angle substitution, the separation inequality becomes 16 polynomials in two variables and the two motion inequalities two quartics in one variable, certified by exact sign checks of 1066 coefficients in $\mathbb{Z}[\sqrt2]$; the rest of the proof is on paper. Preprint, not peer reviewed.

**Background.** M. Jaccon asked on MathOverflow (question 518136, 23 November 2026) whether a staircase of three squares is optimal, and the question pictures configurations for three and four squares and describes them as conjectured optimal, without giving a value for four. Z. He (World Research State WRS-P001906, 3 December 2026) proved $M_3=(36+24\sqrt2)/49$. Deleting a square (valid for $n\ge2$) only gives $M_4\le\frac43M_3=1.9031\ldots$. We found no earlier statement of the value of $M_4$ or of its optimality (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, Zenodo, DataCite, TheoremSearch, Hexagon, World Research State, MathOverflow and GitHub, searched 27 December 2026); this is not a claim of priority.

**Method.** The proof follows He's structure: a criterion for fitting at a fixed orientation, an orientation of $45^\circ$ that every crossing of a corridor narrower than the optimum must pass, and a separation inequality for neighbouring squares in the incoming strip. For four squares the obstruction uses one point in each of the two central squares; a common horizontal line meets both squares, disjointness orders the two sections, and this orders the two points horizontally. The staircase is shown to turn at every angle from $0^\circ$ to $90^\circ$, touching the inner corner at $45^\circ$.

**Verification.** Five Python programs (standard library, exact arithmetic) run in under ten seconds on an Apple Silicon Mac. Two of them compute the certificate coefficients independently, by interpolation on an integer grid and by direct expansion, and a stress test confirms that they agree entry by entry (up to a common factor 4 for the separation inequality), tests the paper steps at exact sample points, and rejects 12 corrupted inputs. Commands and expected output are in the archive's README.

**Scope and limits.** The proof was checked by AI referees, not peer reviewed or formalised. It concerns four squares only; optimality of staircases for five or more squares is not addressed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [four-squares-around-a-corner-maximum-area.pdf](four-squares-around-a-corner-maximum-area.pdf) | 161,302 | `2beff6f3f3fad377311b657b7650f50f` |
| [four-squares-around-a-corner-maximum-area.zip](four-squares-around-a-corner-maximum-area.zip) | 236,816 | `3d30a8c0d3f021a40d629f8533c183c8` |

## How to cite

```bibtex
@misc{pullagurla_four_squares_around_a_corner_maximum_area,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The largest total area of four congruent squares carried rigidly around a corner is (3+2√2)/4},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25679848},
  url          = {https://doi.org/10.5281/zenodo.25679848}
}
```
