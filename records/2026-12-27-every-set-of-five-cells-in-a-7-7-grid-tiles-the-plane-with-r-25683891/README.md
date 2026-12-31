# Every set of five cells in a 7 × 7 grid tiles the plane, with rotations and reflections allowed

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25683891.svg)](https://doi.org/10.5281/zenodo.25683891)

- **Read:** [every-five-cell-set-in-a-7x7-grid-tiles-the-plane.pdf](every-five-cell-set-in-a-7x7-grid-tiles-the-plane.pdf) · [web page](https://decomposition.ai/papers/every-five-cell-set-in-a-7x7-grid-tiles-the-plane/) · [Zenodo record](https://zenodo.org/records/25683891)
- **Cite:** [doi:10.5281/zenodo.25683891](https://doi.org/10.5281/zenodo.25683891) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** animals, polyominoes, tilings of the plane, periodic tilings, lattice tilings, discrete geometry, combinatorics, computer-assisted proof

## Abstract

We prove that every set $X$ of five cells of a $7\times 7$ grid tiles the plane $\mathbb{Z}^2$ by copies $t+RX$, where $t$ is an integer vector and $R$ is one of the eight rotations and reflections of the square; the cells need not be connected, and the tiling can be taken periodic. The 1,906,884 five-element subsets of the grid form 582,540 classes up to translation and 73,413 classes under all these motions, and the attached certificate gives an explicit periodic tiling for one representative of each of the 73,413 classes. Computer-assisted. Preprint, not peer reviewed.

**Background.** V. Chvátal, D. A. Klarner and D. E. Knuth (Stanford report STAN-CS-72-292, 1972, Problem 9) asked whether every 4-celled and every 5-celled animal packs the plane. D. Coppersmith (J. Combin. Theory Ser. A, 1985) proved that every animal (finite set of grid cells, not necessarily connected) with four cells tiles the plane using translations and rotations, and left five cells open. RavenclawPrefect asked on Mathematics Stack Exchange (question 3955595, December 2020) and on MathOverflow (question 380490, January 2021) whether every five-cell animal tiles the plane, with or without reflections, and gave "every size-5 subset of a $7\times7$ grid tiles the plane" as an example of a welcome computational result; a comment on Mathematics Stack Exchange reports that all five-element subsets of a $3\times3$ square tile the plane without reflections. Neither post had an answer on 27 December 2026. V. Gruslys, I. Leader and T. S. Tan (Proc. London Math. Soc., 2016) proved that every nonempty finite subset of $\mathbb{Z}^n$ tiles $\mathbb{Z}^d$ for some $d$. TheoremDB lists the question as open problem P2892; in August 2026 M. Fröhlich recorded there, as self-reported or computational entries made with an AI agent, the scalar case $M=dI$ of the rescaling step below (record number R5575 as displayed on its page, which renders only with JavaScript) and the tiling criterion for a lattice of index five (record number R5548 as displayed on its page). The class counts agree with OEIS A094172 and A162675. We found no earlier proof of the present statement (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, TheoremDB, OEIS, GitHub and the web, searched 27 December 2026); this is not a claim of priority.

**Method.** Each shape is rescaled to a reduced shape $Y$ with $X=z+MY$, where $M$ is $d$ times the identity or $d$ times the matrix with rows $(1,1)$ and $(1,-1)$; conjugation by $M$ preserves the eight motions, so a periodic tiling by $Y$ gives one by $X$ (the case $M=dI$ is Fröhlich's scalar lifting). For $Y$ the certificate lists a lattice $\langle(a,0),(b,c)\rangle$ of index $m=ac\le 60$ and $m/5$ placed copies whose $m$ cells lie in distinct cosets, tested by the residues $(y \bmod c,\ (cx-by) \bmod m)$.

**Verification.** Three programs (Python standard library and one C++17 program, exact integers) run in under one minute on an Apple Silicon Mac. One checks the classes and the coset test on every data line of the certificate; a separate C++ program checks every data line again without the two lemmas, by covering a square torus exactly once with copies of the original five cells (8,559,650 cells in total); a stress file recounts the classes by Burnside's lemma, rebuilds 6,850 tilings by a third route and rejects 39 corrupted inputs. Commands and expected output are in the archive's README.

**Scope and limits.** The theorem covers five cells inside a $7\times7$ box, with reflections allowed. The general five-cell question and the version with rotations only are not decided here. The two short lemmas are proved on paper and were checked by AI referees, not peer reviewed or formalised.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [every-five-cell-set-in-a-7x7-grid-tiles-the-plane.pdf](every-five-cell-set-in-a-7x7-grid-tiles-the-plane.pdf) | 141,374 | `0286100ae2411a1813623ec57c9d05f1` |
| [every-five-cell-set-in-a-7x7-grid-tiles-the-plane.zip](every-five-cell-set-in-a-7x7-grid-tiles-the-plane.zip) | 571,214 | `a70a01ff69d92a5356058293ac0b7546` |

## How to cite

```bibtex
@misc{pullagurla_every_five_cell_set_in_a_7x7_grid_tiles_the_plane,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every set of five cells in a 7 × 7 grid tiles the plane, with rotations and reflections allowed},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25683891},
  url          = {https://doi.org/10.5281/zenodo.25683891}
}
```
