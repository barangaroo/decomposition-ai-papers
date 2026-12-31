# Every polyomino with at least three cells can be singled out by packing exactly two copies

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25656794.svg)](https://doi.org/10.5281/zenodo.25656794)

- **Read:** [every-polyomino-identified-by-two-copies.pdf](every-polyomino-identified-by-two-copies.pdf) · [web page](https://decomposition.ai/papers/every-polyomino-identified-by-two-copies/) · [Zenodo record](https://zenodo.org/records/25656794)
- **Cite:** [doi:10.5281/zenodo.25656794](https://doi.org/10.5281/zenodo.25656794) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** polyominoes, packing, distinguishing frames, Math Magic, discrete geometry, combinatorics, computer-assisted proof

## Abstract

A connected polyomino $F$ (a frame) identifies a polyomino $P$ at count $t$ if $P$ is the only polyomino, of any size, whose maximum number of disjoint copies in $F$ is $t$; rotations and reflections are allowed. For $P$ with $k$ cells we prove: (1) the possible counts are $1,2,3,\dots$ if $k\le 2$ and $2,3,4,\dots$ if $k\ge 3$, and each is attained by a frame with at most $100tk^2$ cells, so two copies always suffice for $k\ge 3$; (2) for every $k\ge 253$ there is a $k$-cell polyomino without holes whose least identifying area lies between $k^{3/2}/25$ and $500k^{3/2}$, both at count two and over all counts; (3) for straight bars and alternating staircases the least area at every count $t\ge 2$ is $\max\{kt,(k-1)(t+1)\}$; (4) for monotone paths with a palindromic turn word the least area over all counts is $3(k-1)$. Computer-assisted: sixteen small shapes are handled by exact enumeration, everything else is proved on paper. Preprint, not peer reviewed.

**Background.** E. Friedman asked for the smallest identifying frames in Math Magic, July 2008, and lists the question as Problem 17 of his unsolved problems. His page credits an anonymous contributor with a proof that a frame always exists; we found no published text of it. In August 2011 he asked a related question for rectangular frames, which our results do not cover. The July 2008 page also shows frames, described as minimum, for all 35 hexominoes, credited to M. Hermsen. T. Hu (December 2026) proved the least areas for the 35 hexominoes, together with the general lower bound $\max\{kt,(k-1)(t+1)\}$ and $t\ge 2$ used here, gave frames for all heptominoes, and recorded $3(k-1)$ for bars and staircases, the case $t=2$ of (3). We found no earlier statement of the other results (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, Zenodo, DataCite, TheoremSearch and GitHub, searched 26 December 2026); this is not a claim of priority.

**Method.** The frame has one special arm that ends in two copies of $P$ and three congruent ordinary arms that contain no $P$ but contain every connected one-cell deletion of $P$ with its surroundings. Any other shape that packs twice then fits in an ordinary arm, so it packs at least three times. Further arms raise the count. The area lower bound in (2) counts isometric placements of one-cell deletions.

**Verification.** Six Python programs (standard library, exact integers) run in under two minutes on an Apple Silicon Mac. One of them is part of the proof: it checks the sixteen small frames completely. The others test finite cases of the statements proved on paper and reject 16 corrupted inputs. Commands and expected output are in the archive's README.

**Scope and limits.** The proofs were checked by AI referees, not peer reviewed or formalised. The question whether some frame of least area needs at most $k$ copies stays open here, as does the largest least area among $k$-cell polyominoes, which our results place between order $k^{3/2}$ and $200k^2$.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [every-polyomino-identified-by-two-copies.pdf](every-polyomino-identified-by-two-copies.pdf) | 247,294 | `006b9d1b1ce64f5df31e6d4f825349ae` |
| [every-polyomino-identified-by-two-copies.zip](every-polyomino-identified-by-two-copies.zip) | 343,646 | `94741e0c1f0e4279900644f4e59924d8` |

## How to cite

```bibtex
@misc{pullagurla_every_polyomino_identified_by_two_copies,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every polyomino with at least three cells can be singled out by packing exactly two copies},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25656794},
  url          = {https://doi.org/10.5281/zenodo.25656794}
}
```
