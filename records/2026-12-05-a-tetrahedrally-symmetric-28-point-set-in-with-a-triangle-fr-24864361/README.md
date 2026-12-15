# A tetrahedrally symmetric 28-point set in ℝ³ with a triangle-free 4-chromatic diameter graph, and covers of the hyperplane projections of the real projector set in ℝ⁹ by nine sets of smaller diameter

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864361.svg)](https://doi.org/10.5281/zenodo.24864361)

- **Read:** [borsuk-diameter-graphs-projections.pdf](borsuk-diameter-graphs-projections.pdf) · [web page](https://decomposition.ai/papers/borsuk-diameter-graphs-projections/) · [Zenodo record](https://zenodo.org/records/24864361)
- **Cite:** [doi:10.5281/zenodo.24864361](https://doi.org/10.5281/zenodo.24864361) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk's partition problem, diameter graph, tetrahedral symmetry, real projective space, rank-one projectors, computer-assisted proof

## Abstract

For a bounded set $S\subset\mathbb{R}^n$ of positive diameter, let $a(S)$ be the least number of sets of smaller diameter covering $S$. (1) We give a 28-point set $S\subset\mathbb{R}^3$, invariant under the full symmetry group of a regular tetrahedron, whose diameter graph has 54 edges, no triangle, and chromatic number 4. So $a(S)=4$ while no four points are mutually at diameter distance; this answers Problem 2 of Hujter and Lángi (Israel J. Math. 199 (2014)) in the negative. (2) Let $X=\{uu^T: u\in S^3\}$ be the rank-one real projectors in the nine-dimensional space of trace-one symmetric $4\times 4$ matrices, which by a 2026 OpenAI preprint (building on a projector embedding it describes as classical, citing Kalai and Conway–Hardin–Sloane) cannot be covered by ten sets of smaller diameter. We prove that every orthogonal projection of $X$ onto an eight-dimensional affine hyperplane of that space is the union of nine compact sets of smaller diameter, and that every nonconstant affine image in $\mathbb{R}^4$ of the analogous set of $3\times 3$ projectors is the union of five. Computer-assisted in part; preprint, not peer reviewed.

**Background.** Hujter and Lángi proved that a finite tetrahedrally symmetric set in $\mathbb{R}^3$ whose diameter graph contains a triangle has four mutually diametral points (Theorem 7 of arXiv:1206.0892v2) and asked whether $a(S)=4$ suffices (Problem 2). Damásdi (arXiv:2610.06340) realizes every simple non-bipartite projective-plane quadrangulation as a diameter graph in $\mathbb{R}^3$, without prescribed symmetry; our graph is such a quadrangulation and our realization has the tetrahedral symmetry required in Problem 2. By a theorem of López-Campos, Oliveros and Ramírez Alfonsín (Eur. J. Combin. 130 (2025)), $a(V)=4$ for a finite $V\subset\mathbb{R}^3$ exactly when $V$ contains an extremal configuration for Vázsonyi's problem, so Problem 2 asks for a tetrahedrally symmetric such set without four mutually diametral points. Zenodo records by Kang and by Li treat the complex projective plane in eight dimensions. Searches of arXiv, Zenodo, the web and the citation list of Hujter–Lángi on 5 December 2026 found no earlier answer to Problem 2 and no earlier statement on hyperplane projections of $X$ (OpenAlex was rate-limited; the nine citers of Hujter–Lángi listed by Semantic Scholar were checked instead); this is not a claim of priority.

**Method.** The 28 points are three orbits with explicit algebraic coordinates; their diameter graph is the antipodal quotient of the unit-square grid on the boundary of a $3\times3\times3$ cube. A height-function argument on the cube surface excludes 3-colourings. For the projections, diameter pairs are orthogonal lines with equal values of the quadratic form $u^TAu$ of the normal $A$; nine continuously moving centre vectors, chosen by the eigenvalue gaps of $A$, give the cover. One case reduces to vertex enumeration of an explicit rational polytope in $\mathbb{R}^4$ and a strip estimate; the other case and the affine-image theorem are proved by hand.

**Verification.** Run `sh verify/run_all.sh` and `python3 verify/mutation_test.py` (Python 3 standard library, exact integer/rational arithmetic, under one second on an Apple M5 Max). Two independent programs check the distances of the 28-point set (54 exact unit identities, all other squared distances at most $0.8331704233$, resp. $0.839721$), and two independent programs check the polytope bound (72 vertices) and the strip estimate (375 dyadic squares, resp. 160 triangles with a concavity argument). The mutation test shows that corrupted inputs are rejected. The code does not check the hand-written proof steps.

**Scope and limits.** The results concern these specific sets and images only; they say nothing about the Borsuk numbers of $\mathbb{R}^4,\dots,\mathbb{R}^8$, about subsets of the projections with smaller diameter, or about non-orthogonal images. The realization has tetrahedral symmetry, not the full automorphism group of its graph (Damásdi's Conjecture 11.1 is not addressed). Youngs' theorem is cited as stated by Damásdi and was not read. The proofs have had internal review only.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-diameter-graphs-projections.zip](borsuk-diameter-graphs-projections.zip) | 164,792 | `65ed4458690de91ea0df06af106a94c7` |
| [borsuk-diameter-graphs-projections.pdf](borsuk-diameter-graphs-projections.pdf) | 144,679 | `4244bd5ef1f790bffc8e6cc884e2f540` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_diameter_graphs_projections,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A tetrahedrally symmetric 28-point set in ℝ³ with a triangle-free 4-chromatic diameter graph, and covers of the hyperplane projections of the real projector set in ℝ⁹ by nine sets of smaller diameter},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864361},
  url          = {https://doi.org/10.5281/zenodo.24864361}
}
```
