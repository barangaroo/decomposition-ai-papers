# Stars minimize total pairwise resistance on six or more nodes for cost exponents up to log(6/5)/log(10/7), a sharp uniform bound

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25593502.svg)](https://doi.org/10.5281/zenodo.25593502)

- **Read:** [resistance-optimal-stars.pdf](resistance-optimal-stars.pdf) · [web page](https://decomposition.ai/papers/resistance-optimal-stars/) · [Zenodo record](https://zenodo.org/records/25593502)
- **Cite:** [doi:10.5281/zenodo.25593502](https://doi.org/10.5281/zenodo.25593502) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** effective resistance, sharp threshold, Kirchhoff index, optimal transport networks, concave cost, network design, graph Laplacian, star graph, computer-assisted proof

## Abstract

**Version 2.** Give each pair of *n* nodes a conductance *w* ≥ 0 at cost *w*^α, with total cost one, and measure the network by the sum of the effective resistances between all pairs of nodes (its Kirchhoff index). Let α_6 = log(6/5)/log(10/7) ≈ 0.51117.

- **Theorem 1.** For every *n* ≥ 7 and 0 < α ≤ α_6, and for *n* = 6 and α < α_6, the unique minimizers are the stars with equal conductances, and the minimum is (*n*−1)^2+1/α. At *n* = 6 and α = α_6 the six-node cycle with equal conductances ties with the star, and for every α > α_6 it beats the star; so α_6 is the largest exponent for which stars are optimal at every size from six on; the sharpness comes from six nodes, and for a fixed *n* ≥ 7 the largest such exponent is not determined. For *n* = 3 the star is the unique minimizer for α ≤ 45/88.
- **Theorem 2.** For *n* = 4, 5, 6 and α ≤ 45/88 the equal cycle is the unique minimizer when 1/α < L_n, the equal star when 1/α > L_n, and both at 1/α = L_n, where L_4 = log(9/5)/log(4/3), L_5 = log(8/5)/log(5/4) and L_6 = 1/α_6.

**What changed from version 1** (doi:10.5281/zenodo.25234163). Version 1 proved these statements for α ≤ 1/2. Version 2 adds Section 6, which covers 1/2 < α ≤ α_6 for *n* ≥ 6 and 1/2 < α ≤ 45/88 for *n* ≤ 6, with two new finite steps and their replay. The proof of version 1 (Sections 2 to 5) is unchanged except that the headings of its two final proofs and the last sentence of the second now state the range λ ≥ 2; the abstract, Theorems 1 and 2, Figure 1, the tables, the verification section and the search record are updated.

The crossing exponents are where two closed-form values agree; they follow from the uniform-competitor formula in the public code of Tovar et al. (github.com/Danpc11/cost-convexity, release v2.0.0), which also states that the star is the best spanning tree. Tovar et al. (arXiv:2610.03627; journal version accepted in Physical Review E on 22 December 2026, doi:10.1103/dlx2-f1l4, of which we read only the abstract) report numerical searches and describe certification of global optimality below α = 1 as not available. This preprint proves the matching lower bound over every network and every weighting in the stated ranges. We found no earlier proof (search dated 2026-12-24); this is not a claim of priority.

The proof reduces a counterexample to one two-connected network on at least seven nodes and excludes it by an explicit lower bound for the trace of the inverse Laplacian, built from test vectors at the nodes of degree at least three and along paths of at most ten links; for α > 1/2 the test vectors carry amplitudes and nodes of degree three get a correction. Four finite steps are computer-assisted and checked in exact arithmetic, each by two independent programs: polynomial inequalities for networks with four to six nodes (390,267 link orderings, and 213 cones plus the six-node ring for shares above 1/10) and path inequalities (13,477 cells for α ≤ 1/2 and 13,801 cells for the new range). The archive replays all of them from source in about four minutes.

The proofs were read by AI referees and have not been peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [resistance-optimal-stars.pdf](resistance-optimal-stars.pdf) | 259,082 | `659b8abe29408588cddddaa939f0ec01` |
| [resistance-optimal-stars.zip](resistance-optimal-stars.zip) | 347,532 | `d10752fdd8e2f95e4827f3ffa640973f` |

## How to cite

```bibtex
@misc{pullagurla_resistance_optimal_stars,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Stars minimize total pairwise resistance on six or more nodes for cost exponents up to log(6/5)/log(10/7), a sharp uniform bound},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25593502},
  url          = {https://doi.org/10.5281/zenodo.25593502}
}
```
