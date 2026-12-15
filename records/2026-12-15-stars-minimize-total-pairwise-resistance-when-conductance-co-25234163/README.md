# Stars minimize total pairwise resistance when conductance costs grow at most like a square root; four- and five-node rings can win

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-15 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25234163.svg)](https://doi.org/10.5281/zenodo.25234163)

- **Read:** [resistance-optimal-stars.pdf](resistance-optimal-stars.pdf) · [web page](https://decomposition.ai/papers/resistance-optimal-stars/) · [Zenodo record](https://zenodo.org/records/25234163)
- **Cite:** [doi:10.5281/zenodo.25234163](https://doi.org/10.5281/zenodo.25234163) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** effective resistance, Kirchhoff index, optimal transport networks, concave cost, network design, graph Laplacian, star graph, computer-assisted proof

## Abstract

Give each pair of *n* nodes a conductance *w* ≥ 0 at cost *w*^α, with total cost one, and measure the network by the sum of the effective resistances between all pairs of nodes (its Kirchhoff index). For every 0 < α ≤ 1/2 and every *n* we determine all minimizing networks.

- **Theorem 1.** For *n* = 3 and every *n* ≥ 6 the unique minimizers are the stars with equal conductances, and the minimum is (*n*−1)^2+1/α.
- **Theorem 2.** For *n* = 4 and 5 the cycle with equal conductances is the unique minimizer when 1/α < L_n, the equal star when 1/α > L_n, and both at 1/α = L_n, where L_4 = log(9/5)/log(4/3) and L_5 = log(8/5)/log(5/4).

At α = 1/2 the minima for *n* = 3, 4, 5, 6 are 16, 80, 250 and 625. Tovar et al. (arXiv:2610.03627) compared the star with the complete network, found the star numerically at twelve nodes, and noted that certifying global optimality below α = 1 was open; their public code (github.com/Danpc11/cost-convexity) states that the star is the best spanning tree and compares it with uniformly weighted competitors. This preprint excludes every competing network and every weighting for α ≤ 1/2.

The proof reduces a counterexample to one two-connected network on at least seven nodes at α = 1/2 and excludes it by an explicit lower bound for the trace of the inverse Laplacian. Two finite steps are computer-assisted and checked in exact arithmetic by two independent programs each: polynomial inequalities for networks with four to six nodes (390,267 link orderings) and an inequality for paths of at most ten links (13,477 cells). The archive replays both from source in one to two minutes.

The proofs were read by AI referees and have not been peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [resistance-optimal-stars.pdf](resistance-optimal-stars.pdf) | 193,790 | `520f8572044f823c97789ad603bea353` |
| [resistance-optimal-stars.zip](resistance-optimal-stars.zip) | 263,503 | `570938af68d97a0445dbd00bfad5f767` |

## How to cite

```bibtex
@misc{pullagurla_resistance_optimal_stars,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Stars minimize total pairwise resistance when conductance costs grow at most like a square root; four- and five-node rings can win},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25234163},
  url          = {https://doi.org/10.5281/zenodo.25234163}
}
```
