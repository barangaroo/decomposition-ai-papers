# Every finite forest has a unimodal domination polynomial (computer-assisted proof)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25770740.svg)](https://doi.org/10.5281/zenodo.25770740)

- **Read:** [forest-domination-unimodal.pdf](forest-domination-unimodal.pdf) · [web page](https://decomposition.ai/papers/forest-domination-unimodal/) · [Zenodo record](https://zenodo.org/records/25770740)
- **Cite:** [doi:10.5281/zenodo.25770740](https://doi.org/10.5281/zenodo.25770740) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** domination polynomial, dominating sets, unimodality, trees, forests, Alikhani–Peng question, binomial mixtures, computer-assisted proof

## Abstract

A set of vertices of a graph dominates if every vertex is in the set or has a neighbour in it; $d_j$ counts the dominating sets of size $j$, and $D_G(x)=\sum_j d_jx^j$ is the domination polynomial. **Theorem 1** (computer-assisted): for every finite forest $G$, the positive coefficients of $D_G$ increase strictly up to a maximum attained at one index or at two consecutive indices, and then decrease strictly. In particular $D_G$ is unimodal. The star on six vertices, $x+5x^2+10x^3+10x^4+6x^5+x^6$, shows that two equal peaks occur. Preprint, not peer reviewed.

**Background.** Alikhani and Peng introduced the domination polynomial and conjectured that it is always unimodal (arXiv:0905.2251); counterexamples among bipartite graphs with cycles have been reported. For trees, Beaton and Schoonhoven (arXiv:2411.02288) showed that log-concavity can fail and proved unimodality for gap less than three; Schaller (arXiv:2612.35698) proved it for gap at most eight and writes that the question for all trees remains open "to our knowledge"; Kim (doi:10.5281/zenodo.25678139) reached gap nine with an order bound on counterexamples; Imanov (doi:10.5281/zenodo.24569605) reports that all trees with at most 39 vertices are unimodal; other partial results cover forests of gap at most four, trees with at most six leaves, some caterpillars and spiders, and trees of sufficiently large order. Theorem 1 proves the tree case for all orders and extends it to forests. We found no earlier proof for trees of every order (arXiv, OpenAlex and Semantic Scholar through fallback indexes, zbMATH Open, Zenodo, DataCite, GitHub, web; searched 29 and 30 December 2026); this is not a claim of priority.

**Method.** Adapting the binomial-mixture method of Li, Vallier and Zhang for independent sets (arXiv:2610.07943), we tilt the counts so that a possible dip sits at the mean of a random dominating set, and write its size as a mixture of shifted binomial laws over fixed and free choices. An exponential bound on the number of free choices and an induction over rooted trees with quadratic forms bound the variance of the mixture. A weighted combination of the two comparisons at the dip then contradicts these bounds: analytically for orders at least 800, and by finite rational certificates for orders 25 to 799. Trees with at most 24 vertices are enumerated.

**Verification.** Every certificate is checked in exact arithmetic by two independent programs; the 63,242,256 trees through order 24 are enumerated twice by different decompositions. Run `verify/run.sh` in the archive (about 634 seconds on one core of an Apple M5 Max). A stress file corrupts data and mutates bounds; every mutation is rejected. No earlier enumeration is used.

**Scope and limits.** The reductions are written proofs; the programs check the finite certificates they need. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [forest-domination-unimodal.zip](forest-domination-unimodal.zip) | 942,393 | `6b719e8d16fc45fa4bc410e92fc764c8` |
| [forest-domination-unimodal.pdf](forest-domination-unimodal.pdf) | 325,696 | `ac54acb4f7a9ade3a2d0ba1b8b7f7def` |

## How to cite

```bibtex
@misc{pullagurla_forest_domination_unimodal,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every finite forest has a unimodal domination polynomial (computer-assisted proof)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25770740},
  url          = {https://doi.org/10.5281/zenodo.25770740}
}
```
