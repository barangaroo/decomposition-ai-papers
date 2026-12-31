# Among trees of the same order, paths minimize homomorphisms into complete multipartite graphs with at most four distinct part sizes

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25716452.svg)](https://doi.org/10.5281/zenodo.25716452)

- **Read:** [multipartite-path-minimum.pdf](multipartite-path-minimum.pdf) · [web page](https://decomposition.ai/papers/multipartite-path-minimum/) · [Zenodo record](https://zenodo.org/records/25716452)
- **Cite:** [doi:10.5281/zenodo.25716452](https://doi.org/10.5281/zenodo.25716452) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** graph homomorphism, H-coloring, trees, Hoffman–London graphs, complete multipartite graph, weighted proper colorings, extremal graph theory, computer-assisted proof

## Abstract

For a tree $T$ and a graph $H$, $\hom(T,H)$ counts the maps $V(T)\to V(H)$ that send edges to edges. D. Galvin, P. Marmorino, E. McMillon, J. Nir and A. Redlich (arXiv:2512.23828v1) call $H$ Hoffman–London if the path $P_n$ minimizes $\hom(T,H)$ among all trees $T$ on $n$ vertices for every $n$; they prove this for complete bipartite graphs and ask in Problem 6.4 whether every complete multipartite graph with at least three parts is Hoffman–London. Computer-assisted; preprint, not peer reviewed.

**Result.** Every complete multipartite graph with $r\ge3$ parts whose sizes take at most four distinct values is Hoffman–London, with no bound on $r$: $\hom(T,H)\ge\hom(P_n,H)$ for every tree $T$ on $n$ vertices, and equality for a non-path forces all parts to have the same size. The same holds for three, four, five or six parts of arbitrary sizes, and for any number of parts when the largest part has at most a third of the vertices. All results are proved for weighted proper colourings with arbitrary positive real weights. A finite sufficient test handles further given lists, for example the weights $1,2,\dots,9,100,150,10000$. In general the question remains open for seven or more parts with at least five distinct sizes and a part holding more than a third of the vertices; there only lists satisfying the spectral condition or passing the finite test are covered.

**Background.** The source paper proves the cases of complete bipartite graphs, regular graphs (equal part sizes) and graphs on at most three vertices. A research draft dated 17 December 2026 on GitHub, no longer accessible on 28 December 2026, is recorded in our notes from when it was public as stating a two-state result that covers at most two distinct part sizes; we could not reread it. We found no other earlier proof of these cases (arXiv, OpenAlex with citing works, Semantic Scholar, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, Palomar, GitHub, searched 28 December 2026); this is not a claim of priority.

**Method.** One lightest colour is split off, rooted trees are encoded by a scalar and a polynomial evaluated at a transfer matrix, and an exact identity describes the merging of two pendant paths. Three and four colours are base cases with their own arguments (parity coordinates for three colours, a final transfer move for four) and their own finite tables. For more colours a smallest counterexample is reduced by local moves to finitely many polynomial inequalities, and a variance bound rules out the last configuration, and a spectral argument covers the case $3\max_i a_i\le\sum_i a_i$. For at most four distinct weights, colours of equal weight are grouped in the recurrences but kept separate in the variance bound, so six polynomial calculations of fixed size cover every number of colours.

**Verification.** Every nonzero coefficient of 2,254 polynomials ($130,844,348$ nonzero coefficients) for the main theorem and of 5,436 polynomials for three to six colours is checked to be positive in exact arithmetic, each table by two separately written programs; stress files recompute the counts on all trees through order 14 and reject mutated inequalities. Everything runs in under 35 minutes on one core of an Apple M5 Max (observed 16–26 minutes). Commands and expected output are in the archive's README.

**Scope and limits.** The reductions are proved on paper and were checked by AI referees; they have not been peer reviewed or formalized. Problem 6.4 is not answered in full.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [multipartite-path-minimum.zip](multipartite-path-minimum.zip) | 326,724 | `d6df3a8838b1ec8cde6118de8ddab54a` |
| [multipartite-path-minimum.pdf](multipartite-path-minimum.pdf) | 229,115 | `4e89f7a9fb5ed105c8dae3cc883af9cb` |

## How to cite

```bibtex
@misc{pullagurla_multipartite_path_minimum,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Among trees of the same order, paths minimize homomorphisms into complete multipartite graphs with at most four distinct part sizes},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25716452},
  url          = {https://doi.org/10.5281/zenodo.25716452}
}
```
