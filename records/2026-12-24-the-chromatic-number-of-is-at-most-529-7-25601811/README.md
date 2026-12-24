# The chromatic number of ℝ²⁸ is at most 529·7¹²

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25601811.svg)](https://doi.org/10.5281/zenodo.25601811)

- **Read:** [chromatic-r28-hurwitz-staggered.pdf](chromatic-r28-hurwitz-staggered.pdf) · [web page](https://decomposition.ai/papers/chromatic-r28-hurwitz-staggered/) · [Zenodo record](https://zenodo.org/records/25601811)
- **Cite:** [doi:10.5281/zenodo.25601811](https://doi.org/10.5281/zenodo.25601811) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, Hadwiger-Nelson problem, Leech lattice, Hurwitz quaternions, lattice colouring, Voronoi cell, Golay code, exact arithmetic

## Abstract

We prove that the chromatic number of 28-dimensional Euclidean space satisfies $\chi(\mathbb{R}^{28})\le 529\cdot 7^{12}=7{,}322{,}040{,}929{,}329$: there is a colouring with this many colours in which no two points at distance $1$, and indeed no two points at distance in $[1,\ell]$ for $\ell^2<15008/14997$, have the same colour. The strongest bounds we found were $560\cdot 7^{12}$ in an unreviewed Zenodo preprint of J. E. Cibanal (doi:10.5281/zenodo.24661958, 29 November 2026) and $3^{28}$ (Arman, Bondarenko, Prymak and Radchenko, doi:10.37236/11794). Preprint, not peer reviewed.

**Background.** Lattice colourings colour the Voronoi cells of a lattice by the cosets of a sublattice. Ivanov and Glushkova (arXiv:2609.20436) gave the exact width of the Leech colouring with $7^{12}$ colours and a product rule for orthogonal sums, obtaining $\chi(\mathbb{R}^{26})\le 19\cdot 7^{12}$. Cibanal relaxed the product rule by staggering: the Leech fibre over each cell of a low-dimensional base is shifted by a deep hole that depends on the parity of the base cell. With a sublattice of index $560$ of $A_4^*$ as base he obtained $560\cdot 7^{12}$ in dimension $28$. We found no bound below $560\cdot 7^{12}$ (arXiv, OpenAlex with citing works, a theorem-statement index, zbMATH Open, Zenodo, the Hexagon catalogue, GitHub and the web, searched 24 December 2026). This is not a claim of priority.

**Method.** We keep Cibanal's Leech fibre and use as base the Hurwitz quaternion order $L$ with the sublattice $qL$, $q=1+2i+3j+3k$, of norm $23$ and index $529$. The doubled Voronoi cell of $L$ lies in the $24$-cell $\{|y_i|\le1,\ \sum|y_i|\le2\}$. Projection on $(1,2,2,2)$ and right multiplication by the $24$ units show that every vector of $qL\setminus 2qL$ has squared distance at least $13$ from it. With the Leech gaps $28/3$ and $22-8\sqrt7$, the four inequalities of the criterion hold at the scales $(67/625,\,711/10000)$. The paper proves the criterion and the two Leech lemmas it uses, so the bound does not depend on the unreviewed preprint. Among sublattices $q'L$ the norm $23$ is the least that satisfies the criterion with these data.

**Verification.** Two independently written programs in exact integer and rational arithmetic (Python standard library) recheck every finite input. They cover the hexacode and the Golay code, the generators of the Leech lattice and the norm-$7$ similarity, the fifteen deep-hole coset weights, the index, vertices and distances of the Hurwitz block, and the four inequalities. Twelve mutations are rejected, and every program refuses `python -O`. A third program screens all Hurwitz integers of norm at most $23$.

**Scope and limits.** The bound uses two classical facts that the programs do not check: the construction of the Leech lattice from the Golay code and its covering radius $\sqrt2$ (Conway, Parker and Sloane, doi:10.1098/rspa.1982.0042). The construction and the criterion are Cibanal's; the new ingredient is the base. No optimality is claimed. Other base lattices, shifts or constructions may give smaller bounds. There has been no external peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chromatic-r28-hurwitz-staggered.zip](chromatic-r28-hurwitz-staggered.zip) | 135,927 | `a8153dfa76e99caad4ad3ebc29aafd4a` |
| [chromatic-r28-hurwitz-staggered.pdf](chromatic-r28-hurwitz-staggered.pdf) | 103,687 | `98c0ddf0913ff1af05fe73fc9fdc22ad` |

## How to cite

```bibtex
@misc{pullagurla_chromatic_r28_hurwitz_staggered,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The chromatic number of ℝ²⁸ is at most 529·7¹²},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25601811},
  url          = {https://doi.org/10.5281/zenodo.25601811}
}
```
