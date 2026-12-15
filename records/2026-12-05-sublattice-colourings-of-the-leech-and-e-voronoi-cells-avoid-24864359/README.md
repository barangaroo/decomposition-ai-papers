# Sublattice colourings of the Leech and E₈ Voronoi cells avoiding one distance need 7¹² and 7⁴ colours, and χ(ℝ²⁹) ≤ 3125·7¹²

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864359.svg)](https://doi.org/10.5281/zenodo.24864359)

- **Read:** [leech-e8-cell-colourings.pdf](leech-e8-cell-colourings.pdf) · [web page](https://decomposition.ai/papers/leech-e8-cell-colourings/) · [Zenodo record](https://zenodo.org/records/24864359)
- **Cite:** [doi:10.5281/zenodo.24864359](https://doi.org/10.5281/zenodo.24864359) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, Leech lattice, E8 lattice, Voronoi cell, sublattice colouring, sphere packing, exact arithmetic

## Abstract

Colour the open Voronoi cells of a lattice $\Lambda$ by the cosets of a full-rank sublattice $\Gamma$. We prove that if such a colouring of the Leech lattice $\Lambda_{24}$ avoids some positive distance, chosen freely, then $[\Lambda:\Gamma]\ge 7^{12}=13{,}841{,}287{,}201$; for $E_8$ the bound is $7^4=2401$. Both bounds are attained by the Eisenstein sublattices of Arman, Bondarenko, Prymak and Radchenko. When the excluded distance is the cell diameter $2R$, the Leech bound also holds for arbitrary assignments of finitely many colours to cells. With exactly $7^{n/2}$ colours no colouring of the open cells avoids an interval $[2R,d]$ with $d > 2R\sqrt{7/6}$, and for every coset colouring of index $7^{n/2}$ that avoids a distance the avoided set is exactly $[2R,g]$ with $g\le 2R\sqrt{7/6}$. As an application of the product rule of Ivanov and Glushkova we record $\chi(\mathbb{R}^{29})\le 3125\cdot 7^{12}=43{,}254{,}022{,}503{,}125$. The proofs are on paper; the finite inequalities are rechecked by exact scripts. Preprint, not peer reviewed.

**Background.** Arman, Bondarenko, Prymak and Radchenko (doi:10.37236/11794; arXiv:2112.13438v2, Open questions 8 and 9) ask for lower bounds on sublattice colourings and whether the excluded distance $2R$ is the best choice. Ivanov and Glushkova (arXiv:2609.20436v1) prove that a sublattice of $E_8$ of width greater than $1$ has index at least $2401$ (Thm. 5.4), note the Leech lower bound $5{,}688{,}009{,}064$, give the exact width $\sqrt{7/6}$ of the Eisenstein colourings (Cor. 4.5) and a product rule (Prop. 4.6). An earlier record of the author (doi:10.5281/zenodo.24561586) proves the $E_8$ case of the arbitrary-assignment bound. For $\mathbb{R}^{29}$ the bounds we found are $3^{29}=68{,}630{,}377{,}364{,}883$ (Arman et al.) and $4220\cdot 7^{12}$ in an unreviewed preprint of Cibanal (doi:10.5281/zenodo.24661958). We found no earlier statement of these results (arXiv, Zenodo, web, Semantic Scholar and OpenAlex citations of the two key papers, searched 4 to 5 December 2026); this is not a claim of priority.

**Method.** If a sublattice contains a vector $v$ and the Voronoi cell contains a point $y$ with $v\cdot y\ge |v|^2/4$ (with a tangent perturbation in the equality case) and $|v-2y|$ is less than $2R$, then the distance intervals of the cells at $0,v,2v,\dots$ overlap and cover every positive distance. Explicit points $y$ exist for every Leech vector of squared length at most $26$ and every $E_8$ vector of squared length at most $12$; so an admissible sublattice has minimum $7\lambda^2$ and the sphere-packing theorems of Viazovska and of Cohn, Kumar, Miller, Radchenko and Viazovska give the index bound, through the packing lower bound for Voronoi-cell colourings of Dutour Sikirić, Madore, Moustrou and Vallentin (arXiv:1907.09751v2, Theorem 4.1), which they apply to $E_8$ and the Leech lattice. The interval statements use explicit points for the shell $7\lambda^2$ and the uniqueness of the optimal periodic packings. The $\mathbb{R}^{29}$ bound multiplies the Leech block by the block $5B_5$ of index $3125$ and width at least $8/3$.

**Verification.** `python3 verify/run_all.py` (Python 3 standard library, integer and rational arithmetic only, about 4 minutes on one laptop core) runs four scripts: the Gram-data check written with the proof; a separately written check over all admissible integer Gram matrices; an explicit check of the $E_8$ statements on all $199{,}920$ nonzero vectors of squared length at most $14$; and an exact check of the five-dimensional block. Each prints its verdicts only after assertions and includes a mutation test. The scripts do not check the continuum arguments, the sphere-packing theorems, or the cited width of the Eisenstein colourings.

**Scope and limits.** The coset results concern these two fixed lattices; the arbitrary-assignment results require the excluded distances to include $2R$. Nothing is claimed about colourings that split cells, other lattices, or $\chi(\mathbb{R}^8)$ and $\chi(\mathbb{R}^{24})$. The width $\sqrt{7/6}$ of the Eisenstein colourings is taken from Ivanov and Glushkova; the covering radii from Conway, Parker and Sloane (doi:10.1098/rspa.1982.0042) and Ivanov and Glushkova. The proofs have had an independent reading but no external peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [leech-e8-cell-colourings.pdf](leech-e8-cell-colourings.pdf) | 122,407 | `f183a50c9512cd021135c3235fd7ec34` |
| [leech-e8-cell-colourings.zip](leech-e8-cell-colourings.zip) | 143,761 | `ca921ea3e729f431ec0077b2ac9d0e79` |

## How to cite

```bibtex
@misc{pullagurla_leech_e8_cell_colourings,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Sublattice colourings of the Leech and E₈ Voronoi cells avoiding one distance need 7¹² and 7⁴ colours, and χ(ℝ²⁹) ≤ 3125·7¹²},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864359},
  url          = {https://doi.org/10.5281/zenodo.24864359}
}
```
