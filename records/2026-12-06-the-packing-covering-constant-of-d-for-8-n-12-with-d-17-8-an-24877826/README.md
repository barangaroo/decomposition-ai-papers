# The packing–covering constant of D⁺ₙ for 8 ≤ n ≤ 12, with γ(D⁺₉) = √(17/8), and whole-cell colourings of E₈ need at least 2401 colours

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877826.svg)](https://doi.org/10.5281/zenodo.24877826)

- **Read:** [exact-dn-plus-and-e8-barriers-v2-paper.pdf](exact-dn-plus-and-e8-barriers-v2-paper.pdf) · [web page](https://decomposition.ai/papers/exact-dn-plus-and-e8-barriers/) · [Zenodo record](https://zenodo.org/records/24877826)
- **Cite:** [doi:10.5281/zenodo.24877826](https://doi.org/10.5281/zenodo.24877826) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** packing-covering constant, covering radius, periodic point sets, D_n^+, E8 lattice, Voronoi cells, chromatic number of Euclidean space, sphere packing, computer-assisted proof

## Abstract

For the two-coset periodic set $D_n^+=D_n\cup(D_n+(\tfrac12)^n)$ we determine the covering radius exactly for $8\le n\le 12$: its square is $n/8$ for even $n$ and $(2n-1)/16$ for odd $n$. With minimal distance $\sqrt2$, the packing–covering constant (covering radius divided by packing radius) is $\gamma(D_n^+)^2=n/4$ for even $n$ and $(2n-1)/8$ for odd $n$. In particular $\gamma(D_9^+)=\sqrt{17/8}\approx 1.4577380$, smaller than the best values for $9$-dimensional lattices that we know: $1.57982271$ (Li and Zong, arXiv:2609.22887v1, Theorem 1) and $\sqrt{7/3}\approx 1.5275252$ (our record doi:10.5281/zenodo.24527166, not peer reviewed). For $n=10$ and $12$ the exact values exceed the best lattice values we know, so $D_n^+$ gives no improvement there; for $n=11$ the same holds if the value $\sqrt{19/8}$ for Anzin's lattice $A_{11}^4$, which we have not rechecked, is correct. Second (proof unchanged from version 1): any colouring of $\mathbb{R}^8$ with no monochromatic pair at distance $2$ that is constant on each open Voronoi cell of $E_8$ (cell diameter $2$) uses at least $2401=7^4$ colours. For colourings by the cosets of a sublattice of $E_8$ this bound, with equality for the sublattice $(3+\omega)E_8$, is Theorem 5.4 of Ivanov and Glushkova (arXiv:2609.20436v1); our only addition is that the bound holds for all whole-cell colourings, periodic or not, so, with a boundary rule given in the paper (each point takes the colour of its lexicographically least nearest point of $E_8$, and Ivanov–Glushkova's Theorem 4.4 separates distinct cells of the same colour by $\sqrt{14/3}>2$), the minimum over all of them is exactly $2401$. Computer-assisted; preprint, not peer reviewed.

**Background.** Ahrend and Dutour Sikirić (arXiv:2609.30513) found periodic sets in the Cohn–Kumar–Schürmann family $D_n^+(\alpha)$ and its generalisations with packing–covering constants below the best lattice values in dimensions $5$, $6$ and $7$, and asked whether similar constructions help in higher dimensions. Version 1 of this record proved only the lower bounds for $\gamma(D_n^+)$. On 5 December 2026 we searched Zenodo, the web (including arXiv listings) and Semantic Scholar for works citing arXiv:2609.30513 and arXiv:2609.22887 (the OpenAlex and arXiv search interfaces were rate-limited that day) and found no statement of $\mu(D_9^+)^2=17/16$ or of the comparison above. We could not consult Conway and Sloane's *Sphere Packings, Lattices and Groups*, which treats $D_n^+$, and cannot exclude that the covering radius is recorded there; for even $n$, where $D_n^+$ is a lattice, the values are probably classical. This is not a claim of priority.

**Method.** The lower bound comes from the explicit points $((\tfrac12)^m,0^m)$ and $(\tfrac14,(\tfrac12)^m,0^m)$. For the upper bound, a parity estimate bounds the squared distance to each coset of $D_n$ by a convex quadratic in the coordinate distances to $\mathbb{Z}$; on a simplex of sorted coordinates the difference of the two quadratics is linear, so the maximum of their minimum is attained at one of finitely many explicit vertices. For $n=9$ the vertex values are given in closed form and the proof can be checked by hand. The colouring bound uses the same forbidden-shell argument as Ivanov and Glushkova, with Viazovska's theorem on sphere packing in dimension $8$ in place of Hermite's constant.

**Verification.** `sh verify/run_all.sh` runs six programs (Python 3 standard library and C++20, exact rational and integer arithmetic; every verdict follows an assertion, and for the final colour-count line of the two $E_8$ programs only the arithmetic is asserted); about 18 s on an Apple M5 Max including compilation. Two new programs that share no code check the vertex step for $n=8,\dots,12$, one listing the vertices from the vertices of the simplex and the other by solving every subsystem of the defining inequalities; both find the same vertex counts ($21, 30, 31, 42, 43$, asserted) and the maxima $n/8$ or $(2n-1)/16$. The four version 1 programs (output labels reworded, computations unchanged) recheck the lower bounds and all $117{,}360\times 240$ root inner products of the colouring proof. Mutation tests (a lowered target value; a weakened vertex enumeration) make the new programs fail. The programs do not check the parity estimate, the convexity step or the use of Viazovska's theorem; these are proved in the paper.

**Scope and limits.** Theorem 1 covers $8\le n\le 12$ only; for $n\ne 9$ the vertex evaluation is computer-assisted. The comparison for $n=9$ is with lattices; $D_9^+$ is not a better covering (covering density $4.3330917$ against $4.076691$ for the lattice of doi:10.5281/zenodo.24527166), and we make no optimality claim for it. We did not read Conway and Sloane, Cohn–Kumar–Schürmann, Agrell–Eriksson or Anzin's paper on $A_{11}^4$; statements about the middle two are as reported in arXiv:2609.30513, and the conclusion for $n=11$ is conditional on the value for $A_{11}^4$. The colouring bound says nothing about colourings that split cells or use another lattice. Lattice values from our own Zenodo records (doi:10.5281/zenodo.24527166, doi:10.5281/zenodo.24561130) are not peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [exact-dn-plus-and-e8-barriers-v2-paper.pdf](exact-dn-plus-and-e8-barriers-v2-paper.pdf) | 111,961 | `31cf26f6df4645bb163eadfdddb4e6da` |
| [exact-dn-plus-and-e8-barriers-v2-certificates.zip](exact-dn-plus-and-e8-barriers-v2-certificates.zip) | 143,390 | `6c42e52f300673f7e0c24bdb794ddf6c` |

## How to cite

```bibtex
@misc{pullagurla_exact_dn_plus_and_e8_barriers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The packing–covering constant of D⁺ₙ for 8 ≤ n ≤ 12, with γ(D⁺₉) = √(17/8), and whole-cell colourings of E₈ need at least 2401 colours},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24877826},
  url          = {https://doi.org/10.5281/zenodo.24877826}
}
```
