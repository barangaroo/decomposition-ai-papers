# Exact polar-polytope verification of four lattice covering records in dimensions 8, 12, 14 and 15

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24561130.svg)](https://doi.org/10.5281/zenodo.24561130)

- **Read:** [polar-polytope-coverings-8d-12d-14d-15d-paper.pdf](polar-polytope-coverings-8d-12d-14d-15d-paper.pdf) · [web page](https://decomposition.ai/papers/polar-polytope-coverings-8d-12d-14d-15d/) · [Zenodo record](https://zenodo.org/records/24561130)
- **Cite:** [doi:10.5281/zenodo.24561130](https://doi.org/10.5281/zenodo.24561130) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice coverings, covering density, packing-covering constant, Delaunay polytopes, Voronoi cells, Coxeter-Todd lattice, Barnes-Wall lattice, k-fold coverings, exact rational arithmetic, computer-assisted proof

## Abstract

We certify four lattice covering and packing–covering values in exact rational arithmetic.

- Dimension $12$: a deformation $K_{12}(-1/2,5/6)$ of the Coxeter–Todd lattice has packing–covering constant $\gamma_{12}=\sqrt{53/20}\approx 1.627882$, below the value $\sqrt{8/3}\approx 1.632993$ of $K_{12}$.
- Dimension $14$: a deformation of $A_{14}^5$ with symmetry $S_{11}\times S_4$ has covering density $\Theta_{14}=8.775014$, below the value $8.825210$ of the lattice $\mathsf{L}_{14}^c$ of Dutour Sikirić, Schürmann and Vallentin.
- Dimension $15$: a projection of the Barnes–Wall lattice $BW_{16}$ along a minimal vector has $\gamma_{15}=\sqrt{37/12}\approx 1.755942$, below the value $\sqrt{23/7}\approx 1.812654$ of Anzin's lattice $A_{15}^8$.
- Dimension $8$, $3$-fold coverings: a compressed $E_8$ lattice has $3$-fold covering density $\Theta_8^{(3)}=7.983596$. We are not aware of published values for this problem; the value for $A_8^*$ is $12.1763$.

The Delaunay polytopes that occur are far from simplicial, so triangulation certificates become too large. The certificates here instead list facet orbits of each Delaunay polytope together with a recursive proof that the listed facets close the polar polytope. Each certificate is checked by two programs that share no code: Python 3 (standard library, `fractions.Fraction`) and C++20 with exact big-rational arithmetic. Controls and tampered certificates are included.

The archive contains the paper, the four certificates with exact rational Gram matrices, both verifiers, reference logs and SHA-256 checksums; `sh verify/run_all.sh` reruns everything in a few minutes. Earlier records in dimensions $7$–$13$ and $15$ are in doi:10.5281/zenodo.24527166 and doi:10.5281/zenodo.24534207.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [polar-polytope-coverings-8d-12d-14d-15d-paper.pdf](polar-polytope-coverings-8d-12d-14d-15d-paper.pdf) | 71,040 | `193ec28da9ea6ef871a6a10c598f9505` |
| [polar-polytope-coverings-8d-12d-14d-15d-certificates.zip](polar-polytope-coverings-8d-12d-14d-15d-certificates.zip) | 5,727,617 | `0a79fbb83e763eca10072e71170609ff` |

## How to cite

```bibtex
@misc{pullagurla_polar_polytope_coverings_8d_12d_14d_15d,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact polar-polytope verification of four lattice covering records in dimensions 8, 12, 14 and 15},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24561130},
  url          = {https://doi.org/10.5281/zenodo.24561130}
}
```
