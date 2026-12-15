# Thinner lattice coverings in dimensions 11, 12 and 15, and a lattice packing–covering constant in dimension 13

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24534207.svg)](https://doi.org/10.5281/zenodo.24534207)

- **Read:** [lattice-coverings-11-15-paper.pdf](lattice-coverings-11-15-paper.pdf) · [web page](https://decomposition.ai/papers/lattice-coverings-11-15/) · [Zenodo record](https://zenodo.org/records/24534207)
- **Cite:** [doi:10.5281/zenodo.24534207](https://doi.org/10.5281/zenodo.24534207) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice covering, covering density, packing-covering constant, Delaunay subdivision, computer-assisted proof

## Abstract

We give lattices in $\mathbb{R}^{11}$, $\mathbb{R}^{12}$ and $\mathbb{R}^{15}$ with covering densities $\Theta = 5.501484$, $6.463795$ and $10.911549$, below the values $5.505591$, $7.465518$ and $11.004951$ of the least dense lattice coverings listed by Dutour Sikirić, Schürmann and Vallentin; in dimension $12$ the improvement is $13.4\%$. We also give a lattice in $\mathbb{R}^{13}$ with packing–covering constant $\gamma = \sqrt{75/26} = 1.698416$, below the value $1.718249$ of the Coxeter lattice $\mathsf{A}_{13}^7$.

The lattices are explicit: $\Lambda_{12} = \mathsf{L}_{12,5}(79/100)$ and $\Lambda_{15} = \mathsf{L}_{15,7}(1/2)$, where $\mathsf{L}_{n,m}(c) = \mathbb{Z}^n + \mathbb{Z}\tfrac1m\mathbf{1}$ with Gram matrix $I + cJ$; $\Lambda_{11}$ is a glued $\mathbb{Z}^{10}\oplus\mathbb{Z}$ with an explicit quadratic form; and the $13$-dimensional lattice is a rescaled projection of $\mathsf{A}_{14}^5$. Each bound is proved by an exact Delaunay-subdivision certificate (orbits of Delaunay polytopes with certified neighbours across every facet, and empty circumspheres), checked in exact rational arithmetic by two independently written verifiers that use only the Python standard library.

Files:

• lattice-coverings-11-15-paper.pdf — the paper (3 pages).

• lattice-coverings-11-15-certificates.zip — the four certificates, the verifiers (run `sh verify/run_all.sh`), a check that each Gram matrix is the stated lattice, their outputs, and the LaTeX source. See README.md.

The lattices were found by computer search with substantial AI assistance. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [lattice-coverings-11-15-certificates.zip](lattice-coverings-11-15-certificates.zip) | 825,933 | `b78045178eaa89e9a265631c18a820a8` |
| [lattice-coverings-11-15-paper.pdf](lattice-coverings-11-15-paper.pdf) | 89,227 | `e817c752b2113ee5a1631176a3c384e1` |

## How to cite

```bibtex
@misc{pullagurla_lattice_coverings_11_15,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Thinner lattice coverings in dimensions 11, 12 and 15, and a lattice packing–covering constant in dimension 13},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24534207},
  url          = {https://doi.org/10.5281/zenodo.24534207}
}
```
