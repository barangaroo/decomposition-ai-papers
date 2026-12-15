# Exact covering data for three Frank–Kasper point sets, and certificates for the initial steps of the lattice covering problem in dimension 7

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24611091.svg)](https://doi.org/10.5281/zenodo.24611091)

- **Read:** [foams-3d-and-covering-7d.pdf](foams-3d-and-covering-7d.pdf) · [web page](https://decomposition.ai/papers/foams-3d-and-covering-7d/) · [Zenodo record](https://zenodo.org/records/24611091)
- **Cite:** [doi:10.5281/zenodo.24611091](https://doi.org/10.5281/zenodo.24611091) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** sphere covering, lattice covering, packing-covering constant, Delaunay triangulation, Frank-Kasper phases, A15, secondary cone, exact certificates, computer-assisted proof, discrete geometry

## Abstract

This note records exact computations on sphere coverings. All certificates are checked in rational arithmetic by a Python program and a C++ port of it; these are not independent checks.

**Dimension 3 (negative results).** For the point sets of the Frank–Kasper structures A15 and C15 and one deformation of A15 (symmetry group $Pm\bar{3}$; not the Weaire–Phelan cell centres) we give the exact covering radius $\mu$, covering density $\Theta$ and packing–covering constant $\gamma=\mu/\rho$. With cubic lattice constant $1$: A15 has $\mu^2=\tfrac{25}{192}$, $\gamma^2=\tfrac{25}{12}$, $\Theta\approx 1.574479$; C15 has $\mu^2=\tfrac{97}{1536}$, $\gamma^2=\tfrac{97}{48}$, $\Theta\approx 1.595404$; the deformed set has $\gamma^2=\tfrac{157609}{69312}$, $\Theta\approx 1.588441$. All three are worse than the body-centred cubic lattice $\mathsf{A}_3^*$ ($\gamma^2=\tfrac53$, $\Theta\approx 1.463503$) in both quantities. For $\gamma$ this is a special case of a theorem of Böröczky (1986). We looked for the A15 and C15 values on 28 November 2026 (arXiv:2609.30513, arXiv:math/0403272, web searches) and did not find them; the search was not exhaustive and no priority is claimed. Three periodic sets of Ahrend and Dutour Sikirić (arXiv:2609.30513) in dimensions $5$ and $6$ are re-certified; the records are theirs.

**Dimension 7 (initial steps of Garber's method).** Garber (arXiv:2611.28562) proved that the Schürmann–Vallentin lattice $\mathsf{L}_6^{c}$ is the thinnest lattice covering of $\mathbb{R}^6$ and reported that the method did not go through for $\mathsf{L}_7^{c}$ ($\Theta\approx 2.900024$, the best known among lattices only; arXiv:2609.30513 has a non-lattice periodic set with $\Theta\approx 2.734541$). For $\mathsf{L}_7^{c}$ we give: (1) exact data of $Q_7^{c}$ ($\det=2\cdot 11^6$, $\mu^2=\tfrac{15}{2}$, $\Theta=225\sqrt{15}\,\pi^3/9317$) and a rational dual certificate, with weights $\tfrac{1}{960}$ and $\tfrac{1}{2880}$ on $2520$ Delaunay simplices, showing that $\det Q\le 2^8\cdot 11^6/15^7$ whenever these simplices have circumradius at most $1$, with equality only for $\tfrac{2}{15}Q_7^{c}$. This is not a new statement: it is Theorem 11.11 and Proposition 9.2 of Schürmann and Vallentin (arXiv:math/0403272); only the explicit rational weights are added. (2) The list of the $214$ possible types of pairs of adjacent unimodular Delaunay simplices under the hypotheses of the method ($1{,}467{,}159$ candidate edges). (3) Exact certificates that exclude $191$ of these types; $23$ are not excluded by the pair test. (4) An explicit set of $650$ simplices with six facet types that the determinant relaxation does not exclude; each is a Delaunay simplex of a rational form $Q_w$ with $\det Q_w\approx 2.674899>2^8\cdot 11^6/15^7\approx 2.654344$.

**What this paper does not show.** It does not show that $\mathsf{L}_7^{c}$ is the thinnest lattice covering of $\mathbb{R}^7$: missing are the exclusion of simplices of normalized volume $2$, the exclusion of $20$ additional facet types, and the final global step. The covering radius of $Q_w$ is not computed, so (4) says nothing about whether a thinner lattice covering exists. Items (2) and (3) concern unimodular simplices only and use our transfer of Garber's lemmas from dimension $6$ to $7$, which nobody else has reviewed. Item (2), the Delaunay property in (1) and (4), and one further property in (4) rest on a single-implementation script, which reproduces Garber's counts in dimension $6$ ($17822$ edges, $23$ types). Statements marked numerical in the paper are floating-point observations. The note has not been refereed.

**How to verify.** Run `./verify/run_verify.sh` in the archive (needs `python3` and a C++20 compiler). Expected last line: `== ALL CHECKS PASSED ==`. Runtime: 60 seconds on an Apple M5 Max laptop. The archive contains the paper, ten certificate files, the two verifiers, the supplementary script and the log of our run.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [foams-3d-and-covering-7d.pdf](foams-3d-and-covering-7d.pdf) | 136,785 | `9dca35f668e1e19c492b0ba8422fcfc6` |
| [foams-3d-and-covering-7d-v1.zip](foams-3d-and-covering-7d-v1.zip) | 271,597 | `df84073c24efb93ce791b01f35a8c032` |

## How to cite

```bibtex
@misc{pullagurla_foams_3d_and_covering_7d,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact covering data for three Frank–Kasper point sets, and certificates for the initial steps of the lattice covering problem in dimension 7},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24611091},
  url          = {https://doi.org/10.5281/zenodo.24611091}
}
```
