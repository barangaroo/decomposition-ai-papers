# Chromatic numbers of ℝ¹¹, …, ℝ¹⁴ below 3ⁿ, and colorings of ℝ⁹ and ℝ¹⁰ avoiding an interval of distances

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24533701.svg)](https://doi.org/10.5281/zenodo.24533701)

- **Read:** [chi-rn-11-14-paper.pdf](chi-rn-11-14-paper.pdf) · [web page](https://decomposition.ai/papers/chi-rn-11-14/) · [Zenodo record](https://zenodo.org/records/24533701)
- **Cite:** [doi:10.5281/zenodo.24533701](https://doi.org/10.5281/zenodo.24533701) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, Hadwiger-Nelson problem, lattice colorings, forbidden distances, computer-assisted proof

## Abstract

We prove $\chi(\mathbb{R}^{11})\le 137781$, $\chi(\mathbb{R}^{12})\le 400221$, $\chi(\mathbb{R}^{13})\le 1240029$ and $\chi(\mathbb{R}^{14})\le 4251528$. The previous best bounds in these dimensions were $3^n$ (Arman, Bondarenko, Prymak and Radchenko); the improvements are $22.2\%$, $24.7\%$, $22.2\%$ and $11.1\%$.

We also give the first explicit bounds for colorings of $\mathbb{R}^9$ and $\mathbb{R}^{10}$ with no monochromatic distance in $[1,3/2]$ or $[1,2]$: $\chi(\mathbb{R}^9,[1,3/2])\le 82944$, $\chi(\mathbb{R}^9,[1,2])\le 393216$, $\chi(\mathbb{R}^{10},[1,3/2])\le 371293=13^5$ and $\chi(\mathbb{R}^{10},[1,2])\le 2818048$.

All colorings are lattice colorings by the cosets of a sublattice; the lattices are sheared fibrations of $E_8$ or of the Coxeter lattice $A_{11}^4$ over small base lattices. Every bound is a finite computation in exact rational arithmetic, checked by two independently written verifiers that use only the Python standard library. The covering radius of $A_{11}^4$ used in dimensions $13$ and $14$ is proved by an included Delaunay tiling certificate.

Files:

• chi-rn-11-14-paper.pdf — the paper (4 pages).

• chi-rn-11-14-certificates.zip — the eight coloring certificates, the $A_{11}^4$ Delaunay certificate, the verifiers (run `sh verify/run_all.sh`), their outputs, and the LaTeX source. See README.md.

The colorings were found by computer search with substantial AI assistance. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-rn-11-14-paper.pdf](chi-rn-11-14-paper.pdf) | 96,614 | `3491f352c1daba5350a43a42208ce974` |
| [chi-rn-11-14-certificates.zip](chi-rn-11-14-certificates.zip) | 287,806 | `54943de2862903eadf50b64cf211d9e5` |

## How to cite

```bibtex
@misc{pullagurla_chi_rn_11_14,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Chromatic numbers of ℝ¹¹, …, ℝ¹⁴ below 3ⁿ, and colorings of ℝ⁹ and ℝ¹⁰ avoiding an interval of distances},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24533701},
  url          = {https://doi.org/10.5281/zenodo.24533701}
}
```
