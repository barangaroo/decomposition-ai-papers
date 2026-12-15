# Chromatic numbers of ℝ¹¹, …, ℝ¹⁴ below 3ⁿ, and colorings of ℝ⁹ and ℝ¹⁰ avoiding an interval of distances

**DOI:** [10.5281/zenodo.24533701](https://doi.org/10.5281/zenodo.24533701)  
**Zenodo record:** https://zenodo.org/records/24533701  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-25  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [chi-rn-11-14-paper.pdf](chi-rn-11-14-paper.pdf) (96,614 bytes, md5 `3491f352c1daba5350a43a42208ce974`)
- [chi-rn-11-14-certificates.zip](chi-rn-11-14-certificates.zip) (287,806 bytes, md5 `54943de2862903eadf50b64cf211d9e5`)

## Description

We prove $\chi(\mathbb{R}^{11})\le 137781$, $\chi(\mathbb{R}^{12})\le 400221$, $\chi(\mathbb{R}^{13})\le 1240029$ and $\chi(\mathbb{R}^{14})\le 4251528$. The previous best bounds in these dimensions were $3^n$ (Arman, Bondarenko, Prymak and Radchenko); the improvements are $22.2\%$, $24.7\%$, $22.2\%$ and $11.1\%$.

We also give the first explicit bounds for colorings of $\mathbb{R}^9$ and $\mathbb{R}^{10}$ with no monochromatic distance in $[1,3/2]$ or $[1,2]$: $\chi(\mathbb{R}^9,[1,3/2])\le 82944$, $\chi(\mathbb{R}^9,[1,2])\le 393216$, $\chi(\mathbb{R}^{10},[1,3/2])\le 371293=13^5$ and $\chi(\mathbb{R}^{10},[1,2])\le 2818048$.

All colorings are lattice colorings by the cosets of a sublattice; the lattices are sheared fibrations of $E_8$ or of the Coxeter lattice $A_{11}^4$ over small base lattices. Every bound is a finite computation in exact rational arithmetic, checked by two independently written verifiers that use only the Python standard library. The covering radius of $A_{11}^4$ used in dimensions $13$ and $14$ is proved by an included Delaunay tiling certificate.

Files:

• chi-rn-11-14-paper.pdf — the paper (4 pages).

• chi-rn-11-14-certificates.zip — the eight coloring certificates, the $A_{11}^4$ Delaunay certificate, the verifiers (run sh verify/run_all.sh), their outputs, and the LaTeX source. See README.md.

The colorings were found by computer search with substantial AI assistance. Code in the zip is MIT-licensed.
