# New thinnest known lattice coverings in dimensions 8, 9, 10 and lattice packing–coverings in dimensions 7–10

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1.1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24527166.svg)](https://doi.org/10.5281/zenodo.24527166)

- **Read:** [lattice-coverings-7-10-paper.pdf](lattice-coverings-7-10-paper.pdf) · [web page](https://decomposition.ai/papers/lattice-coverings-7-10/) · [Zenodo record](https://zenodo.org/records/24527166)
- **Cite:** [doi:10.5281/zenodo.24527166](https://doi.org/10.5281/zenodo.24527166) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice covering, covering density, packing-covering constant, Delaunay subdivision, E8 lattice, computer-assisted proof

## Abstract

**v1.1:** corrects the first author of arXiv:2609.30513 in the references (S. Ahrend, not M. Ahrend). Results, certificates and verifiers are unchanged.

We give explicit lattices whose sphere-covering densities are $\Theta_8 \le 3.120678$, $\Theta_9 \le 4.076691$ and $\Theta_{10} \le 4.760449$, below the values $3.142202$, $4.268575$ and $5.154463$ of the least dense lattice coverings listed by Dutour Sikirić, Schürmann and Vallentin (Duke Math. J. 142 (2008)). We also give lattices with packing–covering constants $\gamma_7 \le 1.4949577$, $\gamma_8 \le 1.4140967$, $\gamma_9 \le \sqrt{7/3}$ and $\gamma_{10} \le \sqrt{12/5}$; the last two improve the values $1.5798227$ and $1.5634767$ of Li and Zong (arXiv:2609.22887), while the first two are small improvements (by about $2.5\cdot 10^{-5}$ and $3.4\cdot 10^{-5}$). All results are for lattices.

Each bound is proved by an exact Delaunay-subdivision certificate, checked in exact rational arithmetic by two independently written verifiers that use only the Python standard library.

Files:

• lattice-coverings-7-10-paper.pdf — the paper (3 pages).

• lattice-coverings-7-10-certificates-and-verifiers.zip — the certificates (data/), the independent verifier (verify/indep_delaunay_verify.py; run "python3 verify/indep_delaunay_verify.py data/*.json"), the verifiers from the search (verify/search_verifiers/), the outputs of both verifiers (logs/), and the LaTeX source.

The lattices were found by an AI-assisted computer search; correctness rests only on the certificates, which can be checked independently. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [lattice-coverings-7-10-paper.pdf](lattice-coverings-7-10-paper.pdf) | 89,771 | `f9157fd93cbc1177b05549772447891b` |
| [lattice-coverings-7-10-certificates-and-verifiers.zip](lattice-coverings-7-10-certificates-and-verifiers.zip) | 627,611 | `92a55120c526dd09f1deb4af095057b0` |

## How to cite

```bibtex
@misc{pullagurla_lattice_coverings_7_10,
  author       = {Pullagurla, Aditya Reddy},
  title        = {New thinnest known lattice coverings in dimensions 8, 9, 10 and lattice packing–coverings in dimensions 7–10},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.1},
  doi          = {10.5281/zenodo.24527166},
  url          = {https://doi.org/10.5281/zenodo.24527166}
}
```
