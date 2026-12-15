# Real tensor rank of SO(3) Clebsch–Gordan tensors

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1.2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24629394.svg)](https://doi.org/10.5281/zenodo.24629394)

- **Read:** [so3-cg-real-rank-v1.2-paper.pdf](so3-cg-real-rank-v1.2-paper.pdf) · [web page](https://decomposition.ai/papers/so3-cg-real-rank/) · [Zenodo record](https://zenodo.org/records/24629394)
- **Cite:** [doi:10.5281/zenodo.24629394](https://doi.org/10.5281/zenodo.24629394) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · SO(3) Kernels
- **Keywords:** tensor rank, Clebsch–Gordan coefficients, real rank, equivariant neural networks, spherical harmonics, computer-assisted proof

## Abstract

**Version 1.2** corrects version 1.1; no theorem changed. (1) The lower bound $\underline{R}_{\mathbb{C}}(C^{(1,\ell\to\ell)})\ge 3\ell+2$ is Strassen's theorem on $3$-slice tensors (Strassen 1983; see Ottaviani, arXiv:math/0702151, Theorem 3.2 and Remark 3.3), which version 1.1 did not credit; it also gives equality, $\underline{R}_{\mathbb{C}}=3\ell+2$ for every $\ell$. (2) Version 1.1 said the table gives upper bounds for $30$ channels; it covers $27$ distinct channels with $\ell_1,\ell_2\le 4$ (three rows are permutations of others, and $(3,4\to6)$, $(4,4\to5)$, $(4,4\to7)$ are not covered). (3) The real-versus-complex effect is now presented as an instance of the classical fact that rank can grow over a field with too few interpolation points. (4) Two proof steps are written out, the computer-dependent step of Proposition 4 is labelled, the description of the Krawczyk certificates is corrected, and `v8_spin_l5_l6.py` no longer needs SciPy. The changes follow a review by two AI agents (a prior-work search and an adversarial referee), not a human referee.

The Clebsch–Gordan tensor $C^{(\ell_1,\ell_2\to\ell_3)}$ is the $SO(3)$-equivariant bilinear map $V_{\ell_1}\times V_{\ell_2}\to V_{\ell_3}$ between real irreducible representations. For the stretched channels $\ell_3=\ell_1+\ell_2=d$ its complex rank is $2d+1$, but its real border rank is at least $2d+2$, its real rank at least $2d+3$ when $d\ge 3$, and at least $2d+4$ when $\ell_1,\ell_2\ge 2$. This determines the real ranks $6$, $9$ and $12$ of the channels $(1,1\to 2)$, $(1,2\to 3)$ and $(2,2\to 4)$. The cause is that the conic $x^2+y^2+z^2=0$ has no real points.

The channel $(1,\ell\to\ell)$ has real and complex rank exactly $3\ell+2$ ($8, 11, 14, 17, 20$) for $\ell=2,\dots,6$ (computer-assisted for $\ell\ge3$); $C^{(3,3\to 5)}$ has real border rank at least $14$; $C^{(2,2\to 2)}$ has complex rank $8$; and we give certified real rank upper bounds for $27$ distinct channels with $\ell_1,\ell_2\le 4$ (exact rational decompositions or Krawczyk interval certificates).

Files: `so3-cg-real-rank-v1.2-paper.pdf` (the paper, 5 pages); `so3-cg-real-rank-v1.2-certificates.zip` (tensors, decompositions, certificates, independently written checkers, their outputs, LaTeX source; see README.md). The exact checks need only the Python standard library; `v8` needs NumPy; the e3nn checks need NumPy, PyTorch and e3nn.

What this does not show: the exact spin-channel ranks are proved only for $\ell\le6$; most table entries are upper bounds only; for $\ell=3,4$ the certificates use floating-point error bounds rather than exact arithmetic. The searches and code were produced with substantial AI assistance; correctness rests on the arguments in the paper and the checks. Code in the zip is MIT-licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [so3-cg-real-rank-v1.2-certificates.zip](so3-cg-real-rank-v1.2-certificates.zip) | 301,200 | `46a5f5b2f1a9929ca51fedcef90354cc` |
| [so3-cg-real-rank-v1.2-paper.pdf](so3-cg-real-rank-v1.2-paper.pdf) | 123,239 | `381546e9dff27a1bb35d16faedb5c1be` |

## How to cite

```bibtex
@misc{pullagurla_so3_cg_real_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Real tensor rank of SO(3) Clebsch–Gordan tensors},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.2},
  doi          = {10.5281/zenodo.24629394},
  url          = {https://doi.org/10.5281/zenodo.24629394}
}
```
