# Exact bilinear complexity of ℤ[ζ₁₂], 𝔽₂[x]/(x⁶ − 1) and (ℤ/4ℤ)[x]/(x⁶ ± 1)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24561113.svg)](https://doi.org/10.5281/zenodo.24561113)

- **Read:** [cyclotomic-x6-phi12-exact-ranks-paper.pdf](cyclotomic-x6-phi12-exact-ranks-paper.pdf) · [web page](https://decomposition.ai/papers/cyclotomic-x6-phi12-exact-ranks/) · [Zenodo record](https://zenodo.org/records/24561113)
- **Cite:** [doi:10.5281/zenodo.24561113](https://doi.org/10.5281/zenodo.24561113) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, polynomial multiplication, cyclotomic integers, cyclic convolution, rank over the integers, mod-4 lifting, Farkas duality, computer-assisted proof

## Abstract

We determine the exact bilinear complexity (tensor rank of multiplication) of several small rings.

- $R_{\mathbb{Z}}(\mathbb{Z}[\zeta_{12}])=R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^4-x^2+1))=R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4+x^2+1))=9$, while the rank over $\mathbb{F}_3$ is $8$ and the rank over $\mathbb{Q}$ is $6$.
- $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^6-1))=R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^6\pm 1))=12$. This settles the entry $[11,12]$ for the cyclic algebra $C_6$ over $\mathbb{F}_2$ in Wang, arXiv:2603.07280v11, Table 5.
- $R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^3+1))=5$.
- Upper bounds with explicit schemes: $R_{\mathbb{Z}}(\mathbb{Z}[x]/(x^6+1))\le 15$ and $R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^6+1))\le 14$.
- A mod-$4$ lifting obstruction, certified by Farkas dual vectors, for $400$ rank-$22$ schemes of $\mathbb{F}_2[x]/(x^8+1)$; this is a statement about those schemes, not a lower bound for $(\mathbb{Z}/4\mathbb{Z})[x]/(x^8+1)$.

The lower bound $9$ is a complete enumeration over $\mathbb{F}_2$. The value $12$ follows from the decomposition $\mathbb{F}_2[x]/(x^6-1)\cong\mathbb{F}_2[u]/(u^2)\oplus\mathbb{F}_2[x]/(x^4+x^2+1)$ and a substitution lemma, a special case of the direct sum theorem of Ja'Ja' and Takche.

Every claim is checked by two programs that share no code (C++20 and Python 3 standard library), with positive controls and tamper tests. The archive contains the paper, the programs, the schemes, reference logs and SHA-256 checksums; `sh verify/run_all.sh` reruns everything in about two minutes.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cyclotomic-x6-phi12-exact-ranks-paper.pdf](cyclotomic-x6-phi12-exact-ranks-paper.pdf) | 76,390 | `08730cfed39296b0419f94a823e49911` |
| [cyclotomic-x6-phi12-exact-ranks-certificates.zip](cyclotomic-x6-phi12-exact-ranks-certificates.zip) | 101,118 | `2cedfec2df420570fe755cbaab869adf` |

## How to cite

```bibtex
@misc{pullagurla_cyclotomic_x6_phi12_exact_ranks,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact bilinear complexity of ℤ[ζ₁₂], 𝔽₂[x]/(x⁶ − 1) and (ℤ/4ℤ)[x]/(x⁶ ± 1)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24561113},
  url          = {https://doi.org/10.5281/zenodo.24561113}
}
```
