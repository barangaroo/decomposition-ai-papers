# Components and border ranks of the fourteenth cactus variety (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544782.svg)](https://doi.org/10.5281/zenodo.25544782)

- **Read:** [cactus-fourteen.pdf](cactus-fourteen.pdf) · [web page](https://decomposition.ai/papers/cactus-fourteen/) · [Zenodo record](https://zenodo.org/records/25544782)
- **Cite:** [doi:10.5281/zenodo.25544782](https://doi.org/10.5281/zenodo.25544782) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor border rank, cactus varieties, secant varieties, smoothability, Gorenstein algebras, Veronese embeddings, border apolarity

## Abstract

For a smooth complex projective variety the fourteenth cactus variety lies in the fifteenth secant variety. For the Veronese embedding of $\mathbb P^n$ the fourteenth cactus and secant varieties differ exactly in degree three with $n\ge8$ or in degrees at least 4 with $n\ge6$. In both ranges the cactus variety has two irreducible components. Ordinary and symmetric border rank both equal 15 everywhere on the difference in degrees at least 4, and at a general point of the second component for cubics. Preprint, not peer reviewed.

**Background.** Gałązka, Mańdziuk and Rupniewski (arXiv:2007.16203v3, Theorem 1.3) describe the components in degrees at least five for $n\ge6$. This paper also addresses the two questions in Remark 5.10 on the membership algorithm in degree five and on a separating equation in degree six. Searches on 13 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex supplied individual records but rate limited the initial citation queries. No priority is claimed.

**Method.** We construct smoothable covers, apply Jelisiejew's multiplication criterion and study limits of spaces of matrices. The nine-variable cubic calculation tests two orders of deformation. The equations of degree $414$ use Mańdziuk's double exterior product.

**Verification.** From the extracted directory run `python3 verify/check.py` and the seven other Python commands in the README. Each took under 30 seconds on an Apple M5 Max. The eight programs use Python 3.9 or later and two also require a GCC- or Clang-compatible C++17 compiler. Independent computations check ranks and determinants. In the nine-variable test, the first-order corrections vanish and the second-order systems are inconsistent.

**Scope and limits.** The cubic conclusion on ranks is generic on the second component. The finite calculations do not replace the general proofs on paper. The original code is MIT licensed. The AI checks are not peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cactus-fourteen.pdf](cactus-fourteen.pdf) | 227,182 | `f010aa888ea9d3636468cf1e63980e63` |
| [cactus-fourteen.zip](cactus-fourteen.zip) | 312,295 | `0532aee9a9aade9fd2c269d9c7a9e9de` |

## How to cite

```bibtex
@misc{pullagurla_cactus_fourteen,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Components and border ranks of the fourteenth cactus variety (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544782},
  url          = {https://doi.org/10.5281/zenodo.25544782}
}
```
