# Infinite average condition number of tensor rank decomposition for binary tensors and three-way tensors with a side at most three (partial results)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571839.svg)](https://doi.org/10.5281/zenodo.25571839)

- **Read:** [tensor-decomposition-infinite-mean-condition.pdf](tensor-decomposition-infinite-mean-condition.pdf) · [web page](https://decomposition.ai/papers/tensor-decomposition-infinite-mean-condition/) · [Zenodo record](https://zenodo.org/records/25571839)
- **Cite:** [doi:10.5281/zenodo.25571839](https://doi.org/10.5281/zenodo.25571839) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank decomposition, canonical polyadic decomposition, condition number, average-case analysis, secant varieties, tangential variety, Segre variety, identifiability, computer-assisted proof

## Abstract

Beltrán, Breiding and Vannieuwenhoven conjectured that the expected condition number of the tensor rank decomposition problem is infinite for Gaussian identifiable tensors of every rank $r\ge2$ in every generically identifiable format (arXiv:1903.05527v2, Conjecture 1.8). We prove this, under the identifiability hypothesis on the format itself, for (i) every format with a side of length at least $r$, (ii) every binary format $2\times\cdots\times2$ of order $d\ge3$, and (iii) every three-way format with a side of length two or three. Theorem 1 can also give the conclusion for a single format and rank through one exact rank computation; this gives an infinite mean for $4\times4\times4$ tensors of rank five and $5\times5\times5$ tensors of rank six. We know of no generically identifiable format and rank where the dimension statement fails, but the conjecture for all formats, and the infinite families beyond those above (for example all cubic formats $n\times n\times n$), remain open. Preprint, not peer reviewed.

**Background.** The conjecture was proved at rank two and, at higher ranks, under an additional identifiability hypothesis on the format with every side reduced by two (arXiv:1903.05527v2, Theorems 1.5 and 1.6). That hypothesis requires all sides to be at least three. For a side of length three it holds only up to rank three. For tensors whose rank-one terms have independent Gaussian factor vectors, a different probability model, the expected condition number of $n_1\times n_2\times2$ tensors is infinite (arXiv:1801.01673v2, Corollary 1.1). Searches on 23 December 2026 covered arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub and the web. Several arXiv and zbMATH queries and the automatic citation queries were rate limited or failed; the works citing the 2023 journal paper were listed separately. There is no claim of priority.

**Method.** Theorem 1 shows that the mean is infinite whenever the join of the tangential variety of the Segre variety with $r-2$ copies of the Segre variety has dimension one less than the expected dimension of the $r$-th secant variety. The proof follows two rank-one terms that cancel, with condition number at least of order $t^{-2}$ along a family of positive volume. Ballico (arXiv:1708.01029v1, Theorem 1.3) proved this dimension statement for some formats with at least four factors. For the three families we prove it. For a long side we use general points and their derivatives. For binary formats we move dimensions between two coefficient slots with pairs of points, using a replacement argument after Taveira Blomenhofer and Casarotti (arXiv:2312.12335v2, Lemma 3.2), for orders $d\ge13$, and exact certificates for $3\le d\le12$. For three-way formats we reduce to interpolation by matrices of quadrics on a plane. In the harder range we restrict to a smooth plane cubic and use semistable bundles; 34 formats are handled by exact certificates. Exact certificates also give $4\times4\times4$ at rank five and $5\times5\times5$ at rank six.

**Verification.** From the unpacked directory run `python3 binary_primal.py`, `binary_dual.py`, `three_primal.py`, `three_dual.py`, `cube_exact.py`, `cube_dual.py`, `arithmetic.py` and `stress.py` in `verify/`, with assertions enabled; the slowest took about one minute on an Apple M5 Max. Each certificate is checked by two programs that use different code and different primes. The stress file rejects corrupted witnesses and checks the refusal to run under `python3 -O`.

**Scope and limits.** All results assume generic complex identifiability of the format at the given rank. The proofs of Theorems 1 to 4 are on paper. They were checked by AI referees, are not formalized and have not been peer reviewed. The most intricate step is a dimension count on a plane cubic (Proposition 13). The conjecture remains open as a statement about all formats; single formats beyond those listed were not computed. Some certified instances are vacuous because the format is not generically identifiable at that rank (arXiv:1403.4157v1, Theorem 1.1). The code is MIT licensed and the text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [tensor-decomposition-infinite-mean-condition.pdf](tensor-decomposition-infinite-mean-condition.pdf) | 201,010 | `db0ca8465e82b08c3eee59f3f4a14349` |
| [tensor-decomposition-infinite-mean-condition.zip](tensor-decomposition-infinite-mean-condition.zip) | 258,801 | `1b517be2a2e232b31b0b2d4a3364c714` |

## How to cite

```bibtex
@misc{pullagurla_tensor_decomposition_infinite_mean_condition,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Infinite average condition number of tensor rank decomposition for binary tensors and three-way tensors with a side at most three (partial results)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25571839},
  url          = {https://doi.org/10.5281/zenodo.25571839}
}
```
