# Infinite average condition number of tensor rank decompositions: binary, three-way with a side at most three, and some large formats (partial results)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25593538.svg)](https://doi.org/10.5281/zenodo.25593538)

- **Read:** [tensor-decomposition-infinite-mean-condition.pdf](tensor-decomposition-infinite-mean-condition.pdf) · [web page](https://decomposition.ai/papers/tensor-decomposition-infinite-mean-condition/) · [Zenodo record](https://zenodo.org/records/25593538)
- **Cite:** [doi:10.5281/zenodo.25593538](https://doi.org/10.5281/zenodo.25593538) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank decomposition, canonical polyadic decomposition, condition number, average-case analysis, secant varieties, tangential variety, Segre variety, identifiability, computer-assisted proof

## Abstract

**Version 2.** This version keeps the content and numbering of version 1 (DOI 10.5281/zenodo.25571839) and adds two families of large formats, two sufficient criteria, a corollary of a nondefectivity theorem from an arXiv preprint, and three programs.

Beltrán, Breiding and Vannieuwenhoven conjectured that the expected condition number of the tensor rank decomposition problem is infinite for Gaussian identifiable tensors of every rank $r\ge2$ in every generically identifiable format (arXiv:1903.05527v2, Conjecture 1.8). We prove this, under the identifiability hypothesis on the format itself, for (i) every format with a side of length at least $r$, (ii) every binary format $2\times\cdots\times2$ of order $d\ge3$, (iii) every three-way format with a side of length two or three, and, new in version 2, (iv) every format of order $d\ge4$ whose smallest side $n\ge3$ satisfies $\lfloor nM/(n+b)\rfloor\ge8b^2$, where $M$ is the product of the other sides and $b$ the sum of their lengths minus one (for example every $3\times\cdots\times3$ of order $d\ge10$), and (v) every three-way format $n\times p\times q$ with $10^6\le p\le q\le n\le2p$, at every rank whose parameter count is below $npq$. A nondefectivity theorem for joins in a preprint of Taveira Blomenhofer and Casarotti (arXiv:2509.10443v1, Theorem 3.3), combined with our Theorem 1, already gives an infinite expected condition number in every format with $(2m+1)^2<n_1\cdots n_d$, where $m=\sum_k(n_k-1)$, at every rank except at most the $2m$ largest ones (Corollary 22). We missed this at first; a referee pointed it out. In such formats (i) is contained in Corollary 22, and the new content of (iv) and (v), of the binary orders $d\ge9$ in (ii), and of the criteria lies at those largest ranks. Version 2 also proves two sufficient criteria with coefficient slots; for $2\times N\times N\times N$ with $N=160$ the first covers every rank from $2$ to 16662, where the parameter count allows ranks up to 17102 and Corollary 22 reaches 16147. Theorem 1 can also give the conclusion for a single format and rank through one exact rank computation; this gives an infinite mean for $4\times4\times4$ tensors of rank five and $5\times5\times5$ tensors of rank six. We know of no generically identifiable format and rank where the dimension statement fails, but the conjecture for all formats, and the infinite families beyond those above (for example all cubic formats $n\times n\times n$ with $n<10^6$), remain open. Preprint, not peer reviewed.

**Background.** The conjecture was proved at rank two and, at higher ranks, under an additional identifiability hypothesis on the format with every side reduced by two (arXiv:1903.05527v2, Theorems 1.5 and 1.6). That hypothesis requires all sides to be at least three. For a side of length three it holds only up to rank three, and at the largest rank of every format of (v), and of the formats of (iv) that we checked, the reduced format has more parameters than its dimension. Corollary 22 is the special case of Theorem 3.3 of arXiv:2509.10443v1 for the join of the tangential variety with copies of the Segre variety, combined with Theorem 1. For tensors whose rank-one terms have independent Gaussian factor vectors, a different probability model, the expected condition number of $n_1\times n_2\times2$ tensors is infinite (arXiv:1801.01673v2, Corollary 1.1). Searches on 23 December 2026 and 24 December 2026 covered arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub, the Hexagon catalogue and the web. Some queries were rate limited or timed out and were rerun or searched by hand. There is no claim of priority.

**Method.** Theorem 1 shows that the mean is infinite whenever the join of the tangential variety of the Segre variety with $r-2$ copies of the Segre variety has dimension one less than the expected dimension of the $r$-th secant variety. The proof follows two rank-one terms that cancel, with condition number at least of order $t^{-2}$ along a family of positive volume. Ballico (arXiv:1708.01029v1, Theorem 1.3) proved this dimension statement for some formats with at least four factors at ranks below the square root of the number of entries. For the five families we prove it. For a long side we use general points and their derivatives. For binary formats we move dimensions between two coefficient slots with pairs of points, using a replacement argument after Taveira Blomenhofer and Casarotti (arXiv:2312.12335v2, Lemma 3.2), for orders $d\ge13$, and exact certificates for $3\le d\le12$. For three-way formats with a side three we reduce to interpolation by matrices of quadrics on a plane and use semistable bundles on a smooth plane cubic; 34 formats are handled by exact certificates. For family (iv) we distribute the terms over coefficient slots and balance the slots with pairs and triples of points; for family (v) we use two-dimensional coefficient blocks, groups of points with nearly equal coefficients that move dimensions from one block to the next, and an explicit count in matrix coordinates.

**Verification.** From the unpacked directory run `python3 binary_primal.py`, `binary_dual.py`, `three_primal.py`, `three_dual.py`, `cube_exact.py`, `cube_dual.py`, `arithmetic.py`, `stress.py`, `large_arith.py`, `slots_check.py` and `stress_large.py` in `verify/`, with assertions enabled; the slowest took about one minute on an Apple M5 Max. Each certificate is checked by two programs that use different code and different primes. The version 2 programs replay the integer allocations of the proofs of families (iv) and (v) on finite lists of formats and check finite steps and instances of the new arguments; they do not check the proofs. The stress files reject corrupted witnesses and mutated configurations and check the refusal to run under `python3 -O`.

**Scope and limits.** All results assume generic complex identifiability of the format at the given rank. The proofs are on paper, are not formalized and have not been peer reviewed. The arguments of version 1 were checked by AI referees; the arguments added in version 2 were checked by AI referees on earlier notes and by a fresh-context AI referee on this text, who found no mathematical error. The constants $10^6$ and $8b^2$ come from crude estimates. The conjecture remains open as a statement about all formats. Some certified instances are vacuous because the format is not generically identifiable at that rank (arXiv:1403.4157v1, Theorem 1.1). The code is MIT licensed and the text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [tensor-decomposition-infinite-mean-condition.zip](tensor-decomposition-infinite-mean-condition.zip) | 371,034 | `6869aebbd7658d2a2b5c09d648b823b1` |
| [tensor-decomposition-infinite-mean-condition.pdf](tensor-decomposition-infinite-mean-condition.pdf) | 280,671 | `97259eb0b4cb752bf4e513dac065052f` |

## How to cite

```bibtex
@misc{pullagurla_tensor_decomposition_infinite_mean_condition,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Infinite average condition number of tensor rank decompositions: binary, three-way with a side at most three, and some large formats (partial results)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25593538},
  url          = {https://doi.org/10.5281/zenodo.25593538}
}
```
