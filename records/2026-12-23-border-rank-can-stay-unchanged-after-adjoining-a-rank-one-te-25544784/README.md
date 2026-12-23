# Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544784.svg)](https://doi.org/10.5281/zenodo.25544784)

- **Read:** [rank-one-addition.pdf](rank-one-addition.pdf) · [web page](https://decomposition.ai/papers/rank-one-addition/) · [Zenodo record](https://zenodo.org/records/25544784)
- **Cite:** [doi:10.5281/zenodo.25544784](https://doi.org/10.5281/zenodo.25544784) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, tensor direct sum, rank-one summand, tensor decomposition, secant varieties, Hankel tensors, Fourier analysis, Lean 4

## Abstract

A zero-one tensor $T$ of format $27\times12\times12$ has complex border rank $28$, and its direct sum with a single rank-one tensor still has border rank $28$. More generally, for every nonzero complex three-tensor $S$, the border rank of $T\oplus S$ is strictly smaller than the sum of the two border ranks. The direct sum of $k\ge1$ copies of $T$ has border rank $27k+1$ and ordinary rank $29k$. Preprint, not peer reviewed.

**Background.** This gives negative answers to Landsberg's question in Buczyński, Postinghel and Rupniewski (arXiv:1902.06582v2, Problem 2) and to Li's question for an unrestricted partner of a Hankel tensor (arXiv:2610.24982v1, Open Problem 11.1). The earlier example of Schönhage (doi:10.1137/0210032), as described by Buczyński, Postinghel and Rupniewski, has summands of border ranks six and two with total border rank seven. Searches on 13–14 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex returned individual source records but rate limited the initial citation queries. There is no claim of priority.

**Method.** A Fourier sum on the cyclic group of order $28$ gives the upper bound. For the lower bound, the possible limiting rank-one matrices are classified. An approximation by $27$ products would restrict the characters to all but one point and force a rank-one matrix in a pencil containing none. For several copies a rescaling argument keeps track of the limiting points in the different blocks.

**Verification.** From the unpacked directory run `python3 verify/check.py` and `python3 verify/stress.py` with assertions enabled. Each took under one second on an Apple M5 Max. They check the Fourier identity, the exponent relations, supports and finite-field calculations. Lean 4.34.1 with the mathlib revision in the archive checks Theorem 1 and Corollary 2, including the complex lower bound, the scalar extension, the arbitrary-partner result and the limit. The statements in `lean/Challenge.lean` are type-checked against the proofs. From the built mathlib checkout run `lake env sh "$PACKAGE/lean/check.sh"` with the absolute unpacked path in `PACKAGE`. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Scope and limits.** The result concerns complex border rank. Real rank and minimality of the format are outside its scope. The exact formula for copies without a partner, the ordinary rank calculation and the single-matrix threshold are proved on paper. The Lean proof does not cover these extensions. The historical example is cited through the first reference. The original code and formal proofs are MIT licensed. The paper has undergone AI checks and has not been peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rank-one-addition.pdf](rank-one-addition.pdf) | 154,038 | `59206d2a96c88e7de06527f5a5915962` |
| [rank-one-addition.zip](rank-one-addition.zip) | 226,155 | `bb7e5e4c620fa52452827c348e94af9d` |

## How to cite

```bibtex
@misc{pullagurla_rank_one_addition,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544784},
  url          = {https://doi.org/10.5281/zenodo.25544784}
}
```
