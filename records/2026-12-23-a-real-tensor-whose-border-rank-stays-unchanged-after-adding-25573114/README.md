# A real tensor whose border rank stays unchanged after adding a rank-one summand

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573114.svg)](https://doi.org/10.5281/zenodo.25573114)

- **Read:** [real-rank-one-addition.pdf](real-rank-one-addition.pdf) · [web page](https://decomposition.ai/papers/real-rank-one-addition/) · [Zenodo record](https://zenodo.org/records/25573114)
- **Cite:** [doi:10.5281/zenodo.25573114](https://doi.org/10.5281/zenodo.25573114) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, tensor direct sum, rank-one summand, tensor decomposition, secant varieties, Hankel tensors, real border rank, polynomial interpolation

## Abstract

An integer tensor $T$ of format $20\times9\times9$ has rank and border rank $21$ over both the real and complex numbers. After adjoining an independent scalar summand, its border rank is still $21$. The construction works with any $21$ distinct positive real nodes. Two node sets yield equivalent tensors precisely when one is a positive multiple of the other. The direct sum of $k\ge 1$ members has rank $21k$ and border rank $20k+1$. Preprint, not peer reviewed.

**Background.** The question of a rank-one summand is attributed to Landsberg in arXiv:1902.06582v2, Problem 2. The complex case is included in Li's question about a Hankel summand in arXiv:2610.24982v1, Open Problem 11.1. An earlier complex construction by the author (doi:10.5281/zenodo.25544784) uses a character table and has ordinary rank $29$ and border rank $28$. The present construction uses real interpolation. Searches on 14 and 23 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex rate limited the initial citation searches. No priority is claimed.

**Method.** The proof identifies the rank-one points of a matrix space by a moment recurrence. Deleting a node constrains the possible limits of the remaining products. A rescaling argument treats direct sums with different node sets. Quadratic equations recover the node set up to scaling.

**Verification.** In the unpacked directory run `python3 verify/check.py` and `python3 verify/stress.py`. Each took about a second or less on an Apple M5 Max. They check all $2100$ entries of the interpolation limit at nodes 1 through $21$, compute the coefficient rank of the minor equations in two ways and test the multiplication constraints after each deletion over two finite fields.

**Scope and limits.** Border rank uses the usual topology. No minimum format is claimed. The general proofs are on paper, with auxiliary Python checks for the integer example. The code is original and MIT licensed. The work has received AI checks and has not been peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [real-rank-one-addition.zip](real-rank-one-addition.zip) | 172,880 | `26cd8ac8f67e84df2e099fd395299784` |
| [real-rank-one-addition.pdf](real-rank-one-addition.pdf) | 144,572 | `7ac858745922528a5bed3e128d44fc9c` |

## How to cite

```bibtex
@misc{pullagurla_real_rank_one_addition,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A real tensor whose border rank stays unchanged after adding a rank-one summand},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573114},
  url          = {https://doi.org/10.5281/zenodo.25573114}
}
```
