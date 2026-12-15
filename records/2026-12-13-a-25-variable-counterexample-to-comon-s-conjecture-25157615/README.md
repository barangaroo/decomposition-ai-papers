# A 25-variable counterexample to Comon's conjecture

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-13 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25157615.svg)](https://doi.org/10.5281/zenodo.25157615)

- **Read:** [smaller-comon.pdf](smaller-comon.pdf) · [web page](https://decomposition.ai/papers/smaller-comon/) · [Zenodo record](https://zenodo.org/records/25157615)
- **Cite:** [doi:10.5281/zenodo.25157615](https://doi.org/10.5281/zenodo.25157615) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, symmetric rank, Comon's conjecture, cubic tensors, direct sums, prescribed spans, Lean 4

## Abstract

A symmetric tensor in $25$ variables has ordinary rank $52$ and weighted symmetric rank $53$ over every field of characteristic different from two. For the direct sum of $r$ copies of this tensor and $s$ copies of Lovitz's $27$-variable tensor, where $r,s$ are nonnegative integers with $r+s>0$, the ranks are $52r+55s$ and $53r+56s$. For each integer $c\ge0$, the minimum length of an irredundant weighted cube expression spanning a prescribed extension by $c$ dimensions is $53r+56s+3c$. Preprint, not peer reviewed.

**Background.** Lovitz (arXiv:2609.28292v1) gave the $27$-variable example. Li (arXiv:2610.01660v1) computed ordinary rank for all its direct sums and symmetric rank through three copies over the reals and complexes. Earlier work on prescribed spans is in doi:10.5281/zenodo.24864802. Searches on 13 December 2026 included arXiv, OpenAlex citers and later works, Zenodo, GitHub and the web. No priority is claimed.

**Method.** We use Shitov's symmetric adjoin method and change the intersection of the two grids in Lovitz's construction. The proof groups the projected squares of arbitrary summands and bounds the overlaps between the spans of their square roots.

**Verification.** Run `python3 verify/check.py` and `python3 verify/stress.py` from the unpacked archive. Each took under two seconds on an Apple M5 Max. Lean 4.34.1 with the pinned mathlib revision checks two local exclusions. The statements are type-checked in Challenge.lean and use only propext, Classical.choice and Quot.sound. The archive gives exact replay commands.

**Scope and limits.** The minimum of $25$ applies within the specified two-grid family over algebraically closed fields of characteristic different from two and three. The rank and minimum theorems are proved on paper. The original code is MIT licensed. AI checks do not replace peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [smaller-comon.zip](smaller-comon.zip) | 189,432 | `30b4dc3087ac70e62481fc7eefaa96b0` |
| [smaller-comon.pdf](smaller-comon.pdf) | 149,856 | `7fe4870e23cf4c1b2f613dbf91422d83` |

## How to cite

```bibtex
@misc{pullagurla_smaller_comon,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A 25-variable counterexample to Comon's conjecture},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25157615},
  url          = {https://doi.org/10.5281/zenodo.25157615}
}
```
