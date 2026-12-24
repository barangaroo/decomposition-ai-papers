# Exact ranks of direct sums of two counterexamples to Comon's conjecture

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25574273.svg)](https://doi.org/10.5281/zenodo.25574273)

- **Read:** [smaller-comon.pdf](smaller-comon.pdf) · [web page](https://decomposition.ai/papers/smaller-comon/) · [Zenodo record](https://zenodo.org/records/25574273)
- **Cite:** [doi:10.5281/zenodo.25574273](https://doi.org/10.5281/zenodo.25574273) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, symmetric rank, Comon's conjecture, cubic tensors, direct sums, prescribed spans, Lean 4

## Abstract

We determine both exact ranks of all direct sums formed from Lovitz's $27$-variable tensor and a $25$-variable tensor constructed here, over every field of characteristic different from two. The new tensor has ordinary rank $52$ and weighted symmetric rank $53$. For the direct sum of $r$ copies of it and $s$ copies of Lovitz's tensor, where $r,s$ are nonnegative integers with $r+s>0$, the ranks are $52r+55s$ and $53r+56s$. For each integer $c\ge0$, the minimum length of an irredundant weighted cube expression spanning a prescribed extension by $c$ dimensions is $53r+56s+3c$. We also prove that $25$ variables is the minimum within a specified two-grid model over algebraically closed fields of characteristic different from two and three. Preprint, not peer reviewed.

**Background.** Lovitz (arXiv:2609.28292v1) gave the $27$-variable example. Li (arXiv:2610.01660v1) computed ordinary rank for all its direct sums and symmetric rank through three copies over the reals and complexes. Shitov's earlier unreviewed account (doi:10.13140/RG.2.2.28780.94080, §5.9) reports a different nine-variable example with ordinary rank at most 17 and Waring rank 18, and a gap between $\lceil k/2\rceil$ and $3k$ on $k$ copies, over those fields; the proof in the companion collection (doi:10.13140/RG.2.2.23118.63048), as cited in that account, was unavailable to us. In order four, Li (arXiv:2611.13823v1) proved ranks $10k$ and $11k$ for $k$ copies of a real four-variable Hankel tensor. As reported by Lovitz, Shitov (doi:10.13140/RG.2.2.17574.13125) gave order-three examples over every infinite field of characteristic other than two and three; the fields covered here but not by that report are the finite fields and the fields of characteristic three. The example in Shitov's 2017 paper was shown to contain an error (doi:10.1137/23M1623781); only its method is used here. Earlier work on prescribed spans is in doi:10.5281/zenodo.24864802. The search for version 1 on 13 December 2026 covered arXiv, OpenAlex citers and later works, Zenodo, GitHub and the web; Shitov's account was found on 14 December, after version 1, through a MathOverflow answer pointing to ResearchGate. A recheck on 23 December 2026 (OpenAlex, zbMATH Open with its arXiv listings, TheoremSearch, Zenodo, GitHub, web; the arXiv interface was rate-limited) found nothing further. No priority is claimed.

**Changes in version 2.** Version 1 (doi:10.5281/zenodo.25157615) did not credit Shitov's report above, Li's order-four result or Shitov's 2024 preprint, and called the 2017 example "disputed" instead of citing its erratum. Its title and abstract put the 25-variable size first, which could be read as the smallest reported example and as a first report of a gap growing linearly in the number of copies. Version 2 changes the title to the direct-sum formulas, credits these works in the abstract, introduction and a comparison table, adds a figure of the construction, and updates the search statement. No theorem, proof or number changed. The programs and Lean files are byte-identical to version 1.

**Method.** We use Shitov's symmetric adjoin method and change the intersection of the two grids in Lovitz's construction. The proof groups the projected squares of arbitrary summands and bounds the overlaps between the spans of their square roots.

**Verification.** Run `python3 verify/check.py` and `python3 verify/stress.py` from the unpacked archive. Each took under two seconds on an Apple M5 Max. Lean 4.34.1 with the pinned mathlib revision checks two local exclusions. The statements are type-checked in Challenge.lean and use only propext, Classical.choice and Quot.sound. The archive gives exact replay commands.

**Scope and limits.** The minimum of $25$ applies within the specified two-grid family over algebraically closed fields of characteristic different from two and three. The rank and minimum theorems are proved on paper. The original code is MIT licensed. AI checks do not replace peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [smaller-comon.pdf](smaller-comon.pdf) | 173,339 | `3ba5e78a8012a6a7dc4c603ed308c4ec` |
| [smaller-comon.zip](smaller-comon.zip) | 228,065 | `0f39a62ca66a31616e7c177391fab74b` |

## How to cite

```bibtex
@misc{pullagurla_smaller_comon,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact ranks of direct sums of two counterexamples to Comon's conjecture},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25574273},
  url          = {https://doi.org/10.5281/zenodo.25574273}
}
```
