# A symmetric trilinear form with border rank 91 and symmetric border rank 92

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25287230.svg)](https://doi.org/10.5281/zenodo.25287230)

- **Read:** [gap.pdf](gap.pdf) · [web page](https://decomposition.ai/papers/symmetric-border-rank-91-92/) · [Zenodo record](https://zenodo.org/records/25287230)
- **Cite:** [doi:10.5281/zenodo.25287230](https://doi.org/10.5281/zenodo.25287230) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, symmetric border rank, Comon's conjecture, cubic forms, tensor decomposition, apolarity, smoothable rank

## Abstract

We give a computer-assisted argument for a counterexample to border Comon's conjecture. The same rational cubic in 90 variables has ordinary border rank 91 and symmetric border rank 92 over both the complex and real numbers. Adding independent cubes gives full unfolding rank $n$ and border ranks $n+1$ and $n+2$ for every $n\ge90$. The construction also gives infinitely many inequivalent examples. Preprint, not peer reviewed.

**Background.** Oeding records the question in arXiv:0810.3940v1, Section 2. Friedland's Conjecture 8.2 in arXiv:1505.00860v4 includes two further hypotheses, both met by the example. At minimal border rank the two ranks agree for cubic tensors with an invertible polar. Mańdziuk and Ventura study minimal border rank in arXiv:2411.05721v2. Pullagurla gives an equality criterion one above the unfolding bound in DOI 10.5281/zenodo.24864382. Searches on 16 December 2026 included arXiv, GitHub, Zenodo, the web and Semantic Scholar lists of papers citing the sources. OpenAlex searches were rate limited. We make no claim of priority.

**Method.** We change one factor in a sum of weighted products while preserving the mixed lower moments. To exclude a symmetric approximation of the same length, we specialize the limiting moment equations to characteristic 1009. A rational function counts the points needed when two groups separate.

**Verification.** Extract the archive and run `python3 check.py` and `python3 stress.py` in the `verify` directory. On an Apple M5 Max each calculation took about two minutes with Python 3.12.13, NumPy 2.5.5 and python-flint 0.9.0. The two implementations check the rational input and finite calculations. The second also tests 21 deliberate corruptions.

**Scope and limits.** The general deductions are on paper. The implementations share FLINT and the same integer input. The smoothable and cactus ranks in Section 20 concern complex tensors. We do not determine the smallest dimension admitting a gap. AI review has been performed. The manuscript has not been peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gap.zip](gap.zip) | 385,581 | `d6c2a704b108ccf2ff7d29a5d8102021` |
| [gap.pdf](gap.pdf) | 298,640 | `0069446613591aba0c0824730cd67d27` |

## How to cite

```bibtex
@misc{pullagurla_symmetric_border_rank_91_92,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A symmetric trilinear form with border rank 91 and symmetric border rank 92},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25287230},
  url          = {https://doi.org/10.5281/zenodo.25287230}
}
```
