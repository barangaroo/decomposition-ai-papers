# Symmetric tensors of border rank at most the order plus two

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544780.svg)](https://doi.org/10.5281/zenodo.25544780)

- **Read:** [large-order-comon.pdf](large-order-comon.pdf) · [web page](https://decomposition.ai/papers/large-order-comon/) · [Zenodo record](https://zenodo.org/records/25544780)
- **Cite:** [doi:10.5281/zenodo.25544780](https://doi.org/10.5281/zenodo.25544780) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** symmetric tensors, border rank, Comon's conjecture, mixed polars, Hessian rank, apolarity, Lean 4

## Abstract

For symmetric complex tensors of order $d\ge3$, ordinary and symmetric border rank agree if ordinary border rank is at most $d+2$. Over the real numbers the conclusion holds through $d$, with real coefficients on powers. A mixed contraction criterion applies to either border rank or exact rank over both fields. Preprint, not peer reviewed.

**Background.** Mańdziuk and Ventura (arXiv:2411.05721v2, Corollary 5.4) treat the complex case of minimal border rank through $d+1$ essential variables. The conclusion here allows nonminimal rank throughout the stated range. Li (arXiv:2610.24982v1, Theorem 2.7) already gives the complex cubic case of this range. Searches on 13 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex returned individual records but rate limited the initial citation queries. No priority is claimed.

**Method.** A graph records injective evaluations on spaces obtained from the product decompositions. Coverage and connectivity of the graph permit a common operator to be used in all slots. At the boundary we use limits of point schemes, de Bondt's classification of low Hessian ranks and results on the weak Lefschetz property.

**Verification.** Run `python3 verify/check.py` and `python3 verify/stress.py` in the unpacked archive. Each took under one second on an Apple M5 Max. Lean 4.34.1 with the pinned mathlib revision checks the conditional statement of Proposition 18. The challenge file checks the statements and the axiom lists contain only propext, Classical.choice and Quot.sound.

**Scope and limits.** The construction of the formal hypotheses, polarization and the geometric arguments are proofs on paper. The original code is MIT licensed. This paper does not establish the unrestricted comparison. The AI checks are not peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [large-order-comon.pdf](large-order-comon.pdf) | 158,431 | `b706066882935327aaf7aaca898a9a29` |
| [large-order-comon.zip](large-order-comon.zip) | 195,889 | `757983fa1ae76734ad6d9efe599c0e03` |

## How to cite

```bibtex
@misc{pullagurla_large_order_comon,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Symmetric tensors of border rank at most the order plus two},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544780},
  url          = {https://doi.org/10.5281/zenodo.25544780}
}
```
