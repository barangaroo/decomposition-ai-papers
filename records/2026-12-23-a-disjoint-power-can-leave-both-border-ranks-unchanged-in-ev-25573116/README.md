# A disjoint power can leave both border ranks unchanged in every order at least four (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573116.svg)](https://doi.org/10.5281/zenodo.25573116)

- **Read:** [disjoint-powers.pdf](disjoint-powers.pdf) · [web page](https://decomposition.ai/papers/disjoint-powers/) · [Zenodo record](https://zenodo.org/records/25573116)
- **Cite:** [doi:10.5281/zenodo.25573116](https://doi.org/10.5281/zenodo.25573116) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, tensor direct sum, Waring rank, symmetric border rank, symmetric tensor, real tensor, Hankel tensor, Lean 4

## Abstract

For every $d\ge4$ a symmetric tensor with zero-one entries on $2^{d+1}-2$ variables has ordinary and symmetric border ranks $2^{d+1}-1$, and both are unchanged after adding a disjoint $d$th power. Theorem 1 is checked in Lean 4 over the real and complex numbers, with scalar weights allowed over the reals. Preprint, not peer reviewed.

**Background.** Christandl, Gesmundo, Michałek and Zuiddam give strict subadditivity for higher order tensors (arXiv:2007.05458v2). Li asks whether complex border rank is additive with any Hankel summand (arXiv:2610.24982v1, Open Problem 11.1). Here every nonzero complex Hankel tensor of order at least three has a symmetric partner giving strict subadditivity. The paper builds on the author's three-slot examples (doi:10.5281/zenodo.25544784 and doi:10.5281/zenodo.25573112). Searches on 14 and 23 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex rate limited the initial citation searches. No priority claim is made.

**Method.** The tensor records the set of letters in a word. Inclusion-exclusion gives the upper bound. At the flattening bound, the slice spaces in every omitted slot would force distinct product limits. Their independence on the old coordinates contradicts the vanishing of the tensor there.

**Verification.** Lean 4.34.1 checks the literal closure statements against the solutions in the archive. In the specified built mathlib checkout, with the absolute unpacked path in `PACKAGE`, run `lake env sh "$PACKAGE/lean/check.sh"`. A local compile took about 26 seconds on an Apple M5 Max. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. From the archive run `python3 verify/check.py` and `python3 verify/stress.py`. Each took under two seconds locally and checks finite examples.

**Scope and limits.** A cubic with zero-one tensor entries in $52$ variables, integer examples of quadratic size, the partner and multiple-block statements and the classification of grid examples are proved on paper. The paper uses later accounts of Schönhage and the real binary monomial formula. The supplied code is MIT licensed. The work used substantial AI assistance and has not undergone peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [disjoint-powers.zip](disjoint-powers.zip) | 244,809 | `7737d29e762b558f4b15a20b68edbf60` |
| [disjoint-powers.pdf](disjoint-powers.pdf) | 179,021 | `e0f7bc4817013aaf27dbbcfdf884b067` |

## How to cite

```bibtex
@misc{pullagurla_disjoint_powers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A disjoint power can leave both border ranks unchanged in every order at least four (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573116},
  url          = {https://doi.org/10.5281/zenodo.25573116}
}
```
