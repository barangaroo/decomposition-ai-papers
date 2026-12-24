# Limits of finite exact tensor fitting by alternating least squares: fixed full-rank starts, and three or four updates at width 2r−1

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25596808.svg)](https://doi.org/10.5281/zenodo.25596808)

- **Read:** [als-exact-fitting-limits.pdf](als-exact-fitting-limits.pdf) · [web page](https://decomposition.ai/papers/als-exact-fitting-limits/) · [Zenodo record](https://zenodo.org/records/25596808)
- **Cite:** [doi:10.5281/zenodo.25596808](https://doi.org/10.5281/zenodo.25596808) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor decomposition, alternating least squares, canonical polyadic decomposition, overparameterization, finite termination, lower bounds, smoothed analysis

## Abstract

Alternating least squares (ALS) fits a sum of $k$ rank-one terms to a three-way tensor by replacing one whole factor matrix at a time with a minimizer of the squared residual. Arvanitakis, Srinivas and Vijayaraghavan (COLT 2026, Open Problem 2) asked whether randomly started ALS can fit tensors with Gaussian-perturbed rank-$r$ factors using $k=o(r^2)$ terms; an exact-arithmetic construction does this with four whole-mode updates at width $8r-1$, and with three updates at width $2r-1$ when the first tie choice reads a residual vector (doi:10.5281/zenodo.25313256). We prove four limits of finite exact fitting, each with probability one over the perturbation. **Theorem 1:** for order $d\ge3$, mode sizes at least $k+r$ and every fixed starting tuple of full column rank, no finite sequence of whole-mode updates fits exactly when $k<r^{d-1}$, and the update that first completes a visit to every mode fits exactly when $k\ge r^{d-1}$. **Theorem 2:** at width $2r-1$, $r\ge3$, three updates cannot fit exactly if the first minimizer is chosen using only its own least-squares objective (constant term included), the starting factors and independent randomness. **Theorem 3:** at width $2r-1$, $r\ge37$, four updates cannot fit exactly when the mode untouched by the first two updates starts with a column span of dimension at most two and the first two updates read only least-squares objectives. **Theorem 4:** at width $2r-1$, $r\ge131072$, $n\ge3r-1$, four updates cannot fit exactly from any input-independent start when the first two updates read only least-squares objectives and the third is a least-squares minimizer. Computations may use field operations, comparisons and real root extractions. Preprint, not peer reviewed.

**Background.** Tan and Wang (doi:10.5281/zenodo.23585315, version 1.0) proved the threshold $r^{d-1}$ for almost every joint choice of target and start, with one sweep at and above it and every fixed target at $k=r^{d-1}$; Theorem 1 fixes the start instead, and its Fourier witness is a variant of theirs. Esa (preprint, 21 December 2026) reaches width $11r$ with column-block least-squares minimizations from singular starts. The TR-09 open-problem catalogue lists that result with status “Lean verified”. The nearest impossibility-type results we know (arXiv:2608.13060v2, Theorems 4.2 and 4.3) give a positive limiting loss for ALS variants with a constrained factor or half-relaxed parallel updates (the second only on the event of a trajectory certificate); they concern approximate fitting and do not overlap with Theorems 1–4. We found no earlier statement of Theorems 1–4 (arXiv, OpenAlex, a theorem-statement index, zbMATH Open, Zenodo, GitHub code and repositories, the TR-09 open-problem catalogue and its pull requests, and the web; searched 24 December 2026; two OpenAlex lookups were rate limited and covered by hand). This is not a claim of priority.

**Method.** Theorem 1 shows that the state just before the last new mode is visited ranges over a dense set (an inverse-function argument on the least-squares update map), and then uses a Fourier configuration as a witness that every later residual is a nonzero rational function. Theorems 2–4 start from the structure of any exact output at width $2r-1$ whose entries are obtained by field operations and real roots: its coefficient matrices have entrywise reciprocals of rank two, which caps their transcendence degree, and one row cannot move alone. Derivations of the field of the input entries that leave the observed least-squares objectives unchanged then force the final factors to move more than this cap allows; bounds on the information carried by a bilinear observation and on symmetric linear constraints close the counts.

**Verification.** The proofs are written. Exact rational (and modular) programs check the finite ingredients: ALS runs from fixed full-rank starts at and below $r^{d-1}$ with the predicted exact fits and positive residuals, the Fourier witness, exact length-$(2r-1)$ decompositions with reciprocal rank two, the rank bounds of the linear-algebra lemmas on random and adversarial instances, and every numerical endpoint. A stress suite uses a second implementation of the update and rejects ten mutated statements; every program refuses `python -O`.

**Scope and limits.** All statements concern exact output in exact real arithmetic. None gives a lower bound for approximate fitting or for convergence as the number of updates grows (Open Problem 3 of Arvanitakis et al. remains open). Theorem 1 excludes rank-deficient starts and column-block updates; Theorems 2–4 restrict the information used by the first tie choices and do not cover residual-dependent choices. The constant 131072 is not optimized. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [als-exact-fitting-limits.pdf](als-exact-fitting-limits.pdf) | 199,475 | `8b26183b79e7b4865181a980078294b5` |
| [als-exact-fitting-limits.zip](als-exact-fitting-limits.zip) | 269,119 | `4a2251329f3561f7ea86ab37d9f71192` |

## How to cite

```bibtex
@misc{pullagurla_als_exact_fitting_limits,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Limits of finite exact tensor fitting by alternating least squares: fixed full-rank starts, and three or four updates at width 2r−1},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25596808},
  url          = {https://doi.org/10.5281/zenodo.25596808}
}
```
