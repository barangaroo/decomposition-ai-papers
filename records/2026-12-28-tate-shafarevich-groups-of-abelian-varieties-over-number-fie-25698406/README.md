# Tate–Shafarevich groups of abelian varieties over number fields are computable, assuming OpenAI's finiteness preprint, its inputs and an audit of its constants

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25698406.svg)](https://doi.org/10.5281/zenodo.25698406)

- **Read:** [computable-tate-shafarevich-groups.pdf](computable-tate-shafarevich-groups.pdf) · [web page](https://decomposition.ai/papers/computable-tate-shafarevich-groups/) · [Zenodo record](https://zenodo.org/records/25698406)
- **Cite:** [doi:10.5281/zenodo.25698406](https://doi.org/10.5281/zenodo.25698406) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Geometry
- **Keywords:** Tate–Shafarevich group, abelian varieties, number fields, Selmer groups, algorithm, effective bounds, genus-two Jacobians, conditional result

## Abstract

For an abelian variety $A$ over a number field $K$ we give an algorithm that computes an integer $B(A/K)$ such that $\mathrm{Ш}(A/K)[\ell]=0$ for every prime $\ell>B(A/K)$, and then outputs the invariant factors of the Tate–Shafarevich group $\mathrm{Ш}(A/K)$, with no restriction on dimension, rank, polarization or endomorphisms. The result is conditional: it assumes the statements, at listed source lines, of two OpenAI preprints of 19 December 2026, on finiteness of $\mathrm{Ш}$ for abelian varieties over number fields and on symmetric powers of elliptic curves (github.com/openai/math, commit 0364b3e), together with three further OpenAI preprints on which the finiteness preprint relies. None of these is peer reviewed, and we do not prove them. To compute the thresholds of those preprints from equations, the theorem also assumes our audit of their constants, which has not been independently verified. Preprint, not peer reviewed.

**Background.** Given finiteness, M. K. Pham (Hexagon 2612.04924v1, §§4.1–4.2) computes each $\ell$-primary part of $\mathrm{Ш}$, and Pham (2612.04924v1, Proposition 1.7; restated in Hexagon 2612.09529v1, Theorem 1.5(c)) showed that for general $A/K$ computing $\mathrm{Ш}(A/K)$ is equivalent to computing a bound on its largest prime divisor. An OpenAI preprint at the same commit states the Birch and Swinnerton-Dyer formula for every $A/K$, but continues $L(A/K,s)$ only near $s=1$ without effective constants, so it gives no way to evaluate the formula. Other conditional algorithms use analytic data for $L(A/K,s)$: A. Surroca Ortiz (arXiv:0801.1054v2), Pham's Theorem 1.5(a),(b), and an unreviewed GitHub manuscript on certified computation of $\mathrm{Ш}$ in arbitrary rank. We found no earlier computable bound on the primes dividing $\mathrm{Ш}(A/K)$ for general abelian varieties over number fields (arXiv, OpenAlex, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub, searched 28 December 2026; citation coverage incomplete); this is not a claim of priority.

**Method.** After an effective reduction to simple principally polarized factors, we make effective the outer parameter of the finiteness argument for one class of large prime order. An auxiliary split prime $p$, $P=\log p$, gives an upper bound $P^{-4}$ and a lower bound larger than $1/(400gk_*UP)$ on the same pairing increment, which is impossible once $P^3>400gk_*U$. The resulting bound is doubly exponential and of no practical use. Pham's Selmer-tower computation below the bound gives the group. The algorithm never evaluates an $L$-function.

**Verification.** As a check at an exceptional prime we compute $\mathrm{Ш}$ of three genus-two Jacobians $J_n$ of $y^2=6(x^2+4D)(x^2+D)(x^2-2D)$, $D=2n$, through their two elliptic quotients: trivial for $n=1$, $(\mathbb Z/4)^2$ for $n=1513$ and $(\mathbb Z/10)^2$ for $n=110057$, the last two under the Birch and Swinnerton-Dyer formula for two elliptic curves of rank two. Exact programs, each with an independent recomputation, check these examples, a ramification computation and the final inequalities; 8 deliberate corruptions are rejected. Everything runs in about half a minute on one core of an Apple M5 Max. Commands and expected output are in the archive's README.

**Scope and limits.** The audit of the constants assigns explicit bounds to thresholds the preprints state only for sufficiently large parameters; independent AI referees checked a sample of the cited passages but could not verify the audit, so it is assumed, not independently verified. If the thresholds are computable but not bounded as in the audit, the argument shows only that such an algorithm exists. Nothing here has been peer reviewed or formalized, and the code does not implement the general algorithm.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [computable-tate-shafarevich-groups.pdf](computable-tate-shafarevich-groups.pdf) | 330,548 | `027ba1dee39378b6bb31879367348ee0` |
| [computable-tate-shafarevich-groups.zip](computable-tate-shafarevich-groups.zip) | 475,572 | `cc70482f0ad5323a5b499f3584b1b76b` |

## How to cite

```bibtex
@misc{pullagurla_computable_tate_shafarevich_groups,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Tate–Shafarevich groups of abelian varieties over number fields are computable, assuming OpenAI's finiteness preprint, its inputs and an audit of its constants},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25698406},
  url          = {https://doi.org/10.5281/zenodo.25698406}
}
```
