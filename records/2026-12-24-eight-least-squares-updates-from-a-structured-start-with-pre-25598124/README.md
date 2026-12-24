# Eight least-squares updates from a structured start with prescribed ties fit perturbed rank-r tensors exactly at the least exact width 2r−1, r≥16

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25598124.svg)](https://doi.org/10.5281/zenodo.25598124)

- **Read:** [als-eight-updates-minimal-width.pdf](als-eight-updates-minimal-width.pdf) · [web page](https://decomposition.ai/papers/als-eight-updates-minimal-width/) · [Zenodo record](https://zenodo.org/records/25598124)
- **Cite:** [doi:10.5281/zenodo.25598124](https://doi.org/10.5281/zenodo.25598124) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor decomposition, alternating least squares, canonical polyadic decomposition, overparameterization, smoothed analysis, polynomial interpolation

## Abstract

Alternating least squares (ALS) fits a sum of $k$ rank-one terms to a three-way tensor by replacing one whole factor matrix at a time with a minimizer of the squared residual. For a tensor whose $r$ factors are arbitrary real $n\times r$ matrices plus independent Gaussian perturbations, no exact decomposition with entries computed from the tensor by field operations and comparisons has fewer than $2r-1$ terms (doi:10.5281/zenodo.25313256, Theorem 3). We show that ALS from a structured, rank-deficient start with a prescribed tie rule reaches this least exact width. **Theorem 1:** for $r=8,11,13,14$ and every $r\ge16$ ($n\ge r$), eight whole-mode least-squares updates at width $2r-1$, in the order $X,Y,X,Y,X,Y,X,Z$, fit the tensor exactly. **Theorem 2:** for every $r\ge6$, at most ten updates suffice. Every update is a global minimizer over its whole factor matrix; ties are broken using only the current affine set of minimizers, the step number and a random tape drawn before the input. Almost surely over the perturbation the conditional probability of exact fit is one for independent atomless tape entries and at least $3/4$ for polynomially many fair bits (polynomial but very large: more than $10^{60}$ bits per tape entry), and the cost is polynomial in field operations and comparisons, and in bit operations on rational input. Preprint, not peer reviewed.

**Background.** Open Problem 2 of Arvanitakis, Srinivas and Vijayaraghavan (COLT 2026) asks whether ALS from random initialization can fit such tensors with $k=o(r^2)$ terms; its TR-09 formulation uses exact real arithmetic and input-independent initialization. Within those conventions, and with the stated tie rules, the procedure here is a whole-mode ALS method at the least possible width. Earlier exact constructions: four updates at width $8r-1$ and three at width $2r-1$ with a residual-dependent tie (doi:10.5281/zenodo.25313256); width $11r$ with column-block updates (Esa, preprint, 21 December 2026); Holden's algebraic non-ALS recovery with $2r-1$ terms. In the information model of the companion record doi:10.5281/zenodo.25596808, which contains this procedure, three updates cannot fit exactly at width $2r-1$ for $r\ge3$ (its Theorem 2), four cannot from a start like this one for $r\ge37$ and $n\ge r$ (its Theorem 3), and four cannot from any start for $r\ge131072$ and $n\ge3r-1$ (its Theorem 4); so for this start and $r\ge37$ the least number of updates is between five and eight, and for $r\ge131072$, $n\ge3r-1$ the same holds over all starts from which some schedule fits exactly. The start must be rank-deficient: below width $r^2$ almost every start (Tan and Wang, doi:10.5281/zenodo.23585315, Theorem 2.1 and Corollary 7.5) and every full-column-rank start with mode sizes at least $k+r$ (companion, Theorem 1) admit no finite exact whole-mode ALS fit. Related December 2026 preprints by 512 Lab (doi:10.5281/zenodo.25391194) and X. Li (doi:10.5281/zenodo.25108136) treat approximate fitting with whitening and the instability of parallel ALS. We found no earlier statement of Theorems 1 and 2 (arXiv, OpenAlex, a theorem-statement index, zbMATH Open, Zenodo, GitHub code and repositories, the Hexagon catalogue, the TR-09 catalogue and its pull requests, and the web; searched 24 December 2026). This is not a claim of priority.

**Method.** Until the last update the third factor is fixed with columns $g+t_ih$, so only two slices enter. The tie choices plant polynomial moment relations: the first update pins pairs of moments, the second turns them into length-two chains of slot vectors, and two extension steps grow a single chain $w,wD,\dots,wD^{r-1}$ whose moments are the iterates of the hidden pencil. Both factors then have rank-one displacement, their products are evaluations of products of Lagrange-type polynomials at the $2r-1$ nodes, and the third-mode least-squares update interpolates every slice exactly. Genericity is proved by explicit witnesses and a parameter-counting lemma for transitions between chain lists.

**Verification.** An exact rational implementation runs both schedules on small integer instances ($r=8,11,13$ with eight updates; the ten-update schedule at $r=6$, where it shortens to eight updates, and at $r=7$, all ten); an independent program recomputes from the full tensor that every update satisfies the whole-mode normal equations and that the final residual is exactly zero, and, in every run except $r=7$, checks that each choice is unchanged when the data are altered invisibly to the affine set. Every integer side condition is checked for $r\le10^5$. A stress suite rejects eight mutations, and every program refuses `python -O`.

**Scope and limits.** Exact real arithmetic only: intermediate rationals grow quickly and nothing is claimed about floating-point accuracy, approximate fitting, independent Gaussian or full-rank starts, or minimum-norm ties. The number of updates is not shown to be optimal, and ranks $r\le5$ are not covered. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [als-eight-updates-minimal-width.zip](als-eight-updates-minimal-width.zip) | 214,162 | `280c1d7a35938f6811587dedf6eb6f9b` |
| [als-eight-updates-minimal-width.pdf](als-eight-updates-minimal-width.pdf) | 155,661 | `f7912940a214b8b74df56f0d69cf4abe` |

## How to cite

```bibtex
@misc{pullagurla_als_eight_updates_minimal_width,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Eight least-squares updates from a structured start with prescribed ties fit perturbed rank-r tensors exactly at the least exact width 2r−1, r≥16},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25598124},
  url          = {https://doi.org/10.5281/zenodo.25598124}
}
```
