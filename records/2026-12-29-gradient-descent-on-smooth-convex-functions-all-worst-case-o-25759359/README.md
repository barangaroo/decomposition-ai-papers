# Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25759359.svg)](https://doi.org/10.5281/zenodo.25759359)

- **Read:** [gsw-gradient-norm-five-steps.pdf](gsw-gradient-norm-five-steps.pdf) · [web page](https://decomposition.ai/papers/gsw-gradient-norm-five-steps/) · [Zenodo record](https://zenodo.org/records/25759359)
- **Cite:** [doi:10.5281/zenodo.25759359](https://doi.org/10.5281/zenodo.25759359) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** gradient descent, step sizes, stepsize schedules, gradient norm, performance estimation, minimax optimality, smooth convex optimization, computer-assisted proof, semidefinite programming

## Abstract

$N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h\in\mathbb{R}^N$ are applied to convex functions on $\mathbb{R}^d$ with $1$-Lipschitz gradient; $\Psi_N^{(d)}(h)$ is the worst case of $\|\nabla f(x_N)\|^2/(2(f(x_0)-\min f))$. **Theorem 1** (computer-assisted): for $1\le N\le5$ and $d\ge N+1$ all $h\in\mathbb{R}^N$ that minimize $\Psi_N^{(d)}$, negative steps included, are determined. There is one for $N=1,2,3,5$, and there are two for $N=4$. For $N=5$ it is $(3/2,\sqrt{7+4\sqrt2},\sqrt2,2,\sqrt2)$ with worst case $1/(8+4\sqrt2+2\sqrt{7+4\sqrt2})\approx0.0481413843$; for $N=3$ it is $(3/2,1+\sqrt2,\sqrt2)$ with worst case $1/(6+4\sqrt2)$. Preprint, not peer reviewed.

**Background.** These schedules and their worst-case values are due to Grimmer, Shu and Wang (arXiv:2403.14045 for $N=1$ and $N=3$, arXiv:2410.16249 for every $N$) and to Zhang and Jiang (arXiv:2410.12395). Grimmer, Shu and Wang conjectured that for every number of steps each minimax optimal schedule for the final gradient is of the kind they construct (basic and $g$-composable). Theorem 1 gives this conjecture for up to five steps, in dimension at least $N+1$ or with the worst case over all dimensions. For $N\le2$ and nonnegative steps the result was proved by Agrawal (doi:10.5281/zenodo.25598403, a preprint). The corresponding results of the author for the final objective gap are doi:10.5281/zenodo.25593072 (four steps) and doi:10.5281/zenodo.25751327 (five steps). We found no earlier proof for $N=3,4,5$ (arXiv, Zenodo, GitHub, OpenAlex through fallback indexes, a theorem-statement index, zbMATH Open; searched 29 December 2026); this is not a claim of priority.

**Method.** The minimizer of $f$ is eliminated, which leaves Gram matrices of the $N+1$ gradients. Quadratic test functions exclude every schedule with a step of size at least $4096$. Quadratic and two-threshold test functions of one variable exclude every schedule with a nonpositive step. In $[0,4096]^N$, one-dimensional test functions and boxes with Gram certificates ($29{,}246$ for $N=5$) exclude everything outside balls of radius $5/64$ around the listed schedules; cone certificates over number fields ($3{,}310$ for $N=5$) cover the balls. The interpolation theorem of Taylor, Hendrickx and Glineur turns each certificate into a function.

**Verification.** Two programs with different formulas (Python with exact integers and rationals; C++20 with GMP) check every certificate and every cover in exact arithmetic; in the archive, run `verify/verify_py.py` and `verify/verify_cpp.sh` (about 70 and 62 seconds on an Apple M5 Max). A stress file recomputes the claims at sample points and corrupts the stored data; both programs reject all $136$ corruptions, and both programs also stop with an error when $40$ stored boxes are removed.

**Scope and limits.** For $2\le N\le5$ and $d\le N$ only the value at the listed schedules is proved, not their optimality. The interpolation theorem is cited. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gsw-gradient-norm-five-steps.pdf](gsw-gradient-norm-five-steps.pdf) | 140,645 | `6a41a21b42fcd075edb03087385ea66b` |
| [gsw-gradient-norm-five-steps.zip](gsw-gradient-norm-five-steps.zip) | 3,479,773 | `9e7d4b7625ee8ba6a44430a491225871` |

## How to cite

```bibtex
@misc{pullagurla_gsw_gradient_norm_five_steps,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25759359},
  url          = {https://doi.org/10.5281/zenodo.25759359}
}
```
