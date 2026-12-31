# Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25751327.svg)](https://doi.org/10.5281/zenodo.25751327)

- **Read:** [gsw-five-step-global-optimality.pdf](gsw-five-step-global-optimality.pdf) · [web page](https://decomposition.ai/papers/gsw-five-step-global-optimality/) · [Zenodo record](https://zenodo.org/records/25751327)
- **Cite:** [doi:10.5281/zenodo.25751327](https://doi.org/10.5281/zenodo.25751327) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** gradient descent, step sizes, stepsize schedules, performance estimation, minimax optimality, smooth convex optimization, computer-assisted proof, semidefinite programming

## Abstract

Five steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h=(h_0,\dots,h_4)$ are applied to convex functions on $\mathbb{R}^d$ with $1$-Lipschitz gradient; $\Phi_5^{(d)}(h)$ is the worst case of $(f(x_5)-\min f)/\|x_0-x_\star\|^2$. **Theorem 1** (computer-assisted): for every $d\ge6$ the minimum of $\Phi_5^{(d)}$ over all $h\in\mathbb{R}^5$, negative steps included, is $C=1/(16+8\sqrt2+4\sqrt{7+4\sqrt2})\approx0.0240706922$, attained only at $h^\star=(\sqrt2,2,\sqrt2,\sqrt{7+4\sqrt2},3/2)$. Preprint, not peer reviewed.

**Background.** Das Gupta, Van Parys and Ryu (arXiv:2203.07305, Tables 11 and 12) computed $h^\star$ and its value to about six decimals with a numerical branch-and-bound solver and reported them as globally optimal. Grimmer, Shu and Wang (arXiv:2410.16249) gave an exact construction of $h^\star$, proved its worst case, and conjectured that for each number of steps every minimax optimal schedule is of their kind (basic and $f$-composable). Theorem 1 adds an exact proof of optimality, valid on all of $\mathbb{R}^5$, and uniqueness, which gives the conjecture for five steps. Excluding nonpositive steps for four steps as well, and using the author's theorem for nonnegative four-step schedules (doi:10.5281/zenodo.25593072, a preprint), it also holds for four steps. Strict local optimality of $h^\star$ was proved earlier (doi:10.5281/zenodo.24586801). We found no earlier proof of Theorem 1 (arXiv, Zenodo, GitHub, OpenAlex through fallback indexes, a theorem-statement index, zbMATH Open; searched 29 December 2026); this is not a claim of priority.

**Method.** Quadratic test functions exclude every schedule with a step of size at least $4096$. Quadratic and two-threshold test functions of one variable exclude every schedule with a nonpositive step. In $[0,4096]^5$, one-dimensional test functions and $27{,}952$ boxes with seven-point Gram certificates of rank $6$ exclude everything outside a ball of radius $5/64$ around $h^\star$; $2{,}095$ cone certificates over $\mathbb{Q}(\theta)$, $\theta^4-46\theta^2+17=0$, cover the ball. The interpolation theorem of Taylor, Hendrickx and Glineur turns each certificate into a function.

**Verification.** Two programs with different formulas (Python with exact integers and rationals; C++20 with GMP) check every certificate and every cover in exact arithmetic; in the archive, run `verify/verify_py.py` and `verify/verify_cpp.sh` (about 39 and 46 seconds on an Apple M5 Max). A stress file recomputes the inequalities from their definition at sample points and corrupts certificates; all $57$ corrupted inputs of the Python program and all $25$ of the C++ program are rejected, and both cover checks reject when $40$ stored boxes are removed.

**Scope and limits.** For $d\le5$ only the value at $h^\star$ is proved, not its optimality. The interpolation theorem is cited. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gsw-five-step-global-optimality.pdf](gsw-five-step-global-optimality.pdf) | 142,422 | `26dd2cbc7f4f2e055315fbc2fa81265e` |
| [gsw-five-step-global-optimality.zip](gsw-five-step-global-optimality.zip) | 3,607,858 | `0a12f1997a9cdb2a0d7ed07a6cfa0311` |

## How to cite

```bibtex
@misc{pullagurla_gsw_five_step_global_optimality,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25751327},
  url          = {https://doi.org/10.5281/zenodo.25751327}
}
```
