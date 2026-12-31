# Gradient descent with up to 25 steps: no small change improves the best Grimmer–Shu–Wang step sizes for the final gradient (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25767043.svg)](https://doi.org/10.5281/zenodo.25767043)

- **Read:** [gsw-local-minimizers-25.pdf](gsw-local-minimizers-25.pdf) · [web page](https://decomposition.ai/papers/gsw-local-minimizers-25/) · [Zenodo record](https://zenodo.org/records/25767043)
- **Cite:** [doi:10.5281/zenodo.25767043](https://doi.org/10.5281/zenodo.25767043) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** gradient descent, step sizes, stepsize schedules, gradient norm, performance estimation, local optimality, smooth convex optimization, computer-assisted proof, semidefinite programming

## Abstract

$N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h\in\mathbb{R}^N$ are applied to convex functions on $\mathbb{R}^d$ with $1$-Lipschitz gradient; $\Psi_N^{(d)}(h)$ is the worst case of $\|\nabla f(x_N)\|^2/(2(f(x_0)-\min f))$. Grimmer, Shu and Wang build schedules for this criterion by joining shorter ones. **Theorem 1** (computer-assisted): for $1\le N\le25$ and $d\ge N+1$, each schedule of their basic $g$-composable family with the smallest worst case for its length is a strict local minimizer of $\Psi_N^{(d)}$. Every other schedule $h'$ close enough to it has $\Psi_N^{(d)}(h')\ge(1+\kappa\|h'-h\|)\Psi_N^{(d)}(h)$ with some $\kappa>0$. This covers $251$ schedules, ties included. Preprint, not peer reviewed.

**Background.** The schedules and their worst-case values are due to Grimmer, Shu and Wang (arXiv:2410.16249); see also Zhang and Jiang (arXiv:2410.12395). Grimmer, Shu and Wang conjectured that for every number of steps each minimax optimal schedule for the final gradient is of the kind they construct (basic and $g$-composable). If so, the schedules of Theorem 1 are the optimal ones. For $N\le5$ the conjecture and hence Theorem 1 follow from the author's record doi:10.5281/zenodo.25759359. For the objective gap, strict local optimality for $N=3,4,5$ is in doi:10.5281/zenodo.24586801, and global results for four and five steps are in doi:10.5281/zenodo.25593072 and doi:10.5281/zenodo.25751327. We found no earlier proof of Theorem 1 for $N\ge6$ (arXiv, Zenodo, GitHub, OpenAlex and Semantic Scholar through fallback indexes, zbMATH Open, web; searched 30 December 2026); this is not a claim of priority.

**Method.** The construction of the schedules comes with an identity that writes the upper bound as a positive combination of interpolation inequalities with nothing left over. This gives a criterion for strict local minimality, valid for every $N$: a rank condition and finitely many strict inequalities at a few points, or at a single point. The interpolation theorem of Taylor, Hendrickx and Glineur turns the points into functions.

**Verification.** Two programs check the criterion for all $251$ schedules in ball arithmetic; one uses $2N$ points for each schedule, the other one stored point and separate formulas. In the archive, run `verify/second.py` and `verify/first.py` (about 13 and 226 seconds on an Apple M5 Max). A stress file compares the programs, corrupts the data and tests the conclusion at nearby schedules.

**Scope and limits.** The statement is local and gives no radius. It does not show that these schedules are global minimizers for $N\ge6$, and the criterion is not proved to hold for all $N$. The interpolation theorem and the composition theorems are cited. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gsw-local-minimizers-25.pdf](gsw-local-minimizers-25.pdf) | 114,094 | `28a4e761545c150dda9450eb57967044` |
| [gsw-local-minimizers-25.zip](gsw-local-minimizers-25.zip) | 532,967 | `bacdf23a7434812f0a033b75f97fee14` |

## How to cite

```bibtex
@misc{pullagurla_gsw_local_minimizers_25,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gradient descent with up to 25 steps: no small change improves the best Grimmer–Shu–Wang step sizes for the final gradient (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25767043},
  url          = {https://doi.org/10.5281/zenodo.25767043}
}
```
