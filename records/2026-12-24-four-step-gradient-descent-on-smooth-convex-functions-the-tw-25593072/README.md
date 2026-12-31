# Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25593072.svg)](https://doi.org/10.5281/zenodo.25593072)

- **Read:** [gsw-four-step-global-optimality.pdf](gsw-four-step-global-optimality.pdf) · [web page](https://decomposition.ai/papers/gsw-four-step-global-optimality/) · [Zenodo record](https://zenodo.org/records/25593072)
- **Cite:** [doi:10.5281/zenodo.25593072](https://doi.org/10.5281/zenodo.25593072) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** gradient descent, step sizes, stepsize schedules, performance estimation, minimax optimality, smooth convex optimization, computer-assisted proof, Lean 4

## Abstract

Four steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h=(h_0,h_1,h_2,h_3)$ of nonnegative step sizes, applied to convex functions on $\mathbb{R}^d$ with $1$-Lipschitz gradient; $\Phi_4^{(d)}(h)$ is the worst case of $(f(x_4)-\min f)/\|x_0-x_\star\|^2$. Grimmer, Shu and Wang (arXiv:2410.16249) constructed optimized schedules of every length and conjectured that every minimax optimal schedule is of their kind (basic and $f$-composable); for four steps their construction gives two schedules $h_A,h_B$ with worst case $C_4\approx0.0311697790$, where $C_4\in\mathbb{Q}(\theta_4)$ and $\theta_4^8+22\theta_4^4=7$.

**Proved.** Theorem 1 (computer-assisted): for every $d\ge5$, $\min_{h\in\mathbb{R}_{\ge0}^4}\Phi_4^{(d)}(h)=C_4$, attained only at $h_A$ and $h_B$. Hence the conjecture holds for four steps when the step sizes are restricted to be nonnegative (Corollary 1). Theorem 2 (Lean 4 kernel, no hypotheses): in dimension one the rational schedule $h_{1D}=(1.60277,1.41421,3.00522,1.49869)$ has worst case at most $62339/2000000<C_4$, so one-dimensional test functions cannot prove Theorem 1. Preprint, not peer reviewed.

**Background.** An earlier record of the author (doi:10.5281/zenodo.24586801) proved $\Phi_4^{(d)}(h_A)=\Phi_4^{(d)}(h_B)=C_4$, strict local optimality on balls of radius $1/512$, and published a cover excluding all nonnegative schedules except a region of volume $1115/2048$ around $h_A,h_B$, without written proofs of its per-box bounds. This record closes that region and writes those proofs out. We found no earlier proof that $h_A,h_B$ are the global minimizers (arXiv, OpenAlex, zbMATH Open, a theorem-statement index, Zenodo by title and by relevance, the Hexagon repository, GitHub and the later papers of Grimmer; searched 24 December 2026; the citing-works channels were rate-limited and were replaced by hand searches, see the search log). This is not a claim of priority.

**Method.** A step at least $4096$ is excluded by five quadratic test functions. The cube $[0,4096]^4$ is partitioned into $9{,}383$ boxes: $5{,}679$ are excluded by one-dimensional quadratic, Huber, overshoot or two-threshold Huber functions with explicit lower bounds; $3{,}592$ by six-point Gram certificates of rank $5$ whose interpolation inequalities hold on the whole box because they are affine in the step sizes; the $112$ boxes inside the balls of radius $5/64$ around $h_A,h_B$ are covered by $884$ cone certificates over $\mathbb{Q}(\theta_4)$ that interpolate between an optimal Gram matrix at the schedule and a second one on the sphere. The interpolation theorem of Taylor, Hendrickx and Glineur turns each certificate into a function. Theorem 2 splits the one-dimensional problem into $360$ orderings of the six points and certifies each by a Farkas combination or a positive definite quadratic form.

**Verification.** Two programs that follow the same stages (Python with exact rationals; C++20 with exact integers) check every certificate and the partition, and each rejects twelve built-in corrupted inputs. A separately written stress file checks exact identities in $\mathbb{Q}(\theta_4)$, recomputes the bounds at thousands of random schedules by running gradient descent exactly on the test functions or rebuilding the Gram certificates, rebuilds cone certificates at points of the collars in exact arithmetic over $\mathbb{Q}(\theta_4)$, tests random one-dimensional functions against Theorem 2, runs a numerical SDP sanity check, and confirms that corrupted certificate files are rejected. The Lean 4 project (Lean 4.34.1, Mathlib pinned; no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only) proves Theorem 2, the soundness of the box certificates and of the cone certificates in the special form without a correction term (most stored cones use one; for them the soundness lemma is proved in the paper), and the case analysis of Theorem 1 with the interpolation theorem and the certificate covers as explicit hypotheses; all its theorems were also replayed through the Lean 4.37.0 kernel and three independent checkers.

**Scope and limits.** Negative step sizes, dimensions $d=2,3,4$, and other numbers of steps are not treated. The certificate collections are checked by the two programs, not in Lean, and the interpolation theorem is cited, not formalized. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gsw-four-step-global-optimality.zip](gsw-four-step-global-optimality.zip) | 747,942 | `bdfbf6ef47a3d47c52e688137d9e4424` |
| [gsw-four-step-global-optimality.pdf](gsw-four-step-global-optimality.pdf) | 162,253 | `853aac09d8945eadf0ddbe41f0e8c219` |

## How to cite

```bibtex
@misc{pullagurla_gsw_four_step_global_optimality,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25593072},
  url          = {https://doi.org/10.5281/zenodo.25593072}
}
```
