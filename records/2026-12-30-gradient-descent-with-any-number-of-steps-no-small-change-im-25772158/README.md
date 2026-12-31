# Gradient descent with any number of steps: no small change improves a best Grimmer–Shu–Wang schedule for the final gradient (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25772158.svg)](https://doi.org/10.5281/zenodo.25772158)

- **Read:** [gsw-local-minimizers-all-steps.pdf](gsw-local-minimizers-all-steps.pdf) · [web page](https://decomposition.ai/papers/gsw-local-minimizers-all-steps/) · [Zenodo record](https://zenodo.org/records/25772158)
- **Cite:** [doi:10.5281/zenodo.25772158](https://doi.org/10.5281/zenodo.25772158) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** gradient descent, step sizes, stepsize schedules, gradient norm, performance estimation, local optimality, smooth convex optimization, computer-assisted proof, interval arithmetic

## Abstract

$N$ steps of gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with a fixed schedule $h\in\mathbb{R}^N$ are applied to convex functions on $\mathbb{R}^d$ with $1$-Lipschitz gradient; $\Psi_N^{(d)}(h)$ is the worst case of $\|\nabla f(x_N)\|^2/(2(f(x_0)-\min f))$. Grimmer, Shu and Wang build schedules for this criterion by joining shorter ones. **Theorem 1** (computer-assisted): for every $N\ge1$ at least one schedule $h_N$ with the smallest worst case in their basic $g$-composable family is a strict local minimizer of $\Psi_N^{(d)}$ for all $d\ge N+1$. Every other schedule $h'$ close enough to it has $\Psi_N^{(d)}(h')\ge(1+\kappa\|h'-h_N\|)\Psi_N^{(d)}(h_N)$ with some $\kappa>0$ that depends on $N$. Preprint, not peer reviewed.

**Background.** The schedules and their worst-case values are due to Grimmer, Shu and Wang (arXiv:2410.16249); see also Zhang and Jiang (arXiv:2410.12395). Grimmer, Shu and Wang conjectured that for every number of steps each minimax optimal schedule for the final gradient is of the kind they construct. For $N\le25$ the local statement is known for all best schedules of the family (the author's record doi:10.5281/zenodo.25767043), and for $N\le5$ the conjecture is proved (doi:10.5281/zenodo.25759359). The proof uses that the inner blocks can be split evenly, a theorem of Liu, Chen, Jiang and Wang (arXiv:2609.11788). We found no earlier proof of the local statement for $N\ge26$ (arXiv, Zenodo, GitHub, the works listed by Semantic Scholar as citing arXiv:2410.16249, web; searched 30 December 2026); this is not a claim of priority.

**Method.** A criterion from the earlier record asks for one positive definite matrix with a linear independence property. The independence is proved here for every schedule of the family. The matrix is built by a recursion that follows the joins of the schedule. Its signs are controlled by induction over the size of the blocks and along the chain of blocks.

**Verification.** The start of the induction and two compact covers are checked in ball arithmetic by `verify/first.py` (about 11 seconds on an Apple M5 Max). A second program builds the full matrix for 67 values of $N$ up to $300$ and tests it from the definitions. A separately written program repeats the finite checks in double precision over larger ranges, and a stress file tests the lemmas on random schedules and rejects corrupted versions.

**Scope and limits.** The statement is local and gives no radius. It does not show that $h_N$ is a global minimizer for $N\ge6$, and for $N\ge26$ it does not treat the other best schedules of the family. The criterion, the interpolation theorem and the worst-case values are cited. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [gsw-local-minimizers-all-steps.pdf](gsw-local-minimizers-all-steps.pdf) | 199,815 | `e6618db55f19ba6f8d497080865311e3` |
| [gsw-local-minimizers-all-steps.zip](gsw-local-minimizers-all-steps.zip) | 291,359 | `04da94cb0c4bf3fb3ce9d79d0aaeebfa` |

## How to cite

```bibtex
@misc{pullagurla_gsw_local_minimizers_all_steps,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gradient descent with any number of steps: no small change improves a best Grimmer–Shu–Wang schedule for the final gradient (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25772158},
  url          = {https://doi.org/10.5281/zenodo.25772158}
}
```
