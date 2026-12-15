# The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-13 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135691.svg)](https://doi.org/10.5281/zenodo.25135691)

- **Read:** [two-error-flattening-rank.pdf](two-error-flattening-rank.pdf) · [web page](https://decomposition.ai/papers/two-error-flattening-rank/) · [Zenodo record](https://zenodo.org/records/25135691)
- **Cite:** [doi:10.5281/zenodo.25135691](https://doi.org/10.5281/zenodo.25135691) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** matrix rank, tensor flattening, low-rank approximation, 2-adic approximation, Smith normal form, arithmetic tensor geometry, products of shared indices

## Abstract

Let $R(n,b,q,\epsilon)$ be the least rank of a rational matrix $Z$ with $I_n = Z + G + E$, where $2^b Z$ is integral, $G \in 2^q \mathbb{Z}^{n\times n}$ and $\|E\|_F \le \epsilon\sqrt{n}$. We prove that for $b \ge 1$, $d = \gcd(b,q)$ and $(4^d-1)^{-1/2} \le \epsilon < \min\{n^{-1/2},\, 2^{d/n}-1\}$, $R = \lceil nq/(b+q) \rceil$. For fixed $0 < \epsilon < 1$, as $n, q \to \infty$ with $b/q \to \lambda \in [0,\infty)$, $R/n \to (1-\epsilon^2)/(1+\lambda)$. Thus OpenAI's lower bound (below) is asymptotically sharp. In the window, the exact value comes from a determinant bound and can exceed its rounded-up value. The same holds for any one cut of a product of shared indices. We then ask when one approximation attains the unrounded value $\rho n_A$, $\rho = q/(b+q) = a/p$ in lowest terms, on several cuts $A$ at once, for errors in an explicit window. For prime $p$ this happens if and only if some label split in the same way by every requested cut has size divisible by $p$. For composite $p$, divisibility of the product of such sizes is necessary, and it is sufficient when $p$ is a power of two, when $a \in \{1, p-1\}$, and for all $p \le 13$. The paper also proves that saturating one cut of a single label shared by $h \ge 3$ parties forces full rank on every other cut, determines the Pareto frontier $\{(3,3,3), (2,4,4)\ \text{and permutations}\}$ for the three-party diagonal tensor on four symbols at $b = q = 18$, and shows by exhaustive computation that for two symbols and $b = q = 3$ rank one on all cuts first becomes possible at $\epsilon = 1/\sqrt{2}$. The proofs are on paper, and two cases ($p = 9, 10$) use matrices checked by computer. Preprint, not peer reviewed.

**Background.** The lower bound $\operatorname{rank} Z_A \ge (1-\epsilon^2)\, r\, (q - \log_2(1+\epsilon/\sqrt{1-\epsilon^2}))/(q+b)$ for a flattening of rank $r$ is Theorem 2.1 of OpenAI's unrefereed preprint *Arithmetic tensor geometry* (OpenAI Math Release, December 11, 2026 edition), which does not discuss whether it is attained. Within our window it is not always attained: at $n=3$, $b=2$, $q=6$, $\epsilon=15^{-1/2}$ it gives about $1.98$, while $R=3$. The quasi-triangular realization theorem of Anguas, Dopico, Hollister and Mackey (Linear Algebra Appl. 665 (2023), Theorem 3.1) gives a second route to the upper bound in the limiting law, without explicit constants. We found no earlier determination of $R$, exact or asymptotic, and no criterion for simultaneous attainment. Searched on 13 December 2026: arXiv, Zenodo, GitHub (code, and issues and pull requests of the source repository), Semantic Scholar and Crossref citation lists, and the web. OpenAlex was rate-limited. The logs are in the archive. This is not a claim of priority.

**Method.** The upper bound is an explicit lower triangular integer matrix with diagonal $2^b$ that has $\lfloor nb/(b+q) \rfloor$ dependent columns modulo $2^{b+q}$. These dependencies come from a carry process on consecutive coordinates. Lifting them lowers the rank, at the cost of an error whose rows have squared norm at most $1/(4^d-1)$. The lower bound compares the size and the $2$-adic divisibility of a determinant, following OpenAI's argument. For several cuts, saturation makes every maximal minor of the perturbed flattening integral. A Cramer's-rule argument then forces exact zero patterns, and a count of generators of finite $2$-groups yields the divisibility condition. Composite denominators use circulant matrices from $\{0,\pm1\}$ divisors of $1-X^p$ and, for $p = 9, 10$, six block matrices.

**Verification.** Exact-arithmetic programs (Python standard library and C++17) check 1872 one-cut constructions plus three larger ones, 900 single-cut and 140 cyclic tensor constructions, 100 cuts of composite-denominator constructions and the six block matrices, and the frontier witnesses. They also run two independent exhaustive searches for the binary case, one over all 70,554,353 integer arrays of squared norm at most 64. Each command takes under one second on an Apple M5 Max. Every success line follows an assertion. The scripts refuse to run with assertions disabled, and corrupted inputs are rejected. The programs do not check the lower-bound proofs.

**Scope and limits.** The classification concerns the unrounded value inside the stated error window. The paper gives explicit examples where rounded minima and larger errors behave differently. Sufficiency for composite denominators beyond the listed cases, tensor rank, and the planar wire cost of the source paper are not addressed. An independent AI referee read every proof and reran all programs. The proofs have not been checked by human experts, peer reviewed or formalized. Code MIT licence; text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [two-error-flattening-rank.pdf](two-error-flattening-rank.pdf) | 120,728 | `6689e878027d03b6d065e517cc6f6521` |
| [two-error-flattening-rank.zip](two-error-flattening-rank.zip) | 159,281 | `688795d8398ac21d085f82d0d1cf508b` |

## How to cite

```bibtex
@misc{pullagurla_two_error_flattening_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25135691},
  url          = {https://doi.org/10.5281/zenodo.25135691}
}
```
