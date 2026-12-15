# Exact Rectangular Matrix Multiplication Exponents and Rigidity Over Every Commutative Ring: An Exposition of the Strong Minimum Principle on Spectral Tripods, Nonscalar Gate Formalization, and Algorithmic Consequences

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-25 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24528752.svg)](https://doi.org/10.5281/zenodo.24528752)

- **Read:** [exact_rectangular_matrix_multiplication.pdf](exact_rectangular_matrix_multiplication.pdf) · [web page](https://decomposition.ai/papers/omega-nine-fourths-kit/) · [Zenodo record](https://zenodo.org/records/24528752)
- **Cite:** [doi:10.5281/zenodo.24528752](https://doi.org/10.5281/zenodo.24528752) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** matrix multiplication exponent, rectangular matrix multiplication, algebraic complexity theory, arithmetic circuits, tensor rank, Lean 4, formal verification, fine-grained complexity

## Abstract

An exposition, independent kernel re-check and partial extension of OpenAI's November 24, 2026 release "The matrix multiplication exponent is nine fourths" (github.com/openai/math, Family 379, commit 3344da5).

**1. Exact rectangular exponent.** The preprint proves $\omega_F = 9/4$ over every field $F$ and bounds the dual exponent only by $1/2 \le \alpha_F \le 2/3$. The accompanying Lean 4 library proves more: for every nonzero commutative ring $A$ and weights sorted as $x \ge y \ge z \ge 0$, $\omega(A;a,b,c) = x + y + \max(0,(x+y)z - xy)^2/(4xyz)$, so $\alpha(A;x,y) = xy/(x+y)$ and $\alpha = 1/2$. We give a human-readable account: a Cauchy–Schwarz computation of the support function of the harmonic polar body $\{d^*(x) \le 1\}$, the strong minimum principle for tripod defects (presented under Lean's Tripod and Comparison hypotheses), and the unconditional route through omega_eq_and_rigidity.

**2. Corollary 1.2, formalized.** The release lists the finite-size bound of $\lceil n^{9/4}/2 \rceil$ nonscalar multiplication or division gates as unformalized. Three short Lean 4 modules, built on OpenAI's library, prove it for every field and every $n \ge 2$ (multiplication by a field constant and division by a nonzero constant are free), and prove the rectangular form $\lceil \exp(U(\ln a, \ln c, \ln b))/2 \rceil \ge \lceil (abc)^{3/4}/2 \rceil$ for an $a \times b$ by $b \times c$ product. All theorems depend only on propext, Classical.choice and Quot.sound.

**3. Verification.** We built the needed part of the library (531 modules, including the proof of $\omega_F = 9/4$) and our modules with Lean v4.34.1 on macOS and Linux, and ran OpenAI's Comparator tool with the Lean kernel and with the independent nanoda kernel. Both OpenAI's MatrixExponent challenge and our NonscalarGateBound challenge passed every run. Logs are in the archive.

**4. Algorithmic consequences.** Under $\omega(1,k,1) = \max(2, 1 + k + 1/(4k))$: Zwick's APSP becomes $\tilde O(n^{5/2})$, Cohen–Lee–Song linear programming $\tilde O(n^{9/4})$, row/column dynamic matrix inverse $O(n^{3/2})$, and element-wise dynamic matrix inverse about $n^{1.3099}$ by the van den Brand–Nanongkai–Saranurak bound. We also give rough crossover estimates for Pass's constructive $\omega \le 9/4$ scheme under an explicit model.

The $\omega = 9/4$ and rectangular-exponent results and their formal proofs are OpenAI's. This deposit contributes the exposition, the Corollary 1.2 formalization and the independent re-check.

Files:
• exact_rectangular_matrix_multiplication.pdf — the paper (12 pages).
• omega-nine-fourths-kit-v1.zip — the three Lean 4 modules (lean/), the Comparator challenge and its configuration (lean/ComparatorChallenges/), the outputs of #print axioms and of the four Comparator runs (logs/), a script that rebuilds and re-checks everything from a fresh clone of openai/math at commit 3344da5 (scripts/verify_openai_math.sh), and the LaTeX source. See README.md.

The exposition and the Lean modules were written with substantial AI assistance; correctness of the formal results rests on the Lean kernel checks, which can be reproduced independently. Lean code and scripts in the zip are Apache-2.0-licensed (the licence of openai/math).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [omega-nine-fourths-kit-v1.zip](omega-nine-fourths-kit-v1.zip) | 217,383 | `8fb888ea0c81f783f3b9c91874aab394` |
| [exact_rectangular_matrix_multiplication.pdf](exact_rectangular_matrix_multiplication.pdf) | 185,316 | `c824f5e3ba18b7aeb77930b709f06209` |

## How to cite

```bibtex
@misc{pullagurla_omega_nine_fourths_kit,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact Rectangular Matrix Multiplication Exponents and Rigidity Over Every Commutative Ring: An Exposition of the Strong Minimum Principle on Spectral Tripods, Nonscalar Gate Formalization, and Algorithmic Consequences},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24528752},
  url          = {https://doi.org/10.5281/zenodo.24528752}
}
```
