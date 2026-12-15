# Bodies of constant width in ℝ⁴ have X-ray number 4 and illumination number at most 8 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24805997.svg)](https://doi.org/10.5281/zenodo.24805997)

- **Read:** [constant-width-4d-xray-illumination.pdf](constant-width-4d-xray-illumination.pdf) · [web page](https://decomposition.ai/papers/constant-width-4d-xray-illumination/) · [Zenodo record](https://zenodo.org/records/24805997)
- **Cite:** [doi:10.5281/zenodo.24805997](https://doi.org/10.5281/zenodo.24805997) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** illumination problem, X-ray number, Hadwiger covering problem, bodies of constant width, convex geometry, computer-assisted proof, interval arithmetic, Lean 4

## Abstract

We prove that every convex body $W \subset \mathbb{R}^4$ of constant width has X-ray number $X(W) = 4$ and illumination number $I(W) \le 8$. By Boltyanski's equivalence the Hadwiger covering number is also $c(W) \le 8$. More precisely, a set of rotations $Q \in \mathrm{SO}(4)$ of positive Haar measure has the property that the four coordinate lines $Q e_1, \dots, Q e_4$ X-ray $W$ and the eight directions $\pm Q e_j$ illuminate it. The proof is computer-assisted. It is posted as a preprint that has not been peer reviewed, to invite independent checking.

**Background.** For bodies of constant width in $\mathbb{R}^4$, Bezdek and Kiss proved $X(W) \le 6$ and $I(W) \le 12$ (arXiv:0903.4830, Theorem 3.2 and Corollary 3.3; doi:10.4153/CMB-2009-037-0). The survey of Bezdek and Khan records $4 \le X(W) \le 6$ and $5 \le I(W) \le 12$ in $\mathbb{R}^4$ (arXiv:1602.06040, Theorem 3.6 and Corollary 3.7). Bondarenko, Prymak and Radchenko improved the bounds in dimensions $5$ to $15$ and left dimension $4$ unchanged (arXiv:2011.06398). We found no earlier proof of $X(W) = 4$, or of any bound below $X(W) \le 6$ or $I(W) \le 12$, for all bodies of constant width in $\mathbb{R}^4$. We searched arXiv, OpenAlex and Semantic Scholar (including the works citing Bezdek and Kiss and Bondarenko, Prymak and Radchenko), Zenodo and the web on 3 and 4 December 2026. This is not a claim of priority.

**Method.** Normal cones of a body of constant width in $\mathbb{R}^4$ have spherical diameter at most $\pi/3$. The cones of positive measure are pairwise disjoint and disjoint from the negatives of one another, so their normalized measures sum to at most $1/2$. A random orthonormal frame fails on a cone $C$ only if each of its four axes is orthogonal to some point of $C$. The proof shows that this failure probability is less than twice the normalized measure of $C$ (Theorem 2), and that cones of measure zero contribute a null set of frames (Proposition 3.3). It extends the averaging argument of the three-dimensional record doi:10.5281/zenodo.24763919. Theorem 2 is proved analytically for minimal enclosing caps with $\sin^2 r \le 0.265$, and by three integer-arithmetic certifiers for $\sin^2 r \in [0.265, 3/8]$, using a spherical Jung analysis and gnomonic volume bounds.

**Verification.** `bash reproduce.sh` in the archive compiles and runs the three C99 certifiers with `clang -O3 -Wall -Wextra -Werror`. They use only 64- and 128-bit integer arithmetic with outward rounding, no floating point and no libm. The script then runs four mutation tests (corrupted certifiers must fail), builds the Lean 4 project (Lean `v4.33.1`, Mathlib `v4.33.1`) and checks it. Lean checks $11$ statements, each depending only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and each having the same kernel type in the solution file as in the challenge file. The full run took about 30 minutes on an Apple M5 Max; the log of a run from a fresh unpacking of the archive is included.

**Scope and limits.** The main theorem is not machine-checked as a whole. The Lean main theorem takes Theorem 2 and Proposition 3.3 as hypotheses; they are proved on paper and by the certifiers. Several steps are proved on paper only, listed in Section 5 of the paper. These include Proposition 3.3, the gnomonic volume bounds, the asymmetric slab bound and the range $\sin^2 r \le 0.265$. Some certified bands pass by small margins: on one band the bound is $0.009000$ against a budget of $0.009013$. The thresholds passed between the certifiers are copied by hand. An independent AI referee (a separate model instance, not a human reviewer) read the argument and the code, re-derived most analytic constants and reran two of the three certifiers; its requested changes were applied and checked by a second AI referee. Specialists in convex geometry have not reviewed the paper. Schramm (1988) and Dekster (1995) were not read in full.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-4d-xray-illumination.zip](constant-width-4d-xray-illumination.zip) | 296,228 | `98f63da7bf75f85de9bdf462839345b1` |
| [constant-width-4d-xray-illumination.pdf](constant-width-4d-xray-illumination.pdf) | 188,438 | `50ae99e6d5eecebf3e0b4d8520c9220a` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_4d_xray_illumination,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bodies of constant width in ℝ⁴ have X-ray number 4 and illumination number at most 8 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24805997},
  url          = {https://doi.org/10.5281/zenodo.24805997}
}
```
