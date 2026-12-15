# Bodies of constant width in ℝ³ can be illuminated by four directions

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-03 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763919.svg)](https://doi.org/10.5281/zenodo.24763919)

- **Read:** [constant-width-3d-illumination.pdf](constant-width-3d-illumination.pdf) · [web page](https://decomposition.ai/papers/constant-width-3d-illumination/) · [Zenodo record](https://zenodo.org/records/24763919)
- **Cite:** [doi:10.5281/zenodo.24763919](https://doi.org/10.5281/zenodo.24763919) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** illumination problem, Hadwiger covering problem, bodies of constant width, convex geometry, computer-assisted proof, interval arithmetic, exact integer arithmetic

## Abstract

We prove that every convex body $K \subset \mathbb{R}^3$ of constant width is illuminated by four directions. Since no convex body in $\mathbb{R}^3$ is illuminated by three directions, the illumination number is $I(K) = 4$, and by Boltyanski's equivalence the Hadwiger covering number is $c(K) = 4$. The proof is computer-assisted. It is posted as a preprint that has not been peer reviewed, to invite independent checking.

**Background.** For bodies of constant width in $\mathbb{R}^3$ the bound $I(K) \le 6$ was proved by Lassak (1997), Weißbach (1996) and Bezdek, Lángi, Naszódi and Papez (Ball-polyhedra, doi:10.1007/s00454-007-1334-7); it also follows from the theorem of Bezdek and Kiss (arXiv:0903.4830) that the X-ray number is $3$. The value $4$ is Conjecture 2.7 in the survey of Bezdek and Khan (arXiv:1602.06040), where the bound $6$ is Theorem 2.6. Related work on constant width in other dimensions (Schramm 1988; Bondarenko, Prymak and Radchenko, arXiv:2011.06398; Arman, Bondarenko and Prymak, arXiv:2304.10418; Glazyrin, arXiv:2305.04485) does not give a bound below $6$ in $\mathbb{R}^3$. We found no earlier proof of $I(K) = 4$, or of any bound below $6$, for all bodies of constant width in $\mathbb{R}^3$ (arXiv, OpenAlex including works citing Bezdek and Kiss, and a web search, 3 December 2026); this is not a claim of priority.

**Method.** Let $\delta_{\max}(K)$ be the largest spherical diameter of a normal cone of $K$; the proof splits at $\delta_0 = 2\arcsin(105/233) \approx 53.570^\circ$. If $\delta_{\max}(K) \le \delta_0$, a measure argument on $\mathrm{SO}(3)$ shows that a set of rotated regular tetrahedra of positive Haar measure illuminates $K$. This needs $4\pi p_4(C) < 2\sigma(C)$ for every spherically convex set $C$ of diameter at most $\delta_0$, where $p_4(C)$ is the probability that a random rotated tetrahedron fails on $C$; the inequality is reduced to four parameters and checked by an exact branch-and-bound program. If $\delta_{\max}(K) \ge \delta_0$, $K$ is normalized by six exact rational boundary points, and a second program certifies that, over a partition of the remaining three-parameter family of bodies, one fixed quadruple of integer directions illuminates every boundary point.

**Verification.** Both certifiers are single C files using only 64-bit, 128-bit and 256-bit integer arithmetic with outward rounding (no floating point, no libm). Compile with `clang -O3 -Wall -Wextra -Werror -pthread` and run `./certify_branch_a 16` and `./certify_branch_b 16 branch_b_witnesses.txt`. On an Apple M5 Max with $16$ threads, Branch A took $1227$ s and Branch B took $368$ s (run from a fresh unzip of the archive), each with $0$ failures and exact volume bookkeeping of the leaf boxes. The Branch B witness file stores only the outer three-dimensional tree ($2{,}725$ leaves) and one direction quadruple per certified leaf; the inner six-dimensional subdivision (about $98$ million leaves) is recomputed by the certifier. The archive contains the paper, both certifiers, the witness file and its generator, run logs, and a separate floating-point sanity check that is not part of the proof.

**Limits.** The theorem depends on the correctness of the two certifiers (about $2{,}700$ lines of C), the compiler and the hardware. An independent referee read the argument and code, reran both certifiers with matching counts and mutation-tested the Branch B certifier; this version applies the referee's corrections, including a two-line fix to the Branch A certifier that did not change any count. Specialists in convex geometry have not reviewed the paper.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-3d-illumination.zip](constant-width-3d-illumination.zip) | 288,110 | `bf51e5e502d3fbaa192aea7fd5c3a4ea` |
| [constant-width-3d-illumination.pdf](constant-width-3d-illumination.pdf) | 159,137 | `f75285d7a039a0dd4de6c791730de244` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_3d_illumination,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bodies of constant width in ℝ³ can be illuminated by four directions},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24763919},
  url          = {https://doi.org/10.5281/zenodo.24763919}
}
```
