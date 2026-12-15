# An explicit near-cube radius for Hadwiger's covering problem: c(K) ≤ 2ⁿ − 1 when (1 − 1/(8n))[−1,1]ⁿ ⊆ T(K) ⊆ [−1,1]ⁿ and K is not a parallelotope (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24763703.svg)](https://doi.org/10.5281/zenodo.24763703)

- **Read:** [hadwiger-near-cube-explicit.pdf](hadwiger-near-cube-explicit.pdf) · [web page](https://decomposition.ai/papers/hadwiger-near-cube-explicit/) · [Zenodo record](https://zenodo.org/records/24763703)
- **Cite:** [doi:10.5281/zenodo.24763703](https://doi.org/10.5281/zenodo.24763703) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, Banach-Mazur distance, cube, homothetic covering, Lean 4, formal verification

## Abstract

Let $Q_n = [-1,1]^n$ and let $K \subset \mathbb{R}^n$, $n \ge 2$, be a convex body that is not a parallelotope. We prove that if $(1-\frac{1}{8n})\,Q_n \subseteq A(K)+b \subseteq Q_n$ for some invertible linear map $A$ and vector $b$, then $\partial K$ is illuminated by $2^n-1$ directions and $K$ is covered by $2^n-1$ smaller positive homothets of itself with one common ratio, so $I(K) = c(K) \le 2^n-1$. In terms of the Banach–Mazur distance (non-symmetric definition) this holds whenever $d_{BM}(K,Q_n) < 1+\frac{1}{16n-1}$; the concentric hypothesis implies $d_{BM}(K,Q_n) \le 1+\frac{1}{8n-1}$, but we do not prove the theorem for that whole ball. We also prove the difference-body form: if $(1-\frac{1}{16n})\,Q_n \subseteq A(\frac{1}{2}(K-K)) \subseteq Q_n$, then $c(K) \le 2^n-1$.

**Relation to Livshyts–Tikhomirov.** Livshyts and Tikhomirov (Discrete Comput. Geom. 63 (2020); arXiv:1710.05070) proved, for $n \ge 3$, that $I(K) \le 2^n-1$ for every non-parallelotope with $d_{BM}(K,Q_n) \le 1+\delta(n)$, where $\delta(n)>0$ is not explicit; they give no value, even for $n=3$. This record gives the first explicit radius we know of. The construction follows theirs: $2^n-2$ directions near the sign vectors, some coordinates scaled by $\theta=\frac{1}{4}$, plus one direction replacing two adjacent sign vectors. The new part is a proof with explicit constants (a localization step, a coercivity estimate on $\{\pm 1\}^{n-1}$ that replaces continuity arguments, and a contraction step). For $n=2$ the statement follows from Levi's theorem (1955).

**The case $\mathbb{R}^3$.** A separate argument of the same kind gives a larger neighbourhood in $\mathbb{R}^3$: if $\frac{19}{20}Q_3 \subseteq A(K)+b \subseteq Q_3$ (or $\frac{39}{40}Q_3 \subseteq A(\frac{1}{2}(K-K)) \subseteq Q_3$) and $K$ is not a parallelepiped, then $c(K) \le 7$; in Banach–Mazur terms this covers $d_{BM}(K,Q_3) < \frac{40}{39}$. As a corollary with a very small constant, if $\frac{1}{2}(K-K)$ is in John's position and its mean half-width exceeds $\frac{3}{2}-10^{-12}$ (the maximum $\frac{3}{2}$ is attained only by parallelepipeds, Aiger–Har-Peled–Žužić), then it is within the $\frac{39}{40}$ neighbourhood and $c(K) \le 7$.

**Formal verification.** Theorems for all $n \ge 2$ and for $\mathbb{R}^3$ are proved in Lean 4 (v4.33.1, Mathlib v4.33.1) with no `sorry`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. The audited interface is two challenge files written with Mathlib definitions only: `NearCubeNdChallenge.lean` (Theorem A and the difference-body form, covering and illumination) and `NearCubeChallenge.lean` (the $\mathbb{R}^3$ theorem, four forms). A kernel check confirms that each proved theorem has exactly the type of its challenge statement. The difference-body stability lemma and the John-position corollary are internal Lean lemmas stated with project definitions; the Banach–Mazur reformulation is proved on paper only. The $n$-dimensional project depends only on Mathlib. The $\mathbb{R}^3$ project builds on the unchanged Lean formalization of Aiger, Har-Peled and Žužić (arXiv:2611.32334) and uses one file from our earlier record (doi:10.5281/zenodo.24734429).

How to verify: in `lean_nd/` and `lean_3d/` run `lake exe cache get`, then `lake build NearCubeNdChallenge NearCubeNdSolution` (respectively `lake build NearCubeChallenge NearCubeSolution`), then `lake env lean audit/Axioms.lean` and `lake env lean audit/CompareTypes.lean`. Builds take about $35$ s and $130$ s on an Apple Silicon Mac after the Mathlib cache. Two numerical scripts in `verify/` (about $1$ s and $4$ s) are sanity checks, not part of the proof.

Literature search (3 December 2026): we checked all 7 works citing Livshyts–Tikhomirov in OpenAlex and searched arXiv, OpenAlex and the web (including work by Naszódi and Bezdek) for later explicit radii; we found none. One citing 2026 thesis (Ivanov, University of Calgary) could not be accessed. This is a report of our search, not a claim of priority.

Limits: we do not know whether the radius is optimal; Hadwiger's conjecture far from the cube is not addressed. Specialists have not reviewed this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger-near-cube-explicit.pdf](hadwiger-near-cube-explicit.pdf) | 107,874 | `4ecad6953c762a0f06a86d3c2a9eae63` |
| [hadwiger-near-cube-explicit.zip](hadwiger-near-cube-explicit.zip) | 490,447 | `7c898e2d65c68a338ec200c0a80dc240` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_near_cube_explicit,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An explicit near-cube radius for Hadwiger's covering problem: c(K) ≤ 2ⁿ − 1 when (1 − 1/(8n))[−1,1]ⁿ ⊆ T(K) ⊆ [−1,1]ⁿ and K is not a parallelotope (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24763703},
  url          = {https://doi.org/10.5281/zenodo.24763703}
}
```
