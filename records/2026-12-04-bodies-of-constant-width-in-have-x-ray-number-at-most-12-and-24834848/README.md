# Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 24 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24834848.svg)](https://doi.org/10.5281/zenodo.24834848)

- **Read:** [constant-width-5d-illumination.pdf](constant-width-5d-illumination.pdf) · [web page](https://decomposition.ai/papers/constant-width-5d-illumination/) · [Zenodo record](https://zenodo.org/records/24834848)
- **Cite:** [doi:10.5281/zenodo.24834848](https://doi.org/10.5281/zenodo.24834848) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** illumination problem, X-ray number, Hadwiger covering problem, bodies of constant width, convex geometry, computer-assisted proof, interval arithmetic, Lean 4

## Abstract

We prove that every convex body $W \subset \mathbb{R}^5$ of constant width has X-ray number $X(W) \le 12$ and illumination number $I(W) \le 24$. By Boltyanski's equivalence of illumination and covering, the Hadwiger covering number is also $c(W) \le 24$. More precisely, for an explicit set $L_{12}$ of $12$ lines in $\mathbb{R}^5$, a set of rotations $Q \in \mathrm{SO}(5)$ of positive Haar measure has the property that the lines $Q L_{12}$ X-ray $W$ and the $24$ directions $\pm Q\ell$ illuminate it. The proof is computer-assisted and only partly formalised in Lean 4 (see Verification). It is posted as a preprint that has not been peer reviewed, to invite independent checking.

**Background.** For bodies of constant width in $\mathbb{R}^5$, Bezdek and Kiss proved $X(W) \le 16$ (arXiv:0903.4830, Theorem 3.2; doi:10.4153/CMB-2009-037-0). Bondarenko, Prymak and Radchenko constructed $30$ antipodal points on $S^4$ with covering radius at most $\arccos\sqrt{2/5}$ (arXiv:2011.06398v3, Theorem 1; doi:10.4153/S0008439521001016), which gives $X(W) \le 15$ and $I(W) \le 30$. We found no earlier bound below these for all bodies of constant width in $\mathbb{R}^5$. We searched arXiv (including recent papers of Prymak and of Bondarenko and the math.MG listings to 3 December 2026), Semantic Scholar (works citing Bondarenko, Prymak and Radchenko, and works citing Bezdek and Kiss), Zenodo and the web on 4 December 2026; OpenAlex was not reachable that day. This is not a claim of priority. This record extends our records for $\mathbb{R}^3$ (doi:10.5281/zenodo.24763919) and $\mathbb{R}^4$ (doi:10.5281/zenodo.24805997).

**Method.** $L_{12}$ consists of eight lines with dihedral symmetry in a $3$-dimensional coordinate subspace and the four lines of a regular octagon in the complementary plane. As in the records for $\mathbb{R}^3$ and $\mathbb{R}^4$ (probabilistic arguments of this kind go back to Schramm, 1988), we average over random rotations: a rotation fails only on normal cones of $W$, and the normal cones of positive measure have total normalised measure at most $1/2$. Normal cones of measure zero lie in a hyperplane, have squared sine circumradius at most $3/8$ by a spherical Jung bound, and are handled by every rotation because the antipodal covering threshold of $L_{12}$ is $s_0 \ge 38267/100000 > 3/8$. For cones of positive measure, a lower bound on spherical volume in terms of the circumradius (from a contact simplex, a determinant bound and a gnomonic projection) is compared with the failure probability of a cap, which splits into a product over $S^2$ and $S^1$.

**Verification.** `bash reproduce.sh` compiles and runs a C99 certifier that uses only 64- and 128-bit integer arithmetic with outward rounding (no floating point, no libm), six mutation tests (changed copies that must fail), a Python verifier using only the standard library, and the Lean 4 build (Lean `v4.33.1`, Mathlib `v4.33.1`). Lean checks $10$ statements; each has the same kernel type in the solution file as in the challenge file and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean main theorem proves the conclusions for any $12$ unit vectors satisfying two hypotheses, a covering condition (`hCov`) and a volume inequality for normal cones of positive measure (`hPosVol`). That $L_{12}$ satisfies them is proved on paper, with the numerical inequalities checked by the certifier and by two Python programs with different grids. The full run took 44 s on an Apple M5 Max from a fresh unpacking of the archive; the logs are included.

**Scope and limits.** The main theorem is not machine-checked as a whole. Proved on paper only: the existence of the contact simplex, the step from the Lean spectral and determinant lemmas to the volume bound, the gnomonic volume bound, the reduction to caps, the product splitting and the symmetry reduction on $S^2$. No program links the certifier output to the Lean hypotheses. An AI referee (a separate model instance, not a human reviewer) read the argument and the code, reran the programs and wrote the second Python verifier, which needs `mpmath` and `numpy`; two errors it found were corrected. Specialists in convex geometry have not reviewed the paper. Schramm (1988) and Boltyanski (1960) were not read in full. The bounds are not known to be sharp.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-5d-illumination.pdf](constant-width-5d-illumination.pdf) | 113,319 | `0242a32a3cdc01ab89206587d2ef3cb6` |
| [constant-width-5d-illumination-v1.zip](constant-width-5d-illumination-v1.zip) | 210,631 | `28300f8e79b0b53f8554fb1067c2adbf` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_5d_illumination,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 24 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24834848},
  url          = {https://doi.org/10.5281/zenodo.24834848}
}
```
