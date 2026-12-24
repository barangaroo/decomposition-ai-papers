# Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 21 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25592447.svg)](https://doi.org/10.5281/zenodo.25592447)

- **Read:** [constant-width-5d-illumination-v2.pdf](constant-width-5d-illumination-v2.pdf) · [web page](https://decomposition.ai/papers/constant-width-5d-illumination/) · [Zenodo record](https://zenodo.org/records/25592447)
- **Cite:** [doi:10.5281/zenodo.25592447](https://doi.org/10.5281/zenodo.25592447) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** illumination problem, X-ray number, Hadwiger covering problem, bodies of constant width, convex geometry, Haar measure, computer-assisted proof, Lean 4

## Abstract

**Version 2.** We prove that every convex body $W \subset \mathbb{R}^5$ of constant width has illumination number $I(W) \le 21$, hence Hadwiger covering number $c(W) \le 21$ by the equivalence of illumination and covering (Bezdek and Khan, arXiv:1602.06040, Section 1; doi:10.1007/978-3-319-78434-2_1). Version 1 of this record proved $X(W) \le 12$ and $I(W) \le 24$; that result, its proof, its partial Lean 4 formalisation and its programs are kept unchanged. The proof is computer-assisted. It is posted as a preprint that has not been peer reviewed, to invite independent checking.

**What is new in version 2.** For an explicit set $D_{21}$ of $21$ unit directions in $\mathbb{R}^5$, given by integer rows, a Haar-random rotation $Q \in \mathrm{SO}(5)$ makes the directions $-Qp$, $p \in D_{21}$, illuminate $W$ with probability at least $3/5$ (Theorem 5). We also note that a body of constant width in $\mathbb{R}^5$ invariant under two reflections with independent normals has X-ray number $5$ (Proposition 10). New: Theorem 5, Lemmas 6–8, Computational result 9, Proposition 10, Tables 1–2, Figure 1, the data file of the $21$ rows, five new programs and a prior-work search dated 24 December 2026. The title now says $21$ in place of $24$.

**Background.** For bodies of constant width in $\mathbb{R}^5$, Bezdek and Kiss proved $X(W) \le 16$ (arXiv:0903.4830, Theorem 3.2; doi:10.4153/CMB-2009-037-0). Bondarenko, Prymak and Radchenko constructed $30$ antipodal points on $S^4$ with covering radius at most $\arccos\sqrt{2/5}$ (arXiv:2011.06398v3, Theorem 1; doi:10.4153/S0008439521001016), which gives $X(W) \le 15$ and $I(W) \le 30$. Version 1 of this record (doi:10.5281/zenodo.24834848) gave $X(W) \le 12$ and $I(W) \le 24$. On 24 December 2026 we searched arXiv, OpenAlex (works citing Bondarenko, Prymak and Radchenko), TheoremSearch, zbMATH Open, Zenodo, the Hexagon catalogue, GitHub and the web, and found no bound below $24$ for the illumination number in $\mathbb{R}^5$ other than this record; some automated queries were refused by rate limits, and the search log in the archive lists them. This is not a claim of priority. Related records: $\mathbb{R}^3$ (doi:10.5281/zenodo.24763919), $\mathbb{R}^4$ (doi:10.5281/zenodo.24805997); for $\mathbb{R}^3$ see also Wu and Zhang (arXiv:2612.18165).

**Method of Theorem 5.** As in our earlier records (probabilistic arguments of this kind go back to Schramm, 1988, doi:10.1112/S0025579300015175), we average over rotations. A normal cone whose smallest enclosing cap has squared sine radius at most $189/500$ is illuminated by every rotation, because the convex hull of the $21$ scaled rows contains the centred ball of squared radius $s_a > 189/500$ (facet enumeration). A wider normal cone has five contact normals and contains a spherical cap of explicit radius; the probability that a rotation fails on it is at most the measure of the set of unit vectors that no row approaches within the corresponding angle, and this is less than $4/5$ of the cap area on each of four bands of radii. The normal cones of positive measure and their antipodes have disjoint interiors, so the failure probability is at most $2/5$.

**Verification.** `bash reproduce.sh` runs the version-1 checks (a C99 integer certifier with six mutation tests, a standard-library Python verifier, the Lean build and kernel audit) and the new programs. Computational result 9 is checked twice by programs that share no code: facets by integer minors and by exact rational normals (both give the same rational $s_a$ and $156$ supporting facet subsets); hole bounds by two C99 programs in integer arithmetic on ten charts of $S^4$, with different subdivisions and area-element bounds. A stress file compares the two checks, tests base cases, compares with a Monte Carlo estimate and refuses 12 mutations. The version-1 Lean project (Lean v4.33.1, Mathlib v4.33.1; ten statements, standard axioms only) was rebuilt and its theorems were replayed through the Lean v4.37.0 kernel and independent checkers. Logs from a fresh unpacking of the archive are included.

**Scope and limits.** No main theorem is machine-checked as a whole. Theorem 1 is proved in Lean from two hypotheses that are established on paper and by computation; Theorem 5 and Proposition 10 are proved on paper with the finite computations checked by the programs. Specialists in convex geometry have not reviewed the paper; version 1 was read by an AI referee (a separate model instance, not a human reviewer), and version 2 by an independent AI reviewer with no access to the earlier work, who found no mathematical error; the changes it asked for are made. The $21$ directions were found by a numerical search that is not part of the proof. The bounds are not known to be sharp, and Theorem 5 gives no X-ray bound.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-5d-illumination-v2.pdf](constant-width-5d-illumination-v2.pdf) | 172,731 | `0b76393ea33dd374fb78e33c7aea75ea` |
| [constant-width-5d-illumination-v2.zip](constant-width-5d-illumination-v2.zip) | 311,582 | `1e22d7102d182624a0295cad43b596cb` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_5d_illumination,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 21 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25592447},
  url          = {https://doi.org/10.5281/zenodo.25592447}
}
```
