# Exact Motzkin density for almost all sets of d+2 missing differences in ℤᵈ

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-12 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25127751.svg)](https://doi.org/10.5281/zenodo.25127751)

- **Read:** [motzkin-generic-density.pdf](motzkin-generic-density.pdf) · [web page](https://decomposition.ai/papers/motzkin-generic-density/) · [Zenodo record](https://zenodo.org/records/25127751)
- **Cite:** [doi:10.5281/zenodo.25127751](https://doi.org/10.5281/zenodo.25127751) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** Motzkin problem, sets with missing differences, kappa value, character bound, almost all, independence ratio, Cayley graphs of abelian groups

## Abstract

For fixed $d \ge 1$ and $r = d + 2$, we prove that among the ordered $r$-tuples $D$ of vectors in $[-B,B]^d \cap \mathbb{Z}^d$, all but $O_d(B^{dr - 1/20})$ satisfy $\delta(D) = \max_{\theta \in (\mathbb{R}/\mathbb{Z})^d} \min_{a \in D} \|a \cdot \theta\|$, where $\delta(D)$ is the supremal upper density of a subset of $\mathbb{Z}^d$ with no difference in $D$ and $\|\cdot\|$ is the distance to the nearest integer. In these cases a rational character and an interval of residues in its finite image give a periodic set attaining the optimum. The count includes tuples generating proper sublattices. Thus the character bound (the kappa value) is the exact density for almost all sets of $d + 2$ missing differences, a regime (relation rank two, $d \ge 2$) not covered by the methods of Candela, Chamizo and Córdoba. The proof is on paper. Preprint, not peer reviewed.

**Background.** The kappa value is a lower bound for the density, studied for Motzkin's problem in $\mathbb{Z}$ since Cantor and Gordon (1973); for three integer differences, equality is a conjecture of Haralambis (Conjecture 3 in Liu and Robinson, arXiv:1611.03940v2), for which Davis and GPT-6.2 Astra posted an unrefereed proof for all triples of distinct positive integers. Candela, Chamizo and Córdoba (arXiv:2408.09301v4) reduce the problem in compact abelian groups to quotients by relation lattices, ask about rationality and periodic attainment (Questions 2.8 and 2.10), and treat relation ranks one and $r - 1$. Our earlier preprints treat up to three differences generating an infinite subgroup (doi:10.5281/zenodo.25078174) and families and a bounded census of four planar differences (doi:10.5281/zenodo.25118332). We found no earlier density-one result in any dimension. Searched on 12 December 2026: arXiv, OpenAlex (including works citing the source paper), Zenodo, GitHub and the web; logs in the archive. This is not a claim of priority.

**Method.** An optimal set gives a translation-invariant random independent set; complementing its bit on odd coordinate sums turns the upper bound into a lower bound for change probabilities. In a normalized frame where a minimizing parity point is $(1,1)$, two directions $u$, $v$ (a supporting normal and a normal separating an opposite-sign parity point) are rounded at random to a finite grid, preserving their means, and the grid edges are realized by words of single and paired coordinate steps whose expected counts are exact. A cochain argument with odd periods forces at least $A$ disagreements on each grid, which gives the exact bound under three explicit inequalities. Counting the matrices where these inequalities fail, and the kernels with short vectors, gives the exceptional proportion $O_d(B^{-1/20})$. The orientation of a dual graph follows Davis and GPT-6.2 Astra; the two-direction frame follows our earlier preprint.

**Verification.** The proof is analytic and combinatorial and needs no computation. An illustrative script, `python3 verify/sanity.py` (about 1 minute on an Apple M5 Max, standard library, exact arithmetic), checks two combinatorial steps on small cases: the minimum number of disagreements on every grid with $A \le 6$ is exactly $A$ (exhaustive), and the single-step and pair inequalities hold on small tori; `sh verify/mutation.sh` shows that two corrupted variants fail. These checks are not part of the proof.

**Scope and limits.** The estimate is for fixed $d$ and growing boxes, and gives no classification of the exceptions; whether the equality holds for every set of four differences generating $\mathbb{Z}^2$ is open. The argument has been checked by independent AI referees but not formalized or peer reviewed. Cantor–Gordon and Haralambis are cited as in Candela–Chamizo–Córdoba. Code MIT licence; text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [motzkin-generic-density.pdf](motzkin-generic-density.pdf) | 93,092 | `7385a2e3d1da3c98d1ce35322a920eec` |
| [motzkin-generic-density.zip](motzkin-generic-density.zip) | 141,236 | `031b18b63df50bb933b863d7017262e9` |

## How to cite

```bibtex
@misc{pullagurla_motzkin_generic_density,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact Motzkin density for almost all sets of d+2 missing differences in ℤᵈ},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25127751},
  url          = {https://doi.org/10.5281/zenodo.25127751}
}
```
