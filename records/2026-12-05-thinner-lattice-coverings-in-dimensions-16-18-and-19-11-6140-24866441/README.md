# Thinner lattice coverings in dimensions 16, 18 and 19: Θ₁₆ ≤ 11.614026, Θ₁₈ ≤ 14.732716 and Θ₁₉ ≤ 18.464914

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24866441.svg)](https://doi.org/10.5281/zenodo.24866441)

- **Read:** [lattice-coverings-16-19.pdf](lattice-coverings-16-19.pdf) · [web page](https://decomposition.ai/papers/lattice-coverings-16-19/) · [Zenodo record](https://zenodo.org/records/24866441)
- **Cite:** [doi:10.5281/zenodo.24866441](https://doi.org/10.5281/zenodo.24866441) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** lattice covering, covering density, sphere covering, Delaunay subdivision, computer-assisted proof, exact arithmetic

## Abstract

We determine exactly the covering radii of three lattices of the form $L_{n,m}(c)=\mathbb{Z}^n+\mathbb{Z}\tfrac1m\mathbf{1}$ with quadratic form $|x|^2+c(\sum_i x_i)^2$, giving $\Theta_{16}\le\Theta(L_{16,6}(4/5))=11.6140256537\ldots$, $\Theta_{18}\le\Theta(L_{18,7}(5/4))=14.7327157527\ldots$ and $\Theta_{19}\le\Theta(L_{19,7}(1083/2500))=18.4649136406\ldots$ for the least density of a lattice covering of $\mathbb{R}^n$ by equal balls. Exact data: $\det G=23/60$, $47/98$, $23077/122500$; $\mu^2=23/15$, $1042817071/610276576$, $1842624983/1071875000$. Computer-assisted; preprint, not peer reviewed.

**Background.** Table 1 of Garber (arXiv:2611.28562v2) lists $A_{16}^*$ ($\Theta=15.310927$), $A_{18}^*$ ($21.840949$) and $A_{19}^{10}$ ($21.229200$) as the lattices with the least known covering densities in these dimensions; according to Garber the $A_{19}^{10}$ value is from Dutour Sikirić, Schürmann and Vallentin (doi:10.1215/00127094-2008-003). Our values are lower by $3.696901$, $7.108233$ and $2.764286$. We searched arXiv, Zenodo, the web and the works citing Dutour Sikirić–Schürmann–Vallentin (via Semantic Scholar) on 5 December 2026 and found no lattice covering in these dimensions below Garber's values. This is not a claim of priority. The author's earlier records (doi:10.5281/zenodo.24527166, 10.5281/zenodo.24534207, 10.5281/zenodo.24561130) treat other dimensions.

**Method.** The parameter $c$ was chosen by a numerical scan. Each covering radius is certified by a symmetry-reduced Delaunay subdivision: orbit representatives of the Delaunay polytopes, a triangulation of each, and for every boundary facet a lattice isometry to a neighbouring polytope. A generic-segment argument shows the images cover $\mathbb{R}^n$, which bounds $\mu$ by the largest circumradius; an empty-sphere check at the deepest polytope gives equality.

**Verification.** Two separately written verifiers (Python 3 standard library, exact integer and rational arithmetic for every check in the proof): `gate_verify_par.py` (Gram identity with $L_{n,m}(c)$, the covering argument, the empty deep sphere, a rational enclosure of $\Theta$) and `verify_delaunay_2_par.py` (empty sphere for every polytope, oriented boundary of each triangulation, facet-neighbour isometries). `python3 -I verify/run_all.py 4 19 16 18` runs both on every certificate, requires exit code 0 and asserts the stated exact values; from a fresh unzip on a heavily loaded Apple M5 Max (4 worker processes) both verifiers passed on the $n=16$ and $n=19$ certificates in about 33 and 34 minutes; for $n=18$ the archive contains the earlier passing runs of the same verifiers on the identical certificate (about 1.5 hours). Mutation tests (a deleted simplex; a redirected facet neighbour) are rejected by both verifiers.

**Scope and limits.** Upper bounds only; no optimality is claimed. The comparison is with lattice coverings. The verifiers check the certificates, not how they were found; both were written with AI assistance in the same lab, along different routes. A dimension-17 candidate is still being checked and is not included. Specialists have not reviewed the note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [lattice-coverings-16-19.pdf](lattice-coverings-16-19.pdf) | 81,839 | `0632bf0fbb33b17f2d88b89b1ac99676` |
| [lattice-coverings-16-19.zip](lattice-coverings-16-19.zip) | 18,198,202 | `8ceb2f9084f0b4db7b625bea5d043fb7` |

## How to cite

```bibtex
@misc{pullagurla_lattice_coverings_16_19,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Thinner lattice coverings in dimensions 16, 18 and 19: Θ₁₆ ≤ 11.614026, Θ₁₈ ≤ 14.732716 and Θ₁₉ ≤ 18.464914},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24866441},
  url          = {https://doi.org/10.5281/zenodo.24866441}
}
```
