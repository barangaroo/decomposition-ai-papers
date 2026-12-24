# The Rankin constant γ₆,₃ equals 4/√3, with E₆ and E₆* the only extremal lattices, conditional on Li's value of γ₅,₂

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573868.svg)](https://doi.org/10.5281/zenodo.25573868)

- **Read:** [rankin-constant-6-3-conditional.pdf](rankin-constant-6-3-conditional.pdf) · [web page](https://decomposition.ai/papers/rankin-constant-6-3-conditional/) · [Zenodo record](https://zenodo.org/records/25573868)
- **Cite:** [doi:10.5281/zenodo.25573868](https://doi.org/10.5281/zenodo.25573868) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** Rankin constant, Hermite-Rankin constant, E6 lattice, perfect forms, Voronoi theory, densest sublattice, geometry of numbers, conditional result

## Abstract

**Conditional result.** Assuming the value $\gamma_{5,2}=16^{1/5}$ proved in the unrefereed preprint of Zhixing Li (arXiv:2611.30885v1, Theorem 1.6), we prove that the Rankin constant $\gamma_{6,3}$, the largest value over $6$-dimensional lattices of determinant one of the squared minimal determinant of a $3$-dimensional sublattice, equals $4/\sqrt{3}$, and that a lattice attains it if and only if it is similar to $E_6$ or $E_6^*$. Under the same assumption the Bergé–Martinet constant is $\gamma'_{6,3}=4/\sqrt{3}$ and the constant $c_{6,3}$ of Sawatani, Watanabe and Okuda (Section 2) is $81/2$. Preprint, not peer reviewed.

**Background.** The strongest unconditional bounds in the literature are $4/\sqrt{3}\le\gamma_{6,3}\le\sqrt{6}$ (Sawatani, Watanabe and Okuda, doi:10.5802/jtnb.712, Proposition 3.2). Li's value of $\gamma_{5,2}$ with Rankin's inequality gives $\gamma_{6,3}\le(128/\sqrt{3})^{1/5}\approx2.364449$. Searches on 23 December 2026 covered arXiv, OpenAlex, Semantic Scholar, zbMATH Open, Zenodo, GitHub, the Hexagon repository and the web; some citation queries were rate limited. We found no earlier proof. This is not a claim of priority.

**Method.** The proof follows the perfect-cone method of Li. Rankin-type inequalities from the value of $\gamma_{5,2}$ exclude five of the seven perfect cones in dimension six; the $E_6^*$ cone gives only $E_6$. In the $E_6$ cone two exact identities among minimal vectors of $E_6^*$ show that every densest $3$-dimensional sublattice comes from one of $E_6^*$. A convexity argument bounds $\gamma_{6,3}$ and a second-variation argument gives uniqueness.

**Verification.** From the unpacked archive run `python3 verify/check.py` and `python3 verify/stress.py` with assertions enabled (Python 3.8 or later, standard library). Each took under two seconds on an Apple M5 Max. The two programs share no code and check in exact rational arithmetic the seven perfect forms, the shells of $E_6^*$, the identities for all roots and all relevant pairs of minimal vectors, all $2925$ triples of minimal vectors and every numerical inequality. They do not check the analytic steps.

**Scope and limits.** The main theorem and its corollaries depend on Li's unrefereed Theorem 1.6, which we read but did not check. The count of perfect forms (Barnes), Voronoi's covering and Rankin's attainment theorem are cited through later sources. The proofs are on paper, checked by AI referees and not by peer review; nothing is formalized. The code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rankin-constant-6-3-conditional.zip](rankin-constant-6-3-conditional.zip) | 188,670 | `8b2392ec5d378801b72d92ceb71c9ca3` |
| [rankin-constant-6-3-conditional.pdf](rankin-constant-6-3-conditional.pdf) | 153,859 | `22c873affd34f13c68af3994793e77a8` |

## How to cite

```bibtex
@misc{pullagurla_rankin_constant_6_3_conditional,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The Rankin constant γ₆,₃ equals 4/√3, with E₆ and E₆* the only extremal lattices, conditional on Li's value of γ₅,₂},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573868},
  url          = {https://doi.org/10.5281/zenodo.25573868}
}
```
