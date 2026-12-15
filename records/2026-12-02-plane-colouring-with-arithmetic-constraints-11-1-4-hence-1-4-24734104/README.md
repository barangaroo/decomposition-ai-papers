# Plane colouring with arithmetic constraints: χ(ℚ × ℚ(√11), 1) = 4, hence χ(ℚ × ℝ, 1) ≥ 4, and exact off-diagonal six-colourings for d ∈ [0.3023, 0.3028] ∪ [0.3132, 0.6671]

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734104.svg)](https://doi.org/10.5281/zenodo.24734104)

- **Read:** [plane-colouring-arithmetic.pdf](plane-colouring-arithmetic.pdf) · [web page](https://decomposition.ai/papers/plane-colouring-arithmetic/) · [Zenodo record](https://zenodo.org/records/24734104)
- **Cite:** [doi:10.5281/zenodo.24734104](https://doi.org/10.5281/zenodo.24734104) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of the plane, Hadwiger-Nelson problem, unit-distance graphs, off-diagonal colourings, rational points, number fields, computer-assisted proof, exact arithmetic

## Abstract

Four statements about colouring subsets of the plane, each with a finite certificate and verifiers that need only the Python standard library.

- **(A) Off-diagonal six-colourings (computational result, exact).** Six periodic polygonal tilings with rational vertices give colourings of the plane with six colours in which colours $1$–$5$ contain no two points at distance $1$ and colour $6$ contains no two points at distance $d$, for every $d \in [3023/10000,\, 757/2500] \cup [783/2500,\, 6671/10000]$, that is $d \in [0.3023, 0.3028] \cup [0.3132, 0.6671]$. Two separately written programs check each tiling in exact rational arithmetic (tiling of the plane, diameters, separations) and report the same extremal values; for colours $1$–$5$ the squared diameters are at most $0.99998000\ldots$ and the squared separations at least $1.00002000\ldots$. The published range is $[0.354, 0.657]$ (Mundinger, Pokutta, Spiegel, Zimmer, arXiv:2404.05509). An unrefereed Zenodo record of 10 November 2026 (C. Crocker, doi:10.5281/zenodo.24098033) reports $[0.32113, 0.39188]$ and $[0.655, 0.6719]$. Relative to both, this record adds $[0.3023, 0.3028] \cup [0.3132, 0.32113)$; its upper end $0.6671$ is below $0.6719$.
- **(B) Two vertical generators force a fourth colour (theorem).** A $68$-vertex, $150$-edge, triangle-free, vertex-critical graph shows $\chi(\mathbb{Z} \times (\mathbb{Z} + \sqrt{11}\,\mathbb{Z}), 30) = 4$, while $\chi(\mathbb{Z} \times \sqrt{N}\,\mathbb{Z}, d) \le 3$ for every squarefree $N$ and every integer $d$, with equality for $N = 3$, $d = 30$. This answers in the negative the question, asked after Theorem 2.1 of Axenovich, Choi, Lastrina, McKay, Smith and Stanton (Graphs Combin. 30, 2014), whether several radicals can need more colours than the worst single radical at the same distance. With their Theorem 2.3 for the upper bound it gives $\chi(\mathbb{Q} \times \mathbb{Q}(\sqrt{11}), 1) = 4$, hence $\chi(\mathbb{Q} \times \mathbb{R}, 1) \ge 4$; that paper knows $\chi(\mathbb{Q} \times \mathbb{R}, 1) \ge 3$ and asks whether it equals $4$.
- **(C) A second proof (theorem).** A $101$-vertex, $210$-edge graph gives $\chi(\mathbb{Z} \times (\sqrt{3}\,\mathbb{Z} + \sqrt{5}\,\mathbb{Z}), 42) = 4$, hence $\chi(\mathbb{Q} \times (\sqrt{3}\,\mathbb{Q} + \sqrt{5}\,\mathbb{Q}), 1) = 4$.
- **(D) A remark on S. Galán's split-place method.** If complex units $u_j$ have rational traces and $D$ is the lcm of the trace denominators, a $6$-chromatic unit-distance graph in $\mathbb{Z}[1/D][u_j, u_j^{-1}]$ needs $30 \mid D$; for the Polymath16 rotations $\omega_t$ this reads $30 \mid \operatorname{lcm}(t_j)$. The method and the values $\chi(H_4) = 4$, $\chi(H_9) = 3$ are Galán's; added here are an explicit $5$-colouring of $H_{25}$, giving $\chi(H_{25}) = 5$, and the packaged statement.

How to verify: `python3 verify/run_all.py` (standard library; about 7 minutes with two parallel jobs on a laptop; `--quick` runs (B)–(D) in a few seconds). The colourability checks for (B), (C) and $H_{25}$ also run CaDiCaL when `python-sat` is installed.

What this does not show: $\chi(\mathbb{Q} \times \mathbb{R}, 1) = 4$ remains open; only the lower bound is proved. For (C) the lower bound rests on the finite certificate; the character-lemma argument in the lab note was not independently checked. (D) is a necessary condition, and no $5$- or $6$-chromatic graph in these rings is given. Optimality in (A) is not claimed. No specialist has reviewed this record.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [plane-colouring-arithmetic.pdf](plane-colouring-arithmetic.pdf) | 100,867 | `7bae5e5408ed4dadfd6cda488179e16e` |
| [plane-colouring-arithmetic-v1.zip](plane-colouring-arithmetic-v1.zip) | 385,948 | `c6cfd0205b942404683e00fa178fcc25` |

## How to cite

```bibtex
@misc{pullagurla_plane_colouring_arithmetic,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Plane colouring with arithmetic constraints: χ(ℚ × ℚ(√11), 1) = 4, hence χ(ℚ × ℝ, 1) ≥ 4, and exact off-diagonal six-colourings for d ∈ [0.3023, 0.3028] ∪ [0.3132, 0.6671]},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24734104},
  url          = {https://doi.org/10.5281/zenodo.24734104}
}
```
