# How large can persistent holes be when correlations match a Poisson process through fixed order?

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25263003.svg)](https://doi.org/10.5281/zenodo.25263003)

- **Read:** [poisson-correlations.pdf](poisson-correlations.pdf) · [web page](https://decomposition.ai/papers/poisson-correlations/) · [Zenodo record](https://zenodo.org/records/25263003)
- **Cite:** [doi:10.5281/zenodo.25263003](https://doi.org/10.5281/zenodo.25263003) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Random Topology
- **Keywords:** persistent homology, point processes, extreme values

## Abstract

For stationary point patterns of finite dependence range in dimension $d$, the scale $n^{1/(d(k-1)+j)}$ is sharp for the largest death-to-birth ratio in homology degree $1\le j<d$ when correlations through a fixed order $k\ge 2$ match those of a unit Poisson process. The paper characterizes the possible joint laws at these scales for Čech and Vietoris–Rips persistence. Preprint, not peer reviewed.

**Background.** Bobrowski, Kahle and Skraba obtained the smaller order $(\log n/\log\log n)^{1/j}$ for a Poisson sample. Bobrowski and Skraba give a limiting constant in the Čech setting. A search dated 16 December 2026 covered extreme cycles and truncated moment problems. No priority is claimed.

**Method.** The component-size argument builds on Bobrowski, Kahle and Skraba. A comparison of local and distant fillings gives a reduction to independent maxima. Two convex shapes control the geometry of each rare event. A change in the remaining local distribution restores the specified correlations.

**Verification.** Run `python3 check.py` and `python3 stress.py` in `verify/`. Together these took about three seconds on an Apple M5 Max. They check finite examples with exact arithmetic. The general proofs are on paper.

**Scope and limits.** The results allow degenerate limits and give no characterization of fluctuations below the stated scales. They do not identify a physical interaction law. The proofs are unformalized. The checks use the Python standard library. The optional illustration uses Matplotlib. The accompanying text is licensed CC BY 4.0 and code is under the MIT license.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [poisson-correlations.pdf](poisson-correlations.pdf) | 198,389 | `084a242ded8c76e1ba48bda913d1a49f` |
| [poisson-correlations.zip](poisson-correlations.zip) | 272,001 | `d06b9dc553f40f6cc082da819c9dead3` |

## How to cite

```bibtex
@misc{pullagurla_poisson_correlations,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How large can persistent holes be when correlations match a Poisson process through fixed order?},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25263003},
  url          = {https://doi.org/10.5281/zenodo.25263003}
}
```
