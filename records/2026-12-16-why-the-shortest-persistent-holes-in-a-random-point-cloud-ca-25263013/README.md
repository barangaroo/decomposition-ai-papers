# Why the shortest persistent holes in a random point cloud can come in groups

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25263013.svg)](https://doi.org/10.5281/zenodo.25263013)

- **Read:** [shortest-intervals.pdf](shortest-intervals.pdf) · [web page](https://decomposition.ai/papers/shortest-intervals/) · [Zenodo record](https://zenodo.org/records/25263013)
- **Cite:** [doi:10.5281/zenodo.25263013](https://doi.org/10.5281/zenodo.25263013) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Random Topology
- **Keywords:** persistent homology, point processes, extreme values

## Abstract

Distinct intervals in a Vietoris–Rips persistence diagram can share both endpoints even with all interpoint distances different. For independent samples from a continuous positive density on a compact convex body, the shortest positive Čech and Rips endpoint pairs have independent Poisson limits with multiplicity marks. The paper characterizes all possible Rips vectors over one field. Multiplicity is unbounded from degree three on, even for planar samples. Preprint, not peer reviewed.

**Earlier work.** Chenavier and Hirsch studied short additive lifetimes in bounded components. Counting each positive interval gives a compound Poisson law in the Rips degrees above one in their setting. The minimum exponents are unchanged. Heo studied the near-diagonal coefficients for Čech loops in dimensions two and three. The archive documents a search dated 16 December 2026 and its limitations. No priority is claimed.

**Method.** Relative homology describes how nearby changes interact. Integrating over nearly equal endpoint times gives the limiting rates. A geometric construction realizes the marks.

**Verification.** Run `python3 check.py`, `python3 fields.py`, `python3 rates.py` and `python3 stress.py` in `verify/`. The checks use exact arithmetic on finite examples and rational enclosures of rates. Timings on an Apple M5 Max are included.

**Limits.** The arguments are unformalized. No finite-sample accuracy or universal law for dependent particle systems is asserted. The scripts use the Python standard library, with Matplotlib for the optional illustration. Text is licensed CC BY 4.0 and code under the MIT license.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [shortest-intervals.zip](shortest-intervals.zip) | 228,001 | `92d8f3fb1414a4bc9c1fd0c0c56fc9b6` |
| [shortest-intervals.pdf](shortest-intervals.pdf) | 171,081 | `d4d943e8f38dddbb6dd27f5c5b8a023d` |

## How to cite

```bibtex
@misc{pullagurla_shortest_intervals,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Why the shortest persistent holes in a random point cloud can come in groups},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25263013},
  url          = {https://doi.org/10.5281/zenodo.25263013}
}
```
