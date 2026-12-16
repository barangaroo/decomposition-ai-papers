# How often do holes in random point clouds persist across scales?

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25262995.svg)](https://doi.org/10.5281/zenodo.25262995)

- **Read:** [persistence-tails.pdf](persistence-tails.pdf) · [web page](https://decomposition.ai/papers/persistence-tails/) · [Zenodo record](https://zenodo.org/records/25262995)
- **Cite:** [doi:10.5281/zenodo.25262995](https://doi.org/10.5281/zenodo.25262995) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Random Topology
- **Keywords:** persistent homology, point processes, extreme values

## Abstract

For independent samples from a compact convex body with continuous positive density, the probability under the limiting law of a persistence ratio greater than $t$ has negative logarithm of order $t^j\log t$ in degree $1\le j<d$. Near one the limiting probability of a ratio below $1+x$ has order $\sqrt{x}$ for Čech and $x$ for Vietoris–Rips. The limiting law has locally bounded density away from one. No positive affine changes of the log-log ratios give a common limiting distribution across the two filtrations or a left-skewed Gumbel law in either. Preprint, not peer reviewed.

**Background.** Heo previously excluded the proposed Gumbel form for Čech loops in two and three dimensions. Bobrowski and Skraba studied limiting distributions with a death cutoff. Their later work gives a sharp vertex bound for binary Čech persistence, used here to evaluate the leading logarithmic right-tail coefficient in that case. Chenavier and Hirsch found different minimum exponents for additive lifetimes. The search on 16 December 2026 is documented with its limitations. No priority is claimed.

**Method.** The proof uses empty regions at entry times, a count of later cofaces, a connected component argument related to work of Bobrowski, Kahle and Skraba, and a block approximation for ranks.

**Verification.** Run `python3 check.py` and `python3 stress.py` in `verify/`. Each took under two seconds in a timed run on an Apple M5 Max. They test finite configurations with exact arithmetic. The general proofs are on paper.

**Scope and limits.** These estimates do not give a calibrated test on a finite sample or cover arbitrary dependent inputs. The proofs are unformalized. The scripts use the Python standard library. The optional figure uses Matplotlib. Text is licensed CC BY 4.0 and code is under the MIT license.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [persistence-tails.zip](persistence-tails.zip) | 209,855 | `9c9d1e320a2bcfc824a4c73d204b900d` |
| [persistence-tails.pdf](persistence-tails.pdf) | 155,506 | `c2c77526476f767ffaaaf889c4e8f370` |

## How to cite

```bibtex
@misc{pullagurla_persistence_tails,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How often do holes in random point clouds persist across scales?},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25262995},
  url          = {https://doi.org/10.5281/zenodo.25262995}
}
```
