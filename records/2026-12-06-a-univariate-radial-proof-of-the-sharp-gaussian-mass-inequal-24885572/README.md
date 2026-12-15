# A univariate radial proof of the sharp Gaussian-mass inequality for weakly stable lattices in dimensions n ≤ 8 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885572.svg)](https://doi.org/10.5281/zenodo.24885572)

- **Read:** [rsd-radial-sturm-n8.pdf](rsd-radial-sturm-n8.pdf) · [web page](https://decomposition.ai/papers/rsd-radial-sturm-n8/) · [Zenodo record](https://zenodo.org/records/24885572)
- **Cite:** [doi:10.5281/zenodo.24885572](https://doi.org/10.5281/zenodo.24885572) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** reverse Minkowski, Gaussian mass, stable lattices, Sturm sequences, sum of squares, computer-assisted proof

## Abstract

**Preprint, not peer reviewed; computer-assisted.** For $1\le n\le 8$, every full-rank lattice $L\subset\mathbb{R}^n$ with $\det(L')\ge 1$ for all sublattices $L'\subseteq L$, and every $t>0$, we prove $\Theta_L(t)\le\Theta_{\mathbb{Z}^n}(t)$ with equality for some $t>0$ iff $L\cong\mathbb{Z}^n$, by a short univariate argument (39 polynomials of odd degree $\le 9$). We also prove $\Delta_X\Theta_L(t)>0$ without assuming stationarity for unit-covolume lattices with $\lambda_1(L)\ge1$, $\lambda_1(L^*)\ge1$ in $n\in\{5,6\}$.

**Background.** The case $n\le 4$ is due to Regev and Stephens-Davidowitz (arXiv:1611.05979v6, Theorem 1.6; Ann. of Math. 199 (2024)). The statement for $n\le 8$ is contained in the companion record on dimensions $n\le 12$; this record gives a different and lighter proof for $n\le 8$ and is not a stronger result. Kominers (arXiv:2605.26803v1) shows that no single scalar Poisson certificate proves the inequality for $n\ge 8$; the argument here is not of that form. Searches dated 6 December 2026 found no earlier proof for general lattices with $n\ge 5$; this is not a claim of priority.

**Method.** A rank-1 directional second variation along a shortest vector, combined with the boundary-splitting induction of Regev and Stephens-Davidowitz, reduces the claim to univariate polynomial inequalities, certified by Sturm sequences and exact sum-of-squares identities over $\mathbb{Q}$.

**Verification.** From the archive root run `python3 verify_sturm_n5_n8.py`, `verify_sos_n5_n8.py`, `verify_sturm.py`, `verify_sos.py` (standard library, exact arithmetic; each under one second on an Apple M5 Max) and `python3 referee/independent_check.py`. Logs are in `logs/`.

**Scope and limits.** Dimensions $n\le 8$ only. The reduction steps are paper proofs, reviewed by one independent AI referee, not a human referee. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rsd-radial-sturm-n8.pdf](rsd-radial-sturm-n8.pdf) | 147,790 | `bd5515acb48dfb5f31895b3aee254ca0` |
| [rsd-radial-sturm-n8-v1.zip](rsd-radial-sturm-n8-v1.zip) | 401,119 | `20e4fcff9e41511336f901fb76a60122` |

## How to cite

```bibtex
@misc{pullagurla_rsd_radial_sturm_n8,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A univariate radial proof of the sharp Gaussian-mass inequality for weakly stable lattices in dimensions n ≤ 8 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24885572},
  url          = {https://doi.org/10.5281/zenodo.24885572}
}
```
