# Gluing linearized polynomials along coordinate cylinders: across dimensions, no constant multiple of the Reed–Solomon degree bound suffices

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1.1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25472351.svg)](https://doi.org/10.5281/zenodo.25472351)

- **Read:** [cylinder-gluing-rank-metric-codes.pdf](cylinder-gluing-rank-metric-codes.pdf) · [web page](https://decomposition.ai/papers/cylinder-gluing-rank-metric-codes/) · [Zenodo record](https://zenodo.org/records/25472351)
- **Cite:** [doi:10.5281/zenodo.25472351](https://doi.org/10.5281/zenodo.25472351) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** Gabidulin codes, linearized polynomials, rank-metric codes, sum-rank metric, linearized Reed-Solomon codes, tensor codes, coordinate cylinders, cylinder gluing, polynomial interpolation

## Abstract

A cylinder in a grid $S_1\times\dots\times S_m$ fixes the coordinates in a set $I$ to a point of a base $W\subseteq\prod_{i\in I}S_i$. For Reed–Solomon codes, compatible data of degree less than $h_j$ on finitely many cylinders extend to one polynomial of degree less than $h_j$ in each variable as soon as $h_i\ge\max\{1,\sigma_i\}$, where $\sigma_i=\sum_{\alpha:\,i\in I_\alpha}w_\alpha$ is the sum of the interpolation bounds of the cylinders through coordinate $i$ (doi:10.5281/zenodo.25454467, Theorem 1; a preprint by the same author, not peer reviewed). We show that this fails for multivariate linearized polynomials, that is for tensor products of Gabidulin codes, with interpolation bounds measured by $q$-degree. For every prime power $q$, every $m\ge2$ and $w\ge1$ there are $\mathbb{F}_q$-linearly independent sets $S_i\subseteq\mathbb{F}_{q^n}$, $m$ hyperplane cylinders over a common $w$-element base and one $w^m$-point cylinder with linearized interpolation bound $w$, so $\sigma_i=2w$, such that at $h_i=2w+c$ the compatible data exceed the image of the tensor code by at least $w^m-\binom{w+c+m-1}{m}$ dimensions. Hence every $1\le h_i<\sigma_i$ fails (Theorem 6(2)), and so does $h_i=\sigma_i$ for all $m,w\ge2$; at $m=2$ no fixed additive offset suffices; for every $m$ and every factor $\alpha<(1+(m!)^{1/m})/2$ the bound $\lfloor\alpha\sigma_i\rfloor$ fails for large $w$, so no constant multiple of $\sigma_i$ suffices; families of lines fail for every $m\ge3$; and the same holds for linearized Reed–Solomon (sum-rank) codes. Preprint, not peer reviewed.

**Background.** The Reed–Solomon threshold and its sharpness are Theorems 1 and 2 of doi:10.5281/zenodo.25454467. Dual codes of Gabidulin and linearized Reed–Solomon codes are known: Gabidulin (1985, as cited by Martínez-Peñas and Kschischang), Martínez-Peñas and Kschischang, IEEE Trans. Inform. Theory 65 (2019), Theorem 4 (arXiv:1805.03789), and Caruso and Durand, Des. Codes Cryptogr. 91 (2023), Theorem 5.6 (arXiv:2110.12675). We give self-contained proofs of these duals and of the skew Reed–Solomon dual, used in the verification. The support bound $|T_i|\le h_i$ for arbitrary linear codes (Proposition 2) also appears, with proof, in the companion preprint doi:10.5281/zenodo.25461803 by the same author (cylinder gluing for general linear codes, products of curves and symmetric polynomials), released at the same time; we make no separate claim for it. The multivariate linearized polynomials here (one argument per coordinate) differ from the linearized multivariate skew polynomials of Martínez-Peñas, Linear Algebra Appl. 637 (2022) (arXiv:2001.01273), whose variables act on one argument; no result of that paper is used. Proposition 9 on slices of free skew polynomials follows from the evaluation formula of Martínez-Peñas and Kschischang, J. Algebra 525 (2019), Theorem 2 (arXiv:1710.09606). We found no earlier study of cylinder gluing for Gabidulin, linearized Reed–Solomon or skew polynomial codes (arXiv, OpenAlex including citers of the sources, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority.

**Method.** Vanishing on a $w$-dimensional $\mathbb{F}_q$-subspace $V$ factors through composition with its subspace polynomial $\tau_V$. The points of the $w^m$-point cylinder are chosen in cosets $x_k+V$ so that all their coordinates have the same image $u_k$ under $\tau_V$ while linearized interpolation with bound $w$ still holds; an inclusion–exclusion identity for multi-additive polynomials makes this choice possible. The restriction of the tensor code to that cylinder is then spanned by the functions $u_k^{q^{t_1}+\dots+q^{t_m}}$, which depend only on the multiset $\{t_i\}$. Figure 1 shows the family for $m=w=2$ and the growing factor $(1+(m!)^{1/m})/2$.

**Verification.** The proofs are on paper. `verify/check.py` checks, in exact $\mathrm{GF}(p^n)$ arithmetic, the duals, the support bound (running its construction on every vector of a basis of the compatible data, 145 vectors in 12 cases) and witnesses of Theorem 6 over $\mathrm{GF}(2^6)$, $\mathrm{GF}(2^{12})$, $\mathrm{GF}(2^{20})$, $\mathrm{GF}(2^{10})$, $\mathrm{GF}(2^{18})$ for $(m,w)=(2,2),(2,3),(2,4),(3,2),(4,2)$, with gaps $1,3,6,4,11$ at $h_i=2w$ (further examples over $\mathrm{GF}(2^6)$ and $\mathrm{GF}(3^6)$), and the Reed–Solomon gap $0$ on the same sets. `verify/stress.py` recomputes these with its own arithmetic and construction and rejects 11 mutations. Both refuse to run under `python3 -O`.

**Scope and limits.** The proofs were read by AI referees, not by specialists. The Reed–Solomon comparison uses the preprint doi:10.5281/zenodo.25454467 (same author, not peer reviewed), and that the bases of Theorem 6 also admit ordinary interpolation with bound $w$ is checked on the computed witnesses only. The exact threshold for the family of Theorem 6 is open (between the bounds above and $w+w^m$). Gabidulin (1985) was not read. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cylinder-gluing-rank-metric-codes.pdf](cylinder-gluing-rank-metric-codes.pdf) | 216,339 | `af8f43fedef9dcf0ac3e44ab080e2a94` |
| [cylinder-gluing-rank-metric-codes.zip](cylinder-gluing-rank-metric-codes.zip) | 313,332 | `93b0e969ccc366ba87feac658a0ef8f5` |

## How to cite

```bibtex
@misc{pullagurla_cylinder_gluing_rank_metric_codes,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gluing linearized polynomials along coordinate cylinders: across dimensions, no constant multiple of the Reed–Solomon degree bound suffices},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.1},
  doi          = {10.5281/zenodo.25472351},
  url          = {https://doi.org/10.5281/zenodo.25472351}
}
```
