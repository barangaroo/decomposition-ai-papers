# Four-dimensional sets of diameter one lying close to a plane split into five smaller pieces: partial cases of Borsuk's problem (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570324.svg)](https://doi.org/10.5281/zenodo.25570324)

- **Read:** [borsuk-4d-near-plane.pdf](borsuk-4d-near-plane.pdf) · [web page](https://decomposition.ai/papers/borsuk-4d-near-plane/) · [Zenodo record](https://zenodo.org/records/25570324)
- **Cite:** [doi:10.5281/zenodo.25570324](https://doi.org/10.5281/zenodo.25570324) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk problem, partition into sets of smaller diameter, four-dimensional Euclidean space, universal cover, regular hexagon, computer-assisted proof, exact certificate

## Abstract

Let $K\subset\mathbb{R}^4$ have diameter $1$. (1) If every point of $K$ is within distance $1607/4000=0.40175$ of some affine two-plane, then $K$ is a union of at most five sets of diameter less than $1$. (2) If the closure of $K$ contains three points at mutual distance $1$ and every point of $K$ is within $11/25$ of the plane through them, the same conclusion holds (computer-assisted). Neither statement assumes anything about the circumradius. We also show that the product of a regular hexagon of width $1$ with a disc of radius $t$ is a union of five sets of diameter less than $1$ for $t<0.391337$ and is not for $t\ge 1/\sqrt6$. These are partial cases of Borsuk's problem in dimension four; whether every bounded set in $\mathbb{R}^4$ splits into five smaller pieces remains open. Preprint, not peer reviewed.

**Background.** Chalmers (arXiv:2611.17375v1, Theorem 1) and Tolmachev (arXiv:2611.16775v1) proved that six pieces always suffice in $\mathbb{R}^4$. Five pieces are known under circumradius conditions, for example squared circumradius at most $773/2500$ (doi:10.5281/zenodo.24829824). Statement (1) is an immediate consequence of the planar five-part bound $0.5953$ proved by Tolmachev and Protasov (Doklady RAN 499 (2021) 44–48, doi:10.31857/S2686954321040147, Table 1; English translation doi:10.1134/S1064562421040141), improving $0.6020$, and listed by Tolmachev, Protasov and Voronov (arXiv:2210.12394v1, Table 1). We reprove that planar bound in exact arithmetic. Searches on 23 December 2026 covered arXiv listings, OpenAlex and Semantic Scholar citers, TheoremSearch, zbMATH Open, Zenodo, GitHub and the web, as well as public notes on the four-dimensional problem on GitHub. We found no earlier statement of (2), (1) or the hexagon results. This is not a claim of priority.

**Method.** For (1), project to the plane, place the projection in a regular hexagon of width $1$, and cover it by five convex polygons of diameter below $0.595215$ after a complete case reduction on its support function; the reduction uses four of the five covering sets of Tolmachev and Protasov, whose partitions are published, and replaces the fifth, which has no published partition, by a case of our own (from their figure the two appear to differ; this was not determined exactly); the fans are recomputed exactly. The lifting estimate used for (1) cannot be below $1$ beyond $(1+\sqrt5)/8\approx0.40451$. For (2), five affine functions split a convex body cut out by three unit balls and a cylinder, and Lagrangian upper bounds on $1817$ boxes of directions show that every cell has squared diameter below $0.999996$. The hexagon product is split by five rational polygons; twelve points show the threshold $1/\sqrt6$.

**Verification.** From the unpacked directory run the nine programs listed in README.md, for example `cd verify; python3 triangle_check.py data/triangle_cert.json` and `python3 stress.py`, with assertions enabled. Together they took about ten seconds on an Apple M5 Max. Three programs check the certificate of (2) with rational and integer arithmetic, two check the planar bound, two check the hexagon split, and the stress file rejects 30 mutated inputs and tests boundary thicknesses. The programs check finite inequalities only; the geometric reductions are proved in the paper.

**Scope and limits.** The thicknesses are not claimed to be optimal. We do not know which sets that could fail to split into five pieces, if any, satisfy these hypotheses. Pál's universal cover is cited through arXiv:2210.12394v1 and reproved here. The proofs on paper were checked by AI referees and have not been peer reviewed. The code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-4d-near-plane.pdf](borsuk-4d-near-plane.pdf) | 106,379 | `4844eeedf2c51ae92f776a6e7989460f` |
| [borsuk-4d-near-plane.zip](borsuk-4d-near-plane.zip) | 394,519 | `160172800ba09466ca15fe1f48e33309` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_4d_near_plane,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Four-dimensional sets of diameter one lying close to a plane split into five smaller pieces: partial cases of Borsuk's problem (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25570324},
  url          = {https://doi.org/10.5281/zenodo.25570324}
}
```
