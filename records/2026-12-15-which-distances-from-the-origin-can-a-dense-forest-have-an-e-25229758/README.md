# Which distances from the origin can a dense forest have? An exact criterion in all dimensions d ≥ 2

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-15 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25229758.svg)](https://doi.org/10.5281/zenodo.25229758)

- **Read:** [spiral-dense-forests.pdf](spiral-dense-forests.pdf) · [web page](https://decomposition.ai/papers/spiral-dense-forests/) · [Zenodo record](https://zenodo.org/records/25229758)
- **Cite:** [doi:10.5281/zenodo.25229758](https://doi.org/10.5281/zenodo.25229758) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** dense forests, visibility, Danzer problem, spiral sets, phyllotaxis, lattice points in spherical shells, uniformly discrete sets, discrete geometry

## Abstract

We determine exactly which multisets of distances from the origin can occur for a dense forest in $\mathbb{R}^d$, $d\ge2$. A dense forest is a set of finite density that comes within any $\epsilon>0$ of every sufficiently long line segment. **Theorem 1:** a multiset $A$ of positive reals is the multiset $\{|y|\}$ of a dense forest if and only if $A((0,R])=O(R^d)$ and, for each $h>0$, $A([r,r+h))\ge c(h)\,r^{d-1}$ for all large $r$. **Theorem 2:** a uniformly discrete dense forest exists if and only if, in addition, $A$ is finite on bounded intervals and $A([r,r+1])=O(r^{d-1})$. The directions of the points are free. For example, the radii $\lfloor n^{1/d}\rfloor$ are excluded, although their counts in balls, $(\lfloor R\rfloor+1)^d-1$, are asymptotic to those of the spiral radii $n^{1/d}$: every shell strictly between two integers is empty. The criteria need $d\ge2$; in dimension one, $\mathbb{Z}\setminus\{0\}$ is a dense forest whose radii fail the shell condition. The proofs are on paper and have been read by AI referees. Preprint, not peer reviewed.

**Background.** Dense forests arose from Danzer's question (open; Adiceam, Enseign. Math. 2022, arXiv:2010.06756). Solomon and Weiss (arXiv:1406.3807) constructed uniformly discrete dense forests in every dimension, and Shirandami (arXiv:2303.14719) gave a criterion for unions of finitely many grids to be dense forests. Alon (doi:10.1017/S0963548317000505) and Kashkan (arXiv:2407.01633) bounded the visibility function. Adiceam and Tsokanos (arXiv:2111.01843) conjectured that no spiral set $\{n^{1/d}u_n\}$ is a dense forest. Tevet (arXiv:2506.22863) proved that no Fermat spiral is one and conjectured the existence of a planar spiral set that is. The special case of Theorem 2 for the radii $n^{1/d}$ (Corollary 3: spiral dense forests exist in every dimension $d\ge2$) is *not new*. It was stated publicly on 2026-12-07, with visibility $O_d(\epsilon^{1-d}\log(2/\epsilon))$ and a Lean 4 development, in the repository https://github.com/CoolRmal/dense-forests, which we have not checked. We found no earlier criterion for general radial multisets. We searched arXiv, OpenAlex citers, Crossref, Zenodo, GitHub and the web on 2026-12-15. This is not a claim of priority.

**Method.** Necessity follows from disjoint tangent segments in thin shells. For sufficiency, at scale $2^{-k}$ we take a union of $d$ thin rectangular grids, which every long segment must pass near. A Fourier count of lattice points in thin spherical shells shows that each grid fits into its share of the prescribed radii, and its points are moved radially onto them. Disjoint index classes are reserved for different scales. For uniformly discrete forests the grids are replaced by sparse layers obtained by random thinning of one separated set, and the remaining radii are placed greedily. For the radii $n^{1/d}$, the radial assignment and greedy filling steps also appear in the repository cited above.

**Verification.** Run `python3 -B -I verify.py` and `python3 -B -I stress.py` in `verify/`. On Apple M5 Max (18 CPU cores, arm64), Python 3.9.6 they take 1.33 s and 0.97 s. In exact arithmetic for stated finite ranges, they check the spiral counts, the index-class lemma and the grid lemma. They also recompute the counts independently, test boundary cases, and reject 7 deliberate corruptions. They do not check the proofs.

**Scope and limits.** The proofs are on paper only. They were read by AI referees, not by human experts, and nothing is formalised. The results give no rate for the visibility function, and the constructions use random choices. Nothing is said about spiral sets with a prescribed angular rule, such as the golden-angle sunflower, or about Danzer's question. Theorem numbers of cited works refer to the arXiv versions read.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [spiral-dense-forests.pdf](spiral-dense-forests.pdf) | 628,234 | `502d3f72ed26bae71363d2fae3718a69` |
| [spiral-dense-forests.zip](spiral-dense-forests.zip) | 695,089 | `2bcada5a4b9faa8417325d89f0d32e7e` |

## How to cite

```bibtex
@misc{pullagurla_spiral_dense_forests,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which distances from the origin can a dense forest have? An exact criterion in all dimensions d ≥ 2},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25229758},
  url          = {https://doi.org/10.5281/zenodo.25229758}
}
```
