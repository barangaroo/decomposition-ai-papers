# Which distances from the origin can a dense forest have? Exact criteria, and the shell resolution each visibility rate needs

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25593506.svg)](https://doi.org/10.5281/zenodo.25593506)

- **Read:** [spiral-dense-forests.pdf](spiral-dense-forests.pdf) · [web page](https://decomposition.ai/papers/spiral-dense-forests/) · [Zenodo record](https://zenodo.org/records/25593506)
- **Cite:** [doi:10.5281/zenodo.25593506](https://doi.org/10.5281/zenodo.25593506) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** dense forests, visibility, Danzer problem, spiral sets, phyllotaxis, lattice points in spherical shells, uniformly discrete sets, discrete geometry, visibility rates, local lemma

## Abstract

**Version 2.** This version adds Section 4 on rates (Theorems 11 and 14, Corollaries 12 and 13, Proposition 17, Lemmas 15–22, Table 2, Figures 4–5 and the scripts `rates.py` and `rates_stress.py`). Sections 1–3 of Version 1 (doi:10.5281/zenodo.25229758) are unchanged apart from cross-references, an extended Table 1, and updated prior-work, verification and scope text.

We determine exactly which multisets of distances from the origin can occur for a dense forest in $\mathbb{R}^d$, $d\ge2$. A dense forest is a set of finite density that comes within any $\epsilon>0$ of every sufficiently long line segment. **Theorem 1:** a multiset $A$ of positive reals is the multiset $\{|y|\}$ of a dense forest if and only if $A((0,R])=O(R^d)$ and, for each $h>0$, $A([r,r+h))\ge c(h)\,r^{d-1}$ for all large $r$. **Theorem 2:** a uniformly discrete dense forest exists if and only if, in addition, $A$ is finite on bounded intervals and $A([r,r+1])=O(r^{d-1})$. The directions of the points are free. For example, the radii $\lfloor n^{1/d}\rfloor$ are excluded, although their counts in balls, $(\lfloor R\rfloor+1)^d-1$, are asymptotic to those of the spiral radii $n^{1/d}$: every shell strictly between two integers is empty. The criteria need $d\ge2$; in dimension one, $\mathbb{Z}\setminus\{0\}$ is a dense forest whose radii fail the shell condition. **Rates (Version 2).** Call a function $g\le1$ a resolution if $g(r)\ge c\,r^{1-d}$ and $g(s)/g(r)$ is bounded above and below for $r\le s\le2r$, and call a multiset admissible at resolution $g$ if $A$ is finite on bounded intervals, $A([r,r+1])=O(r^{d-1})$ and $A([r,r+h))\ge c\,h\,r^{d-1}$ whenever $g(r)\le h\le1$. **Theorem 11:** for boxes at least $d-k$ of whose sides are at most $\Lambda$ times the shortest side $w$, and a nonincreasing cost $W$ with $W(w)\ge c_W(1+\log^+(1/w))$ and $W(w/2)\le C_WW(w)$ for $w\le1$, every admissible multiset is the radial multiset of a uniformly discrete set meeting every such box of volume at least $D\,W(w)$ if and only if $r^{k/2}g(r)^{d-k/2}=O(W(g(r)))$; otherwise one admissible multiset defeats every set, separated or not. **Corollary 12:** for logarithmic cost the critical resolution is $((\log r)^2/r^k)^{1/(2d-k)}$; for rods ($k=1$) it is the exact resolution that guarantees visibility $O(\epsilon^{1-d}\log(2/\epsilon))$. **Corollary 13** gives the threshold for power resolutions and power costs. **Theorem 14:** if $g=O(r^{-\eta})$, one uniformly discrete realization meets every box of volume at least $D_1(1+\log^+(1/w))$ whose range of radii is at least $D_2\,g$, simultaneously for all shape classes and costs. The proofs are on paper and have been read by AI referees. Preprint, not peer reviewed.

**Background.** Dense forests arose from a question of Bishop on rectifiability of curves and are closely related to Danzer's question, which is open (Adiceam, Enseign. Math. 2022, arXiv:2010.06756). Solomon and Weiss (arXiv:1406.3807) constructed uniformly discrete dense forests in every dimension, and Shirandami (arXiv:2303.14719) gave a criterion for unions of finitely many grids to be dense forests. Alon (doi:10.1017/S0963548317000505) and Kashkan (arXiv:2407.01633) bounded the visibility function. Adiceam and Tsokanos (arXiv:2111.01843) conjectured that no spiral set $\{n^{1/d}u_n\}$ is a dense forest. Tevet (arXiv:2506.22863) proved that no Fermat spiral is one and conjectured the existence of a planar spiral set that is. The special case of Theorem 2 for the radii $n^{1/d}$ (Corollary 3: spiral dense forests exist in every dimension $d\ge2$) is *not new*. It was stated publicly on 2026-12-07, with visibility $O_d(\epsilon^{1-d}\log(2/\epsilon))$ and a Lean 4 development, in the repository https://github.com/CoolRmal/dense-forests, which we have not checked. The logarithmic visibility of a uniformly discrete spiral set, a special case of Corollary 12(a), is also stated in that repository, which further states, for a set without prescribed radii, counts in all boxes above a logarithmic volume threshold; our Proposition 17 is a version of that construction starting from an arbitrary separated supply of sites. We found no earlier criterion for general radial multisets (search of 2026-12-15) and no earlier statement relating the resolution of shell counts to visibility rates (search of 2026-12-24 over arXiv, OpenAlex and Semantic Scholar citers, Crossref, TheoremSearch, zbMATH Open, Zenodo and GitHub). This is not a claim of priority.

**Method.** Necessity follows from disjoint tangent segments in thin shells. For sufficiency, at scale $2^{-k}$ we take a union of $d$ thin rectangular grids, which every long segment must pass near. A Fourier count of lattice points in thin spherical shells shows that each grid fits into its share of the prescribed radii, and its points are moved radially onto them. Disjoint index classes are reserved for different scales. For uniformly discrete forests the grids are replaced by sparse layers obtained by random thinning of one separated set, and the remaining radii are placed greedily. For the radii $n^{1/d}$, the radial assignment and greedy filling steps also appear in the repository cited above. For the rate results, necessity comes from multisets whose elements sit at the midpoints of radial bins of length comparable to $g$, so that thin boxes fit in the vacant shells. Sufficiency combines a coarse set, built block by block from separated sites by random resampling, the local lemma and compactness, with a fine set sampled uniformly on the prescribed spheres away from the coarse set; thin boxes carry enough spherical mass to be hit.

**Verification.** Run `python3 -B -I verify.py` and `python3 -B -I stress.py` in `verify/`. On Apple M5 Max (18 CPU cores, arm64), Python 3.9.6 they take 2.4 s and 2.0 s. In exact arithmetic for stated finite ranges, they check the spiral counts, the index-class lemma and the grid lemma. They also recompute the counts independently, test boundary cases, and reject 7 deliberate corruptions. In Version 2, `rates.py` and `rates_stress.py` (3.2 s and 2.7 s) check in exact rational arithmetic the exponent identities of Corollaries 12–13, that the empty-shell box lies in its vacant shell (1974 parameter sets), the box-geometry lemma (1466 random boxes) and elementary constants, recompute box radius extremes independently, and reject 7 corruptions. They do not check the proofs.

**Scope and limits.** The proofs are on paper only. They were read by AI referees, not by human experts, and nothing is formalised. Theorems 1–2 give no rate for the visibility function. The constructions use random choices, and the constants in Section 4 are not effective. Theorem 11 characterises a guarantee over the class of admissible multisets, not the best rate for an individual multiset. Nothing is said about spiral sets with a prescribed angular rule, such as the golden-angle sunflower, or about Danzer's question. Theorem numbers of cited works refer to the arXiv versions read.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [spiral-dense-forests.zip](spiral-dense-forests.zip) | 846,065 | `6e706fb1030702da8ad6e21bae7b2ca1` |
| [spiral-dense-forests.pdf](spiral-dense-forests.pdf) | 748,515 | `60cea21909cb14e01c24e5f64d4e2d6a` |

## How to cite

```bibtex
@misc{pullagurla_spiral_dense_forests,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which distances from the origin can a dense forest have? Exact criteria, and the shell resolution each visibility rate needs},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25593506},
  url          = {https://doi.org/10.5281/zenodo.25593506}
}
```
