# Polystability of rank-two tensor products and slope bounds for low-rank subbundles of exterior powers of Hermitian vector bundles

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24883810.svg)](https://doi.org/10.5281/zenodo.24883810)

- **Read:** [paper.pdf](paper.pdf) · [web page](https://decomposition.ai/papers/bost-polystability-rank-two/) · [Zenodo record](https://zenodo.org/records/24883810)
- **Cite:** [doi:10.5281/zenodo.24883810](https://doi.org/10.5281/zenodo.24883810) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** Hermitian vector bundles, Arakelov geometry, semistability, polystability, tensor products, exterior powers, Bost conjecture, slopes

## Abstract

Chen and Yuan (arXiv:2611.28474) proved Bost's tensor-product semistability conjecture for Hermitian adelic vector bundles. Two questions of André (*Tohoku Math. J.* 63 (2011), §3.5) remain open: semistability of exterior powers in rank $\delta \ge 6$, and polystability of tensor products of polystable bundles. Over an arbitrary number field $K$ and over $\operatorname{Spec}\mathcal{O}_K$, we prove five theorems built on Chen–Yuan.

**Results.** (1) A semistable bundle has a unique maximal polystable subbundle, its socle, a finite orthogonal sum of strictly stable subbundles of the same slope; polystability satisfies Galois descent and ascent for finite extensions $K'/K$. (2) If $\overline{E},\overline{F}$ are strictly stable of ranks $m,n$, every proper saturated subbundle of $\overline{E}\otimes\overline{F}$ of slope $\mu(\overline{E})+\mu(\overline{F})$ has rank $s$ with $\max(m,n)\le s\le mn-\max(m,n)$. (3) André's polystability question has a positive answer when one factor is polystable of rank at most $2$. For strictly stable $\overline{E}$ of rank $2$ and $\overline{F}$ of rank $n$, the product is strictly stable when $n$ is odd or $K=\mathbb{Q}$, and for even $n$ it either stays strictly stable or splits into two strictly stable rank-$n$ summands, exactly when a quadratic extension unramified at all finite primes splits both factors; continuous splitting families over $\mathbb{Q}(\sqrt{-5})$ in ranks $2\times 2$ and $2\times 4$ show this occurs. (4) For every $\overline{U}$ of rank $\delta\ge 3$, saturated rank-$1$ subbundles of $\bigwedge^3\overline{U}$ have slope at most $p_{\overline{U}}(3)$, and likewise in corank $1$; for semistable $\overline{U}$, non-decomposable ones satisfy a strict gap. (5) For every $\overline{U}$ of rank $\delta\ge 2$, saturated subbundles of $\bigwedge^2\overline{U}$ of rank at most $3$ have slope at most $p_{\overline{U}}(2)$, with the dual corank statements. Theorem 5 uses a rank-$5$ certificate from Pei (2026).

**What is not proved.** Semistability of $\bigwedge^c\overline{U}$ for general $c$ and $\delta\ge 6$ is not proved here; polystability of $\overline{E}\otimes\overline{F}$ is proved only when $\min(\operatorname{rk}E,\operatorname{rk}F)\le 2$. The paper has not been peer reviewed.

**Verification.** `verify/verify_pure.py` (Python standard library) and `verify/verify_sympy.py` (SymPy 1.14.0) independently check, in exact arithmetic with assertions and tamper tests, four finite identities used in the proofs: an $85$-term identity for the Hitchin quartic $J_4$, the $\mathbb{Q}(\sqrt{-5})$ splitting isometries, $\det\kappa_3=-12$ with Jacobian rank $30/30$, and $606$ weighted-discriminant profiles. All theorems rest on the prose proofs in the paper. Logs are in `logs/`; an independent referee report is in `review/`.

**Prior work.** Searched on 2026-12-06 across arXiv, OpenAlex (including citers of André 2011 and Bost–Chen 2013), Zenodo and the web. Builds on Chen–Yuan (2026), André (2011), Bost–Chen (2013) and Pei (2026, doi:10.5281/zenodo.24705596 and 10.5281/zenodo.24708330). Preprint (`paper/`) CC BY 4.0; code MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [bost-polystability-rank-two.zip](bost-polystability-rank-two.zip) | 307,311 | `fee1d585e5f2e3cdb0ccf624360a1d8f` |
| [paper.pdf](paper.pdf) | 248,593 | `a8b42b8c4863c7390ba2d3bd90d66550` |

## How to cite

```bibtex
@misc{pullagurla_bost_polystability_rank_two,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Polystability of rank-two tensor products and slope bounds for low-rank subbundles of exterior powers of Hermitian vector bundles},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24883810},
  url          = {https://doi.org/10.5281/zenodo.24883810}
}
```
