# Gluing functions along coordinate cylinders: a sufficient criterion for linear codes, with degree bounds for curve products and symmetric polynomials

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25461803.svg)](https://doi.org/10.5281/zenodo.25461803)

- **Read:** [cylinder-gluing-curve-products.pdf](cylinder-gluing-curve-products.pdf) · [web page](https://decomposition.ai/papers/cylinder-gluing-curve-products/) · [Zenodo record](https://zenodo.org/records/25461803)
- **Cite:** [doi:10.5281/zenodo.25461803](https://doi.org/10.5281/zenodo.25461803) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** coordinate cylinders, tensor codes, algebraic geometry codes, Riemann-Roch spaces, Hermitian curve, symmetric polynomials, Boolean sum interpolation, product codes

## Abstract

A cylinder in a finite grid $S_1\times\dots\times S_m$ fixes the coordinates in a set $I$ and leaves the others free. Given spaces $V_i$ of functions on $S_i$, we ask when functions prescribed on finitely many cylinders, lying in the tensor product of the free factors and agreeing on overlaps, are restrictions of one element of $V_1\otimes\dots\otimes V_m$. Theorem 1: over every field and for every $m$ this holds when restriction from $V_i$ to the set $T_i$ of $i$-th coordinates of the cylinders through $i$ is onto; the condition is necessary for hyperplane cylinders, and dually it describes the codewords of the sum code supported on the union. Corollary 2 and Theorem 3: for Riemann–Roch spaces on smooth projective curves over a finite field this gives gluing when $\deg D_i\ge|T_i|+2g_i-1$, and $|T_i|+2g_i-2$ fails exactly when $D_i\sim K+T_i$; for one-point divisors this happens when $T_i$ is a union of fibres of $x$ on hyperelliptic curves at a rational ramification point of the degree-two map $x$, and on Hermitian curves. Theorem 4: one-point spaces $L(d_iP_i)$ on products of curves glue when $d_i\ge\sum_{\alpha\ni i}(w_\alpha+\sigma_i)-\sigma_i$, with $\sigma_i\le2g_i+1$ the least pole order separating points of $S_i$. Theorem 5: symmetric and alternating polynomials of degree less than $h$ in each variable glue along the hyperplanes $X_i=a$ over every field, without dividing by $m!$; for total degree the needed degree can rise from $4$ to $5$. Preprint, not peer reviewed.

**Background.** For $m=2$ and hyperplane cylinders Theorem 1 is Lemma 7 of Kalachev and Panteleev (arXiv:2206.09973v3); for hyperplane cylinders and polynomial spaces it is Proposition 4.11(a) of the manuscript of Tan and Zhu, *Uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids* (GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a); it is an elementary lemma of the kind used in the product-code literature. The companion note by the same author, *Gluing linearized polynomials along coordinate cylinders: no constant multiple of the Reed–Solomon degree bound suffices* (doi:10.5281/zenodo.25461799, released at the same time), uses the same statement. Corollary 2 and Theorem 3 follow from the Riemann–Roch theorem. Theorem 4 extends Theorem 1 of our record doi:10.5281/zenodo.25454467 from polynomials on the projective line to products of curves. The lift in Theorem 5 is the Boolean sum of interpolation projectors of Gordon's blending-function methods (SIAM J. Numer. Anal. 8 (1971), doi:10.1137/0708019, cited from its record; we could not obtain its text), and its restriction to the hyperplanes is the argument of Tan–Zhu, Proposition 4.11(a); the reduction of alternating to symmetric polynomials uses the classical Vandermonde factorization. The exact-generation theorem of Ding and Hsieh (arXiv:2611.08172v1, Theorem 8.5) for carriers made of non-axis pair divisors is not replaced. We found no earlier statement of Theorem 4 or of the reduction for $h<|A|$ in Theorem 5 (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority.

**Method.** Theorem 1 is a Lagrange-interpolation argument with linear duality. Theorem 4 is a recursion on the family of cylinders that corrects with a function of pole order $\sigma_i$ vanishing at one point and not at another, combined with Theorem 1 on any set of coordinates. Theorem 5 applies the Boolean sum to compatible symmetric data (it stays symmetric with coefficients $\pm1$), reduces $h<|A|$ to $h=|A|$, and reduces alternating to symmetric polynomials by the Vandermonde factor. Figure 1 shows, on the cube of the Hermitian curve over $\mathbb{F}_9$, where Theorem 4 applies and Corollary 2 does not, and the rank drop behind Theorem 3.

**Verification.** The statements are proved on paper. `verify/check.py` tests them in exact arithmetic over fields of 2 to 13 elements, runs the recursion of Theorem 4 and asserts its hypothesis and conclusions at all 2,351 recursive calls. `verify/stress.py`, with its own arithmetic, recomputes extension as the equality of a rank and the dimension of the compatible data (36 configurations, 14 predicted failures), checks Theorem 5 as identities of polynomials, and rejects 8 altered copies of `check.py`. Both run in seconds and refuse to run under `python3 -O`.

**Scope and limits.** Read by AI referees, not by specialists; not peer reviewed; nothing is formalised. The curve statements are proved over finite fields. Sharpness on hyperelliptic curves is claimed only at a rational ramification point. We do not know whether Theorem 4 is sharp.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cylinder-gluing-curve-products.pdf](cylinder-gluing-curve-products.pdf) | 212,724 | `abd0ca6aa5a0ead13047ac01ce15c9a3` |
| [cylinder-gluing-curve-products.zip](cylinder-gluing-curve-products.zip) | 309,613 | `8f620cbf4f1c70966ffa525c5f6fa6e6` |

## How to cite

```bibtex
@misc{pullagurla_cylinder_gluing_curve_products,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gluing functions along coordinate cylinders: a sufficient criterion for linear codes, with degree bounds for curve products and symmetric polynomials},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25461803},
  url          = {https://doi.org/10.5281/zenodo.25461803}
}
```
