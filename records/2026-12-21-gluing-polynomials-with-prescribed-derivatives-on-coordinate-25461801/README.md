# Gluing polynomials with prescribed derivatives on coordinate slices: a degree bound over fields, sharp for constant multiplicities, and what changes over rings

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25461801.svg)](https://doi.org/10.5281/zenodo.25461801)

- **Read:** [cylinder-gluing-multiplicity-rings.pdf](cylinder-gluing-multiplicity-rings.pdf) · [web page](https://decomposition.ai/papers/cylinder-gluing-multiplicity-rings/) · [Zenodo record](https://zenodo.org/records/25461801)
- **Cite:** [doi:10.5281/zenodo.25461801](https://doi.org/10.5281/zenodo.25461801) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** polynomial interpolation, Hermite interpolation, Hasse derivatives, coordinate cylinders, multiplicity codes, Galois rings, finite chain rings, cylinder gluing

## Abstract

We prove that, over every field $F$, jets prescribed on a finite family of coordinate cylinders in $F^m$ (values and Hasse derivatives of total order less than $\rho_\alpha(p)$ in the fixed variables, of degree less than $h_j$ in each free variable $X_j$, compatible where cylinders meet) come from one polynomial of degree less than $h_j$ in each variable as soon as $h_i\ge\max\{1,\sum_{\alpha:\,i\in I_\alpha}r_\alpha w_\alpha\}$, where $w_\alpha$ is an interpolation bound of the base of cylinder $\alpha$ and $r_\alpha$ its largest multiplicity. This extends our values-only theorem (doi:10.5281/zenodo.25454467) to Hasse derivatives of every order in every characteristic. For constant multiplicities and $|S_i|\ge\sum_\alpha w_\alpha$, the threshold cannot be lowered by one at any coordinate, both for extension and for the dual statement about tensor products of univariate multiplicity codes (codewords supported on the union of the cylinders are sums of codewords on free-direction fibres). Over commutative local rings the extension statement holds when the coordinates of the bases have distinct residues, and the dual form holds over finite chain rings such as $\mathbb{Z}/p^k\mathbb{Z}$ and Galois rings $\mathrm{GR}(p^k,d)$ when the grid coordinates have distinct residues. Over finite chain rings such as $\mathbb{Z}/p^k\mathbb{Z}$ with colliding residues we give an exact criterion for gluing along hyperplanes, and an explicit datum on three lines in $(\mathbb{Z}/4\mathbb{Z})^3$ that satisfies all pairwise conditions but extends to no polynomial of any degree. Preprint, not peer reviewed.

**Background.** Our earlier record (doi:10.5281/zenodo.25454467) proves the case $\rho\equiv1$ over fields and its sharpness. Hakopian and Sahakian (J. Approx. Theory 80 (1995), doi:10.1006/jath.1995.1004) recover polynomials of total degree $n$ on $\mathbb{R}^k$ from traces and derivative traces on intersections of hyperplanes; Kechriniotis, Delibasis, Oikonomou and Tsigaridas (arXiv:2301.01833) treat Hermite interpolation on full grids in characteristic zero. Multiplicity codes are those of Kopparty, Saraf and Yekhanin (J. ACM 61 (2014), doi:10.1145/2629416). Gordon's blending-function methods of multivariate interpolation (SIAM J. Numer. Anal. 8 (1971), doi:10.1137/0708019) are a nearby subject; we could not read that paper and did not check whether it implies cases of ours. We found no earlier statement of our theorems (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority.

**Method.** A recursion on the family of cylinders fixes one block of coordinates at a time and corrects the remaining cylinders with factors $(X_j-a_j)^r$ times powers of delta interpolants, inverted modulo powers of the ideals $\mathfrak m_{I,p}$; this keeps the degree added per cylinder at $r_\alpha w_\alpha$. The dual form follows from a duality lemma valid over fields and finite chain rings. The hyperplane criterion over chain rings diagonalises all vanishing ideals at once in a tensor basis built from Smith normal forms. Figure 1 shows the sharpness configuration and the obstruction over $\mathbb{Z}/4\mathbb{Z}$.

**Verification.** The statements are proved on paper; the proofs do not depend on the earlier record or on any unrefereed source. `verify/check.py` runs the recursive construction in exact arithmetic on every vector of a basis of the compatible data of 9 cases over fields, asserting its invariants at every recursive call, and on planted data over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$ and $\mathrm{GR}(4,2)$; it checks the dual forms, the sharpness cases, the hyperplane criterion and the obstruction. `verify/stress.py` recomputes the statements by other routes, including brute-force enumeration over finite rings, and rejects 6 altered copies of `check.py`. Both run in seconds and refuse to run under `python3 -O`.

**Scope and limits.** The proofs were read by AI referees, not by specialists. For per-point multiplicities the threshold is not sharp in general. Only total-order jets are treated. Beyond hyperplanes we do not characterise extendable data over chain rings with colliding residues. Of the works of Hakopian–Sahakian and Kechriniotis et al. we read only the zbMATH review and the abstract, and Gordon's paper not at all. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cylinder-gluing-multiplicity-rings.zip](cylinder-gluing-multiplicity-rings.zip) | 307,900 | `2484f9e7da646447e4fb70b600cb501d` |
| [cylinder-gluing-multiplicity-rings.pdf](cylinder-gluing-multiplicity-rings.pdf) | 207,583 | `446ec58c40b3fbe386188b0526e1433e` |

## How to cite

```bibtex
@misc{pullagurla_cylinder_gluing_multiplicity_rings,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gluing polynomials with prescribed derivatives on coordinate slices: a degree bound over fields, sharp for constant multiplicities, and what changes over rings},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25461801},
  url          = {https://doi.org/10.5281/zenodo.25461801}
}
```
