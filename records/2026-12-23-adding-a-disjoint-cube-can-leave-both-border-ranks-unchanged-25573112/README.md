# Adding a disjoint cube can leave both border ranks unchanged (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573112.svg)](https://doi.org/10.5281/zenodo.25573112)

- **Read:** [disjoint-cube.pdf](disjoint-cube.pdf) · [web page](https://decomposition.ai/papers/disjoint-cube/) · [Zenodo record](https://zenodo.org/records/25573112)
- **Cite:** [doi:10.5281/zenodo.25573112](https://doi.org/10.5281/zenodo.25573112) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, tensor direct sum, Waring rank, symmetric border rank, symmetric tensor, real tensor, cubic forms, Lean 4

## Abstract

A cubic on $28$ variables can have both border ranks equal to $29$ and keep both when the cube of a new variable is added. A zero-one symmetric tensor gives the complex example. A second construction works over both the real and complex numbers. For $k\ge1$ copies the ordinary and symmetric border ranks are $28k+1$. Ordinary and symmetric rank are $63k$. Preprint, not peer reviewed.

**Background.** Landsberg's question in Buczyński, Postinghel and Rupniewski (arXiv:1902.06582v2, Problem 2) asks whether a nonzero summand on three one-dimensional complex spaces always increases complex border rank. The example of Schönhage discussed there has summands of border ranks six and two and total border rank seven. The author's companion preprint (doi:10.5281/zenodo.25544784) gives a partially symmetric example with a one-dimensional summand. Here the tensor is fully symmetric. Border rank is strictly subadditive with every nonzero partner of order three. Symmetric border rank is strictly subadditive with every nonzero symmetric partner. Searches on 14 and 23 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex rate limited the initial citation queries. No priority claim is made.

**Method.** Vanishing moments give approximations by cubes. A putative shorter approximation by unrestricted products would omit one point from a set of squares and force a linear map excluded by the mixed entries. The complex example uses characters of a cyclic group. The real example starts from a simple real root of a degree-16 determinant and deforms two coincident lists with equal sums of cubes.

**Verification.** From the unpacked archive run `python3 verify/check.py` and `python3 verify/stress.py`. Each took under five seconds locally on an Apple M5 Max. They check the finite calculations, including two modular specializations. Lean 4.34.1 checks Theorem 1 and partner inequalities for the complex cyclic example. In the built mathlib checkout specified in the archive, run `lake env sh "$PACKAGE/lean/check.sh"` with the absolute unpacked path in `PACKAGE`. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Scope and limits.** The real example uses exact computations and a proof on paper. The exact finite formula for copies without a partner and the ordinary rank calculation are proved on paper. There is no claim of minimal dimension or rationality for the real construction. The paper discusses Schönhage through later accounts. The code is MIT licensed. The manuscript has had AI checks and has not been peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [disjoint-cube.pdf](disjoint-cube.pdf) | 169,923 | `3c86367191f61d8638a3485becd3165a` |
| [disjoint-cube.zip](disjoint-cube.zip) | 260,220 | `e5ba8dc068bcf7b801860406c7a3874d` |

## How to cite

```bibtex
@misc{pullagurla_disjoint_cube,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Adding a disjoint cube can leave both border ranks unchanged (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573112},
  url          = {https://doi.org/10.5281/zenodo.25573112}
}
```
