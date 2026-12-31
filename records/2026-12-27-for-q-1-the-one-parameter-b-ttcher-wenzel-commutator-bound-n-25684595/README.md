# For q < −1, the one-parameter Böttcher–Wenzel commutator bound needs only the two largest singular values of either matrix

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25684595.svg)](https://doi.org/10.5281/zenodo.25684595)

- **Read:** [sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.pdf](sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.pdf) · [web page](https://decomposition.ai/papers/sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below/) · [Zenodo record](https://zenodo.org/records/25684595)
- **Cite:** [doi:10.5281/zenodo.25684595](https://doi.org/10.5281/zenodo.25684595) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Matrix & Polynomial Inequalities
- **Keywords:** Böttcher–Wenzel inequality, commutator, Ky Fan norm, singular values, matrix inequality, Frobenius norm, computer-assisted proof

## Abstract

For complex $n\times n$ matrices $A,B$ and real $q$ let $f_q(A,B)=\operatorname{Re}\langle BA-AB,BA-qAB\rangle$ (Hilbert–Schmidt inner product) and $c(q)=\tfrac12\bigl(1+q+\sqrt{2(1+q^2)}\bigr)$. We prove that for every $q<-1$, every $n\ge 2$ and all $A,B$, $f_q(A,B)\le c(q)\min\{S(A)\|B\|_F^2,\ \|A\|_F^2S(B)\}$, where $S(X)=s_1(X)^2+s_2(X)^2$ is the sum of the squares of the two largest singular values, and that the constant $c(q)$ cannot be lowered. This answers Open question 2, (10.19), of J. Nicolas (Hexagon preprint 2612.00073v1). Computer-assisted; preprint, not peer reviewed.

**Background.** D. Chruściński, G. Kimura, H. Ohno and T. Singal (arXiv:2208.10005) proved $f_q(A,B)\le c(q)\|A\|_F^2\|B\|_F^2$ for $n=2$ or normal $A$ and conjectured it in general. J. Nicolas proved the sharper bound with $S(A)$ for $q\ge -1$ (Theorem 1.4 of 2612.00073v1), proved it for several classes of matrices when $q<-1$, and asked whether it holds for all $q<-1$. A Lean 4 proof of the Frobenius form for every real $q$ was merged into the public GitHub repository open-math-agents on 3 December 2026 (unreviewed). T. Suzuki (arXiv:2612.35172v1, Theorem A) proved the Frobenius form for every real $q$, with a correction term; it gives the sharper form when $\operatorname{rank}A\le 2$, and the corrected bound is not comparable with ours. Z. He (World Research State preprint WRS-P003638 v1) proved the sharper form for each fixed $q<-1$ near the matrix unit $E_{12}$. We found no earlier proof of the sharper form for all $q<-1$ and all sizes (arXiv, OpenAlex with citing works, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub, searched 27 December 2026); this is not a claim of priority.

**Method.** Following Nicolas's signed parametrization of $q$, we fix the component of $B$ along a leading singular vector of $A$, bound the rest of $B$ by testing against four explicit matrices, and reduce the dimension-free inequality to the sign of one $6\times 6$ determinant. Its sign is established by an exact integer certificate: a polynomial whose angular expansion has 47,438 integer terms is split into 3,680 coefficient arrays, which are grouped and subdivided in 4,790 nodes.

**Verification.** Two separately written exact expansions of the determinant give identical term lists. A standalone C++ checker, fed only by the second expansion and the certificate, checks every node in integer arithmetic. A stress file confirms the first bound exactly, for every partner $B$, at 30 fixed pairs $(A,q)$, and rejects 12 deliberate corruptions. Everything runs in 7 to 17 minutes on one core of an Apple M5 Max. Commands and expected output are in the archive's README.

**Scope and limits.** The reduction is proved on paper and was checked by AI referees; it has not been peer reviewed or formalized. Cases of equality for $q<-1$ are not classified.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.zip](sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.zip) | 561,404 | `ad84102da4eba7fb2d8f48547740a2bf` |
| [sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.pdf](sharp-ky-fan-bound-for-the-boettcher-wenzel-functional-below-minus-one.pdf) | 243,683 | `b061d89142bbd8a54d107c2e61baa176` |

## How to cite

```bibtex
@misc{pullagurla_sharp_ky_fan_bound_for_the_boettcher_wenzel_functional_below,
  author       = {Pullagurla, Aditya Reddy},
  title        = {For q < −1, the one-parameter Böttcher–Wenzel commutator bound needs only the two largest singular values of either matrix},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25684595},
  url          = {https://doi.org/10.5281/zenodo.25684595}
}
```
