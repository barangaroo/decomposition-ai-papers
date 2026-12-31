# Product formulas for three families of shifted binomial determinants: Conjecture 13 of Koutschan, Krattenthaler and Schlosser in the range n ≥ max(1, x) (computer-assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-11 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25077351.svg)](https://doi.org/10.5281/zenodo.25077351)

- **Read:** [kks-conjecture-13.pdf](kks-conjecture-13.pdf) · [web page](https://decomposition.ai/papers/kks-conjecture-13-shifted-binomial-determinants/) · [Zenodo record](https://zenodo.org/records/25077351)
- **Cite:** [doi:10.5281/zenodo.25077351](https://doi.org/10.5281/zenodo.25077351) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Symbolic Combinatorics
- **Keywords:** determinant evaluations, binomial determinants, Koutschan–Krattenthaler–Schlosser determinants, Möbius transformations, generating functions, computer-assisted proof

## Abstract

**Proof on paper with one identity checked by computer algebra; preprint, not peer reviewed.** For $a\in\{0,1,2\}$ let $D_a(n,x)=\det_{0\le i,j<n}\bigl(3^{i+x}\binom{i+3j+a-x}{3j+a}+\binom{-i+3j+a-3x}{3j+a}\bigr)$. Using Theorem 12 of Koutschan, Krattenthaler and Schlosser as published, we prove that for all integers $x\ge1$ and $n\ge x$ the ratio $D_a(n,x)/D_a(n,0)$ equals $(-1)^{\lfloor(x+d_a)/3\rfloor}\,2^{[x-a\equiv1\ (\mathrm{mod}\ 3)]-[a=2]}\,\Xi(x)$, where $(d_0,d_1,d_2)=(0,2,1)$ and $\Xi(x)=\prod_{i=2}^{x}\frac{3\,(i-1)!\,(4i-4)!\,(4i-3)!}{2\,((3i-3)!)^2\,(3i-2)!}$. This gives equations (7.19)–(7.21) of their Conjecture 13 for all $x\ge0$ and $n\ge\max(1,x)$.

**Background.** The conjecture is stated in C. Koutschan, C. Krattenthaler and M. J. Schlosser, J. Symbolic Comput. 127 (2025) 102352 (arXiv:2401.08481v1, Conjecture 13), for all $x\ge0$ and $n\ge x$. At $n=x=0$ the printed right-hand sides differ from the empty determinant, so the conjecture as printed fails there and the range proved is $n\ge\max(1,x)$. Theorem 12 of that paper already gives the cases $x\le2$ for $a=0$ and $x\le3$ for $a=1,2$ when $n\ge3$. Chen, Chern and Yoshida (arXiv:2507.15665v2, Theorem 5.1) proved two other conjectured evaluations from the same paper, (10.8) and (10.9). Searches of arXiv, OpenAlex (including the works citing the source), Zenodo, GitHub and the web, and of the trureturing, Lean4Human and MathDB problem lists, on 11 December 2026 found no earlier proof of the remaining cases; this is not a claim of priority.

**Method.** A generating-function calculation shows that $D_a(n,x)\,D_a(x,0)=D_a(x,x)\,D_a(n,0)$ for $n\ge x$. For $n=x$, polynomial interpolation turns the correction factor into a sum over a Klein four-group of Möbius transformations, and a triangular calculation with the invariant rational function $y(y^3-1)/(1+8y^3)$ evaluates it as a signed power of two.

**Verification.** The proof is written out in the paper, except for one identity between rational functions of $x$ in the final normalisation step, which is checked by computer algebra (`normalisation_check.py`, `product_check.py`). The archive also contains exact-arithmetic tests: 348 determinants against the printed formulas ($x\le12$), Lemma 1 in 324 cases and Lemma 2 in 250 cases, with mutation tests. Run `bash reproduce.sh` (Python 3 with SymPy; about 45 s on an Apple M5 Max). These programs test finite ranges and do not check the proof.

**Scope and limits.** The values of the determinants with $x=0$ are taken from Theorem 12 of the source, a computer proof that was not re-checked; only the case $n=x$ is independent of it. Nothing is proved for $n<x$, where the printed formulas fail in most cases. Numbers of the source were read in the arXiv version v1. The proof is not formalised and has not been checked by a specialist; it was reviewed by a separate AI system.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kks-conjecture-13.zip](kks-conjecture-13.zip) | 142,157 | `a9381c4a3b13e6813ed5c66c16d1393c` |
| [kks-conjecture-13.pdf](kks-conjecture-13.pdf) | 122,072 | `65851fa0cc17103322edb86c20ae98e5` |

## How to cite

```bibtex
@misc{pullagurla_kks_conjecture_13_shifted_binomial_determinants,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Product formulas for three families of shifted binomial determinants: Conjecture 13 of Koutschan, Krattenthaler and Schlosser in the range n ≥ max(1, x) (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25077351},
  url          = {https://doi.org/10.5281/zenodo.25077351}
}
```
