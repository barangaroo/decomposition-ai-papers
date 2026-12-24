# A complex Hadamard matrix of order 15 with defect 16 is isolated: an exact computer-assisted proof

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25592971.svg)](https://doi.org/10.5281/zenodo.25592971)

- **Read:** [hadamard-15-isolated.pdf](hadamard-15-isolated.pdf) · [web page](https://decomposition.ai/papers/hadamard-15-isolated/) · [Zenodo record](https://zenodo.org/records/25592971)
- **Cite:** [doi:10.5281/zenodo.25592971](https://doi.org/10.5281/zenodo.25592971) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** complex Hadamard matrices, isolated complex Hadamard matrix, defect, Petersen graph, commuting squares, sum of squares certificate, computer-assisted proof

## Abstract

A complex Hadamard matrix is isolated if every complex Hadamard matrix close enough to it is equivalent to it (up to permutations and unimodular scalings of rows and columns). We prove that the complex Hadamard matrix of order 15, $H=I+wK-T$ with $w=(5+\sqrt{-11})/6$, where $K$ and $T$ are the adjacency matrices of the Kneser graph $KG(6,2)$ and the triangular graph $T(6)$, is isolated, and so is its complex conjugate. Both have defect 16. Preprint, not peer reviewed.

**Background.** Defect zero implies isolation (Tadej and Życzkowski). Hall and Nicoară (arXiv:2611.20136, preprint) gave an isolated matrix of order 13 with defect 1, and the author's earlier record (doi:10.5281/zenodo.24531563, not peer reviewed) lists isolated Butson matrices with defects up to 7. The matrix $H$ was found by Szöllősi (matrix $V_{15}$, arXiv:1001.3062) and by Chan in the Bose–Mesner algebra of the line graph of the Petersen graph (arXiv:1102.5601); Ikuta and Munemasa (doi:10.1515/spma-2015-0009) observed that it fails the span condition, and the Catalog of Complex Hadamard Matrices of Bruzda, Tadej and Życzkowski lists $A_{15C}$ and $A_{15D}$ among the matrices whose isolation is undecided. We found no earlier proof of isolation (arXiv, OpenAlex with citing works, a theorem-statement index, zbMATH Open, Zenodo, GitHub, the Hexagon catalogue, the catalogue above and the web; searched 24 December 2026; failed automated channels were repeated by hand). This is not a claim of priority.

**Method.** Nicoară's second-order restriction on directions of convergence (in the form of Lemma 3.1 of Hall and Nicoară, whose proof is repeated), applied to every first-order deformation at once, shows: if $H$ were not isolated, the cubic obstruction $\mathcal O_H$ on the 16-dimensional deformation space would have a nonzero real critical point. An exact certificate excludes this: an identity of degree 8, symmetric under the symmetric group $S_6$, writes $720\,(x^{\mathsf T}G_0x)^4$ plus a sum of squares (11 positive definite Gram blocks of total size 413) as a combination of the 16 gradient equations with 692 multipliers.

**Verification.** The certificate is checked in exact arithmetic. A C++ program with overflow-checked integers evaluates the certificate at 720 sample points; the resulting $720\times720$ system has an exact solution over $\mathbb Q$, computed exactly; the Gram blocks are positive definite by exact $LDL^{\mathsf T}$; a Molien-series computation and a rank test show that the 720 points determine every $S_6$-invariant form of degree 8. A second program (NumPy integers) recomputes every entry of the system and agrees exactly, the identity is confirmed at points outside the sample set, and a stress suite rejects 6 corrupted inputs. Every program refuses `python -O`.

**Scope and limits.** The result concerns these two matrices only. The reduction from isolation to the certificate is a written proof, checked by the author and by AI referees, not by peer review; it uses a lemma taken with its proof from the unrefereed preprint arXiv:2611.20136. Nothing is formalized in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadamard-15-isolated.pdf](hadamard-15-isolated.pdf) | 138,513 | `fae2a7d948539cedb04e28402046d4be` |
| [hadamard-15-isolated.zip](hadamard-15-isolated.zip) | 3,454,014 | `51fc31c357073b9f47cca7507284a2d8` |

## How to cite

```bibtex
@misc{pullagurla_hadamard_15_isolated,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A complex Hadamard matrix of order 15 with defect 16 is isolated: an exact computer-assisted proof},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25592971},
  url          = {https://doi.org/10.5281/zenodo.25592971}
}
```
