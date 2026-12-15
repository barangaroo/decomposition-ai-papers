# Kleppe's degenerate-splitting question for complex cubics in five and eight variables (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24883849.svg)](https://doi.org/10.5281/zenodo.24883849)

- **Read:** [kleppe-cubic-splittings.pdf](kleppe-cubic-splittings.pdf) · [web page](https://decomposition.ai/papers/kleppe-additive-splitting-six-cases/) · [Zenodo record](https://zenodo.org/records/24883849)
- **Cite:** [doi:10.5281/zenodo.24883849](https://doi.org/10.5281/zenodo.24883849) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** additive splitting, direct sum decomposition, limits of direct sums, cubic forms, Koszul flattening, Gorenstein algebras, border rank, computer-assisted proof

## Abstract

In his 2005 thesis (arXiv:1307.3532), J. Kleppe asked (Question 4.1) whether every form $f$ of degree $d \ge 3$ is the specialization at $t=0$ of a polynomial family $f_t$ that splits over $\mathbb{C}(t_1,\dots,t_n)$ into $\dim M_f$ nonzero forms in linearly independent sets of variables, where $M_f$ is the algebra of matrices $A$ with $A\nabla f$ a gradient. He proved this for concise forms in at most four variables, gave counterexamples elsewhere, and left six pairs (variables, degree) undecided (Remark 4.24): $(5,3),(6,3),(7,3),(8,3),(5,4),(6,4)$. This note decides two of them over $\mathbb{C}$. **Theorem A:** the concise cubic $F = xu^2+yuv+zv^2+a^3+b^3+c^3+uab+vbc$ has $\dim M_F = 5$, no polynomial family (any number of parameters) specializing to $F$ splits into five summands, and a one-parameter family with four summands exists; so the answer for $(8,3)$ is negative, and with Kleppe's examples it is negative for cubics in every number $r \ge 8$ of variables. **Theorem B:** every concise complex cubic in five variables admits the family Kleppe asks for. The pairs $(6,3),(7,3),(5,4),(6,4)$ are not treated. Computer-assisted; preprint, not peer reviewed.

**Background.** Buczyńska, Buczyński, Kleppe and Teitler (Michigan Math. J. 2015) characterize concise limits of direct sums; Huang, Lu, Ye and Zhang (Linear Multilinear Algebra 2022) relate them to non-semisimple centers; Canino, Flavi and Jelisiejew (arXiv:2512.05215) show that a centroid element with minimal polynomial of degree $n$ gives a limit of direct sums with $n$ summands. Koide's Zenodo record (doi:10.5281/zenodo.24102154) studies minimal border rank symmetric cubics through seven variables and is not used here. On 5 and 6 December 2026 we searched arXiv, the web and Zenodo, and the full texts of the works citing Kleppe's thesis listed by Semantic Scholar, and the full texts of all five works that OpenAlex records as citing the thesis (the fifth is a 2024 Waterloo master's thesis). We found no earlier treatment of the pairs $(5,3)$ or $(8,3)$; this is a report of our search, not a claim of priority.

**Method.** For Theorem A, a projected Koszul flattening (Landsberg–Ottaviani) of $F$ has rank $58$, while any $8$-variable cubic that splits into five blocks has symmetric border rank at most $9$ and hence flattening rank at most $54$; the bound passes to specializations because the flattening minors are polynomials in the parameters. For Theorem B, an invertible polar makes the center a subalgebra of a commutative algebra with invariant form; the cases are a nonlocal center (reduced to Kleppe's four-variable theorem), monogenic centers (Kleppe's Theorem 4.5), a square-zero center of length 3, and local Gorenstein algebras of length 5 with Hilbert functions $(1,3,1)$ and $(1,2,1,1)$, each handled by an explicit polynomial family; a vanishing Hessian reduces to the Perazzo cubic by Gondim–Russo, and its five-cube family realizes the border rank bound of Huang–Michałek–Ventura, Lemma 6.1.

**Verification.** Python 3 (standard library), exact rational arithmetic, every verdict from an assert: `python3 verify_eight.py` (center dimension 5, flattening rank 58, the four-summand family), `python3 replay_modular.py` (independent mod-101 recomputation of the flattening rank and the center dimension), `python3 verify_five.py` (all explicit families of Theorem B), `python3 mutation_test.py` (three corrupted inputs must fail). Each runs in under 0.3 s on an Apple Silicon Mac; a log of a run from a fresh unzip is included. The code does not check the hand-proved lemmas or the cited theorems.

**Scope and limits.** Only $(5,3)$ and $(8,3)$ are decided. The families are not required to be flat, as in Kleppe's Question 4.1. Theorem B uses Kleppe's Theorems 4.5 and 4.9 and Gondim–Russo's Theorem 4.2 as stated. Specialists have not reviewed this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kleppe-cubic-splittings.pdf](kleppe-cubic-splittings.pdf) | 115,015 | `2ec1c3b141e0e77f27ee37a756e88022` |
| [kleppe_additive_splitting.zip](kleppe_additive_splitting.zip) | 143,804 | `bddbdaabf0ed87115ce8a0d18d30dc7f` |

## How to cite

```bibtex
@misc{pullagurla_kleppe_additive_splitting_six_cases,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Kleppe's degenerate-splitting question for complex cubics in five and eight variables (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24883849},
  url          = {https://doi.org/10.5281/zenodo.24883849}
}
```
