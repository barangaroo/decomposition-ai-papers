# Twenty-four translates of any subspace of at least 31999/32000 of the full dimension span each irreducible SL₃(ℂ) representation

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25650977.svg)](https://doi.org/10.5281/zenodo.25650977)

- **Read:** [question-7-8-sl3-covering-complexity.pdf](question-7-8-sl3-covering-complexity.pdf) · [web page](https://decomposition.ai/papers/question-7-8-sl3-covering-complexity/) · [Zenodo record](https://zenodo.org/records/25650977)
- **Cite:** [doi:10.5281/zenodo.25650977](https://doi.org/10.5281/zenodo.25650977) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Representation Theory
- **Keywords:** additive diameter, covering complexity, SL3, irreducible representations, Borel-stable subspaces, translates of subspaces, mixed tensors, Pascal matrix minors, mutually unbiased bases, Hermite interpolation, representation theory

## Abstract

Let $G = \mathrm{SL}_3(\mathbb{C})$ act on its irreducible module $V = V(a,b)$ of highest weight $a\omega_1 + b\omega_2$, and let $d(V,U)$ be the least number of $G$-translates of a nonzero subspace $U$ whose sum is $V$. We prove that for all integers $a, b \ge 0$, every subspace with $\dim U \ge \frac{31999}{32000}\dim V$ satisfies $d(V,U) \le 24$, and that for subspaces stable under the upper triangular group one list of 24 translates works for all of them. With Proposition 7.1 and Lemma 7.2 of Jezernik and Špenko (arXiv:2609.03882v1) this gives covering complexity $C(V(a,b)) < 273$ for every pair $(a,b)$, a positive answer to their Question 7.8 with $\theta = 31999/32000$ and $C_0 = 24$. The proof is on paper; preprint, not peer reviewed.

**Background.** Jezernik and Špenko (arXiv:2609.03882v1) define the covering complexity $C(V)$ as the largest ratio between the group-additive diameter of a subspace and the dimension bound $\lceil \dim V/\dim U \rceil$ (Definition 3.6), reduce bounds on $C(V)$ to large Borel-stable subspaces (Proposition 7.1, Lemma 7.2), and prove $C(\mathrm{Sym}^k\mathbb{C}^3) < 16$ (Theorem 7.6; the duals $V(0,k)$ by the paragraph after its proof, p. 29); on that family their bound is better than ours. Their Question 7.8 asks for uniform constants for large Borel-stable subspaces of all $V(a,b)$, where both coefficients may grow at unrelated rates. For $\mathrm{SL}_3(\mathbb{C})$ the theorem contains the boundedness asked in the first sentence of their Question 7.9; the proposed bound $\max(1, \dim G/B) = 3$ and other groups are not addressed. Related work: Jezernik and Špenko, arXiv:2504.07573; Ingrosso, arXiv:2609.06023. A dated search on 26 December 2026 (arXiv, OpenAlex with citing works, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub code, issues and pull requests, public formal-mathematics repositories) found no earlier answer to Question 7.8; this is not a claim of priority.

**Method.** The module is realized on polynomials in $x_1, x_2, x_3, y_1, y_2, y_3$ modulo $x_1y_1 + x_2y_2 + x_3y_3$. In a polynomial chart two commuting raising operators act as multiplications, and the dimension of a small Borel-stable subspace bounds the number of nonzero Taylor coefficients of a binary polynomial at the two points $0$ and $1$; an admissible Pascal minor shows that these counts add up to at least the degree plus two. Intersecting the six coordinate orders leaves two cases: when $a - b \ge 3a/20$ Hermite interpolation on binary forms separates the subspace from its Fourier translate, and when $a - b < 3a/20$ a sum of squares over four mutually unbiased bases of $\mathbb{C}^3$ contradicts the Casimir value. Duality turns the 24 translates with zero intersection into 24 translates that span. The Pascal-minor theorem is formalized in Google DeepMind's formal-papers repository and two of the four bases appear in OpenAI's math repository; both are credited, and the paper proves what it uses.

**Verification.** Three standard-library Python scripts (exact integer and rational arithmetic) check finite identities used by the proof: the order filtration and scalar of the chart lemma, invertibility of the charts, the Pascal systems, the dimension count, the corrected Laurent expansion, the mutually unbiased bases, the interpolation matrices, and the numerical inequalities, including $24(83/8 + 31999/32000) < 273$ and $\ln 32000 < 83/8$. They refuse `python3 -O`, reject 5 deliberately false variants and run in under 2 seconds in total on Apple Silicon. They test finite parameter ranges and do not check the proof.

**Scope and limits.** The proof is on paper, checked in an internal review, not peer reviewed and not formalized. The constants are not optimized and no sharpness is claimed. Only $\mathrm{SL}_3(\mathbb{C})$ is treated. Code MIT, text CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [question-7-8-sl3-covering-complexity.pdf](question-7-8-sl3-covering-complexity.pdf) | 138,929 | `eac278f5f77acd1757a935aa8fd4f0b3` |
| [question-7-8-sl3-covering-complexity.zip](question-7-8-sl3-covering-complexity.zip) | 181,591 | `3ff7e4857d549e0b401177f05f5029f2` |

## How to cite

```bibtex
@misc{pullagurla_question_7_8_sl3_covering_complexity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Twenty-four translates of any subspace of at least 31999/32000 of the full dimension span each irreducible SL₃(ℂ) representation},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25650977},
  url          = {https://doi.org/10.5281/zenodo.25650977}
}
```
