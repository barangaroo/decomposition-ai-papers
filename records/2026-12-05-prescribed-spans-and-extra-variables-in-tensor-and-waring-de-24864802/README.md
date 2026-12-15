# Prescribed spans and extra variables in tensor and Waring decompositions

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864802.svg)](https://doi.org/10.5281/zenodo.24864802)

- **Read:** [prescribed-spans-extra-variables.pdf](prescribed-spans-extra-variables.pdf) · [web page](https://decomposition.ai/papers/prescribed-spans-extra-variables/) · [Zenodo record](https://zenodo.org/records/24864802)
- **Cite:** [doi:10.5281/zenodo.24864802](https://doi.org/10.5281/zenodo.24864802) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, Waring decomposition, Segre variety, concision, irredundant decomposition, Comon's conjecture, matroid union, Lean 4

## Abstract

Let $T$ be a nonzero tensor over a field $\mathbb{F}$ with ordinary rank $R$ over $\mathbb{F}$ and intrinsic factor spaces $A_i$ (the images of its flattenings), and let $V_i\supseteq A_i$ be prescribed. We prove that the least number of simple tensors in a decomposition that irredundantly spans $T$ and whose factors span every $V_i$ is $R+\sum_i(\dim V_i-\dim A_i)$, over every field. This answers Open Problem 1.4 of E. Ballico, *Tensor decompositions in rank +1* (2020; Question 1.4 in arXiv v1). For symmetric (Waring) decompositions we prove: over $\mathbb{C}$, an expression of a nonzero form of degree $d\ge2$ and Waring rank $r$ whose linear forms span $c$ extra variables has at least $r+2c$ terms; an irredundant expression of an identifiable complex form of degree $d\ge3$ spanning one extra variable has at least $r+3$ terms (exactly $r+3$ for cubics); for Lovitz's 27-variable cubic (Waring rank 56) the minimum over $\mathbb{R}$ and $\mathbb{C}$ is $56+3c$; for two copies we prove that the minimum is $111+3c$ or $112+3c$ (using lemmas of a 2026 preprint of J. Li) and give only a sketch for $112+3c$. We also describe shortest codimension-one decompositions under a rigidity hypothesis over fields with at least $d+1$ elements, and classify them for complex binary forms (a line or a conic); over algebraically closed fields of characteristic 0, the line case and the minimal length for binary forms follow from Theorem 6 of Ballico (2013) and its proof. We also give finite-field examples where rank and intrinsic dimension do not determine the minimum. Proofs on paper, with exact finite checks and six Lean 4 lemmas for steps of the first proof. Preprint, not peer reviewed.

**Background.** Ballico (Rend. Istit. Mat. Univ. Trieste 52 (2020) 613–620) posed the problem (Open Problem 1.4, p. 614) and proved the case of one appended projective factor of dimension at least two (Proposition 3.1); his Proposition 2.4 gives the upper construction $t+d(n-m)$ for Veronese decompositions, which we use for all upper bounds in the symmetric case. A related paper of Ballico (arXiv:2002.09720) bounds the number of factors of the minimal multiprojective space containing a circuit; that question differs from ours. The matrix case is Sylvester's rank inequality, and the rank-one case follows from Corollary 10 of Lovitz and Petrov (Forum Math. Sigma 2023). Ballico (*Rank 1 decompositions of symmetric tensors outside a fixed support*, ISRN Geometry 2013, article 704072) works over algebraically closed fields of characteristic 0. For a proper linear subspace $T$, his Theorem 6 shows that an irredundant spanning set not contained in $T$ has at least $d+1$ points outside $T$, and that when at most $2d-2$ points lie outside $T$ (his proof gives $2d-1$, the bound in his abstract) they are $d+1$ points on a line through a point $Q$ of $T$, with the target in the span of $Q$ and the points in $T$; no rigidity hypothesis is needed. His Proposition 1 and Lemma 10 give the line construction and its converse for a single point. Over such fields our codimension-one structure theorem follows from his Theorem 6 for minimizers with at most $2d-1$ exterior points (entirely when $r\le d-1$), and the minimal length $r+d$ and the line case for complex binary forms follow from it together with $r\le d$. Our additions are: arbitrary fields with at least $d+1$ elements; minimizers with at least $2d$ exterior points (relevant when $r\ge d$), so that under the rigidity hypothesis the lower bound $r+d$ holds for all expressions; and, for binary forms, the conic case ($2d$ exterior points, forcing $T=\mu x^{d-1}y$), which lies outside his range. Lovitz (arXiv:2609.28292) gave the 27-variable cubic with ordinary rank 55 and symmetric rank 56; Li (arXiv:2610.01660) treated two and three copies. The bound $r\le d$ for complex binary forms is taken from Comas and Seiguer (Found. Comput. Math. 2011). Searches of arXiv, OpenAlex (record metadata; the citing-works listing was rate-limited), Semantic Scholar citations, Zenodo and the web on 4–5 December 2026 found no earlier statement of the general formula or of the symmetric bounds for $c\ge1$ (for $c=0$ the values 56 and 112 are the ranks found by Lovitz and Li); this is not a claim of priority.

**Method.** The lower bound for ordinary tensors shows, using irredundancy and simultaneous projections, that the quotient column matroids $V_i/A_i$ admit disjoint bases among the terms (matroid partition and base-packing theorems of Edmonds and Fulkerson, 1965); projecting along these bases kills $\sum_i(\dim V_i-\dim A_i)$ terms. The upper bound splits a term along a new direction. The symmetric results combine this with projection centres on chords (complex forms), Lovitz's substitution lemma and his classification of the binary span of a rank-one residual, Li's lemmas for two copies, the Cayley–Bacharach-type criterion of Eisenbud, Green and Harris for points on a line or conic, and the endpoint of the projective Reed–Muller code for finite fields.

**Verification.** Python 3 standard-library scripts, exact arithmetic, each output after passing assertions: all 255 nonzero binary $2\times2\times2$ tensors satisfy the formula (0.16 s); a binary implementation of the disjoint-basis step agrees with brute-force oracles on 7,096 packing instances and 250 tensor expressions (1.75 s); six finite-field examples with minima 2, 6, 5, 13, 11, 12 (0.37 s); interpolation weights for degrees 2–12 (0.35 s) and line-replacement and chord identities (0.39 s); Apple-silicon laptop, Python 3.9.6. A changed expected value makes the scripts fail. The Lean 4 file (Lean 4.33.1, Mathlib) proves six auxiliary lemmas using only the standard axioms propext, Classical.choice, Quot.sound; the theorems themselves are not formalized.

**Scope and limits.** The proofs are on paper and have not been refereed outside the author's AI-assisted workflow. The results for Lovitz's cubic and two copies depend on 2026 preprints of Lovitz and Li, including a step inside the proof of Lovitz's Lemma 3.4. For two copies the exact value $112+3c$ is only sketched. The gap between $r+2c$ and $r+dc$ for general irredundant complex expressions is open. Text and code were produced with substantial help from AI systems (Anthropic Claude); the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [prescribed-spans-extra-variables.zip](prescribed-spans-extra-variables.zip) | 206,357 | `a8b4349466f3ac9b791839b97d511c48` |
| [prescribed-spans-extra-variables.pdf](prescribed-spans-extra-variables.pdf) | 174,980 | `09183df429ba02d8facfd8317d6d767a` |

## How to cite

```bibtex
@misc{pullagurla_prescribed_spans_extra_variables,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Prescribed spans and extra variables in tensor and Waring decompositions},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864802},
  url          = {https://doi.org/10.5281/zenodo.24864802}
}
```
