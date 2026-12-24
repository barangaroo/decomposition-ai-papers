# Every sequence of length 4k+8 in C₄³ has k disjoint nonempty zero-sum subsequences, sharp for all k ≥ 2 (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573870.svg)](https://doi.org/10.5281/zenodo.25573870)

- **Read:** [generalized-davenport-c4-cube.pdf](generalized-davenport-c4-cube.pdf) · [web page](https://decomposition.ai/papers/generalized-davenport-c4-cube/) · [Zenodo record](https://zenodo.org/records/25573870)
- **Cite:** [doi:10.5281/zenodo.25573870](https://doi.org/10.5281/zenodo.25573870) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** generalized Davenport constant, zero-sum sequences, disjoint zero-sum subsequences, finite abelian groups, additive combinatorics, Fano plane, Lean 4

## Abstract

For a finite abelian group $G$ and $k\ge1$, the generalized Davenport constant $\mathsf D_k(G)$ is the least $\ell$ such that every sequence of $\ell$ elements of $G$ has $k$ pairwise disjoint nonempty zero-sum subsequences. We prove $\mathsf D_k(C_4^3)=4k+8$ for every $k\ge2$, so $\mathsf D_0(C_4^3)=8$ and $k_{\mathsf D}(C_4^3)=2$, and $\mathsf D_k(C_4\oplus C_{4n}\oplus C_{4n})=4(k+1)n+4$ for all $n\ge1$ and $k\ge2$. Preprint, not peer reviewed.

**Background.** The lower bound $\mathsf D_k(C_4^3)\ge4k+8$ is Theorem 4.1 of Freeze and Schmid (doi:10.1016/j.disc.2010.07.028). The quotient inequality of Delorme, Ordaz and Quiroz (doi:10.1016/S0012-365X(00)00365-4), as stated by Freeze and Schmid (Theorem 3.6), with $\mathsf D_j(C_2^3)=2j+3$ gives $\mathsf D_k(C_4^3)\le4k+9$; our result improves this by exactly one. Values of $\mathsf D_k$ for all $k\ge2$ were known for $C_2^3$ and, in recent unrefereed preprints of S. C. Yiu, for $C_3^3$, $C_5^3$, $C_{3^b}^3$ and $C_{2\cdot3^b}^3$ ($b\ge1$), and for $C_{n_1}\oplus C_{n_1s}\oplus C_{n_1s}$ with $n_1\in\{2,3^b,2\cdot3^b\}$ (arXiv:2612.32250, Theorems 9.5 and 9.6; arXiv:2609.04950). The second theorem follows from the first by the quotient argument of Girard and Schmid (doi:10.1016/j.jnt.2018.08.016); it is the case $n_1=4$ of Yiu's Theorem 9.6 once the first theorem is known, and its lower bound also appears, with a different sequence, as Lemma 9.1 of arXiv:2612.32250. Searches on 23 December 2026 covered arXiv, OpenAlex, Semantic Scholar, zbMATH Open, Zenodo, GitHub, the Hexagon repository, OEIS and the web; some citation queries were rate limited. We found no earlier determination of $\mathsf D_k(C_4^3)$ for $k\ge2$. This is not a claim of priority.

**Method.** Reduce modulo $2$. A zero-sum sequence of length $4k+9$ without $k+1$ disjoint zero-sum subsequences meets each of the seven nonzero classes an odd number of times, and the halves of the sums of pairs inside these classes take every nonzero value of $C_2^3$ an odd number of times; two lemmas on the Fano plane exclude this for $k=2$ and $k=3$. A recursion of Freeze and Schmid gives all $k\ge4$.

**Verification.** Both theorems and the general lower bound are proved in standalone Lean 4.36.0 with no external libraries; the case of general $n$ takes the published rank-two value as an explicit hypothesis, and the case of $n$ a power of $2$ is unconditional. Run `sh lean/check.sh` (about 10 seconds on an Apple M5 Max); the only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The programs `verify/check.py` and `verify/stress.py` (Python 3.8 or later, standard library) check the finite lemmas exhaustively.

**Scope and limits.** Only $C_4^3$ and $C_4\oplus C_{4n}\oplus C_{4n}$ are determined. The paper lemmas are proved on paper and the main statements in Lean; the intermediate Lean lemmas are not matched one by one to the paper. The paper was checked by AI referees, not by peer review. The code and Lean sources are MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [generalized-davenport-c4-cube.pdf](generalized-davenport-c4-cube.pdf) | 113,728 | `7f9b102a885cd121daa1d4893c27b58c` |
| [generalized-davenport-c4-cube.zip](generalized-davenport-c4-cube.zip) | 184,379 | `171381dcce9fb25fa2cfb39a724c3a5b` |

## How to cite

```bibtex
@misc{pullagurla_generalized_davenport_c4_cube,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every sequence of length 4k+8 in C₄³ has k disjoint nonempty zero-sum subsequences, sharp for all k ≥ 2 (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25573870},
  url          = {https://doi.org/10.5281/zenodo.25573870}
}
```
