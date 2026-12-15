# Non-uniqueness of the circulant C₂ₖ for every even n ≥ 8, and the 213 maximal basic {0,1} matrices of real rank 5 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889045.svg)](https://doi.org/10.5281/zenodo.24889045)

- **Read:** [parnas-shraibman-real-rank-5.pdf](parnas-shraibman-real-rank-5.pdf) · [web page](https://decomposition.ai/papers/parnas-shraibman-real-rank-5/) · [Zenodo record](https://zenodo.org/records/24889045)
- **Cite:** [doi:10.5281/zenodo.24889045](https://doi.org/10.5281/zenodo.24889045) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** binary rank, Boolean rank, real rank, isolation number, circulant matrices, tournaments, computer-assisted proof, Lean 4

## Abstract

We prove that the circulant $C_{2k}$ is not the only $2k\times 2k$ $\{0,1\}$ matrix with real rank $k+1$ and binary rank $=$ Boolean rank $=$ isolation number $=2k$ for any $k\ge 4$ (two explicit infinite families: a tournament family and a sparse bordering of $C_{2m}$); together with the $n=4,6$ uniqueness of Parnas and Shraibman, uniqueness holds, among even $n\ge4$, exactly for $n\in\{4,6\}$. At $n=8$ exactly three equivalence classes occur. By exhaustive exact enumeration we also classify all $213$ inclusion-maximal basic $\{0,1\}$ matrices of real rank $5$ and derive $\max i=8<9=\max\operatorname{rank}_{\mathbb{B}}=\max\operatorname{rank}_{\mathrm{bin}}$ at real rank $5$, the four basic classes with binary rank $9$, and the bounds $b_6\le 16$ and $b_7\le 26$ on the largest binary rank at real ranks $6$ and $7$ (these two also rely on reductions of Parnas and of Kupavskii–Tsarev that we did not recheck). For every $d\ge 7$ we give matrices of real rank $d$ with isolation number $>2d-2$ (explicit families for odd $d\ge7$ and even $d\ge10$, a computed witness for $d=8$). Computer-assisted proof; preprint, not peer reviewed.

**Background.** The questions are stated in Parnas and Shraibman, arXiv:2507.05824v2. Parnas (arXiv:2609.30203v2) had already proved $b_5=9$ and $b_6\le17$, $b_7\le 28$; Oelze–Vandaele–Weltge (arXiv:1406.4895v1, Table 3) list the matrix $M_{10}$ with rectangle covering number $9$; Grande–Padrol–Sanyal (arXiv:1601.02416v2) give $\operatorname{rc}(\Delta_{6,2})=12$, hence $b_6\ge 12$; Kupavskii–Tsarev (arXiv:2404.17933v1, Figure 1) plot the sizes of rank-5 matrices. We found no earlier proof of the results above (arXiv, Crossref/DataCite, Zenodo and the web by search, 2026-12-06; Zenodo and OpenAlex APIs were rate limited, so Zenodo was covered by web search only); this is not a claim of priority.

**Method.** The tournament family is $M(T)=\begin{pmatrix} I+T & T^{\top}\\ T^{\top} & I+T\end{pmatrix}$, whose real rank follows from an orthogonal block diagonalisation. Basic matrices of fixed real rank $d$ are described by bicliques in a Schur-complement compatibility graph over the nonsingular $d\times d$ matrices, which makes the $d=5$ census a finite exact enumeration.

**Verification.** Eight Python verifiers, two C++ enumerators and two Lean 4 files (17 theorems, axioms `propext, Classical.choice, Quot.sound`) were rerun on 2026-12-06 on an Apple M5 Max; the Python and C++ parts were rerun again from a freshly unzipped archive; all pass (commands in the README; each takes seconds). All arithmetic is exact (integers or rationals); mutation tests confirm the verifiers reject corrupted inputs. The Lean files cover only the subclaims listed in the paper.

**Scope and limits.** Theorems 9 and 11 use results of Parnas and of Kupavskii–Tsarev whose published proofs we did not recheck. Some paper proofs (Gram matrix, pair counts, asymptotic exponent) are not formalised. The two code bases are separately written but were produced within one project. Searches for rank-6 extremal matrices were not exhaustive, so $b_6\in[12,16]$ remains open here. No third-party code is included; code is MIT, text CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [parnas-shraibman-real-rank-5.zip](parnas-shraibman-real-rank-5.zip) | 1,137,906 | `25f273040b27763de73d58bd029fc51a` |
| [parnas-shraibman-real-rank-5.pdf](parnas-shraibman-real-rank-5.pdf) | 231,397 | `f98fab7f91ef896634f7855a711c95e6` |

## How to cite

```bibtex
@misc{pullagurla_parnas_shraibman_real_rank_5,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Non-uniqueness of the circulant C₂ₖ for every even n ≥ 8, and the 213 maximal basic {0,1} matrices of real rank 5 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889045},
  url          = {https://doi.org/10.5281/zenodo.24889045}
}
```
