# An independent seven-vertex flag-algebra certificate that the Turán density of the complete 4-graph on five vertices is below 0.69888 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25586962.svg)](https://doi.org/10.5281/zenodo.25586962)

- **Read:** [k5-4-turan-order7.pdf](k5-4-turan-order7.pdf) · [web page](https://decomposition.ai/papers/k5-4-turan-order7/) · [Zenodo record](https://zenodo.org/records/25586962)
- **Cite:** [doi:10.5281/zenodo.25586962](https://doi.org/10.5281/zenodo.25586962) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** Turán density, hypergraph Turán problem, complete 4-graph, Turán systems, flag algebras, semidefinite programming, computer-assisted proof, exact integer arithmetic

## Abstract

**Version 2** (24 December 2026) corrects version 1. Version 1 stated that the strongest upper bound we had found in the literature was $751/1020 \approx 0.736275$ (Sidorenko 2021), described $0.69888$ as an improvement on it, and gave the interval $[11/16, 0.69888]$. Its prior-work search missed B. Mérola Corrêa's earlier and stronger Zenodo record, and those statements are withdrawn. Version 2 rewrites the prior-work section and adds Figure 1, two tables of dated bounds and method limits, a stress file, a fresh replay, and a two-line guard in each Python verifier that refuses to run with assertions disabled. Theorem 1, its proof, the certificate and the logic of the verifiers are unchanged.

We prove the computer-assisted upper bound $\pi(K_5^{(4)}) \le 880588589950229/1260000000000000 < 2184/3125 = 0.69888$ on the Turán density of the complete 4-uniform hypergraph $K_5^{(4)}$ on five vertices; equivalently $t(5,4) \ge 941/3125$. This is an upper bound only, and it is not the best known one (see Background). The value of $\pi(K_5^{(4)})$ remains open; Giraud's construction gives the lower bound $11/16 = 0.6875$. Preprint, not peer reviewed.

**Background.** On 8 October 2026, B. Mérola Corrêa posted on Zenodo a seven-vertex flag-algebra certificate with exact rational entries and separately written checking programs for $\pi(K_5^{(4)}) < 0.691600$ (doi:10.5281/zenodo.23245169; version 1.0.1, doi:10.5281/zenodo.23245170, Theorem 2(a) of the preprint of 8 October 2026; version 1.1.0, doi:10.5281/zenodo.23605788, Theorems 1.1 and 3.5(a) of the edition of 23 October 2026). That bound is smaller than ours by $0.00728$. Theorem 1.5(b) of the edition of 23 October 2026 shows that no plain seven-vertex flag-algebra certificate, a class that contains ours, proves a bound below $0.6915987$. We have not run the record's checking programs. Version 1 of this record (4 December 2026) was prepared without knowledge of that record; we keep it as a second, weaker certificate of the same kind, found and checked separately. Later the same day L. Eriksson's Zenodo record (doi:10.5281/zenodo.24841251, Theorem 1.1) gave $\pi(K_5^{(4)}) \le 0.70702648$, which is weaker. T. Correia's Zenodo record (doi:10.5281/zenodo.25276366, 16 December 2026) bounds a different quantity, the minimum-codegree Turán density, by $\gamma(K_5^{(4)}) \le 429/625$, and its Theorem 2 shows that seven-vertex flag squares, even with a first-order vertex-stationarity condition, cannot prove $\pi(K_5^{(4)}) < 0.69159$. The earlier published bounds are $1753/2380$ (from Markström 2009, doi:10.1016/j.disc.2009.03.035) and $751/1020$ (Sidorenko, Discrete Math. 2021, doi:10.1016/j.disc.2021.112544, arXiv:2009.12955v2, Section 2). Searches of 24 December 2026 (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo sorted by relevance and by date, GitHub, and the Hexagon preprint catalogue) found no upper bound below $0.691600$; this is not a claim of priority.

**Method.** Razborov's flag-algebra semidefinite method (Razborov 2007, doi:10.2178/jsl/1203350785) on seven vertices, with types of sizes 1, 3 and 5 (seven blocks of dimensions 2, 23, 1024, 960, 904, 854, 809) and no further constraints. The certificate is 162 integer vectors $u_{b,r}$; the matrices $Q_b = 10^{-12}\sum_r u_{b,r}u_{b,r}^{\top}$ are positive semidefinite by construction. The function $\Phi(H) = |E(H)|/35 + \sum_b \langle Q_b, M_b(H)\rangle$ is evaluated as an integer after multiplying by $2520 \cdot 10^{12}$, and its maximum over all 3,908,438 isomorphism classes of $K_5^{(4)}$-free 4-graphs on 7 vertices is $1761177179900458/(2520\cdot 10^{12})$. A standard averaging lemma, proved on paper in the PDF, turns this into the density bound.

**Verification.** `bash run_all.sh` in the unpacked archive (clang++ with C++17 and `__int128`, Python 3 standard library) runs (1) the author's C++17 integer verifier with a Python harness that also checks 8 graphs by exact rational sums over all $7! = 5040$ vertex orderings and rejects 6 corrupted certificates; (2) a second C++17 verifier written separately with no shared code, which also counts the 19,199,206,747 labelled $K_5^{(4)}$-free 4-graphs on 7 vertices by brute force over all $2^{35}$ edge sets; (3) 10 further corrupted certificates, each rejected by both programs; (4) a stress file that recomputes the block structure by brute force and the six-vertex counts by Burnside's lemma, bounds |Φ^Z| and both sides of the tested comparison far below the 128-bit limit of the C++ integer type, checks the position among the known bounds exactly, tests the identities of the averaging lemma on small random host graphs, and rejects 12 mutations, and compiles and runs both C++ programs again to assert that they report the same maximum, with an exact-bound test (the exact maximum passes, one less fails). From a fresh unpack on 24 December 2026 the four stages took 16.6 s, 12.5 s, 42.0 s and 27.7 s with 12 threads on an Apple M5 Max (macOS 27.2.1). The code does not check the averaging lemma.

**Scope and limits.** Asymptotic statement; no explicit $n_0$. The averaging lemma is proved on paper and not formalised. The certificate was found by a numerical semidefinite-programming search that is not included; only the integer certificate is checked. Giraud (1990), Markström (2009) and Katona, Nemetz and Simonovits (1964, existence of the limit) were not read and are stated as in Sidorenko (2021). We have not checked the records of Eriksson and Correia, nor run Mérola Corrêa's programs. By the bounds known to us, $\pi(K_5^{(4)})$ lies in $[11/16, 0.691600]$. Version 1 was checked by an independent referee pass carried out with an AI system. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [k5-4-turan-order7.pdf](k5-4-turan-order7.pdf) | 115,714 | `3aa86219efc8992e74da96a54d857448` |
| [k5-4-turan-order7-v2.zip](k5-4-turan-order7-v2.zip) | 217,631 | `d0bfb8e23592d2c6926b8b207b1e3bdf` |

## How to cite

```bibtex
@misc{pullagurla_k5_4_turan_order7,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An independent seven-vertex flag-algebra certificate that the Turán density of the complete 4-graph on five vertices is below 0.69888 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25586962},
  url          = {https://doi.org/10.5281/zenodo.25586962}
}
```
