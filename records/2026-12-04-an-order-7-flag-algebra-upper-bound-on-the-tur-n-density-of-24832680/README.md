# An order-7 flag-algebra upper bound on the Turán density of K₅⁽⁴⁾: π(K₅⁽⁴⁾) < 0.69888 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24832680.svg)](https://doi.org/10.5281/zenodo.24832680)

- **Read:** [k5-4-turan-order7.pdf](k5-4-turan-order7.pdf) · [web page](https://decomposition.ai/papers/k5-4-turan-order7/) · [Zenodo record](https://zenodo.org/records/24832680)
- **Cite:** [doi:10.5281/zenodo.24832680](https://doi.org/10.5281/zenodo.24832680) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** Turán density, hypergraph Turán problem, complete 4-graph, Turán systems, flag algebras, semidefinite programming, computer-assisted proof, exact integer arithmetic

## Abstract

We prove the computer-assisted upper bound $\pi(K_5^{(4)}) \le 880588589950229/1260000000000000 < 2184/3125 = 0.69888$ on the Turán density of the complete 4-uniform hypergraph $K_5^{(4)}$ on 5 vertices; since $t(5,4) = 1 - \pi(K_5^{(4)})$, this gives $t(5,4) \ge 941/3125$. This is an upper bound only: the value of $\pi(K_5^{(4)})$ remains open, and Giraud's construction gives the lower bound $11/16 = 0.6875$. Preprint, not peer reviewed. Reserved DOI: 10.5281/zenodo.24832680.

**Background.** The strongest upper bound we found is $\pi(K_5^{(4)}) \le 1 - 807/\binom{18}{4} = 751/1020 \approx 0.736275$, obtained by Sidorenko (arXiv:2009.12955v2, Section 2; Discrete Math. 2021, doi:10.1016/j.disc.2021.112544) from Markström's bound $T(17,5,4) \ge 627$ (Discrete Math. 2009, doi:10.1016/j.disc.2009.03.035), which itself gives $1753/2380 \approx 0.736555$. Gao, Kuang, Pikhurko and Wang (arXiv:2608.23967v1) and Pikhurko, Yang and Zhu (arXiv:2610.11757v2) state this bound, attributing it to Sidorenko (Section 2). Our bound is lower by $23839/637500 \approx 0.037395$. Prior-work search on 2026-12-04: arXiv listing search, works citing Markström (2009) and Sidorenko (2021) in Semantic Scholar and OpenAlex, Zenodo (including the Turán-density records posted 19 November to 4 December 2026, none of which concerns $K_5^{(4)}$), Baber's thesis, the Flagmatic examples, and the web. We found no upper bound below $751/1020$; this is not a claim of priority.

**Method.** Razborov's flag-algebra semidefinite method at order 7, with types of sizes 1, 3 and 5 (seven blocks of dimensions 2, 23, 1024, 960, 904, 854, 809) and no degree or stability constraints. The certificate is 162 integer vectors $u_{b,r}$; the matrices $Q_b = 10^{-12}\sum_r u_{b,r}u_{b,r}^{\top}$ are positive semidefinite by construction. The functional $\Phi(H) = |E(H)|/35 + \sum_b \langle Q_b, M_b(H)\rangle$ is evaluated as an integer after multiplying by $2520 \cdot 10^{12}$, and its maximum over all 3,908,438 isomorphism classes of $K_5^{(4)}$-free 4-graphs on 7 vertices is $1761177179900458/(2520\cdot 10^{12})$. A standard averaging lemma, proved on paper in the PDF, turns this into the density bound.

**Verification.** `bash run_all.sh` in the unpacked archive (clang++ with C++17 and `__int128`, Python 3 standard library) runs (1) the author's C++17 integer verifier with a Python harness that also checks 8 graphs by exact rational sums over all $7! = 5040$ vertex orderings and rejects 6 corrupted certificates; (2) a second C++17 verifier written separately with no shared code, which also counts the 19,199,206,747 labelled $K_5^{(4)}$-free 4-graphs on 7 vertices by brute force over all $2^{35}$ edge sets; (3) 10 further corrupted certificates, each rejected by both programs. Total runtime 91 s with 12 threads on an Apple M5 Max. Both programs report the same maximum. The code does not check the averaging lemma.

**Scope and limits.** Asymptotic statement; no explicit $n_0$. The averaging lemma is proved on paper and not formalised. The certificate was found by a numerical semidefinite-programming search that is not included; only the integer certificate is checked. Giraud (1990) and Markström (2009) were not read in full and are stated as in Sidorenko (2021). The interval for $\pi(K_5^{(4)})$ is now $[0.6875, 0.69888]$. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [k5-4-turan-order7-v1.zip](k5-4-turan-order7-v1.zip) | 165,005 | `e12297fffcc91abb4231495d663657c8` |
| [k5-4-turan-order7.pdf](k5-4-turan-order7.pdf) | 83,518 | `ee3ce6e2096d4b6cdd946c2e4cedce10` |

## How to cite

```bibtex
@misc{pullagurla_k5_4_turan_order7,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An order-7 flag-algebra upper bound on the Turán density of K₅⁽⁴⁾: π(K₅⁽⁴⁾) < 0.69888 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24832680},
  url          = {https://doi.org/10.5281/zenodo.24832680}
}
```
