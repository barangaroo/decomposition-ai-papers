# Green's Problem 12 on Möbius-ladder counts holds at density at least 4/39 and in all abelian groups of order ≤ 800 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25652581.svg)](https://doi.org/10.5281/zenodo.25652581)

- **Read:** [green12-density-4-39-order-800.pdf](green12-density-4-39-order-800.pdf) · [web page](https://decomposition.ai/papers/green12-density-4-39-order-800/) · [Zenodo record](https://zenodo.org/records/25652581)
- **Cite:** [doi:10.5281/zenodo.25652581](https://doi.org/10.5281/zenodo.25652581) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** Green's open problems, Möbius ladder, Sidorenko's conjecture, Cayley graphs, additive combinatorics, regular bipartite graphs, computer-assisted proof, exact certificates, Bernstein polynomials

## Abstract

Let $G$ be a finite abelian group of order $N$, $A \subseteq G$ with $m = |A|$, and $L$ the number of pairs $(x, y) \in G^5 \times G^5$ with $x_i + y_{i+d} \in A$ for all $i \in \mathbb{Z}/5$ and $d \in \{0, 1, 2\}$. Problem 12 of Ben Green's *100 open problems* (version of 30 January 2026, p. 9) asks whether $m^{15} \le N^5 L$ always. Theorem 1: for every finite abelian group $G$ and every $f : G \to [0, 39/4]$ of mean one, the normalized Möbius-ladder density satisfies $t(f) \ge 1$; hence (Corollary 2) $m^{15} \le N^5 L$ whenever $39m \ge 4N$, that is, at every density at least $4/39 \approx 0.102564$. Theorem 3: for every simple bipartite graph with parts of size $N \le 800$ in which every vertex has degree $m \ge 1$, with $39m < 4N$, the same count inequality holds. Corollary 4: $m^{15} \le N^5 L$ for every subset of every abelian group of order at most $800$; it rests only on Theorems 1 and 3. Computer-assisted; preprint, not peer reviewed.

**Background.** The strongest universal density threshold we found earlier is $2/19 \approx 0.105263$, a Lean theorem in G. H. Liu's repository GaryHaoyuLiu/green-12 (commit 44746c0, 17 December 2026), which also proves the inequality for every abelian group of order at most $640$. Earlier thresholds: $10/17$ and $9/20$ (Yi Yu, Zenodo, doi:10.5281/zenodo.24740272 and doi:10.5281/zenodo.24894846), $5/13$ for biregular graphs (Peng and Wu, doi:10.5281/zenodo.25032663, Thm. 4.4), $1/4$ for biregular kernels (C. Davis's project, 1337isnot1337/solved-conjectures). The author's earlier record (doi:10.5281/zenodo.25425806) proved the sparse range $19m < 2N$ for $N \le 788$ and, assuming Liu's $2/19$ theorem, every subset for $N \le 788$. A dated search on 2026-12-26 (arXiv, OpenAlex with citers, TheoremSearch, zbMATH Open, Zenodo, DataCite, Palomar, Hexagon, GitHub code, issues and pull requests) found no earlier proof below density $2/19$ in all abelian groups, and none for every subset at an order above $788$; this is not a claim of priority.

**Method.** Theorem 1 follows Liu's proof of $2/19$: the rung operator and rectangle positivity $T + D/3 \succeq 0$ of Peng and Wu, a quadratic test adapted from Davis, Liu's four-step fold, positive spectral tests and two-sided shift estimate. New here are a tilted zero-mode trial vector orthogonal to every momentum trial vector, a third-moment term in the shifted test, a symmetrized bound on the four-frequency correlation, an exact expansion of the fifth trace in each momentum block, and a rational parametrization that removes all square roots; the remaining inequalities are finite polynomial positivity statements in at most three variables, certified on 14 intervals with 460 + 14 Bernstein boxes. Theorem 3 specializes the operator chain of the order-$788$ record to shift zero, adds an integer bound on the codegrees valid for every regular bipartite graph, and uses three fixed parameter rows for the 6361 pairs with $39m < 4N$, $m^5 > N^3$, $N \le 800$; smaller $m$ follow from a star count. Theorem 1 is needed for Corollary 4: at orders $789$ to $800$, $14$ pairs with $4/39 \le m/N < 2/19$ are not covered by the three rows.

**Verification.** The certificate for Theorem 1 (integer pairs only, SHA-256 e8451a3961d9d014cb6aea7ee7bb373e52707de94ea843c2978eab6addf2bdaf) is accepted by three independent exact programs: a Python program, a C++17/GMP program, and a separately written Python program. Theorem 3 is proved for all 6361 pairs by an integer Bernstein program and an independent rational Sturm program. A stress file recounts $L$ from its definition on 231 subsets of small groups, checks the sparse lemmas exactly on small hosts, and with the other programs rejects 31 corrupted inputs. All Python programs use the standard library only, refuse `python3 -O`, and each runs in under one minute (observed 0.2–6 s) on Apple Silicon. The programs check the finite statements exactly; the operator inequalities are proved on paper and only tested on small cases by the programs.

**Scope and limits.** The proofs are on paper, checked by AI referees and not peer reviewed; nothing is formalized. Problem 12 remains open below density $4/39$ in groups of order above $800$; at $(N, m) = (801, 80)$ the three rows of Theorem 3 fail. Liu's results are cited from the README and notes of Liu's repository at commit 44746c0; Liu's Lean projects were not rebuilt; Yu's thresholds are cited from the record titles. Code MIT, text CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [green12-density-4-39-order-800.pdf](green12-density-4-39-order-800.pdf) | 228,937 | `5d7cf4859768ad9d8acc81828f7bcc83` |
| [green12-density-4-39-order-800.zip](green12-density-4-39-order-800.zip) | 370,131 | `a14d99c40cef753ae6a6db6d9aed04fc` |

## How to cite

```bibtex
@misc{pullagurla_green12_density_4_39_order_800,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Green's Problem 12 on Möbius-ladder counts holds at density at least 4/39 and in all abelian groups of order ≤ 800 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25652581},
  url          = {https://doi.org/10.5281/zenodo.25652581}
}
```
