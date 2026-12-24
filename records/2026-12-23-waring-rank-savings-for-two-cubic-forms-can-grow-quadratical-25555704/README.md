# Waring-rank savings for two cubic forms can grow quadratically in the smaller number of essential variables, conditional on an unrefereed preprint

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25555704.svg)](https://doi.org/10.5281/zenodo.25555704)

- **Read:** [quadratic-direct-sum-savings.pdf](quadratic-direct-sum-savings.pdf) · [web page](https://decomposition.ai/papers/quadratic-direct-sum-savings/) · [Zenodo record](https://zenodo.org/records/25555704)
- **Cite:** [doi:10.5281/zenodo.25555704](https://doi.org/10.5281/zenodo.25555704) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** Waring rank, cubic forms, tensor rank, direct sum, Strassen's direct sum conjecture, essential variables, rank gap

## Abstract

**Conditional result.** Every theorem below assumes the Euclidean tensor price of an OpenAI preprint of 24 November 2026 (its Theorem 1.1 and sum bound (2.3)), which has not been peer reviewed. Under this hypothesis, for every sufficiently large integer $d$ there are two integer cubic forms $F,G$ in disjoint sets of variables, with $F$ having exactly $d$ essential variables and $G$ more, such that the Waring rank $s$ (least number of weighted cubes of linear forms) satisfies $s(F)+s(G)-s(F+G)\ge d^2/1400$ over $\mathbb{R}$, $\mathbb{C}$ and every field of characteristic zero. At a prescribed smaller Waring rank $r$ the saving can be $r-O(r^{21/22})$. For ordinary three-tensors in characteristic zero, the maximum direct-sum saving at smaller largest flattening rank $d$ is within $5\lceil d^{1/9}\rceil^{17}$ of the maximum rank of a $d\times d\times d$ tensor, with one integer partner for every input, and two tensors of the same full format and rank $r$ can have joint rank $r+O(r^{21/22})$. The proofs are on paper. Preprint, not peer reviewed.

**Background.** Jianze Li (arXiv:2611.04502v1, Theorem 3.14, Corollary 3.15 and Open Problem 8.1) bounds the Waring-rank saving by $d^2/3+d/3+2$ over $\mathbb{R}$ and $\mathbb{C}$ and asks whether a subquadratic bound holds. A companion record by the same author (doi:10.5281/zenodo.25555845, Corollary 3), conditional on its Hypothesis (L) taken from Keewoo Lee's unrefereed thin matrix multiplication theorem, gives savings of order $d^2$ for two identical concise symmetric tensors; the present record adds the explicit constant $1/1400$, summands of different dimensions, and savings $r-o(r)$ at prescribed smaller rank. Shitov (Acta Math. 2019, doi:10.4310/acta.2019.v222.n2.a3) showed that tensor rank is not additive under direct sums. Jin Xie (MathOverflow answer 519681, 14 December 2026, and the Lean proof WeakDirectSum at revision 0987a242) showed that the ratio of joint rank to total rank of two complex three-tensors can approach $1/2$. With the parameters of his Lean proof, a fixed partner already gives a correction $O(d^{81/41})$ in the ordinary maximum-mode question over $\mathbb{C}$. Xie's repository refers to a manuscript, "The sharp constant for the rank of direct sums of complex three-tensors" (21 December 2026), whose specific tensor formats, integer specialization and common-format estimates lie outside his formal comparison; we could not obtain it, it may overlap Theorems 1 and 3, Corollary 2 and Lemma 15, and no priority is claimed for the ordinary-rank statements. Searches on 22 and 23 December 2026 covered arXiv, OpenAlex, Zenodo, GitHub, TheoremSearch, MathOverflow and the web; zbMATH was unavailable. This is not a claim of priority.

**Method.** For cubics, the linear forms of a short Waring decomposition of $\sum_j c_j\sum_i x_{ji}^2$, restricted to $c=0$, cube to a zero sum; an unconditional parameter count shows such a zero sum carries about half the parameters of a general list, giving $s(F)\ge 2N-o(N)$. The second cubic comes from Xie's ordinary block construction, with the block indexing of his Lean proof, whose terms are shared with $F$ through a two-cube identity. For ordinary tensors we follow Xie's derivation, averaging and two-cut argument, but keep both internal coordinates of every block in the two cuts, where his Lean proof fixes the row and the column of every block to a single value, and supply the shared label by grouping a seven-vertex complete graph using Kirill Khoruzhii's asymptotic-rank bound; the price comparison follows Xuyang Peng's displacement lemma (hexagon:2611.01470v1, Lemma A.1). This improves the exponent $81/41$ to $17/9$. A field transfer and a balancing step complete the proofs.

**Verification.** In the unpacked archive run the five Python programs in `verify/` (commands in README.md). On an Apple M5 Max the stress program took under two seconds (1.4–1.6 s in our replays; see logs/stress.log) and each other program under half a second. They check the shared-term and cube identities symbolically and by exact evaluation, the graph and price arithmetic, and the integer estimates, including the exponents for Xie's parameters; the stress program rejects 15 mutations and checks refusal under `python -O`. They do not certify any rank lower bound.

**Scope and limits.** All theorems are conditional on the Euclidean price theorem of the OpenAI preprint (openai/math revision 25d68c07, Theorem 1.1 and (2.3)), which has not been peer reviewed; the argument that uses it follows Peng's Lemma A.1, also not peer reviewed. Khoruzhii's complete-graph bound is reported as kernel-checked in Lean by its repository but is not peer reviewed. The cubic parameter count itself is unconditional. All theorems hold for sufficiently large parameters, with no numerical threshold, and are proved on paper; they were checked by AI reviewers, not by human referees. The two summands may differ. Nothing is claimed about border rank or positive characteristic. Code is MIT licensed, text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [quadratic-direct-sum-savings.pdf](quadratic-direct-sum-savings.pdf) | 175,379 | `ee1d7d14475cecf56af39f394848de09` |
| [quadratic-direct-sum-savings.zip](quadratic-direct-sum-savings.zip) | 218,902 | `bcc1cf123a7b038f8d6c1e4a777c8afd` |

## How to cite

```bibtex
@misc{pullagurla_quadratic_direct_sum_savings,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Waring-rank savings for two cubic forms can grow quadratically in the smaller number of essential variables, conditional on an unrefereed preprint},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25555704},
  url          = {https://doi.org/10.5281/zenodo.25555704}
}
```
