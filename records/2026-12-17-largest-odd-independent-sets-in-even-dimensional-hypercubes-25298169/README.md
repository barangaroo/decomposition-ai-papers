# Largest odd independent sets in even-dimensional hypercubes times odd cycles and in 4×n and 4×4×n tori

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-17 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25298169.svg)](https://doi.org/10.5281/zenodo.25298169)

- **Read:** [odd-independence-cube-cycle.pdf](odd-independence-cube-cycle.pdf) · [web page](https://decomposition.ai/papers/odd-independence-cube-cycle/) · [Zenodo record](https://zenodo.org/records/25298169)
- **Cite:** [doi:10.5281/zenodo.25298169](https://doi.org/10.5281/zenodo.25298169) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** odd independent set, odd independence number, Cartesian product, toroidal grid, hypercube, cycle, Lean 4, graph theory

## Abstract

A set $S$ of vertices of a graph is odd independent if it is independent and every vertex outside $S$ has no neighbour or an odd number of neighbours in $S$; $\alpha_{\rm od}$ is the largest size of such a set. Problem 27 of Caro, Petruševski, Škrekovski and Tuza (arXiv:2510.01897v1) asks for $\alpha_{\rm od}$ of Cartesian products of paths and cycles. We prove three exact formulas. For every even $r \ge 2$ and odd $n \ge 3$, $\alpha_{\rm od}(Q_r \square C_n) = 2^r \lfloor n/3 \rfloor$, where $Q_r$ is the $r$-cube; since $Q_{2k} \cong C_4^{\square k}$, this covers every product of four-cycles with one odd cycle. For every $n \ge 3$, $\alpha_{\rm od}(C_4 \square C_n)$ equals $3n/2$ if $4 \mid n$ and $4\lfloor n/3 \rfloor$ otherwise, and $\alpha_{\rm od}(C_4 \square C_4 \square C_n)$ equals $6n$ for even $n$ and $16 \lfloor n/3 \rfloor$ for odd $n$. More generally, $\alpha_{\rm od}(G \square C_n) \le |V(G)| \lfloor n/3 \rfloor$ for odd $n$ whenever any two distinct vertices of $G$ have an even number of common neighbours, with equality when $G$ is also bipartite with even degrees. Preprint, not peer reviewed.

**Background.** Gonzalez (Zenodo, doi:10.5281/zenodo.21994869, Theorem 1) expresses $\alpha_{\rm od}$ of every finite product of paths and cycles as a max-plus transfer value (a closed walk when the last factor is a cycle), which determines each finite case by computation, and proves $\alpha_{\rm od}(C_m \square C_n) = 3mn/8$ when $4 \mid m, n$ (Corollary 8); this gives our second formula when $4 \mid n$. Caro et al. give $\alpha_{\rm od}(C_3 \square C_4) = 4$ (arXiv:2510.01897v1, p. 6) and $\alpha_{\rm od}(Q_6) = 24$ (arXiv:2509.20763v2, Proposition 28), and their Theorem 22 (arXiv:2509.20763v2) yields the lower bounds $4\lfloor n/3\rfloor$, $2^r\lfloor n/3\rfloor$ ($r$ even) and $6n$ for even $n$ and, with a triangle-partition argument, the case $n=3$ of the first formula; its proof also gives our constructions for odd $n$. An unrefereed GitHub note (keaghan12/odd-independence-cayley-bound, Theorem 1) bounds independent sets with no full neighbourhood in abelian Cayley graphs of degree $r\ge3$ by $\frac{r-1}{2r}|\Gamma|$ (giving $20n/3$ for $C_4\square C_4\square C_n$ also at $n=3$), and the SCOPE2026 repository determines $\alpha_{\rm od}(K_2 \square C_n)$. New here, as far as we found, are the parity identity and the remaining upper bounds: for $Q_r \square C_n$ with odd $n \ge 5$, for $C_4 \square C_n$ with $n \ge 5$, $4 \nmid n$ and $n \ne 6$, and $6n$ for $C_4 \square C_4 \square C_n$ with even $n \ge 6$. The general torus bound $\frac{2d-1}{4d}N$ ($d \ge 2$) (Fernández Burló, doi:10.5281/zenodo.24690142, for equal sides; doi:10.5281/zenodo.24864369, Proposition 2, for unequal sides at least four) gives $20n/3$ for $C_4 \square C_4 \square C_n$ with $n \ge 4$. We found no earlier statement of the new parts (searched 16–17 December 2026: arXiv, Zenodo via DataCite, GitHub code and repositories, Semantic Scholar citation list of arXiv:2510.01897; the OpenAlex citation list was rate-limited). This is not a claim of priority.

**Method.** In $G \square C_n$ with even common-neighbour counts, a vertex of $G$ selected in layers $i$ and $i+2$ is selected in every layer $i+2k \bmod n$, because the square of the adjacency matrix of $G$ is diagonal modulo two. On an odd cycle this forces gaps of at least three in every column. When $G$ is also bipartite with even degrees, a construction with the two colour classes on consecutive layers followed by an empty layer, as in the proof of Theorem 22 of Caro et al., attains the bound. For $C_4 \square C_n$ a case analysis of a repeating column gives the even lengths. For $C_4 \square C_4 \square C_n$ with even $n$, an exhaustive enumeration shows that four consecutive layers hold at most 24 selected vertices, and alternating colour classes with an antipodal pair removed attain $6n$. Figure 1 of the paper shows both constructions.

**Verification.** The counting step of the odd-cycle bound is proved in Lean 4.34.1 with Mathlib (axioms: propext, Classical.choice, Quot.sound); the step from graphs to its hypotheses is on paper. Two Python programs (standard library) that share no code check the constructions, the 24-vertex window bound (743 independent layers, 214,347 admissible middle pairs; and separately by brute force), the exact values of $C_4 \square C_n$ for $n \le 60$ by the transfer formula, exhaustive values on 17 whole graphs including $4 \times 4 \times 5$, and 1992 rejected mutations (plus eleven repeated-vertex lists). Runtime: check.py about 3 s, stress.py about five minutes, on an Apple M5 Max (one thread); see `logs/`.

**Scope and limits.** The proofs of the theorems are on paper and were checked by the author and AI referees, not peer reviewed; the window bound is computer-assisted. Strong odd colourings, path factors other than $K_2$ (the window lemma concerns four-layer windows only), and other side lengths apart from the example $C_8 \square C_5$ are not treated. Code MIT licence; text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [odd-independence-cube-cycle.zip](odd-independence-cube-cycle.zip) | 143,099 | `f74b5034b7273b3215e5e89c22bbad66` |
| [odd-independence-cube-cycle.pdf](odd-independence-cube-cycle.pdf) | 107,894 | `a1d72d1212ac81fd641c158839e90fb2` |

## How to cite

```bibtex
@misc{pullagurla_odd_independence_cube_cycle,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Largest odd independent sets in even-dimensional hypercubes times odd cycles and in 4×n and 4×4×n tori},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25298169},
  url          = {https://doi.org/10.5281/zenodo.25298169}
}
```
