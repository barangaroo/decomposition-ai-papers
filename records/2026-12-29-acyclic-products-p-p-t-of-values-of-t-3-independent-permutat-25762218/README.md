# Acyclic products P₁⋯P_t=λ of values of t≥3 independent permutations: distinct-value solutions number at least (1−o(1)) times the average when Σⱼnⱼ²=o(N)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25762218.svg)](https://doi.org/10.5281/zenodo.25762218)

- **Read:** [mirror-equations-three-unknowns.pdf](mirror-equations-three-unknowns.pdf) · [web page](https://decomposition.ai/papers/mirror-equations-three-unknowns/) · [Zenodo record](https://zenodo.org/records/25762218)
- **Cite:** [doi:10.5281/zenodo.25762218](https://doi.org/10.5281/zenodo.25762218) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Cryptography · Pseudorandomness & Mirror Theory
- **Keywords:** mirror theory, Patarin, sum of permutations, linear hypertrees, equations in more than two unknowns, beyond-birthday security, forbidden values, finite groups

## Abstract

Let $G$ be a finite group of order $N$ and $\pi_1,\dots,\pi_t$ independent uniform permutations of $G$. Outputs of constructions such as sums of permutations give systems of $e$ equations $P_1\cdots P_t=\lambda_m$ in which the $a$-th unknown of each equation is a value of $\pi_a$, an unknown may occur in several equations, and the hypergraph of equations is assumed Berge-acyclic (no cycle of equations closes). Patarin's mirror heuristic says that the number of solutions whose values of each permutation are pairwise distinct is at least about the average $\prod_a(N)_{p_a}/N^e$ over the constants. For equations $P_a=P_b\lambda$ in two unknowns of one permutation, Note 000108 of anthropics/crypto-notes proves this for non-degenerate systems when the cubes of the component sizes sum to at most $N/8$ (for several permutations it gives a factor that can be below 1) and shows that the linear condition $\xi_{\max}p=o(N)$ does not make the count approach the average. Equations in more than two unknowns are Open Problem 5 of Cogliati, Dutta, Nandi, Patarin and Saha (EUROCRYPT 2023). Preprint, not peer reviewed; proofs on paper, finite cases checked by computer.

**Results.** (1) In a system whose equations all have at least three unknowns, over any finite group, under the uniform distribution on all solutions any two unknowns of a component are exactly independent and uniform. This is known: it follows from planted-distribution results of Kothari, Mori, O'Donnell and Witmer (arXiv:1701.04521), and for linear equations over finite fields with the same number of unknowns in every equation from Cogliati, Jha, Naccache, Nandi and Saha (ASIACRYPT 2025); the paper gives a short direct proof. (2) For $t\ge3$, if $q=\frac1N\sum_jn_j^2\le\frac1{17}$, where $n_j$ are the sizes of the components with at least one equation, the number of valid solutions (distinct values for each permutation) is at least $\exp(-3.6q^2)\prod_a(N)_{p_a}/N^e$; since $q\le\xi_{\max}p/N$, the factor tends to 1 whenever $\xi_{\max}p=o(N)$. This is the analogue for $t\ge3$ of the forest form of a conjecture of the AICR archive (statement c/0002), which concerns pairwise XOR systems; a two-permutation example shows it fails for $t=2$. (3) A version with arbitrary forbidden sets of values and no symmetry: relative to the product of the numbers $M_j$ of valid solutions of the components with at least one equation and greedy-process avoidance factors, times an exact factor $\max(0,N-|F_{c}|-\sigma_{c})$ for each unknown in no equation ($\sigma_c$ the number of earlier unknowns of its class $c$), under the load conditions $\sum_jn_j^2/(\alpha_jN)\le1/16$ ($\alpha_j=M_j/N^{n_j-e_j}$) and $\sigma_{i-1}\hat u_i\le1/16$, both over the components with at least one equation. (4) For $t\ge3$, no forbidden values and components of every size, if each equation has its $t$ unknowns in $t$ distinct classes and each class has at most $N/(2(t-1))$ unknowns, the factor is at least $1-(t-2)p^3/N^2$. (5) Exact counts for two equations show that the factor cannot be 1 for any $t\ge3$; with a single permutation over $\mathbb F_2^n$ ($N=2^n\ge8$), two equations on disjoint triples with equal constants already give fewer than $(N)_6/N^2$ solutions, so the exact bound fails there too. (6) For a fixed hypertree of distinct inputs, the total variation distance between products of $t\ge3$ independent permutations and uniform outputs is at most $3.6q^2$ when $q\le1/17$, and at most $(t-1)(t-2)e\max_ap_a^2/N^2$ when $\max_ap_a\le N/(2(t-1))$.

**Related work.** Cogliati, Jha, Naccache, Nandi and Saha (ASIACRYPT 2025, doi:10.1007/978-981-95-5018-0_18) bound the number of solutions of acyclic partite column-uniform linear systems over finite fields with $t\ge3$ unknowns per equation and forbidden values (at most $s$ per class), relative to a mean that accounts for the forbidden values: with $t$ classes, $t$ unknowns per equation, $r$ unknowns, $Q$ equations ($0<Q$, $Q,t<r$), $Q_i$ of them in the $i$-th component, $\xi_S$ the largest number of unknowns in a component and $\xi_S(s+Q)\le N/2$, their error is bounded by terms that include $\sum_i2tQ_i^2/N$ (over components with at least two equations) and $6Q(s+Q)^t/N^t$ (the latter limits it to about $N^{3/4}$ equations for $t=3$); result (2) has a second-order error, holds in every finite group and allows a number of unknowns of order $N$ when the components are small, but has no forbidden values.

**Method.** Pairwise independence bounds the probability that a component (conditioned on its valid solutions, a fraction $\alpha_j$ of all) covers two given distinct points (a value together with its permutation) by $n_j(n_j-1)/(\alpha_jN^2)$, whereas for equations in two unknowns it can be of order $n_j/N$. Inserted into the greedy placement and trace inequality of Note 000108, without its symmetry and intersection hypotheses, this replaces the sum of cubes by the sum of squares. An action of $G^{t-1}$ that is transitive on the values of each permutation makes the main term explicit.

**Verification.** Two separately written exact-arithmetic Python programs check finite cases of the statements (pairwise independence on 49 and 32 hypertrees over abelian and non-abelian groups, the exact counts, two-component instances of the main bound over groups of order 307, 578 and 601, and the forbidden-value bound with no symmetry), a stress file compares them and rejects 12 mutated statements. Running time: under one minute for all programs together (each under 30 seconds). We found no earlier proof of result (2) and of the other results beyond those credited (arXiv, OpenAlex with citing works, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub; searched 29 December 2026); this is not a claim of priority.

**Scope and limits.** The main bound needs every equation to take one unknown from each of the $t$ permutations, in a fixed order; other systems are covered only by the non-explicit bound (3), under its load conditions, and by (4) when each equation has its unknowns in distinct classes. The constants 17 and 3.6 are not optimized. The proofs have not been peer reviewed or formalized.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [mirror-equations-three-unknowns.pdf](mirror-equations-three-unknowns.pdf) | 212,079 | `045e9f682a35b03e2b649c81983c517a` |
| [mirror-equations-three-unknowns.zip](mirror-equations-three-unknowns.zip) | 281,260 | `d9103b7faff11dcdd118c150c7c022cf` |

## How to cite

```bibtex
@misc{pullagurla_mirror_equations_three_unknowns,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Acyclic products P₁⋯P_t=λ of values of t≥3 independent permutations: distinct-value solutions number at least (1−o(1)) times the average when Σⱼnⱼ²=o(N)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25762218},
  url          = {https://doi.org/10.5281/zenodo.25762218}
}
```
