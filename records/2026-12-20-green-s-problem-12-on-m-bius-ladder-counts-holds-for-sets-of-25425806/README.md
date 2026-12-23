# Green's Problem 12 on Möbius-ladder counts holds for sets of density below 2/19 in abelian groups of order at most 788 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-20 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25425806.svg)](https://doi.org/10.5281/zenodo.25425806)

- **Read:** [green12-sparse-order-788.pdf](green12-sparse-order-788.pdf) · [web page](https://decomposition.ai/papers/green12-sparse-order-788/) · [Zenodo record](https://zenodo.org/records/25425806)
- **Cite:** [doi:10.5281/zenodo.25425806](https://doi.org/10.5281/zenodo.25425806) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** Green's open problems, Möbius ladder, Sidorenko's conjecture, Cayley graphs, additive combinatorics, computer-assisted proof, exact certificates

## Abstract

Let $G$ be a finite abelian group of order $N$, let $A\subseteq G$ have $m$ elements, and let $L$ count the pairs $(x,y)\in G^5\times G^5$ with $x_i+y_{i+d}\in A$ for all $i\in\mathbb{Z}/5$ and $d\in\{0,1,2\}$. Problem 12 of Ben Green's list of open problems asks whether $m^{15}\le N^5L$ always. We prove $m^{15}<N^5L$ whenever $N\le 788$, $m\ge1$ and $19m<2N$ (Theorem 1), and, for $N\le 779$, the same strict inequality for every simple bipartite graph with parts of size $N$ in which every vertex has degree $m$ (Theorem 2). Combined with G. H. Liu's Lean theorem for density at least $2/19$ (`G12.green12_two_over_19`, which we cite and did not rebuild), this gives Green's inequality for every abelian group of order at most $788$ (Corollary 3); the corollary depends on Liu's theorem. Computer-assisted: 6762 exact certificates, checked by two independent exact programs. Preprint, not peer reviewed.

**Background.** Green (100 open problems, version of 30 January 2026, Problem 12, p. 9) relates the question to the Cayley-graph case of Sidorenko's conjecture for the Möbius ladder $K_{5,5}\setminus C_{10}$. Liu's repository (github.com/GaryHaoyuLiu/green-12, commit 44746c0, 17 December 2026) proves the inequality in Lean for every abelian group of order at most $640$ (`G12.green12_order_640`) and for density at least $2/19$. Peng and Wu (doi:10.5281/zenodo.25032663, Theorems 3.1, 4.4, 5.1) prove rectangle positivity and the inequality for biregular hosts of density at least $5/13$ or at most $(n_Xn_Y)^{-1/4}$; C. Davis's project (github.com/1337isnot1337/solved-conjectures) proves it for biregular hosts of density at least $1/4$; Y. Yu (doi:10.5281/zenodo.24740272, 10.5281/zenodo.24894846) treats densities at least $10/17$ and $9/20$. We found no earlier claim of the inequality for every abelian group of some order above $640$ (arXiv, OpenAlex including citing works, TheoremSearch, zbMATH Open, Zenodo, GitHub repositories, code and pull requests, searched 2026-12-20). This is not a claim of priority.

**Method.** The proof follows Liu's operator method: the rung operator and rectangle positivity $T+D/3\succeq0$ of Peng and Wu, a quadratic test adapted from C. Davis's project, and Liu's shifted test operator $J=T^2-DT/6+rT$, trace identity, four-step fold and choice of bound on the sign of $R_r(h)=h^2/12-7rh/3-r^2$. New here: a lower bound for the local four-cycle density that applies Cauchy–Schwarz to the codegree entries off the anchor row, anchor column and diagonal, with their exact sum (Liu's order-640 notes already keep those three lines); global degree bounds for the sparse range, including an integer additive-energy bound for Cayley graphs; and parameters chosen separately on intervals of the mean rung degree, with exact certificates for all 6762 pairs $(N,m)$ with $279\le N\le788$, $19m<2N$ and $m^{10}>N^6$. Smaller pairs follow from a star count. Figure 1 of the paper shows the three ranges in the $(N,m)$ plane.

**Verification.** `verify/author_check.py` (sympy rationals, Bernstein bisection; 3 minutes (1750 s of CPU time)) and `verify/referee_check.py` (an independent checker written by an AI referee: Sturm sequences over the rationals; 20 seconds) accept every certificate and check that every pair with $N\le779$ uses only the regular-graph bound. `verify/ingredients.py` checks the trace identity symbolically and tests every inequality of the chain in floating point on 120 small graphs, half of them not Cayley graphs. `verify/stress.py` shows that both checkers reject 31 corrupted certificates and calibrated line raises, runs ablations of the new local bound, and checks the boundary pair $(789,83)$. Times on an Apple M5 Max laptop (18 CPU cores, arm64); all verifiers refuse to run under `python3 -O`. The programs check the certificates, not the operator inequalities, which are proved on paper.

**Scope and limits.** Theorem 1 covers only $19m<2N$ and $N\le788$; the first pair without a certificate is $(N,m)=(789,83)$. Corollary 3 depends on Liu's Lean theorem, read but not rebuilt. The proofs on paper were checked by AI referees, not by a human expert, and are not formalised. Sidorenko's papers were not read; they are cited as in Peng and Wu.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [green12-sparse-order-788.pdf](green12-sparse-order-788.pdf) | 174,019 | `a808b13df8f6e93fcc18716e12d8cf58` |
| [green12-sparse-order-788.zip](green12-sparse-order-788.zip) | 2,197,770 | `fad9c8bd6bd6ca22a5667d3577db2fea` |

## How to cite

```bibtex
@misc{pullagurla_green12_sparse_order_788,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Green's Problem 12 on Möbius-ladder counts holds for sets of density below 2/19 in abelian groups of order at most 788 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25425806},
  url          = {https://doi.org/10.5281/zenodo.25425806}
}
```
