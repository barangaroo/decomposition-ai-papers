# Tensor rank of the algebras 𝔽[x₁, …, xₙ]/(x₁ᵈ, …, xₙᵈ) and of Kronecker powers of the W-state

**DOI:** [10.5281/zenodo.24530819](https://doi.org/10.5281/zenodo.24530819)  
**Zenodo record:** https://zenodo.org/records/24530819  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-25  
**Version:** v1.1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [zuiddam-w-state-ranks-certificates.zip](zuiddam-w-state-ranks-certificates.zip) (135,387 bytes, md5 `94183d1b28dd486e13e095ab45abc6ce`)
- [zuiddam-w-state-ranks-paper.pdf](zuiddam-w-state-ranks-paper.pdf) (101,986 bytes, md5 `4043dff636680043da5d62bec21d718a`)

## Description

v1.1: removes a local file-system path from the metadata of one certificate file (data/A42_gf5_best_p1_EXACT_PURE_Q.json). All decompositions, results and the paper are unchanged.
Let $A_{d,n}=\mathbb{F}[x_1,\dots,x_n]/(x_1^d,\dots,x_n^d)$; for $d=2$ its multiplication tensor is the Kronecker power $W^{\boxtimes n}$ of the W-state tensor. We give new lower and upper bounds for the tensor rank of these tensors.

Upper bounds, by explicit decompositions checked in exact arithmetic: $R_{\mathbb{R}}(W^{\boxtimes 4}) \le 43$ (previously $48$; the decomposition is defined over $\mathbb{Q}(\sqrt{1213})$), and over $\mathbb{Q}$: $R(A_{3,2}) \le 21$, $R(A_{4,2}) \le 47$, $R(A_{3,3}) \le 102$ (previously $25$, $49$, $125$).

Lower bounds, over every field: a refinement of Bläser's substitution bound combined with the Clements–Lindström theorem improves most entries of Zuiddam's table, e.g. $R(A_{3,3}) \ge 60$, $R(A_{4,2}) \ge 34$, and $R(W^{\boxtimes n}) \ge 16, 34, 71, 148$ for $n = 3,4,5,6$. Together: $R(W^{\boxtimes 4}) \in [34,43]$, $R(A_{3,2}) \in [18,21]$, $R(A_{4,2}) \in [34,47]$, $R(A_{3,3}) \in [60,102]$.

Files:

• zuiddam-w-state-ranks-paper.pdf — the paper (3 pages).

• zuiddam-w-state-ranks-certificates.zip — the decompositions (data/), two independently written exact checkers and the lower-bound table computation (verify/), their outputs (logs/), and the LaTeX source. See README.md.

The decompositions were found by computer search with substantial AI assistance; the upper bounds rest only on the exact certificates. Code in the zip is MIT-licensed.
