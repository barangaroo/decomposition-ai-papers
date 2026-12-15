# Centrally symmetric 3-polytopes with at most 12 vertices are illuminated by three pairs of opposite directions

**DOI:** [10.5281/zenodo.24587488](https://doi.org/10.5281/zenodo.24587488)  
**Zenodo record:** https://zenodo.org/records/24587488  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-27  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [hadwiger-symmetric-3d-v12-v1.zip](hadwiger-symmetric-3d-v12-v1.zip) (274,412 bytes, md5 `5f55e12e2bd246a6d2bd3ceee93980dc`)
- [hadwiger-symmetric-3d-v12.pdf](hadwiger-symmetric-3d-v12.pdf) (165,412 bytes, md5 `7b409761c10d448a6d5f3217b6f7db60`)

## Description

Let $c(K)$ be the illumination number of a convex body $K$ (Boltyanski–Hadwiger), and let $c_{\pm}(K)$ be the least even number $2k$ such that $k$ pairs of opposite directions $\pm u_1,\dots,\pm u_k$ illuminate $K$; this is twice the X-ray number of Bezdek and Zamfirescu. For centrally symmetric $K\subset\mathbb{R}^3$, Lassak (1984) proved $c_{\pm}(K)\le 8$.
Theorem. Every centrally symmetric convex polytope $P\subset\mathbb{R}^3$ with at most $12$ vertices that is not a parallelepiped is illuminated by three pairs of opposite directions, and by no two: $c(P)\le c_{\pm}(P)=6$.
The proof is written out in the paper. Its main tool holds in every dimension: two vertices $u,w$ of a centrally symmetric polytope are illuminated by a common direction if and only if $u$ and $-w$ lie on no common facet. With the Danzer–Grünbaum theorem on antipodal sets, a structure lemma and a count with Euler's formula, the theorem reduces to four finite case tables. Only these tables are machine-checked: in the Lean 4 kernel (decide +kernel, no sorry, no native_decide, no Mathlib) and by three independent enumerations. Lean defines no polytope or illumination number; the geometric lemmas are not formalised, and the written proof has not been refereed.
Conjecture (not proved). $c_{\pm}(K)=6$ for every centrally symmetric convex body $K\subset\mathbb{R}^3$ that is not a parallelepiped. Evidence only: $106$ symmetric benchmark polytopes with $6$ to $28$ vertices, checked by two independent exact programs, and a search over $55{,}341$ polytopes with $8$ to $28$ vertices (one exact program), with no exception. The case of $14$ or more vertices is open.
Files: the paper (PDF) and a zip with the LaTeX source, the Lean file, the two exact verifiers (Python, C++20), the table enumerators, a script that tests the paper's lemmas in exact arithmetic, the search program, the benchmark suite and stored results, a one-command verification script, and the log of a complete run.
