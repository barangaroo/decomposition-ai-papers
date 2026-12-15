# Suho Oh fibre systems and pure O-sequences for corank-3 matroids: weighted classes and bounded-line cosimple duals (computer-assisted)

**DOI:** [10.5281/zenodo.24908685](https://doi.org/10.5281/zenodo.24908685)  
**Zenodo record:** https://zenodo.org/records/24908685  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-06  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [corank3-fibre-systems-v1.zip](corank3-fibre-systems-v1.zip) (250,135 bytes, md5 `975744e809949b87e70de95d83072c6f`)
- [corank3-fibre-systems.pdf](corank3-fibre-systems.pdf) (197,796 bytes, md5 `4071b578ac7d7043a0065982e8276725`)

## Description

Stanley conjectured in 1977 that the $h$-vector of every matroid is a pure $O$-sequence. This preprint works with Suho Oh's fibre systems (arXiv:2609.17446v2): a basis carrying a fibre system gives a pure multicomplex with degree sequence $h(M)$. It treats corank-$3$ matroids $M=N(w)^*$, where $N$ is a simple rank-$3$ matroid on $s$ points with parallel-class weights $w\in\mathbb{Z}_{\ge 1}^s$. Computer-assisted; preprint, not peer reviewed.
- Theorems 1–3. An exact corank-$3$ cone-sum identity, a weighted Björner box-sum identity, canonical corank-$2$ fibre families, and purity and $h(K_R)$-dominance of the decoupled offset multicomplex $\mathcal{A}(R)$ for every cosimple corank-$3$ matroid and every dead triangle $R$.
- Question 7.3 of Oh. Infinite non-graphic classes of unbounded rank in which every basis carries a fibre system (Theorems 4A, 4B, 5A, 5B, 7): all cosimple corank-$3$ matroids with lines of at most $3$ points (all ranks; this includes duals of Steiner triple systems, $F_7^*$, $AG(2,3)^*$ and the duals of the Pappus and Desargues configurations), all cosimple corank-$3$ matroids with lines of at most $4$ points and $r(K_R)\ge 10$, all weighted corank-$3$ matroids with $s\le 6$, and all weighted $U_{3,s}(w)^*$.
- Stanley's conjecture (Theorems 5C, 7, 8). Proved via fibre systems for all weighted corank-$3$ matroids with $s\le 7$ parallel classes (arbitrary weights and rank), for all weighted disjoint-line corank-$3$ matroids, and for all weighted corank-$3$ matroids whose geometry is two intersecting lines. Constantinescu, Kahle and Varbaro (arXiv:1212.3426v2, Thm. 2.18) covered $s\le 5$.
- Proposition 6. $F_7^*(1,1,1,1,1,1,2)$, with $(r,g,n)=(5,3,8)$, has a basis carrying no fibre system, and it is the only matroid on $n\le 8$ elements with this property. Oh's example $G_4$ has $18$ elements.
Background. Stanley's conjecture is known for cographic, paving, rank $\le 3$, corank $\le 2$, cotransversal, rank $\le 4$ and positroid matroids and for $n\le 9$ (Merino; Merino, Noble, Ramírez-Ibáñez and Villarroel; Hà, Stokes and Zanello; De Loera, Kemper and Klee; Oh; Klee and Samper; He, Lai and Oh). Yiming Liu (Zenodo, 10.5281/zenodo.23569812) claims the conjecture for duals of simple rank-$3$ matroids by a numerical argument that gives no fibre systems and does not cover arbitrary parallel classes. A search of arXiv, Crossref, Zenodo and the web on 6 December 2026 found no earlier proof of the weighted results or of the fibre-system results here. This is not a claim of priority.
Verification. python3 verify/verify_all.py (Python standard library only, exact integer and Fraction arithmetic, about $2.5$ s on an Apple M5 Max) checks the finite cases: Theorem 4B for $10\le r\le 19$, Theorem 5B ($s=6$, all $9$ classes), Theorem 5C ($s=7$, all $23$ classes and $112$ orbits, using the exact rational Farkas certificates in s7_farkas_certs.json), and Proposition 6 (including all $68$ cosimple $s=8$ classes, $3308$ bases). It runs $5$ built-in mutation tests.
Scope and limits. The structural identities and the infinite tails are proved on paper and are not machine-checked. Stanley's conjecture for general weighted intersecting corank-$3$ matroids with $s\ge 8$ stays open. Theorem 4.10 and Question 7.3 are from Oh's unrefereed preprint. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.
