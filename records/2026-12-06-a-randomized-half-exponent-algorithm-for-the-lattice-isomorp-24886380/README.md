# A randomized half-exponent algorithm for the lattice isomorphism problem, conditional on string canonization

**DOI:** [10.5281/zenodo.24886380](https://doi.org/10.5281/zenodo.24886380)  
**Zenodo record:** https://zenodo.org/records/24886380  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-06  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [lip_half_exponent.pdf](lip_half_exponent.pdf) (226,066 bytes, md5 `f68ccc1ce09525101ca684893073eb69`)
- [lip-half-exponent-package.zip](lip-half-exponent-package.zip) (293,001 bytes, md5 `5d28a1432b92df99cfbd3db2006c2067`)

## Description

Randomized algorithms for the decision, search and automorphism-group versions of the general Lattice Isomorphism Problem on rational lattices, running in time and memory $n^{n/2+o(n)}\cdot\mathrm{poly}(b)$ classically and in time and QRAM size $n^{n/3+o(n)}\cdot\mathrm{poly}(b)$ in the quantum QRAM model, with a fractional matroid connectivity-matching theorem proved via Barthe's isotropic position. The $n^{o(n)}$ canonicalization step is conditional on a black box for canonical forms of strings under permutation groups (Babai, STOC 2019, Theorem 2.2, proof sketched there) together with a classical decision-to-stabilizer reduction that is cited, not re-derived. Preprint, not peer reviewed.
Background. The strongest prior bounds for general lattices are $n^{n+o(n)}$ classically and $n^{2n/3+o(n)}$ in the QRAM model (Aggarwal, Jiang, Li, Liu, ePrint 2026/1406, read from its abstract page only), improving the $n^{O(n)}$ algorithm of Haviv and Regev (SODA 2014). Bennett and Fridberg obtained $2^{n/2+o(n)}$ for self-dual lattices only. I searched arXiv, ePrint, Zenodo and the web on 2026-12-06 and found no earlier $n^{n/2+o(n)}$ algorithm for general LIP; an OpenAlex citer search was rate-limited and is incomplete. This is not a claim of priority.
Method. A heat-comparison argument with a dual Gaussian sample at scale $k\log_2 n$, a matroid basis-union jump lemma, a submodular decomposition extracting at most $2k$ shortest vectors, a birthday collision step, and a local-global canonicalization with block-RREF $\mathbb{Z}_{(p)}$-bases. The overall paradigm follows Haviv–Regev and Aggarwal–Jiang–Li–Liu.
Verification. Eight elementary scalar and list lemmas are checked in Lean 4.36 (no sorry; axioms propext, Quot.sound or none). Three Python scripts (verify_core_lemmas.py, verify_independent.py, verify_oracle.py) check finite exact instances, and their --mutate modes (4 + 3 + 3 corruptions) all fail as required. Logs are in the zip.
Scope and limits. The checks do not cover Theorems 2–4 in general, the $n/2$ exponent, lattices with positive basis-exchange number at the stated scale, or the canonical-form black box. Theorem 5 has had no expert review. Two independent AI referee passes found no mathematical error in Section 3.5 but did not re-verify every analytic constant. Text and code were produced with substantial help from AI systems; the author directed the work.
