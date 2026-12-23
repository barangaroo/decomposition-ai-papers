# Gluing low-degree polynomials along coordinate cylinders and disjoint affine flats: a sharp bound for cylinders, an explicit bound for flats

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25461804.svg)](https://doi.org/10.5281/zenodo.25461804)

- **Read:** [cylinder-gluing-all-m-v2.pdf](cylinder-gluing-all-m-v2.pdf) · [web page](https://decomposition.ai/papers/cylinder-gluing-all-m/) · [Zenodo record](https://zenodo.org/records/25461804)
- **Cite:** [doi:10.5281/zenodo.25461804](https://doi.org/10.5281/zenodo.25461804) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** polynomial interpolation, coordinate cylinders, affine flats, subspace arrangements, Reed-Solomon codes, tensor codes, product expansion, cylinder gluing, quantum LDPC codes

## Abstract

Version 2. We prove that, over every field $F$ and in every dimension $m$, polynomials prescribed on a finite union of coordinate cylinders in a grid $S_1\times\dots\times S_m$, compatible on the overlaps and of degree less than $h_j$ in each free variable $X_j$, are the restrictions of one polynomial of degree less than $h_j$ in each variable, as soon as $h_i\ge\max\{1,\sum_{\alpha:\,i\in I_\alpha}w_\alpha\}$ for every $i$, where cylinder $\alpha$ fixes the coordinates in $I_\alpha$ to a point of a base that admits interpolation with bound $w_\alpha$; the threshold cannot be lowered by one at any coordinate (Theorems 1 and 2, unchanged from version 1). New in version 2: an explicit polynomial of total degree at most $t+\sum_\alpha w_\alpha-1$ that glues data of degree at most $t$ on pairwise disjoint affine flats grouped into parallel families, over every field, with the bound attained for $t=0$ (Theorem 9, Proposition 10); and, in the framework of an unrefereed manuscript of Tan and Zhu, product expansion in every prime characteristic with smaller constants (Corollary 3, replaced; conditional, see below). Preprint, not peer reviewed.

**Background.** In dual form Theorem 1 contains the cylinder-gluing theorem of Chen, Huang, Liu and Tang (arXiv:2609.28028v1, Theorem B.6), proved there by sheaf cohomology over an algebraically closed field of characteristic two under stronger hypotheses. The manuscript of Tan and Zhu, *Uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids* (November 2026, not on arXiv; GitHub repository guanyuzhu2014/Uniform-product-expansion---theory-and-Lean-certification, commit 5e07f3a; cited in arXiv:2611.23762v1), proves $r$-fold product expansion in characteristic two (its Theorem 1.4) assuming that theorem, and uses characteristic two only in its Lemma 4.1. For subspace arrangements, Derksen and Sidman (Adv. Math. 172 (2002), arXiv:math/0109035v1, Theorem 2.1) prove that $d$ linear subspaces of projective space have a $d$-regular ideal, Sidman (Adv. Geom. 2 (2002), arXiv:math/0110184v2, Corollary 1.6) bounds the regularity of a union of pairwise disjoint schemes by the sum, and McKinley, Shekhtman and Tuesink (arXiv:2208.12406v1, Theorem 2.3) prove existence of interpolation on disjoint complex varieties without a degree bound. We found no earlier elementary proof of Theorem 1 for $m\ge3$, no earlier statement of the coordinate-wise threshold, of Theorem 9, or of the manuscript's Lemma 4.1 and Theorem 1.4 in odd characteristic (arXiv, OpenAlex including works citing arXiv:2609.28028, arXiv:2611.23762 and arXiv:math/0109035, TheoremSearch, zbMATH Open, Zenodo, GitHub pull requests, issues and code; searched 21 December 2026). This is not a claim of priority.

**Method.** Theorem 1: a recursion on the family of cylinders fixes one block of coordinates at a time and corrects with factors $(X_j-a_j)$ times delta interpolants; no cohomology, no property of the field. Theorem 9: for flats $A_{\alpha,p}$ of family $\alpha$ the polynomial $L^{(\alpha)}_p(\pi_\alpha X)\prod_{\beta\ne\alpha}\bigl(1-\sum_{q}\ell_{\alpha,p;\beta,q}L^{(\beta)}_q(\pi_\beta X)\bigr)$, with affine forms $\ell$ separating pairs of disjoint flats, restricts to $1$ on $A_{\alpha,p}$ and to $0$ on every other flat. Corollary 3: Lemma 7 proves Lemma 4.1 of the manuscript in every characteristic $p$ (Frobenius powers chosen by the Chinese remainder theorem); step (I) of its Proposition 4.13 is run at the redundancy $\kappa_{|I|}d$ for each index set, and step (I′) with degree vectors (Lemma 8) and Pascal's identity, so that the constant becomes $\kappa_r(P)$ with $\kappa_1=2$, $\kappa_2=2P+3$, $\kappa_m=\sum_{k=1}^{m-1}\binom{m-1}{k-1}\kappa_k+2(m-1)$. If the manuscript is correct outside its Lemma 4.1 and Theorem 4.9, its Theorem 1.4 holds for every prime $p$ with this constant: $\kappa_3(2)=20$ instead of $23{,}472$ (manuscript) and $84$ (version 1); for $r=3$, $P=2$, $\nu=1/8$ the product-expansion constant is $8.1380\cdot10^{-8}$, $74.09$ times that of version 1 and $1.616\cdot10^{9}$ times that of the manuscript. On arrangements of $12$ and $18$ skew lines over $\mathbb{F}_{101}$, Theorem 9 gives degree $5$ and $8$ for constant data, which exact computation shows is the least degree; the elementary construction with one separator for each pair of the $d$ flats gives $t+d-1=11$ and $17$ (the regularity theorem of Derksen and Sidman is a different, projective statement and is not compared). Figure 1 shows the sharpness configuration of Theorem 2 and the constants.

**Verification.** The theorems are proved on paper. Four Python scripts (standard library, exact arithmetic) test them: `check.py` runs the recursion of Theorem 1 on all compatible data of 9 structural and 120 random cases, checks the dual form, the sharpness configurations and the constants; `charp.py` checks Lemma 7 at all 181{,}475 points of $\prod_iK_{m_i}$ in 41 cases ($p=2,3,5,7$) and Lemma 8; `flats.py` checks the polynomials of Theorem 9 as identities on 57 flats and computes the least degrees; `stress.py` recomputes the results by other routes and rejects 13 mutations. All refuse to run under `python3 -O`.

**Scope and limits.** The proofs were read by AI referees, not by specialists. Corollary 3(2) depends on the unrefereed manuscript of Tan and Zhu (November 2026, not on arXiv) outside its Lemma 4.1 and Theorem 4.9, read over an algebraically closed field of characteristic $p$; we did not referee that manuscript as a whole or the use of product expansion in arXiv:2611.23762. The skew-line comparison is with the elementary bound $t+d-1$; no improvement over the regularity theorems of Derksen–Sidman or Sidman is claimed. The constants $\kappa_r$ are not claimed optimal. Nothing is formalised in a proof assistant.

**Changes from version 1.** Corollary 3 is replaced. Version 1 kept the manuscript's step (I′), which covers a set by fewer than $2^m$ pieces of equal bound, and covered characteristic two only, with $K''_2(2)=10$, $K''_3(2)=84$, $K''_6(2)=2{,}765{,}322$; version 2 gives $\kappa_2(2)=7$, $\kappa_3(2)=20$, $\kappa_6(2)=3{,}707$ in every prime characteristic. The constants of version 1 remain valid but are superseded. Section 5 (Theorem 9, Proposition 10) is new; Theorems 1 and 2 are unchanged.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cylinder-gluing-all-m-v2.pdf](cylinder-gluing-all-m-v2.pdf) | 250,942 | `71602eeb62ae5eab6c92b6a6a5247865` |
| [cylinder-gluing-all-m-v2.zip](cylinder-gluing-all-m-v2.zip) | 381,234 | `e3c3127c76f36b96b4964eb5908a369c` |

## How to cite

```bibtex
@misc{pullagurla_cylinder_gluing_all_m,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Gluing low-degree polynomials along coordinate cylinders and disjoint affine flats: a sharp bound for cylinders, an explicit bound for flats},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25461804},
  url          = {https://doi.org/10.5281/zenodo.25461804}
}
```
