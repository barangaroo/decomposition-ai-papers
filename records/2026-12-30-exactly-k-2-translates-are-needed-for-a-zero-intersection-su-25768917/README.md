# Exactly k+2 translates are needed for a zero intersection: subspaces built from k-planes inside (k+1)-planes in representations of GL, Sp and SO

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25768917.svg)](https://doi.org/10.5281/zenodo.25768917)

- **Read:** [adjacent-flag-translates.pdf](adjacent-flag-translates.pdf) · [web page](https://decomposition.ai/papers/adjacent-flag-translates/) · [Zenodo record](https://zenodo.org/records/25768917)
- **Cite:** [doi:10.5281/zenodo.25768917](https://doi.org/10.5281/zenodo.25768917) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Representation Theory
- **Keywords:** representation theory, general linear group, symplectic group, orthogonal group, group-additive diameter, covering complexity, translates of subspaces, partial flag varieties, isotropic Grassmannians

## Abstract

Fix integers $k,m,d\ge1$ and let $W$ be a complex vector space of dimension $N$. Realize the irreducible representation $V$ of $\mathrm{GL}(W)$ of highest weight $m\omega_k+d\omega_{k+1}$ by the span of the functions $P(p)Q(q)$, with $P$ and $Q$ homogeneous of degrees $m$ and $d$, on flags of a $k$-plane inside a $(k+1)$-plane of $W^*$, where $p$ and $q$ are the corresponding $k$- and $(k+1)$-vectors. For a nonzero $a\in W$ let $S_a\le V$ be the space of functions $[t^d]F(p+t\,i_aq)$ with $F$ homogeneous of degree $m+d$. These spaces are the group translates of one subspace. **Theorem 1:** for $N\ge k+2$, translates $S_{a_1},\dots,S_{a_s}$ have zero intersection if and only if $a_1,\dots,a_s$ span at least $k+2$ dimensions. So exactly $k+2$ translates are needed. If the vectors span exactly $k+1$ dimensions, the intersection is given explicitly and has dimension $\binom{m+k}{k}$. The same holds for totally isotropic flags under $\mathrm{Sp}_N$ with $N\ge2k+4$ and, with isotropic $a$, under $\mathrm{SO}_N$ with $N\ge2k+3$. Preprint, not peer reviewed.

**Further results.** A repeated step $h$ gives $S_a\cap hS_a\cap\dots\cap h^jS_a=0$ at $j=k+1$ or for no $j$. The range matters: for $\mathrm{Sp}_6$, $k=2$, $m=d=1$ (a module of dimension $126$), four independent vectors can leave a two-dimensional intersection, while another choice of four gives zero.

**Background.** Jezernik and Špenko (arXiv:2609.03882v1) study the group-additive diameter of a subspace, the least number of translates whose sum is the whole space, and the covering ratio and covering complexity derived from it (Definition 3.6). By duality, Theorem 1 says that the diameter of the annihilator of $S_a$ is $k+2$. For $\mathrm{GL}_N$ with $k$ and $N$ fixed and $m=d$ large, its covering ratio is $(k+2)/2$. This is smaller than the lower bound that their Theorem 5.2 gives with other subspaces, and the result does not answer their Question 7.9. Their Proposition 5.9 is the closest earlier result: for $1\le j\le n-1$, the diameter of the $j$-th exterior power of a hyperplane of $\mathbb C^n$ under $\mathrm{SL}_n$ is $j+1$. For $\mathrm{GL}_N$ the same divisibility argument gives a short proof of Theorem 1, included in the paper. The case $k=1$ for symplectic and orthogonal groups was proved earlier by the author (doi:10.5281/zenodo.25762119). The main content here is the symplectic and orthogonal case with $k\ge2$. We found no earlier statement of Theorem 1 for $k\ge2$ or for the general linear group (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub; searched 30 December 2026; some channels answered only through fallback indexes, and the list of works citing arXiv:2609.03882 could not be retrieved). This is not a claim of priority.

**Method.** On a chart given by $k+1$ independent vectors, membership in $k+1$ of the spaces becomes an equality of derivatives in $k+1$ coordinate directions. A combination of motions of the $(k+1)$-plane that fixes the $k$-plane turns this into a linear system whose only solution is zero, so the coefficients are constant along those motions. For isotropic flags in the stated range, these motions of the $(k+1)$-plane, taken for all of its $k$-planes, and their brackets span all tangent directions of the isotropic Grassmannian of $(k+1)$-planes.

**Verification.** The proofs are on paper, except that the example in $\mathrm{Sp}_6$ uses an exact integer computation. Four programs in the archive check the linear system over the rationals, five small modules with exact integer ranks, and further modules of $\mathrm{GL}_N$, $\mathrm{Sp}_6$, $\mathrm{SO}_5$, $\mathrm{SO}_6$ and $\mathrm{SO}_7$ modulo a prime. Each rejects at least one deliberate error.

**Scope and limits.** The result concerns these subspaces only and gives no upper bound for the covering complexity. The rule for $\mathrm{Sp}_{2k+2}$ with $k\ge2$ is open. Nothing is formalized in a proof assistant. The proofs were checked by AI referees; there has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [adjacent-flag-translates.pdf](adjacent-flag-translates.pdf) | 149,507 | `33fadb573065e34893408a562498c60c` |
| [adjacent-flag-translates.zip](adjacent-flag-translates.zip) | 208,237 | `30c8ba1044bc7dacaf29a46f868cfe61` |

## How to cite

```bibtex
@misc{pullagurla_adjacent_flag_translates,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exactly k+2 translates are needed for a zero intersection: subspaces built from k-planes inside (k+1)-planes in representations of GL, Sp and SO},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25768917},
  url          = {https://doi.org/10.5281/zenodo.25768917}
}
```
