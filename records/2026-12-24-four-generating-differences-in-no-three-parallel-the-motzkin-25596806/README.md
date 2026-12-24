# Four generating differences in ℤ², no three parallel: the Motzkin density equals the character bound when this bound is at most 3/8

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25596806.svg)](https://doi.org/10.5281/zenodo.25596806)

- **Read:** [four-differences-three-eighths.pdf](four-differences-three-eighths.pdf) · [web page](https://decomposition.ai/papers/four-differences-three-eighths/) · [Zenodo record](https://zenodo.org/records/25596806)
- **Cite:** [doi:10.5281/zenodo.25596806](https://doi.org/10.5281/zenodo.25596806) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** Motzkin problem, missing differences, independence ratio, Cayley graphs of Z^2, circular chromatic number, relation lattice, computer-assisted proof

## Abstract

Let $D=\{t_1,t_2,t_3,t_4\}\subset\mathbb{Z}^2\setminus\{0\}$ generate $\mathbb{Z}^2$, and let $\delta(D)$ be the Motzkin density: the largest upper density of a set $A\subset\mathbb{Z}^2$ with no two elements differing by an element of $\pm D$. Every character gives the lower bound $\kappa(D)=\max_\theta\min_i\|\theta\cdot t_i\|$. We prove that $\delta(D)=\kappa(D)$ whenever $\kappa(D)\le 3/8$ and no three elements of $D$ are parallel, with no bound on the coordinates (Theorem 1), and that a periodic set attains the density. This answers Questions 2.8 and 2.10 of Candela, Chamizo and Córdoba positively for the corresponding rank-two relation lattices in $\mathbb{Z}^4$. Through their reduction (their Theorem 2.5), it also gives $\operatorname{Md}_{\mathbb{T}}(D')=\kappa_{\mathbb{T}}(D')$, equality in their lower bound (6.1), for four-element sets $D'$ in the circle group whose relation lattice is that of such a $D$ (Corollary 11). Computer-assisted (finite part). Preprint, not peer reviewed.

**Background.** Candela, Chamizo and Córdoba (Acta Math. Hungar. 177 (2025); arXiv:2408.09301v4) reduce Motzkin's problem in compact abelian groups to quotients $\mathbb{Z}^r/\Lambda$ and treat relation lattices of rank one (Theorem 4.1, value $\lfloor k/2\rfloor/k$) and rank $r-1$ (Theorem 5.1, periodic optimum). Four planar differences give rank two in $\mathbb{Z}^4$, which these results do not cover. Earlier preprints of the author treat three differences generating an infinite subgroup (doi:10.5281/zenodo.25078174), families and the box $[-3,3]^2$ (doi:10.5281/zenodo.25118332), and almost all tuples (doi:10.5281/zenodo.25127751). We searched arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo, GitHub (including formal-conjectures), the Hexagon catalogue and the web on 24 December 2026 and found no earlier proof of Theorem 1; this is not a claim of priority. Some OpenAlex queries failed with rate limits; the archive's search log lists them.

**Method.** A repeated difference reduces to the rank-one formula. A relation of length three is handled on paper: the density is $1/3$ or $t/(3t+1)$, with an explicit character and a coupling of triangles. Otherwise a shortest relation $b$ has length $k\ge4$; a companion $c$ at one-norm distance $d$ from the line of $b$ gives a character with defect at most $(k\bmod 2)/k+1/d$, so $\kappa\le 3/8$ forces $k\le 11$ and $|c|_1\le 22$. An exact enumeration of 1,568,906 relation bases leaves 198 classes, each certified by an integer-weighted window whose maximum independent weight equals the character bound.

**Verification.** Two independently written standard-library Python programs check the enumeration and all 198 certificates in exact arithmetic (about 41 s and 335 s on one core of an Apple silicon laptop). The second discards a basis only with an exact witness (a short relation, a zero column, a non-saturated basis, or a rational vector proving $\kappa>3/8$). A stress file checks the defect formula against brute-force characters, the inequalities of the reduction on random bases, and rejects damaged certificates. Commands and expected output are in the README.

**Scope and limits.** The written proofs (character and window lemmas, the reductions, the finite bound) are not machine-checked. Three parallel differences are excluded from Theorem 1; that case reduces to three integer differences. Nothing is claimed above $3/8$. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [four-differences-three-eighths.zip](four-differences-three-eighths.zip) | 178,089 | `60e5e09af6d1634b45af0b4af6ac3221` |
| [four-differences-three-eighths.pdf](four-differences-three-eighths.pdf) | 125,586 | `ec3f47e6d5275139d9f5a98eea1234ef` |

## How to cite

```bibtex
@misc{pullagurla_four_differences_three_eighths,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Four generating differences in ℤ², no three parallel: the Motzkin density equals the character bound when this bound is at most 3/8},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25596806},
  url          = {https://doi.org/10.5281/zenodo.25596806}
}
```
