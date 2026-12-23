# Irreducible characters whose tensor square contains every irreducible character, for the Weyl group D₂₉ and for D₃₀/{±I} (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-22 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25510520.svg)](https://doi.org/10.5281/zenodo.25510520)

- **Read:** [weyl-d29-pd30-universal-squares.pdf](weyl-d29-pd30-universal-squares.pdf) · [web page](https://decomposition.ai/papers/weyl-d29-pd30-universal-squares/) · [Zenodo record](https://zenodo.org/records/25510520)
- **Cite:** [doi:10.5281/zenodo.25510520](https://doi.org/10.5281/zenodo.25510520) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Representation Theory
- **Keywords:** tensor square, universal character, Weyl group of type D, hyperoctahedral group, Mackey formula, Kronecker coefficients, computer-assisted proof

## Abstract

Call an irreducible character $\psi$ of a finite group $G$ universal if every irreducible character of $G$ is a constituent of $\psi^2$. Let $D_n$ be the Weyl group of type $D_n$ and $PD_{30}=D_{30}/\{\pm I\}$. We show that the restrictions to $D_{29}$ of $\chi^{((6,3,2,1,1,1),(6,3,3,1,1,1))}$ and $\chi^{((5,4,2,2,1),(5,4,3,2,1))}$ are universal characters of $D_{29}$; with Theorem 4 of the earlier paper (doi:10.5281/zenodo.25162507) these are the only two. We show that the restriction to $D_{30}$ of $\chi^{((5,4,2,2,1),(6,4,2,2,1,1))}$ is trivial on $-I$ and universal for $PD_{30}$, and the same for two further pairs. Computer-assisted; preprint, not peer reviewed.

**Background.** The question goes back to Heide, Saxl, Tiep and Zalesski (doi:10.1112/plms/pds062) and, for symmetric groups, to the tensor square conjecture of Pak, Panova and Vallejo (doi:10.1016/j.aim.2015.11.002). The earlier paper (doi:10.5281/zenodo.25162507) verified $D_{2m+1}$ for $7\le 2m+1\le 27$, $2m+1\notin\{9,13\}$ (where none exists), and $PD_{4k+2}$ for $10\le 4k+2\le 26$, and stated both families as open beyond; $D_{29}$ and $PD_{30}$ are the first open case of each. Chen, Gu and Osborne (arXiv:2409.17540v1, Lemma 6.1) treat $B_n$ for $n=k(k+1)$, which includes $n=30$, but only the characters $(\nu,\varnothing)$ and $(\varnothing,\nu)$ and assuming Saxl's conjecture; that is not a statement about $PD_{30}$. We found no earlier statement of these results (searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub and the web on 2026-12-20); this is not a claim of priority.

**Method.** Through the coupled Mackey formula of the earlier paper (its Proposition 10), each statement reduces to the positivity of exact multiplicities in $B_{29}$ or $B_{30}$: 219,595 for each $D_{29}$ pair, which equal the multiplicities in $D_{29}$, and 151,753 for each $PD_{30}$ pair, which are lower bounds for the multiplicities in $PD_{30}$; written as class sums over products of symmetric-group characters.

**Verification.** All multiplicities are computed exactly with GMP big integers by a program written from scratch, independently of the author's, by an AI model (not a human); every one is at least 1. The class-sum formula is checked against brute force over the groups $B_4$, $B_5$, $B_6$, and a second route through Littlewood–Richardson and Kronecker coefficients agrees on 209 sampled witness–target comparisons (127 distinct targets). The stress file rejects 21 mutations. Commands: `python3 check.py`, `python3 formula1_sample.py`, `python3 stress.py` in `verify/` (about three to eight minutes, two to five minutes and under three minutes on an Apple M5 Max laptop (18 CPU cores, arm64)). All values ship in the archive with SHA-256 sums.

**Scope and limits.** These are two groups; whether $D_{2m+1}$ ($m\ge14$) and $PD_{4k+2}$ ($k\ge7$) have universal characters in general remains open. The reduction rests on Proposition 10 and Theorem 4 of the earlier paper and on two short lemmas proved on paper here; the code does not check these proofs. The proofs were checked by AI-model reviewers, not by a human expert.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [weyl-d29-pd30-universal-squares.pdf](weyl-d29-pd30-universal-squares.pdf) | 140,699 | `2d42c99c2367d2fd37564e430c023093` |
| [weyl-d29-pd30-universal-squares.zip](weyl-d29-pd30-universal-squares.zip) | 7,678,533 | `13cdb3eee347f2fe4fcb3a69bb4331e3` |

## How to cite

```bibtex
@misc{pullagurla_weyl_d29_pd30_universal_squares,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Irreducible characters whose tensor square contains every irreducible character, for the Weyl group D₂₉ and for D₃₀/{±I} (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25510520},
  url          = {https://doi.org/10.5281/zenodo.25510520}
}
```
