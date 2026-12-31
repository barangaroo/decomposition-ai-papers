# Over ℂ, a decomposition of n×n matrix multiplication with a transitive finite cyclic group of sandwich symmetries has at least n³ terms

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25587923.svg)](https://doi.org/10.5281/zenodo.25587923)

- **Read:** [mm-transitive-abelian-symmetry.pdf](mm-transitive-abelian-symmetry.pdf) · [web page](https://decomposition.ai/papers/mm-transitive-abelian-symmetry/) · [Zenodo record](https://zenodo.org/records/25587923)
- **Cite:** [doi:10.5281/zenodo.25587923](https://doi.org/10.5281/zenodo.25587923) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** matrix multiplication tensor, tensor rank, symmetric decompositions, automorphism group of an algorithm, abelian groups, group orbits

## Abstract

A decomposition of the matrix multiplication tensor $\langle n,n,n\rangle$ into rank-one terms may be mapped to itself by the sandwich symmetries $T(a,b,c)\colon X\otimes Y\otimes Z\mapsto aXb^{-1}\otimes bYc^{-1}\otimes cZa^{-1}$. We prove, over every field $K$: if a finite abelian group of triples $(a,b,c)$ of invertible matrices, of order not divisible by $\operatorname{char}K$, permutes the terms of a decomposition transitively, then the decomposition has at least $n^3$ terms; the bound is attained for every $n$. Over $\mathbb{C}$ this covers every finite abelian group of sandwich symmetries that lifts to commuting triples, in particular every finite cyclic one. If a cyclic symmetry that also permutes the three tensor factors acts transitively, the length is divisible by 3 or by 2. Extending an argument of Burichenko, a decomposition with a non-identity symmetry $T(a,I,I)$ (of infinite order, or of finite order not divisible by $\operatorname{char}K$) has length at least $\min_{1\le d<n}\bigl(R(\langle d,n,n\rangle)+R(\langle n-d,n,n\rangle)\bigr)$, with equality over algebraically closed fields; for $3\times3$ matrices this is 24 over every field, attained when $|K|\ge3$. Preprint, not peer reviewed. DOI: 10.5281/zenodo.25587923. 

**Background.** Cohn and Umans (FOCS 2003, arXiv:math/0307321v2, Lemma 3.1) showed that an abelian group realizing $\langle n,n,n\rangle$ through the triple product property has at least $n^3$ elements, since the product map is injective. Grochow and Moore built decompositions as group orbits, including one of length $n^3-n+1$ for every $n$ from an orbit of the symmetric group $S_{n+1}$ plus one fixed term (arXiv:1612.01527v2), and wrote that they knew no direct relationship between orbit constructions and the Cohn–Umans approach (arXiv:1708.09398v1). Burichenko proved over $\mathbb{C}$ that a decomposition of $\langle 3,3,3\rangle$ of length at most 22 has no symmetry $T(a,E,E)$ with $a\ne E$ (arXiv:2211.06485v1, Theorem 8) and that $\langle 2,3,3\rangle$ has rank 15 over every commutative ring (Diskr. Mat. 36 (2024), doi:10.4213/dm1804). Our earlier record doi:10.5281/zenodo.25569336 excludes symmetries of prime order at least 17 for decompositions of $\langle 3,3,3\rangle$ of length at most 23. We found no earlier statement of the general results (arXiv, OpenAlex citers and author lists, TheoremSearch, zbMATH Open, Zenodo, GitHub; searched 2026-12-24); this is not a claim of priority. For $3\times3$ matrices over $\mathbb{C}$ the bound 24 also follows by combining Burichenko's two papers; the journal version of his 2022 preprint (Mat. Zametki 119:2 (2026), doi:10.4213/mzm14586) extends his embedding theorem to length 23, and we could read only its abstract and first page. 

**Method.** After simultaneous diagonalization over the algebraic closure, character orthogonality writes each coefficient of the orbit sum as a character sum. The nonzero coefficients of $\langle n,n,n\rangle$ force every entry of the seed term to be nonzero, and the zero coefficients then force the product of eigencharacters $(i,j,k)\mapsto\alpha_i\beta_j\gamma_k$ to be injective, with image in one coset of the characters trivial on a stabilizer; that coset has as many elements as the decomposition has terms. For factor-permuting symmetries, a suitable power is a sandwich map whose matrices are conjugate (or conjugate to inverse transposes), which makes the product map non-injective. For single-slot symmetries, eigenblocks of a prime-order power and an orbit-sum identity reduce the length to ranks of rectangular matrix multiplication. 

**Verification.** In `verify/`: `check.py` (under 5 s) checks the equality cases of Theorem 1 over prime fields for $n=2,\dots,5$, the symmetry identities, the orbit-sum lemma and the construction of Theorem 4; `stress.py` (under 1 s) recomputes them by other routes (cyclotomic fields, rationals, a non-eigenbasis), checks boundary cases and rejects 7 mutated inputs. Exact arithmetic, standard library, Apple M5 Max; both refuse `python3 -O`. 

**Scope and limits.** Theorem 1 needs commuting triples, order prime to the characteristic and a transitive action; it says nothing about several orbits or about abelian groups of sandwich maps without commuting lifts. Theorem 2 gives divisibility only. Theorem 4 concerns symmetries acting on one factor and excludes elements of order divisible by the characteristic; for $n\ge4$ it reduces the question to unknown rectangular ranks. The proofs are on paper and have been read by AI referees only, not peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [mm-transitive-abelian-symmetry.pdf](mm-transitive-abelian-symmetry.pdf) | 122,849 | `1dbae7faa41edbcafa661af86074a697` |
| [mm-transitive-abelian-symmetry.zip](mm-transitive-abelian-symmetry.zip) | 151,973 | `4069ab545b6be9f1a4f43e36ad7027b3` |

## How to cite

```bibtex
@misc{pullagurla_mm_transitive_abelian_symmetry,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Over ℂ, a decomposition of n×n matrix multiplication with a transitive finite cyclic group of sandwich symmetries has at least n³ terms},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25587923},
  url          = {https://doi.org/10.5281/zenodo.25587923}
}
```
