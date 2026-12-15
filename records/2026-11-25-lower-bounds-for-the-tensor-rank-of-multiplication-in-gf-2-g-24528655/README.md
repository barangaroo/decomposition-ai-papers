# Lower bounds for the tensor rank of multiplication in GF(2⁸), GF(3⁶) and GF(4⁶)

**DOI:** [10.5281/zenodo.24528655](https://doi.org/10.5281/zenodo.24528655)  
**Zenodo record:** https://zenodo.org/records/24528655  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-25  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [finite-field-rank-lower-bounds-paper.pdf](finite-field-rank-lower-bounds-paper.pdf) (102,047 bytes, md5 `20b1cd87545a277b2c5f766d56d2c5fb`)
- [finite-field-rank-lower-bounds-verifiers.zip](finite-field-rank-lower-bounds-verifiers.zip) (140,032 bytes, md5 `67788bbe7e67e1216a9f5a5843f987d4`)

## Description

We prove that every $8$-dimensional division algebra over $\mathbb{F}_2$, in particular the field $\mathbb{F}_{2^8}$ used in AES, has tensor rank (bilinear complexity) at least $21$ over $\mathbb{F}_2$, improving the lower bound $20$; the rank of $\mathbb{F}_{2^8}$ now lies in $[21,24]$. The proof is short and computer-free.

We also show that every $6$-dimensional division algebra over $\mathbb{F}_3$ has rank at least $13$, so $\mu_3(6) \in [13,15]$ (the bound $13$ was previously known only for symmetric and partially symmetric decompositions), and, with computer assistance, that every $6$-dimensional division algebra over $\mathbb{F}_4$ has rank at least $13$, so $\mu_4(6) \in [13,14]$. As a corollary, the cyclic and negacyclic convolutions of length $7$ over $\mathbb{F}_3$ have rank in $[14,16]$.

The proofs combine the classical correspondence between bilinear algorithms and linear codes with a third code coming from the output of the multiplication, together with the extended ternary Golay code and Steiner systems $S(5,6,12)$, and the quaternary $[12,6,6]$ quadratic-residue code. All bounds are for the general (asymmetric) rank over the base field.

Files:

• finite-field-rank-lower-bounds-paper.pdf — the paper (4 pages).

• finite-field-rank-lower-bounds-verifiers.zip — two independently written sets of exact verifiers (Python standard library; one C++ program), their outputs, and the LaTeX source. See README.md.

The proofs were found and the code was written with substantial AI assistance; correctness rests on the arguments in the paper and the exact checks. Code in the zip is MIT-licensed.
