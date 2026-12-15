# Every six-dimensional division algebra over 𝔽₃ has bilinear rank at least 14

**DOI:** [10.5281/zenodo.24561056](https://doi.org/10.5281/zenodo.24561056)  
**Zenodo record:** https://zenodo.org/records/24561056  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-26  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [f3-6-division-algebra-rank-lb14-paper.pdf](f3-6-division-algebra-rank-lb14-paper.pdf) (71,325 bytes, md5 `4b2822a71662e14ca00da547ae68e606`)
- [f3-6-division-algebra-rank-lb14-certificates.zip](f3-6-division-algebra-rank-lb14-certificates.zip) (108,639 bytes, md5 `6cbf5ec7c9ef2a801dd7d01830c864ee`)

## Description

We prove that every $6$-dimensional division algebra $D$ over $\mathbb{F}_3$ (not necessarily associative, commutative or unital) has bilinear rank $R_{\mathbb{F}_3}(D)\ge 14$.
- $\mu_3(6)=R_{\mathbb{F}_3}(\mathbb{F}_{3^6})\in[14,15]$ (previously $[13,15]$; the bound $\ge 13$ is in doi:10.5281/zenodo.24528655).
- For the cyclic and negacyclic algebras, $R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^7-1))=R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^7+1))\in[15,16]$ (previously $[14,16]$).
A decomposition of length $13$ gives three $[13,6,\ge 6]_3$ codes that are pairwise mutually intersecting. We classify these codes ($10$ monomial equivalence classes), enumerate the mutually intersecting placements ($235$ double cosets), and exclude every case by exhaustive search with an exact determinant test. The case of a zero coordinate reduces to the extended ternary Golay code and is excluded separately.
The proof is checked by three programs that share no code: two in C++20 and one in Python 3 using only the standard library. They include positive controls and tamper tests. The archive contains the paper, the programs, the code classification, reference logs and SHA-256 checksums; sh verify/run_all.sh reruns the two fast verifiers in about one minute.
