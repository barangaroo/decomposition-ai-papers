# A pseudorandom function from one public permutation and three keys over any finite group, with advantage O((q_π²q_c/α+q_c²)/N²)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25766835.svg)](https://doi.org/10.5281/zenodo.25766835)

- **Read:** [public-permutation-prf-three-keys.pdf](public-permutation-prf-three-keys.pdf) · [web page](https://decomposition.ai/papers/public-permutation-prf-three-keys/) · [Zenodo record](https://zenodo.org/records/25766835)
- **Cite:** [doi:10.5281/zenodo.25766835](https://doi.org/10.5281/zenodo.25766835) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Cryptography · Pseudorandomness & Mirror Theory
- **Keywords:** pseudorandom function, public permutation, beyond-birthday security, sum of permutations, Even-Mansour, coefficient-H technique, mirror theory, finite groups

## Abstract

Let $G$ be a finite group of order $N$ and $\pi$ a uniformly random permutation of $G$ that anyone can evaluate in both directions. For a set $D\subseteq G$ of size $M$ listed as $d_1,\dots,d_M$ and a key $(K_0,K_1,K_2)\in G^3$ with $K_0D\cap K_1D=\emptyset$, the construction is $F_K(x)=K_2\,\pi(K_0d_x)^{-1}\pi(K_1d_x)$. Preprint, not peer reviewed; proofs on paper, finite cases checked by computer.

**Results.** (1) Every adaptive distinguisher with $q_\pi\le N/6$ queries to $\pi$ and $\pi^{-1}$ and $q_c\le\min(M,N/192)$ construction queries ($N\ge192$) has advantage at most $36q_\pi^2q_c/(\alpha N^2)+175q_c^2/N^2$, where $\alpha$ is the fraction of key pairs $(K_0,K_1)$ that separate the two input sets. (2) One construction query gives advantage 0, and one permutation query does not change the advantage. (3) For $N\ge1024$, $9\le q_\pi\le N/2$ and $4\le q_c\le M$, a distinguisher with $9N^2\le q_\pi^2q_c\le10N^2$ has advantage at least $1/12$, so the bound is tight up to a constant factor in $q_\pi^2q_c$. (4) In every group a subgroup of index $r$ gives $\alpha=1-1/r\ge1/2$ and $M=N/r$; an interval of length $\lfloor N/4\rfloor$ in $\mathbb Z/N$ ($N\ge8$) gives $\alpha>1/2$ and $M=\lfloor N/4\rfloor$, and a union of cosets of a normal subgroup of prime index $r\ge5$ gives $\alpha>1/2$ and $M\ge N/5$. (5) A baseline construction with secret injections has advantage independent of permutation queries, an exact formula for two queries and at most $65q_c^2/N^2$.

**Context.** Keyed constructions from public permutations over bit strings, from the sum of Even–Mansour ciphers of Chen, Lambooij and Mennink (CRYPTO 2019, doi:10.1007/978-3-030-26948-7_10) to the single-permutation constructions in Mennink's comparison (ToSC 2025, doi:10.46586/tosc.v2025.i3.230-260, Table 1), are proved secure with bounds of order $(q_\pi^2q_c+q_\pi q_c^2+q_c^3)/N^2$ (for Mennink's sirK, which is this construction over bit strings without the output key and without separated domains, Theorem 2 there contains $7q_\pi q_c^2/2^{2n}$ and $6q_c^3/2^{2n}$), which stop at $q_c\approx N^{2/3}$ even with few primitive queries. Here $q_c$ may be of order $N$ when $q_\pi$ is of order $\sqrt N$ or smaller; with equal budgets the bound is still of order $q^3/N^2$. Keyless indifferentiability results on differences of permutation outputs (Bhaumik, ePrint 2026/2940; Wang and Tan, ePrint 2026/3436) concern a different notion. Lemma 5 treats the setting of the forbidden-value bound of the companion record doi:10.5281/zenodo.25763152 (Corollary 3.6 there) for pairs of points, with a different, explicit main term, proved here directly with explicit constants. We found no earlier proof of a bound of the form of result (1) in the works we read (dated search, 30 December 2026); one related paper (Discrete Mathematics 2026) could not be accessed. This is not a claim of priority.

**Method.** The coefficient-H technique, a bad-event analysis that pins the values of $\pi$ forced by primitive queries, and a version of the greedy placement inequality of Note 000108 of anthropics/crypto-notes for pairs of points with a forbidden set of size up to $33N/192$, the setting of the question of Note 000108 on many forbidden values, which it ties to Open Problem 4 of Cogliati, Dutta, Nandi, Patarin and Saha (EUROCRYPT 2023, doi:10.1007/978-3-031-30634-1_16), and which the companion record answers for general forest systems.

**Verification.** Two separately written exact-arithmetic Python programs compute optimal adaptive advantages for small groups, check the key identity of the proof on 1880 pairs of a transcript and a key, the placement lemma on 65 instances with $N\in\{192,384\}$, and the constants; a stress file compares them and rejects 12 mutated statements. Running time: under 10 seconds for all programs together.

**Scope and limits.** The constants are not optimized; the proofs have not been peer reviewed or formalized; multi-user, quantum and related-key settings are not treated.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [public-permutation-prf-three-keys.zip](public-permutation-prf-three-keys.zip) | 240,436 | `2a0aa2bd5c408f9f7a7873df9eed63db` |
| [public-permutation-prf-three-keys.pdf](public-permutation-prf-three-keys.pdf) | 180,629 | `23261b168c8e6ee56cfc77f096c9a871` |

## How to cite

```bibtex
@misc{pullagurla_public_permutation_prf_three_keys,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A pseudorandom function from one public permutation and three keys over any finite group, with advantage O((q_π²q_c/α+q_c²)/N²)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25766835},
  url          = {https://doi.org/10.5281/zenodo.25766835}
}
```
