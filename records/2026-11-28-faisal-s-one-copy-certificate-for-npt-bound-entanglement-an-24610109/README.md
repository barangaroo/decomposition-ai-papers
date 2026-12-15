# Faisal's one-copy certificate for NPT bound entanglement: an exact check, a further Werner state in dimension 8, and no covariant certificate in dimensions 3 to 7

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24610109.svg)](https://doi.org/10.5281/zenodo.24610109)

- **Read:** [npt-werner-certificate-d8.pdf](npt-werner-certificate-d8.pdf) · [web page](https://decomposition.ai/papers/npt-werner-certificate-d8/) · [Zenodo record](https://zenodo.org/records/24610109)
- **Cite:** [doi:10.5281/zenodo.24610109](https://doi.org/10.5281/zenodo.24610109) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** bound entanglement, NPT bound entanglement, Werner states, entanglement distillation, partial transpose, semidefinite programming, exact certificates, computer-assisted proof, quantum information

## Abstract

I. Faisal (arXiv:2611.34921v1, 24 November 2026) announced a proof that the Werner state $(23\,I-3\,F)/1448$ on $\mathbb{C}^8\otimes\mathbb{C}^8$, with $F$ the swap operator, has a negative partial transpose (NPT) and is bound entangled. The proof reduces the claim for all numbers of copies to a finite object on one copy: completely positive maps $L,M$ and a Hermitian matrix $Q$ on $(\mathbb{C}^8)^{\otimes 4}$ with $J+Q\succeq 0$, $J-Q\succeq 0$, $Q^{\Gamma_{\mathrm{in}}}\succeq 0$ and $(J-Q)(|u\rangle\otimes I)=0$, where $J$ is the Choi matrix of $L\otimes M$. This note is about that finite object.

**Theorem 3 (exact check).** Faisal's $(L,M,Q)$ satisfies the four conditions exactly.

**Theorem 4 (a further state).** $L(X)=161\,\mathrm{tr}(X)\,I-100\,X^{T}$, $M(X)=\mathrm{tr}(X)\,I+2X$ and an explicit $Q$ with $24$ integer coefficients satisfy the four conditions for the Werner state $(151\,I-20\,F)/9504$, that is, $\alpha=-\tfrac{20}{151}<-\tfrac{3}{23}$.

**Corollary 5 (conditional).** If Lemmas 4–6 of Faisal's paper are correct, every Werner state $\propto I+\alpha F$ on $\mathbb{C}^8\otimes\mathbb{C}^8$ with $-\tfrac{20}{151}\le\alpha<-\tfrac18$ is NPT and bound entangled.

**Theorem 7 (nothing below dimension 8).** For $D\in\{3,4,5,6,7\}$ there are no unitarily covariant completely positive maps $L,M$ and no Hermitian $Q$ that satisfy the four conditions for a Werner state with $\alpha\le-1/D$. The proof is a symmetry reduction of $Q$ and $13$ exact rational infeasibility certificates.

**What is and is not claimed.** Theorems 3, 4 and 7 are finite statements about rational matrices, checked in exact arithmetic by a Python verifier (integers and fractions only) and a C++20 port of it with its own big-rational type; the port repeats the same construction, so the two are not independent checks. Corollary 5 rests on Faisal's Lemmas 4–6, a single-author first version that, as far as we know, has not been refereed; those lemmas were not verified independently here. Theorem 7 concerns this construction only: it does not say whether NPT bound entangled states exist in dimensions $3$ to $7$, and it does not cover other maps or certificates on several copies. This note has not been refereed.

The archive contains the paper, the certificate file, both verifiers, a one-command script (`verify/run_verify.sh`; expected last line `== ALL CHECKS PASSED ==`; 60 seconds on an Apple M5 Max) and the log of our run.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [npt-werner-certificate-d8-v1.zip](npt-werner-certificate-d8-v1.zip) | 306,371 | `1775069224120265b3e51be702dbd270` |
| [npt-werner-certificate-d8.pdf](npt-werner-certificate-d8.pdf) | 128,721 | `81a74893c8074b0534b557fe3d8dafec` |

## How to cite

```bibtex
@misc{pullagurla_npt_werner_certificate_d8,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Faisal's one-copy certificate for NPT bound entanglement: an exact check, a further Werner state in dimension 8, and no covariant certificate in dimensions 3 to 7},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24610109},
  url          = {https://doi.org/10.5281/zenodo.24610109}
}
```
