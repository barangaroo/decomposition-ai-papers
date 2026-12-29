# One Schmidt ordering minimizes the second stabiliser Rényi entropy for two five-level systems

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25745021.svg)](https://doi.org/10.5281/zenodo.25745021)

- **Read:** [ququint-schmidt-attainment.pdf](ququint-schmidt-attainment.pdf) · [web page](https://decomposition.ai/papers/ququint-schmidt-attainment/) · [Zenodo record](https://zenodo.org/records/25745021)
- **Cite:** [doi:10.5281/zenodo.25745021](https://doi.org/10.5281/zenodo.25745021) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** non-local magic, stabiliser Rényi entropy, nonstabiliserness, qudits, ququints, Schmidt decomposition, Weyl operators, local unitaries, computer-assisted proof

## Abstract

For a pure state of two five-level systems (two ququints), we determine the minimum of the second stabiliser Rényi entropy over arbitrary local unitaries $U\otimes V$, $U,V\in SU(5)$, with respect to the cyclic Weyl operators. Preprint, not peer reviewed; computer-assisted.

**Results.** (1) Let $\lambda_0\ge\lambda_1\ge\cdots\ge\lambda_4\ge0$ be the Schmidt amplitudes, $\sum_j\lambda_j^2=1$, and put $a=(\lambda_0,\lambda_1,\lambda_3,\lambda_4,\lambda_2)$. The minimum entropy is $-\log\sum_{s,t\in\mathbb F_5}\bigl(\sum_{j\in\mathbb F_5}a_ja_{j+s}a_{j+t}a_{j+s+t}\bigr)^2$ (natural logarithm, indices modulo five), attained by the diagonal state $\sum_j a_j|j,j\rangle$. The same order of the amplitudes works for every spectrum. (2) The largest possible minimum is $\log(27/11)$, attained exactly at Schmidt probabilities $(1/3,1/3,1/3,0,0)$. (3) Every minimizing state is described: both marginal square roots are diagonal in Weyl eigenbases, and the remaining phases are classified up to local Clifford operations, including repeated and zero amplitudes.

**Background.** This is the dimension-five case of Hypothesis 1, Eq. (35), of G. Busoni, J. Gargalionis, E. N. V. Wallace and M. J. White (arXiv:2603.09155v2). T. Newton (doi:10.5281/zenodo.25217808) proved the best ordering, the upper bound $\log(27/11)$, attainment when each party rotates a single two-level plane, and strict local optimality on every nonconstant orbit, and global attainment at every odd prime for one elevated amplitude above equal others; we use his four-copy reduction. Y.-G. Yang (GitHub, problems-and-counterexamples-01, entry 031) proved that this bound is the maximum over spectra, the ordering and phase conditions on permutation supports and local optimality, and left the fixed-spectrum question over arbitrary bases open. Y. Yu (doi:10.5281/zenodo.24628516) gave sparse-support and local results. We found no earlier proof of results (1) and (3) (arXiv, OpenAlex citations, Zenodo, GitHub and the web; searched 29 December 2026); this is not a claim of priority.

**Method.** A four-copy reflection bounds the Weyl purity by an average of purities of positive semidefinite matrices. The exterior product of each pair of eigenvectors gives a real vector of norm at most one in a two-dimensional odd relative space, and these ten vectors sum to zero at every vertex of the complete graph on five vertices. One certificate bounds a quadratic form on these vectors by its value for the displayed order. A second certificate, with six positive Gram matrices and a term from the third exterior power, bounds the fourth Weyl moment by that form plus a spectral polynomial; its strict loss term forces the equality structure.

**Verification.** The archive contains the three certificate files, an exact Python verifier (integers, rationals and the fifth cyclotomic field) and an independent C++ verifier that shares no code with it. Together they check the ordering inequality at all 495 gap monomials, the octic identity on 2045 orbits of 420732 neutral monomials, positivity of every matrix, and all 3840 permutation and gap-pattern comparisons for the equality cases. A stress program rejects four corrupted certificates and refuses optimized Python.

**Scope and limits.** The analytic reductions are proved on paper and the finite steps by exact computation; the work was checked by AI referees, has not been peer reviewed and is not formalized. The argument uses a two-dimensional relative space specific to dimension five and gives no conclusion for other primes, mixed states or other Rényi orders.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [ququint-schmidt-attainment.pdf](ququint-schmidt-attainment.pdf) | 178,211 | `960503f0d9f454e3977a056d0bc1f3d0` |
| [ququint-schmidt-attainment.zip](ququint-schmidt-attainment.zip) | 5,222,853 | `c1be74cb529f3cb51d17862a1ab91397` |

## How to cite

```bibtex
@misc{pullagurla_ququint_schmidt_attainment,
  author       = {Pullagurla, Aditya Reddy},
  title        = {One Schmidt ordering minimizes the second stabiliser Rényi entropy for two five-level systems},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25745021},
  url          = {https://doi.org/10.5281/zenodo.25745021}
}
```
