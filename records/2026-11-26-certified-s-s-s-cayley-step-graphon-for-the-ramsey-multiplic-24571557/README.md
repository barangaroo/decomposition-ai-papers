# Certified S₄ × S₄ × S₂ Cayley step graphon for the Ramsey multiplicity of K₆: c₆ < 0.7411769017 · 2⁻¹⁴

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24571557.svg)](https://doi.org/10.5281/zenodo.24571557)

- **Read:** [web page](https://decomposition.ai/papers/ramsey-k6-cayley-graphon/) · [Zenodo record](https://zenodo.org/records/24571557)
- **Cite:** [doi:10.5281/zenodo.24571557](https://doi.org/10.5281/zenodo.24571557) (the Zenodo record is the version of record)
- **Field:** Combinatorics · Ramsey Theory

## Abstract

**Update, 28 November 2026: this bound has been improved.** Pull request #412 on teorth/optimizationproblems (27 November 2026) gives $c_6 < 0.7406983191 \cdot 2^{-14}$, below the value in this record ($0.7411769017 \cdot 2^{-14}$). We replayed that construction exactly with the two verifiers in this record; they agree on the reduced fraction $4757458776713226325231370030032091 / 105233402846062332139835966609296457728$ (comment: https://github.com/teorth/optimizationproblems/pull/412#issuecomment-7211093433). The certificate here remains a valid, independently checkable upper bound, but it is no longer the best known one. The files are unchanged.

An explicit rational step graphon $W$ on $m = 1024$ equal parts indexed by $\mathbb{Z}_2^{10}$, with $W_{xy} = q[x \oplus y]/2^{15}$ and $q$ invariant under $S_4 \times S_4 \times S_2$ acting on the ten bit coordinates, has monochromatic $K_6$ density $t(K_6, W) + t(K_6, 1-W) = 1083231255329250500234212073078539693680720094445 / 2^{174} = 0.741176901660899\ldots \cdot 2^{-14}$. This gives the upper bound $c_6 < 0.7411769017 \cdot 2^{-14}$ for the Ramsey multiplicity constant of $K_6$ (constant 89c in the optimization-constants table at teorth/optimizationproblems), below the previously recorded $0.7422042116 \cdot 2^{-14}$.

Contents: the certificate (JSON); two separately written exact integer verifiers (Python standard library, and C++17) that agree on the exact fraction and reproduce the earlier published values of Franek (2002), SK (2026) and SCiEL (2026); a tamper-test suite; a log of every check re-run on these exact files; and SHA-256 checksums. The README states the whole construction in closed form (four distinct values of $q$ over 75 orbits).

Status: computer-assisted, self-archived, unrefereed, and not yet independently replayed by a second party. Prepared with AI assistance (Gemini 4 Neon for the search, verifiers and note; Claude for an additional separately written numerical recomputation, which agrees to 15 digits) under the direction of the author.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [run_tamper_tests.py](run_tamper_tests.py) | 12,630 | `7e8b0cb261be51065fe45cb49a1704e6` |
| [verify_89c_cpp.cpp](verify_89c_cpp.cpp) | 63,667 | `ea4bc07ec056b112ef12cc097087ffc9` |
| [README.md](README.md) | 14,066 | `8f6d0d284c8ac64dcef4576ce1b7b87e` |
| [verify_89c_py.py](verify_89c_py.py) | 52,684 | `4a03e8775a24aad70bff2782d71dd784` |
| [SHA256SUMS.txt](SHA256SUMS.txt) | 502 | `29492ca3c1e6d5f574e8c63f643fff19` |
| [z2_10_s4x4x2_d32768.json](z2_10_s4x4x2_d32768.json) | 9,718 | `3a940ae4f978067918d91f46d1ae11ae` |
| [VERIFY_LOG.txt](VERIFY_LOG.txt) | 9,059 | `ce3f9448925b3704877fa8f6f663728a` |

## How to cite

```bibtex
@misc{pullagurla_ramsey_k6_cayley_graphon,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Certified S₄ × S₄ × S₂ Cayley step graphon for the Ramsey multiplicity of K₆: c₆ < 0.7411769017 · 2⁻¹⁴},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24571557},
  url          = {https://doi.org/10.5281/zenodo.24571557}
}
```
