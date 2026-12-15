# Truncated polynomial multiplication over 𝔽₃: R(𝔽₃[x]/(x¹⁰)) ≤ 27 and an explicit family of rank 4n − 13

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1.2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24612511.svg)](https://doi.org/10.5281/zenodo.24612511)

- **Read:** [f3-truncated-crt-jet.pdf](f3-truncated-crt-jet.pdf) · [web page](https://decomposition.ai/papers/f3-truncated-crt-jet/) · [Zenodo record](https://zenodo.org/records/24612511)
- **Cite:** [doi:10.5281/zenodo.24612511](https://doi.org/10.5281/zenodo.24612511) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, polynomial multiplication, truncated product, short product, finite fields, Chinese remainder theorem, computer-assisted proof

## Abstract

Let $T_n$ be multiplication modulo $x^n$ of polynomials of degree less than $n$ over $\mathbb{F}_3$, and $R(T_n)$ its bilinear complexity (tensor rank).

- $R(T_{10}) \le 27$. The previous published bound was $31$ (Cenk–Özbudak, as tabulated by Wang, arXiv:2603.07280), and our earlier flip-graph search gave $28$ (doi:10.5281/zenodo.24561897). The best known lower bound is $21$.
- One construction gives $R(T_n) \le 3n-5$ for $6 \le n \le 8$, $R(T_n) \le 4n-13$ for $9 \le n \le 24$, and $R(T_n) \le \lceil (9n-50)/2 \rceil$ for $24 \le n \le 60$, reproducing our earlier search results for $6 \le n \le 11$. It splits off the top coefficients, recovers the low product by the Chinese remainder theorem, and computes the low coefficients and the cross term together in a small boundary bilinear map.

For $n \ge 11$ we found no published $\mathbb{F}_3$ values to compare with, so the bounds for $n \ge 12$ are listed as explicit schemes, not as improvements on the literature.

Files: the paper (PDF) and a zip with the LaTeX source, explicit schemes for every $6 \le n \le 60$, an independent standard-library Python checker (exhaustive tensor check plus tamper tests), the export script, and the log of a verification run.

What this does not show: all results are upper bounds (for $n=10$, $21 \le R(T_{10}) \le 27$); no claim of optimality and none of improvement for $n \ge 11$; the comparison at $n=10$ uses Wang's table, and the literature search was not exhaustive.

How to verify: run `python3 verify/verify.py data` in the zip (Python 3 standard library only; 48 s on an Apple M5 Max). Expected: `ALL PASS`.

Changes in v1.2 (paper only; schemes, checker and tools unchanged): added the sections "How to verify" and "What this note does not show", and reworded two phrases that overstated a step.

Changes in v1.1: the construction and the explicit schemes are extended from $n \le 24$ to $n \le 60$ (quartic moduli). The results of v1 are unchanged.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [f3-truncated-crt-jet-v1.2.zip](f3-truncated-crt-jet-v1.2.zip) | 303,472 | `00671a3c00c0b54b58932c18538b498f` |
| [f3-truncated-crt-jet.pdf](f3-truncated-crt-jet.pdf) | 80,638 | `6f595c94386cb3ec455a72bc48a54d5c` |

## How to cite

```bibtex
@misc{pullagurla_f3_truncated_crt_jet,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Truncated polynomial multiplication over 𝔽₃: R(𝔽₃[x]/(x¹⁰)) ≤ 27 and an explicit family of rank 4n − 13},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.2},
  doi          = {10.5281/zenodo.24612511},
  url          = {https://doi.org/10.5281/zenodo.24612511}
}
```
