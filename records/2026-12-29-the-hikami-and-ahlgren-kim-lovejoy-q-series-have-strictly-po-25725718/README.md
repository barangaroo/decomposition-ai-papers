# The Hikami and Ahlgren–Kim–Lovejoy q-series have strictly positive integer coefficients under the substitutions 1−q, 1/(1+q) and (1−q)/(1+q)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25725718.svg)](https://doi.org/10.5281/zenodo.25725718)

- **Read:** [hikami-akl-positivity.pdf](hikami-akl-positivity.pdf) · [web page](https://decomposition.ai/papers/hikami-akl-positivity/) · [Zenodo record](https://zenodo.org/records/25725718)
- **Cite:** [doi:10.5281/zenodo.25725718](https://doi.org/10.5281/zenodo.25725718) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Topology · Quantum Topology & q-Series
- **Keywords:** q-series, Habiro ring, generalized Fishburn numbers, strange identities, coefficient positivity, Andrews–Gordon identities, Ramanujan's lost notebook, Euler product

## Abstract

A. Goswami, A. K. Jha, B. Kim and R. Osburn (Math. Z. 304 (2023), Paper No. 57; arXiv:2204.02628v2, Conjecture 4.1) conjectured that, expanded at $q=1$ and after the substitutions $q\mapsto 1-q$, $q\mapsto 1/(1+q)$ and $q\mapsto (1-q)/(1+q)$, a torus-knot family and Hikami's family have strictly positive coefficients under all three, and the Ahlgren–Kim–Lovejoy family under the last two (they had proved the first). D. Chicharro Gordo (arXiv:2612.41011v1, Theorem 2.4, 24 December 2026) proved part (1), for the torus-knot family. Preprint, not peer reviewed.

**Result.** For every $m\ge1$ and $0\le\ell\le m-1$, all coefficients of $X_m^{(\ell)}(1-q)$, $X_m^{(\ell)}(1/(1+q))$ and $X_m^{(\ell)}((1-q)/(1+q))$ are strictly positive integers, where $X_m^{(\ell)}$ is Hikami's $q$-multisum attached to the Andrews–Gordon identities (part (2) of the conjecture). For every $k\ge1$, all coefficients of $\mathscr{G}_k(1/(1+q))$ and $\mathscr{G}_k((1-q)/(1+q))$ are strictly positive integers, where $\mathscr{G}_k$ is the Ahlgren–Kim–Lovejoy family generalizing Entry 9.5.2 of Ramanujan's lost notebook (part (3), for $\mathscr{G}_k$ as defined by Ahlgren, Kim and Lovejoy, the series behind Corollary 3.6 and Table 8 of Goswami, Jha, Kim and Osburn; their Eq. (3.18) prints a different exponent, and that variant is not treated). With Chicharro Gordo's theorem, all three parts of Conjecture 4.1 hold.

**Background.** Goswami, Jha, Kim and Osburn proved positivity of $\mathscr{G}_k(1-q)$ for all $k$, of $X_m^{(\ell)}(1-q)$ for $m\le500$ and along certain slopes, and eventual positivity in high degree for the other two substitutions. Combined with Hikami's expansion at $q=1$, Chicharro Gordo's theorem also gives the slice $\ell=0$ of part (2), and with it the slices where $\ell+1$ divides $2m+1$; that identification is ours. The $1-q$ case of part (2) also follows from Corollary 3.3 of Goswami, Jha, Kim and Osburn, whose sign condition holds for every $n$ by a classical inequality for Bernoulli polynomials. We found no earlier proof of the remaining cases (arXiv, OpenAlex with citing works, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub, searched 28 and 29 December 2026); this is not a claim of priority.

**Method.** The proof extends the moment criterion of Chicharro Gordo to the expansions at $q=1$ proved by Hikami (2006) and by Ahlgren, Kim and Lovejoy (2019). The needed moment inequalities reduce to Taylor coefficients of $\sin(2(\ell+1)y)/(2(\ell+1)y\cos((2m+1)y))$ and of $\cos(y/2)/\cos((2k+1)y/2)$, which are bounded through Euler's product formulas. For Hikami's kernel the simple pole-by-pole bound holds exactly when $3(\ell+1)\le 2m+1$; pairing the first zero with the first pole gives a weaker bound that is still enough in the remaining range.

**Verification.** Two exact-arithmetic Python programs check the moment inequalities for $m\le15$, $k\le25$ and the first ten moments, a rational enclosure of $\pi$, and 729 coefficients computed directly from the defining $q$-multisums against Bernoulli-polynomial $L$-values, 121 of which also appear in the published tables and agree with them; 14 mutated statements are rejected. Everything runs in under 2 seconds on one core of an Apple M5 Max.

**Scope and limits.** The general proofs are written on paper and were checked by AI referees; they have not been peer reviewed or formalized. They take the expansions at $q=1$ from Hikami and from Ahlgren, Kim and Lovejoy as proved in those papers. Other substitutions and expansions at roots of unity other than $1$ are not treated.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hikami-akl-positivity.zip](hikami-akl-positivity.zip) | 307,285 | `78cfcf81be33ceca57e82b07b3f487d1` |
| [hikami-akl-positivity.pdf](hikami-akl-positivity.pdf) | 233,675 | `06753454b065faa1b59d23008a3a3534` |

## How to cite

```bibtex
@misc{pullagurla_hikami_akl_positivity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The Hikami and Ahlgren–Kim–Lovejoy q-series have strictly positive integer coefficients under the substitutions 1−q, 1/(1+q) and (1−q)/(1+q)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25725718},
  url          = {https://doi.org/10.5281/zenodo.25725718}
}
```
