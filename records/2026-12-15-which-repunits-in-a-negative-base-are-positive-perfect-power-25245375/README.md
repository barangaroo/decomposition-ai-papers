# Which repunits in a negative base are positive perfect powers? Only 1 − 19 + 19² = 7³

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-15 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25245375.svg)](https://doi.org/10.5281/zenodo.25245375)

- **Read:** [negative-base-repunit-powers.pdf](negative-base-repunit-powers.pdf) · [web page](https://decomposition.ai/papers/negative-base-repunit-powers/) · [Zenodo record](https://zenodo.org/records/25245375)
- **Cite:** [doi:10.5281/zenodo.25245375](https://doi.org/10.5281/zenodo.25245375) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** Nagell-Ljunggren equation, perfect powers, repunits, negative base, cyclotomic fields, Diophantine equations, Lean 4, computer-assisted proof

## Abstract

We prove that for all integers $x\le -2$, $n>2$, $y>1$ and $q>1$, the Nagell–Ljunggren equation $(x^n-1)/(x-1)=y^q$ holds only for $(x,n,y,q)=(-19,3,7,3)$, that is $19^2-19+1=7^3$. In other words, among the values $1+x+\dots+x^{n-1}$ in negative bases the only perfect power of an integer $y>1$ is $7^3$. This confirms, for $x<0$, the suggestion of Bugeaud and Mignotte (Enseign. Math. 48 (2002), Section 11) that $(-19,3,7,3)$ is the only solution, which they said they were far from proving. The reduction to length $5$ is formalised in Lean 4; the remaining steps are proofs on paper with exact computer checks. Preprint, not peer reviewed.

**Background.** Bennett and Levin (Monatsh. Math. 177 (2015), doi:10.1007/s00605-015-0748-1, Proposition 1), combining earlier results including Bugeaud and Mignotte's bound for negative $x$ (Number Theory for the Millennium I, 2002), record that any further solution with $|x|>1$ has $|x|\ge 10^4$, odd exponent and least prime factor of $n$ at least $5$. Chen and Mihăilescu (Chin. Ann. Math. Ser. B 47 (2026), doi:10.1007/s11401-026-0018-7, Theorem 1.2 and footnote 1) leave possible negative-base exceptions with prime length below $29$ in their criterion. Son treated $n=5$, $q=3$ (Integers 26 (2026) A44, doi:10.5281/zenodo.19403779). The positive-base case is treated in OpenAI's manuscript "Beal's conjecture and primes of order three" (December 14, 2026, github.com/openai/math, Section 8). We found no earlier complete classification for negative bases (arXiv, OpenAlex, Semantic Scholar, Crossref, Zenodo/DataCite, GitHub and the web, searched 2026-12-15 and 2026-12-16; some OpenAlex queries were rate limited). This is not a claim of priority.

**Method.** After the Bennett–Levin restriction, a height comparison using both square roots of $-a^n$, built on the formal spectral inequality and cyclic cover comparison in OpenAI's public Lean library, leaves only length $5$ with a prime exponent below $127$. At length $5$ we factor in $\mathbb{Z}[\zeta_5]$; for prime exponents other than $5$ a norm argument bounds the power base, and for exponent $5$ one algebraic integer is made small in both conjugate pairs of embeddings, related to the method of Bugeaud, Hanrot and Mignotte (doi:10.1112/plms/84.1.59).

**Verification.** The Lean 4.34.1 files compile against openai/math revision d8a83e95f278; `#print axioms SixOrbit.reduce` lists only propext, Classical.choice and Quot.sound, and a fresh kernel replay of the whole import graph succeeded. Two independent exact searches (python-flint) exclude all 6,250,352 candidate pairs for the 28 prime exponents $3\le q\le 113$, $q\ne 5$, in under ten seconds on Apple M5 Max (18 CPU cores, arm64); a stress script recomputes the exponent-5 phase table by a second method and rejects damaged inputs.

**Scope and limits.** Negative bases only. The Bennett–Levin restriction is used as published. The cyclotomic steps are proved on paper and were read by AI referees, not by a human expert. Two Lean files adapt Apache-2.0 code from openai/math (see lean/NOTICE); the upstream library is not included.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [negative-base-repunit-powers.pdf](negative-base-repunit-powers.pdf) | 144,126 | `85abd84b39a2fabc1d62910f413126f7` |
| [negative-base-repunit-powers.zip](negative-base-repunit-powers.zip) | 182,845 | `c1d1829335e67f278db83ca243ef417b` |

## How to cite

```bibtex
@misc{pullagurla_negative_base_repunit_powers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which repunits in a negative base are positive perfect powers? Only 1 − 19 + 19² = 7³},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25245375},
  url          = {https://doi.org/10.5281/zenodo.25245375}
}
```
