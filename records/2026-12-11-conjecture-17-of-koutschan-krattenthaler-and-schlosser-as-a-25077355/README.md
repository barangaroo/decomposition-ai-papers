# Conjecture 17 of Koutschan, Krattenthaler and Schlosser as a corollary of the proof of their Theorem 15: the recurrence for the polynomial factor in their Theorem 16 (computer-assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-11 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25077355.svg)](https://doi.org/10.5281/zenodo.25077355)

- **Read:** [kks-conjecture-17.pdf](kks-conjecture-17.pdf) · [web page](https://decomposition.ai/papers/kks-conjecture-17-polynomial-recurrence/) · [Zenodo record](https://zenodo.org/records/25077355)
- **Cite:** [doi:10.5281/zenodo.25077355](https://doi.org/10.5281/zenodo.25077355) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Symbolic Combinatorics
- **Keywords:** determinant evaluations, binomial determinants, Koutschan–Krattenthaler–Schlosser determinants, holonomic Ansatz, cofactor recurrences, computer-assisted proof

## Abstract

**Computer-assisted; preprint, not peer reviewed.** Koutschan, Krattenthaler and Schlosser proved that $\det_{0\le i,j<n}\bigl(4^i\binom{x+i+2j+3}{2j+3}+\binom{x-i+2j+3}{2j+3}\bigr)$ is an explicit product of linear factors times a monic polynomial $\mathrm{Pol}_n(x)$ of degree $2n-2$ (their Theorem 16), and conjectured a third-order recurrence in $n$ for $\mathrm{Pol}_n(x)$ (their Conjecture 17). We show that this recurrence, for every $n\ge1$, follows from the cofactor recurrences established in the same authors' computer proof of their Theorem 15. The result is a corollary of that published proof (not of the statement of Theorem 15 alone), whose certificates were not re-run here.

**Background.** The statements are in C. Koutschan, C. Krattenthaler and M. J. Schlosser, J. Symbolic Comput. 127 (2025) 102352 (arXiv:2401.08481v1, Theorems 15 and 16, Conjecture 17). The same route was recorded earlier, as a conditional result, in issue 20468 of the trureturing GitHub repository (22 October 2026), which concluded that the conjecture remained unresolved because it was not established that the cofactor recurrences hold for all sizes. What is added here is the observation that this premise is what the published proof of Theorem 15 provides (Section 2 of the source: once (H1) and (H2) are proved for the guessed recurrences, the recurrences hold for the actual normalized cofactors), and the elimination written out. Searches of arXiv, OpenAlex (including the works citing the source), Zenodo, GitHub and the web on 11 December 2026 found no proof of Conjecture 17; on that day the Lean4Human project listed it as an open problem. This is not a claim of priority.

**Method.** $\mathrm{Pol}_n(x)$ is, up to the factor $(-1)^n(x+2)(x+3)/(2n+1)!$, the first-column normalized cofactor $c_{n+1,0}$ of the matrix of Theorem 15. Two of the three recurrences for $c_{m,j}$ in the authors' electronic material are specialized to $j=0$, and the cofactor $c_{m,1}$ is eliminated.

**Verification.** The archive contains exact-arithmetic programs: the conjectured recurrence checked directly from the determinants for $n\le8$ (which proves it for these $n$ without the cited proof); the two cofactor relations and the identification of $\mathrm{Pol}_n$ checked on the actual cofactors for sizes up to 14 at $x=1,\dots,6$; the elimination checked as a polynomial identity; and, given the authors' file `detx41/annc.m`, a check that its operators restrict to the two relations used. Run `bash reproduce.sh` (Python 3 with SymPy; about 2 s on an Apple M5 Max).

**Scope and limits.** The result depends on the computer proof of Theorem 15 in the source, which we did not re-run. The authors' operator file is third-party material without a stated licence and is not included. Numbers of the source were read in the arXiv version v1. The derivation is not formalised and has not been checked by a specialist; an earlier internal note and then this text were each reviewed by a separate AI system.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kks-conjecture-17.zip](kks-conjecture-17.zip) | 87,552 | `3cb450ff5b6dbefd91c5dc451ff3ae5c` |
| [kks-conjecture-17.pdf](kks-conjecture-17.pdf) | 71,015 | `81f8a8a5594f232ed7afd21daf53ab35` |

## How to cite

```bibtex
@misc{pullagurla_kks_conjecture_17_polynomial_recurrence,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Conjecture 17 of Koutschan, Krattenthaler and Schlosser as a corollary of the proof of their Theorem 15: the recurrence for the polynomial factor in their Theorem 16 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25077355},
  url          = {https://doi.org/10.5281/zenodo.25077355}
}
```
