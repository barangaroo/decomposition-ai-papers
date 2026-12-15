# Fermat's equation has no nonzero solutions in ℚ(i) for n ≥ 3, conditional on two unrefereed OpenAI preprints and their consequences (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25253511.svg)](https://doi.org/10.5281/zenodo.25253511)

- **Read:** [fermat-imaginary-quadratic.pdf](fermat-imaginary-quadratic.pdf) · [web page](https://decomposition.ai/papers/fermat-imaginary-quadratic/) · [Zenodo record](https://zenodo.org/records/25253511)
- **Cite:** [doi:10.5281/zenodo.25253511](https://doi.org/10.5281/zenodo.25253511) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** Fermat's Last Theorem, Gaussian integers, imaginary quadratic fields, generalized Fermat equation, Catalan equation, spectral height inequality, wild ramification, interval arithmetic, computer-assisted proof

## Abstract

Assuming cited statements of two unrefereed OpenAI preprints of 14 December 2026 (Hypothesis (H*): Theorems 2.1, 3.3, Proposition 3.4 and Lemma 2.4 of *Absolute spectral height inequalities on the projective line*; Lemmas 4.1 and 6.3 of *Beal's conjecture and primes of order three*, which itself claims a proof of Beal's conjecture, and a fact from the proof of its Lemma 4.1), together with their consequences derived in our earlier unrefereed record doi:10.5281/zenodo.25246359 (Section 2), we prove that Fermat's equation $x^n + y^n = z^n$ has no solution in nonzero elements of $\mathbb{Q}(i)$ for any $n \ge 3$, of $\mathbb{Q}(\sqrt{-2})$ for $n \ge 4$, and of $\mathbb{Q}(\sqrt{-7})$ for $n \ge 3$, $n \ne 4$. Over $\mathbb{Q}(\zeta_3)$, for $n \ge 6$, every solution consists of roots of unity up to a common factor; this part also follows from Theorem 1.3 of the Beal preprint (4-full Eisenstein sums have largest absolute value below $2^{55}$) together with our search, so the new content is the case of the first three fields. In $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{-2}]$ and $\mathbb{Z}[(1+\sqrt{-7})/2]$ there are no pairwise coprime nonzero solutions of $u x^p + v y^q = w z^r$ with units $u, v, w$ and $p, q, r \ge 6$, and no nonzero solutions of $u x^p + v y^q = 1$ with $p, q \ge 5$. Computer-assisted proof; preprint, not peer reviewed.

**Background.** Fermat's equation over $\mathbb{Q}(i)$ for all $n \ge 3$ was proved by Ţurcaş (Res. Number Theory 2018, arXiv:1710.10163) assuming Serre's modularity conjecture over $\mathbb{Q}(i)$. Unconditionally it was known for every $n$ with one of $3, 4, 5, 7, 11, 13, 17$ as a divisor (results of Aigner, Gross–Rohrlich, Tzermias, Hao–Parry, as stated by Ţurcaş). Caraiani and Newton (arXiv:2301.10509) proved modularity of all elliptic curves over $\mathbb{Q}(i)$ and noted that the Fermat application needs more. The OpenAI preprint *Vojta's conjecture and strong Bombieri–Lang* (11 December 2026) claims an effective Vojta inequality over number fields, which would bound the exponent by a computable but unspecified constant. We found no earlier proof of these statements in a search of arXiv, OpenAlex, Crossref, Zenodo, GitHub and the openai/math repository on 16 December 2026; this is not a claim of priority.

**Method.** The spectral height inequality is applied to the degree-6 cover $U^6 = -B/C$ with the six rational flags of the hexagon, following our earlier record doi:10.5281/zenodo.25246359. The step added here is a local analysis at every place of the four fields, including the wildly ramified places above 2 in $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$, using only the different of the local field. This gives explicit bounds for primitive sums of 6-full elements: largest norm below $2^{62}$, $2^{69}$, $2^{67}$, $2^{115}$ in the four rings, and below $2^{91}$, $2^{101}$, $2^{106}$ when one term is a unit and two are 5-full.

**Verification.** The height bounds are certified in 35-digit interval arithmetic by two separately written programs (generic and refined local constants), with a third program recomputing the refined values. Every case below the bounds is excluded by an exhaustive exact search (128-bit coordinates, 256-bit norms) and repeated by separately written searches (Python for the first three rings, a C program for $\mathbb{Z}[\zeta_3]$). The stress file detects 6 of 6 mutations. Replay: `bash verify/run_searches.sh` (about 25 minutes on 16 threads, Apple M5 Max), then `certify_nf.py`, `verify_nf.py`, `local_nf.py`, `stress.py`.

**Scope and limits.** All results are conditional on (H*), which is not checked here; they are only as reliable as the two OpenAI preprints, one of which claims a proof of Beal's conjecture. The local case analysis is proved on paper and was checked by AI referees, not by peer review. The cases $n = 3, 4, 5$ rely on published results that we cite as stated by Ţurcaş and did not read in the original. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fermat-imaginary-quadratic.pdf](fermat-imaginary-quadratic.pdf) | 148,728 | `af4b0e047802afd50e2a5f8f2b184870` |
| [fermat-imaginary-quadratic.zip](fermat-imaginary-quadratic.zip) | 216,514 | `b9c94f6d9155aa4dc78e4ed1a0075cfb` |

## How to cite

```bibtex
@misc{pullagurla_fermat_imaginary_quadratic,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Fermat's equation has no nonzero solutions in ℚ(i) for n ≥ 3, conditional on two unrefereed OpenAI preprints and their consequences (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25253511},
  url          = {https://doi.org/10.5281/zenodo.25253511}
}
```
