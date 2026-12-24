# In every primitive solution of x² + y⁵ = w³ in nonzero integers, some prime divides w exactly once (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557885.svg)](https://doi.org/10.5281/zenodo.25557885)

- **Read:** [square-fifth-cube-simple-prime.pdf](square-fifth-cube-simple-prime.pdf) · [web page](https://decomposition.ai/papers/square-fifth-cube-simple-prime/) · [Zenodo record](https://zenodo.org/records/25557885)
- **Cite:** [doi:10.5281/zenodo.25557885](https://doi.org/10.5281/zenodo.25557885) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** generalized Fermat equation, x^2+y^5=z^3, squarefull numbers, spherical signature, height bounds, Lean 4, formal verification, Diophantine equations

## Abstract

Let $x, y, w$ be nonzero integers, of any signs, with $\gcd(y, w) = 1$ and $x^2 + y^5 = w^3$. We prove that some prime divides $w$ exactly once, so $|w|$ is never squarefull. Consequently $x^2 + y^5 \ne \pm z^{3t}$ for nonzero coprime $y, z$ and every $t \ge 2$. We also prove that coprime nonzero $b, c$ with $x^2 + b + c = 0$, $b$ 5-full and $c$ 6-full satisfy $\max(|b|, |c|) < 2^{420}$. All statements are proved in Lean 4 (version 4.34.1) on top of the `openai/math` Lean library at commit `d8a83e95`, which is imported as checked code; no statement of it is assumed. Its spectral comparison belongs to the Lean development accompanying OpenAI's unrefereed preprints of 14 December 2026. The author's earlier records assumed statements of two of them (*Absolute spectral height inequalities on the projective line* and *Beal's conjecture and primes of order three*); the present proof uses only theorems proved in the library, does not claim that they coincide with theorems of the preprints, and assumes no statement of any preprint, so the record is unconditional, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Preprint, not peer reviewed.

**Background.** The equation has signature $(2, 5, 3)$ and infinitely many coprime solutions, for example $10^2 + 3^5 = 7^3$. Bennett and Chen (doi:10.2140/ant.2012.6.707, Theorem 1) and Bennett, Chen, Dahmen and Yazdani (doi:10.1142/S179304211530001X, Theorem 1) exclude $w = -z^2$ and $w = z^2$; an unrefereed record of Jaswal (doi:10.5281/zenodo.23004660), not checked here, treats $w = \pm z^3$. The author's earlier records doi:10.5281/zenodo.25246359 and doi:10.5281/zenodo.25249813 give the case $w = \pm z^t$, $t \ge 2$, for coprime solutions only under hypotheses from two unrefereed OpenAI preprints; they do not contain the general statement. The second of them (Theorem E(1) with $k = 6$) gives, under those hypotheses, the smaller explicit bound $\max(x^2, |b|, |c|) < 2^{377.766}$ in the setting of the height bound with $x \ne 0$; the height bound here is its unconditional form, with a larger constant. A squarefull $|w|$ that is not a perfect power, such as $108$, is not covered by these results. OpenAI's unrefereed effective abc theorem (The abc conjecture, 11 December 2026, Theorem A) already gives an effective but tower-sized bound of the type of the height bound; what is new here is the unconditional explicit bound $2^{420}$, small enough for the finite search. We found no earlier proof of the main theorem or of an unconditional explicit bound of this size (arXiv, OpenAlex, TheoremSearch, Zenodo, GitHub including google-deepmind/formal-conjectures, and the web, searched 23 December 2026); this is not a claim of priority.

**Method.** The height bound applies the spectral height comparison of the `openai/math` library to one ratio on the 5-full side and a pair of ratios on the 6-full side, with separate local estimates at 2 and 3. A solution with squarefull $|w|$ is then bounded by $2^{420}$, and the descent of the same library to reduced degree-12 binary forms (going back to Edwards, doi:10.1515/crll.2004.043) leaves coprime parameters $|m| \le 142$, $0 \le n \le 86$. A search evaluated by the Lean kernel shows that every candidate value of $|w|$ has a prime of exponent one, by trial division up to 1025 or by one of 24,257 hinted primes with Lucas certificates.

**Verification.** `lean/replay.py` regenerates the 28 files adapted by script from six hash-checked upstream files (a seventh, adapted by hand, is listed with its hash in `lean/UPSTREAM.md`), compiles the 82 modules from scratch, replays each with `leanchecker` and checks the axiom reports (906.07 s with 12 workers on an Apple M5 Max). An independent Python enumeration, `verify/stress.py`, rebuilds the 33 reduced forms, finds 81,705 parameter choices below the bound with 59,411 distinct values of $|w|$, checks a prime of exponent one in each with FLINT, recomputes the two budget inequalities in ball arithmetic and rejects 12 mutations (70.35 s). It does not check the Lean proof.

**Scope and limits.** The paper outlines the Lean proof; it gives no separate proof on paper. Lean 4.34.1 is the version pinned by the upstream library; the result has not been replayed on a later Lean kernel, and the full import closure was not replayed with `leanchecker --fresh`. The `openai/math` library is not peer reviewed; files adapted from it remain under the Apache License 2.0. Solutions with $x = 0$ or $\gcd(y, w) > 1$ are not covered, and nothing is said about squarefull $|x|$ or $|y|$. Checked by AI referees, not by human experts. Text and code were produced with substantial help from AI systems; the author directed the work. Original text CC BY 4.0; original code MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [square-fifth-cube-simple-prime.pdf](square-fifth-cube-simple-prime.pdf) | 110,646 | `83e492554e365501fa9a4f0986fdf944` |
| [square-fifth-cube-simple-prime.zip](square-fifth-cube-simple-prime.zip) | 1,901,461 | `216087bf49bfa24447f33c6e1f4d6798` |

## How to cite

```bibtex
@misc{pullagurla_square_fifth_cube_simple_prime,
  author       = {Pullagurla, Aditya Reddy},
  title        = {In every primitive solution of x² + y⁵ = w³ in nonzero integers, some prime divides w exactly once (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25557885},
  url          = {https://doi.org/10.5281/zenodo.25557885}
}
```
