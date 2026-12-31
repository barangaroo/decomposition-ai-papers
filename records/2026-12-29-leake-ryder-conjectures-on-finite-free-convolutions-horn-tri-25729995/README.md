# Leake–Ryder conjectures on finite free convolutions: Horn triples are necessary exactly up to degree three, multiaffine inclusion exactly up to two variables

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25729995.svg)](https://doi.org/10.5281/zenodo.25729995)

- **Read:** [leake-ryder-thresholds.pdf](leake-ryder-thresholds.pdf) · [web page](https://decomposition.ai/papers/leake-ryder-thresholds/) · [Zenodo record](https://zenodo.org/records/25729995)
- **Cite:** [doi:10.5281/zenodo.25729995](https://doi.org/10.5281/zenodo.25729995) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Matrix & Polynomial Inequalities
- **Keywords:** finite free convolution, real-rooted polynomials, Horn inequalities, real stable polynomials, interlacing, counterexample, computer-assisted proof

## Abstract

J. Leake and N. Ryder (*On the further structure of the finite free convolutions*, arXiv:1811.06382v1) asked which inequalities between roots of finite free convolutions of three real-rooted polynomials hold. Preprint, not peer reviewed; computer-assisted.

**Result.** Their Conjecture 2.4 (every valid 4-tuple $(I,L,J,K)$ has $(I,J,K)$ a Horn triple) holds in degrees $n\le 3$ and fails in every degree $n\ge 4$: $(\{n-1,n\},\{n-1,n\},\{1,3\},\{n-1,n\})$ is a valid 4-tuple, while $(\{n-1,n\},\{1,3\},\{n-1,n\})$ is not a Horn triple. Their Conjecture 3.5, the inclusion $\operatorname{Ab}(p\boxplus q\boxplus r)+\operatorname{Ab}(r)\supseteq\operatorname{Ab}(p\boxplus r)+\operatorname{Ab}(q\boxplus r)$, holds for multiaffine real-stable polynomials in one and two variables and fails in every number $n\ge3$ of variables. For $n\ge3$ we give rational polynomials and a rational point of the right-hand sum that a linear functional separates from the left-hand sum.

**Background.** A three-variable counterexample to Conjecture 3.5 was recorded by Z. He (doi:10.5281/zenodo.24859650, 5 December 2026; the Zenodo page now returns HTTP 410, the DataCite metadata remains); our example is different, certified by rational weighted sums of squares (identities whose multipliers are positive where $x_1x_3>1$ and $x_1+x_3>2$) with gap $1/10$, and extended to all $n\ge3$. He also refuted one branch of Conjecture 2.5 (doi:10.5281/zenodo.25038303). We found no earlier result on Conjecture 2.4 or on the two-variable case of Conjecture 3.5 (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, TheoremSearch, Zenodo, DataCite, Palomar, Hexagon, GitHub; searched 29 December 2026); this is not a claim of priority.

**Method.** The validity of the 4-tuple follows in a few lines from the majorization corollary of Leake and Ryder (Corollary 1.8 of their paper); the new point is that it is not a Horn triple. A second proof: for $n\ge4$, root monotonicity under interlacing reduces the two-polynomial inequality behind the 4-tuple to a degree-four convolution, which is handled by an exact factorization of Euler's resolvent cubic; a Horn triple then chains it to three polynomials. For $n=3$ variables, rational boundary points and two weighted certificate identities separate the point $a+b$ of the right-hand sum from the left-hand sum along a fixed direction; multiplying by further variables gives every $n\ge3$.

**Verification.** Two exact-arithmetic Python programs check selected polynomial identities and the certificates, all 4,368 index 4-tuples in degrees up to three, and Sturm-certified instances in degrees four to seven; 17 mutation predicates (several fixed arithmetic comparisons) are rejected. The general statements rest on the written proofs. Everything runs in under 2 seconds on one core of an Apple M5 Max.

**Scope and limits.** The proofs are written on paper and were checked by AI referees; they have not been peer reviewed or formalized. Conjecture 2.3, the other branch of Conjecture 2.5 and Conjecture 3.5 for multidegrees with an exponent at least 2 are not treated.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [leake-ryder-thresholds.zip](leake-ryder-thresholds.zip) | 365,619 | `13cc4da09ade22abbeeef05ac7140e9b` |
| [leake-ryder-thresholds.pdf](leake-ryder-thresholds.pdf) | 266,774 | `b2fcdfe426ba724673a5e97f6d55933e` |

## How to cite

```bibtex
@misc{pullagurla_leake_ryder_thresholds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Leake–Ryder conjectures on finite free convolutions: Horn triples are necessary exactly up to degree three, multiaffine inclusion exactly up to two variables},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25729995},
  url          = {https://doi.org/10.5281/zenodo.25729995}
}
```
