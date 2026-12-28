# Which numbers of independent draws make one sum's expected shortfall dominate another's? Any addition-closed set, for every power at once

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25712125.svg)](https://doi.org/10.5281/zenodo.25712125)

- **Read:** [additive-sets-of-sample-sizes.pdf](additive-sets-of-sample-sizes.pdf) · [web page](https://decomposition.ai/papers/additive-sets-of-sample-sizes/) · [Zenodo record](https://zenodo.org/records/25712125)
- **Cite:** [doi:10.5281/zenodo.25712125](https://doi.org/10.5281/zenodo.25712125) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Comparison of Experiments
- **Keywords:** stochastic order, lower partial moments, iterated convolutions, numerical semigroups, catalytic stochastic order, independent noise, Laplace transform, complex zeros, polynomials with nonnegative coefficients

## Abstract

For probability laws $\mu,\nu$ on the line and a nondecreasing test function $h$ that vanishes on the negative half-line and is positive on the positive half-line, let $S_h(\mu,\nu)$ be the set of $n\ge1$ for which $\mathbb E\,h(s-X_1-\dots-X_n)\ge\mathbb E\,h(s-Y_1-\dots-Y_n)$ at every real cutoff $s$, with $X_i$ independent draws from $\mu$ and $Y_i$ from $\nu$. Every such set is closed under addition. We prove the converse simultaneously for many tests: for every set $S$ of positive integers closed under addition, the empty set included, there are two laws with smooth densities, positive inside the same compact interval of arbitrarily small length, such that $S_h(\mu,\nu)=S$ for $h(r)=(r_+)^p$ and every real $p\ge0$ at once ($p=0$ is stochastic order), and for any countable list of further tests fixed before the pair is chosen. Requiring the same set for the entire class of tests leaves only the empty set and all positive integers. Preprint, not peer reviewed.

**Further results.** For distinct finite laws, success of some power test at some size is equivalent to strict one-sided Laplace dominance and to success of all large powers at every size; an explicit pair has threshold power two. For distinct compactly supported laws admitting a compactly supported independent noise that repairs stochastic order, the least number of accumulation points of its support is the number of ends of the cumulative difference near which it takes negative values (zero, one or two), and, for distinct compactly supported laws, a finitely supported noise exists exactly when there are no such ends and the bilateral transform of the cumulative difference is strictly positive on the real line. A complex zero $t+i\omega$ of the exponential transform of a nonzero finite positive compactly supported measure forces the tilted mean to increase by at least $(\pi/\omega)\tanh(\pi r/(2\omega))$ over $[t-r,t+r]$; this gives an exact criterion, $\sum_j 1/\omega_j<\infty$, for bounded noise in an explicit separated family of signed products whose real transform inequalities are all strict. The least degree of a common nonzero multiple with nonnegative coefficients of several nonconstant real polynomials with nonzero constant terms, each admitting such a multiple, is exactly the sum of the individual least degrees after rescaling by sufficiently separated positive scales, with an explicit separation bound.

**Background.** Fritz (Math. Struct. Comput. Sci., arXiv:1504.03661) places the additive sets of successful repetition counts in ordered commutative monoids. Aubrun and Nechita (Ann. Inst. H. Poincaré Probab. Statist. 45, 2009, arXiv:0707.0211) gave finite laws whose successful sizes in stochastic order have gaps and showed that the first successful size can be prescribed. The companion paper (doi:10.5281/zenodo.25707161) realizes every additive set for one comparison at a time. The noise results build on Mu, Pomatto, Strack and Tamuz (arXiv:1906.02838 and arXiv:2102.00618) and on Fritz (Bernoulli, arXiv:2004.13655); the quadratic multiplier is Meissner's, as given by Riggs (arXiv:2509.09008), at the least degree recorded by Kepka and Korbelář (arXiv:1210.6868). Close relatives of further statements: Thistle (J. Financ. Quant. Anal. 28, 1993, doi:10.2307/2331292) on moment generating functions and stochastic dominance, Hong and Riggs (arXiv:2301.00331) on the optimality of Curtiss's angle-only degree bound, Borel (Sém. Théor. Nombres Bordeaux 1, 1989) on least degrees of positive multiples, and Salazar (Phys. Rev. E 107, 2023, arXiv:2302.02998) on moment generating function bounds; parts of the further statements may follow from them. We found no earlier statement of the simultaneous realization, and no statement of the other main results in the form given here, in a dated search (arXiv, OpenAlex including citing and later works, Crossref, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub and the web, searched 28 December 2026). This is not a claim of priority.

**Method.** Put left mass $t^g$ at offset $1-g$ for each generator $g$ of $S$, left mass $1$ at offset $1$ (the case $g=0$) and right mass $t$ at offset $0$. A sum of $n$ of these left offsets vanishes exactly when $n$ is a sum of generators, so at every excluded size each contributing left word pays at least one extra factor $t$ (two auxiliary atoms carry a much higher power of $t$ or cannot contribute); for the generators 2 and 7 the offsets are $1,-1,-6$. Infinitely many excluded sizes are kept failing by placing independent blocks at separated scales, and each block's parameter is chosen from the reference test at the next scale where the same size is tested, so that every test not negligible against a fixed reference test detects each excluded size at arbitrarily small cutoffs.

**Verification.** Five standard-library Python programs in exact arithmetic run in under 30 seconds on an Apple Silicon Mac. Two independently written programs confirm 53 sizes of the finite construction and the explicit example; two more confirm the polynomial-multiple optima by dual certificates and by integer vertex enumeration; a stress file makes deliberately wrong runs fail and tests boundary cases. The programs check finite instances only; five deliberate corruptions of the programs must each fail their intended assertion.

**Scope and limits.** In Theorem 1 the countable list of tests is fixed first, a reference test is then built from it and from the powers, and only then is the pair chosen; the pair works for every test not negligible against that reference test. For a nonempty proper set no pair works for the entire class of tests. A characterization of compact repairing noise for general laws with tied extreme outcomes is not given. The proofs are on paper and were checked by AI referees, not peer reviewed or formalized.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [additive-sets-of-sample-sizes.zip](additive-sets-of-sample-sizes.zip) | 354,420 | `c92631906930e457279b5bcd0c0d01b2` |
| [additive-sets-of-sample-sizes.pdf](additive-sets-of-sample-sizes.pdf) | 195,802 | `5cf0923fac72d370945d710c75465b64` |

## How to cite

```bibtex
@misc{pullagurla_additive_sets_of_sample_sizes,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which numbers of independent draws make one sum's expected shortfall dominate another's? Any addition-closed set, for every power at once},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25712125},
  url          = {https://doi.org/10.5281/zenodo.25712125}
}
```
