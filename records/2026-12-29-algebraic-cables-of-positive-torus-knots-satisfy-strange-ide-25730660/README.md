# Algebraic cables of positive torus knots satisfy strange identities at all roots of unity, and positively twisted cables have positive Fishburn expansions

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25730660.svg)](https://doi.org/10.5281/zenodo.25730660)

- **Read:** [cabled-torus-habiro.pdf](cabled-torus-habiro.pdf) · [web page](https://decomposition.ai/papers/cabled-torus-habiro/) · [Zenodo record](https://zenodo.org/records/25730660)
- **Cite:** [doi:10.5281/zenodo.25730660](https://doi.org/10.5281/zenodo.25730660) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Topology · Quantum Topology & q-Series
- **Keywords:** Habiro ring, colored Jones polynomial, cable knots, torus knots, strange identities, partial theta functions, generalized Fishburn numbers, computer-assisted proof

## Abstract

For coprime $s,t\ge2$ and coprime $p\ge2$, $r$, let $C_{p,r}(T(s,t))$ be the zero-framed $(p,r)$-cable of the positive torus knot $T(s,t)$ and $H(q)$ its Habiro element. Preprint, not peer reviewed; computer-assisted.

**Results.** (1) For $r>pst$, $H$ satisfies an all-roots strange identity: at every root of unity $\zeta$, the Taylor expansion of $H(\zeta e^{-\varepsilon})$ agrees to all orders with the radial asymptotic expansion of an explicit two-dimensional partial theta series $\Theta_{s,t;p,r}(\zeta e^{-\varepsilon})$. (2) For every $r$, the Taylor coefficients of $H$ at every root of unity are given by finite sums of products of Bernoulli polynomials. (3) For every $r\ge1$, with $g=\tfrac12\bigl(p(s-1)(t-1)+(p-1)(r-1)\bigr)$, all coefficients of $q^{-g}H$ after the substitutions $q\mapsto 1-X$, $1/(1+X)$ and $(1-X)/(1+X)$ are strictly positive integers; for $r<0$ positivity can fail: normalizing by the topological genus, $C_{2,-5}(T(2,3))$ has a negative coefficient in each of the three expansions, while for $C_{2,-1}(T(7,8))$ the coefficients are positive through degree 20 (all degrees not treated).

**Background.** D. Chicharro Gordo (arXiv:2612.41011v1) proved the strange identity and the positivity for positive torus knots. S. Park (arXiv:2004.02087v2) proved a strange identity at $q=1$ for positive braid knots and asked about other roots of unity; for the algebraic cables above, $\Theta$ has the same expansion at $q=1$ as Park's series, but we do not prove that the two series are equal, so his question for his series is answered only if they coincide. Bijaoui, Boden, Myers, Osburn, Rushworth, Tronsgard and Zhou asked whether strange-type identities exist for satellite knots; result (1) gives such identities for these cables. We found no earlier proof of these results (arXiv, OpenAlex with citing works, zbMATH, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub; searched 29 December 2026); this is not a claim of priority.

**Method.** The colored Jones polynomials of the cables are written through van der Veen's cabling formula and the Rosso–Jones formula, and the Habiro element at a root of unity is extracted at colour zero. A two-dimensional Gaussian operator and a shifted-contour estimate, which needs the quadratic form to be positive definite ($r>pst$), give the strange identity. Positivity follows from the moment criterion of Chicharro Gordo, an Euler-product cancellation for the cabling kernel $pU\sin U/\sin(pU)$, and a trinomial moment comparison.

**Verification.** Two exact-arithmetic Python programs check the cyclotomic Taylor coefficients at roots of unity of orders up to 12, check the values at roots $e^{2\pi ib/M}$ with $b\ne1$ against Galois conjugates, check the identities used in the proof of the heat-operator lemma, compare colored Jones polynomials with an independent skein formula of Murakami (in his range $r>4t$), check the moment inequalities and 576 Fishburn coefficients, and reject 14 mutations. Everything runs in under 30 seconds on one core of an Apple M5 Max.

**Scope and limits.** The proofs are written on paper and were checked by AI referees; they have not been peer reviewed or formalized. The strange identity for $1\le r\le pst$, iterated cables, other satellite knots and hyperbolic knots are not treated.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [cabled-torus-habiro.zip](cabled-torus-habiro.zip) | 430,299 | `1b45a6d241060a85a18aece4bbf621c5` |
| [cabled-torus-habiro.pdf](cabled-torus-habiro.pdf) | 326,915 | `a36573ae3df4b68e5f9571acde492a14` |

## How to cite

```bibtex
@misc{pullagurla_cabled_torus_habiro,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Algebraic cables of positive torus knots satisfy strange identities at all roots of unity, and positively twisted cables have positive Fishburn expansions},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25730660},
  url          = {https://doi.org/10.5281/zenodo.25730660}
}
```
