# Algebraic cables of positive torus knots satisfy strange identities at all roots of unity, and positively twisted cables have positive Fishburn expansions

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026, doi:10.5281/zenodo.25730660. Preprint, not peer reviewed; computer-assisted.

For the zero-framed (p,r)-cable of a positive torus knot T(s,t), the paper proves:

- Theorem 1: when r > pst, the Habiro element of the cable agrees to all orders at every root of unity with the
  radial asymptotic expansion of an explicit two-dimensional partial theta series Θ (a "strange identity").
- Corollary 1: closed formulas, through products of Bernoulli polynomials, for its Taylor coefficients at every
  root of unity, for all r.
- Theorem 2: for every r ≥ 1, the normalized Habiro element q^(-g) H(q) has strictly positive integer coefficients
  after each of the substitutions q → 1−X, 1/(1+X), (1−X)/(1+X), extending Theorem 2.4 of Chicharro Gordo
  (arXiv:2612.41011v1) from positive torus knots to their cables with r > 0 ("positive-winding" in the paper; in
  the standard convention p is the winding number of the pattern). For r < 0 positivity can fail, for example
  for C(2,−5)(T(2,3)); for C(2,−1)(T(7,8)) the coefficients are positive through degree 20 (all degrees not treated).
  Throughout, gcd(s,t) = gcd(p,r) = 1, s,t ≥ 2, p ≥ 2, and g = (p(s−1)(t−1) + (p−1)(r−1))/2.

The expansion of Θ at q = 1 agrees with that of Park's x = 1 series (arXiv:2004.02087v2); we do not prove that the
two are equal as q-series. The proofs are written in the paper. The programs check finite instances in exact
arithmetic; they do not check the arguments on paper.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF) and `make_figure1.py`, which draws it.
- `verify/`: the two programs.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-29.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later, standard library only. Redrawing Figure 1 (from `paper/figures/`) needs matplotlib and imports
`verify/micro_test.py`. No network access is needed.

## How to verify

Run in `verify/`. Total time: under 30 seconds on one core of an Apple M5 Max.

| Command | Output | Time |
|:---|:---|---:|
| `python3 -B micro_test.py --base` | base cases T(2,3) and C(2,13)(T(2,3)) | under 1 s |
| `python3 -B micro_test.py` | `THEOREM1_HEAT_THETA_VERIFIED`, `PROP1_LOGPOS_VERIFIED`, `LEMMA3_TRINOMIAL_VERIFIED`, `THEOREM2_FISHBURN_VERIFIED` lines | about 1 s |
| `python3 -B verify_independent.py` | `LEMMA1_IDENTITIES_VERIFIED` and `INDEPENDENT_LAURENT_BERNOULLI_VERIFIED` lines (14/14 mutations rejected) | about 20 s |

`python3 -O` is refused by every program, and `python3 -B micro_test.py --mutate` must fail.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
