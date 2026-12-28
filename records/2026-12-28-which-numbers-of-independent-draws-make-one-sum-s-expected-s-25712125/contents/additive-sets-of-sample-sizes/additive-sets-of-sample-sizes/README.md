# Which numbers of independent draws make one sum's expected shortfall dominate another's? Any addition-closed set, for every power at once

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, 10.5281/zenodo.25712125. Preprint, not peer reviewed.

Theorem. For probability laws μ, ν on the line and a test function h (nondecreasing, zero on the negative half-line, positive on the positive half-line), let S_h be the set of n ≥ 1 such that E h(s − X_1 − … − X_n) ≥ E h(s − Y_1 − … − Y_n) at every real cutoff s, with X_i independent draws from μ and Y_i from ν. Every such set is closed under addition. Conversely, for every set S of positive integers closed under addition (the empty set allowed) there are two laws with smooth densities, positive inside the same compact interval of arbitrarily small length, such that S_h = S for h(r) = (r₊)^p and every real p ≥ 0 at once (p = 0 is stochastic order), and for any countable list of further tests fixed before the pair is chosen. Requiring the same set for the entire class of tests leaves only the empty set and all positive integers. The paper also proves eleven further statements: on finite laws and power tests, on the number of accumulation points and the finiteness of a compactly supported noise that repairs stochastic order, on what complex zeros of exponential transforms force, and on the least degree of common polynomial multiples with nonnegative coefficients after separated rescalings. The companion paper (doi:10.5281/zenodo.25707161) realizes every addition-closed set for one comparison at a time.

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that draws Figure 1 (needs matplotlib; not needed for verification) and a Pandoc filter.
- `verify/`: the programs. Python 3.10 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 30 seconds on an Apple Silicon Mac (single thread each; observed times are in `logs/`).

| Command | Last line printed after its checks pass |
|---|---|
| `python3 -B check.py --base` | `Ordered point masses and reversed controls confirmed.` |
| `python3 -B check.py` | `Two-point laws: crossing, linear and quadratic tests confirmed.` |
| `python3 -B verify.py` | `Lower prefix sums and quadratic interpolation confirm the two-point example.` |
| `python3 -B products.py --base` | `Individual factors have least degrees 3, 3, 4, 5, 6.` |
| `python3 -B products.py` | `The coincident square needs degree 5 instead of 6.` |
| `python3 -B vertices.py` | `Integer vertex enumeration confirms five factors, eight products and the square.` |
| `python3 -B stress.py` | `Exact rounding into integer bins works at fractional and integral boundaries.` |

`check.py` tests 53 sizes across seven finite blocks of Lemma 2 by integer polynomial expansion, asserting success at every generator and both inequalities (2) literally at every missing size, and checks every knot and quadratic piece of Proposition 5. `verify.py`, written separately, repeats these by multinomial word counts and sorted ranks and recomputes the minima of Proposition 5. `products.py` checks the certificates (15) of Theorem 11 for eight separated products and checks the coincident square by its coefficients; `vertices.py` recomputes the same optima by integer vertex enumeration. `stress.py` runs five deliberate corruptions of the programs that must each fail their intended assertion (`check.py --mutate`, `check.py --mutate-tail`, `verify.py --mutate-tail`, `products.py --mutate`, `products.py --mutate-zero`), checks that every program refuses `python3 -O`, and tests boundary cases: an adaptive test, three finite levels of the scale choice (3) with common noise, the component mixing of Corollary 7, tilted-mean changes (Theorem 9) and rounding with atoms on cell boundaries. The general statements, including every infinite construction, rest on the proofs in the paper, not on the programs.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).
