# At which sample sizes can one two-state statistical experiment be more informative than another? All possible patterns for finite and bounded observations

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25707161. Preprint, not peer reviewed.

Theorem. Compare two binary statistical experiments P and Q (two states) in Blackwell's sense: n independent observations of P succeed against n of Q if they are at least as valuable for every finite decision problem and prior. The set S of successful n is closed under addition. With finitely many signal values the possible sets S are exactly the empty set and the sets closed under addition that omit only finitely many sizes (the restriction is a known theorem of C. Zeng). With bounded log likelihood ratios every set closed under addition occurs, for example the even sizes alone, already with smooth densities positive inside a common short interval or with countably many signal values. The same classification holds separately for sums of n independent copies compared in stochastic order and in convex order, and the finite classification holds for tensor powers of probability vectors under majorization. Success at the sizes of a finite list forces success at k for every pair of vectors exactly when k is a nonnegative integer combination of the list. Example: P = (8, 32, 5)/45 versus (1, 16, 10)/27 and Q = (8, 7)/15 versus (2, 7)/9 succeed exactly at n = 2, 4 and every n ≥ 6. This determines which patterns occur for bounded pairs without the genericity assumption under which Mu, Pomatto, Strack and Tamuz (Econometrica 89, 2021) characterized dominance in large samples.

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that draws Figure 1 (needs matplotlib; not needed for verification) and a Pandoc filter.
- `verify/`: the programs. Python 3.10 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 60 seconds on an Apple Silicon Mac (single thread; observed times are in `logs/`).

| Command | Line printed after its checks pass |
|---|---|
| `python3 check.py` | `All 300 comparisons and strict gap estimates confirmed.` |
| `python3 verify.py` | `Interior minima [-24, 192, -308736, 12288, -2670034944, 786432, 6291456]` |
| `python3 stress.py` | `Two rational scales, a shared end atom and common noise preserve both strict losses.` |
| `python3 diagnostics.py` | `All 27 patterns through seven match. The four formats and two atom settings give 1512 checks.` |

`check.py` builds the finite construction of Lemma 2 for seven generator lists and horizons (50 sizes) in each of the three comparisons, with and without a shared initial atom, and decides each of the 300 comparisons by integer polynomial expansion, asserting agreement with additive membership and the strict margin at each failure; it also checks Proposition 9 through size 7. `verify.py`, written separately, repeats the 300 comparisons by multinomial word counts and sorted lists and recomputes Proposition 9 from two probability vectors of 27 entries, including the seven minima in the paper's table. `stress.py` makes deliberately wrong runs fail (optimized mode and a false prediction at size three), checks the role of the small weights and of the shared atom, five divisibility patterns with three versus two reports, Proposition 9 recomputed from the raw matrices through size 8, the constructor's output formats, and an exact two-scale instance with common noise. `diagnostics.py` realizes all 27 additive patterns within sizes 1 to 7 and checks them with both implementations (1,512 checks). `realize.py` constructs rational examples, for example `python3 realize.py 2 7 --through 7`. The general statements, including every infinite construction, rest on the proofs in the paper, not on the programs.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).
