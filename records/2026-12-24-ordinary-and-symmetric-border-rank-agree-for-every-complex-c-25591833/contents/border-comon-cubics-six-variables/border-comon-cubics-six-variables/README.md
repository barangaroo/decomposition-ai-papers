# Ordinary and symmetric border rank agree for every complex cubic form in at most six variables (computer-assisted)

Version 1, 24 December 2026. Author: Aditya Reddy Pullagurla (decomposition.ai; ORCID 0009-0005-2870-4637). DOI: 10.5281/zenodo.25591833. Preprint, not peer reviewed.

## What this is

The paper (`paper/border-comon-cubics-six-variables.pdf`, LaTeX source `.tex`) compares two ranks of a complex cubic form F: the ordinary border rank (sums of products of three linear forms, with limits) and the symmetric border rank (sums of cubes of linear forms, with limits). It proves:

- **Theorem A.** If F has at most six essential variables, the two border ranks are equal.
- **Theorem B.** If the ordinary border rank of F is at most eight, the two border ranks are equal, in any number of variables.
- **Corollary C.** A cubic form in six variables has ordinary border rank at most nine exactly when it lies in the common zero set of two invariants of degrees 10 and 28 (closed points only).

The case of ordinary border rank nine in Theorem A, and Corollary C, use results of the author's companion preprint on the ninth secant variety of cubic fourfolds (doi:10.5281/zenodo.25570298), which has not been peer reviewed. Theorem B, and Theorem A at ordinary border rank at most eight, do not.

The proofs are on paper. Several steps use exact computations on explicit inputs; the scripts in `verify/` check them (Section 10 of the paper).

## Contents

- `paper/` - paper source (`.tex`, amsart) and PDF; `paper/figures/make_fig1.py` writes the TikZ source `paper/figures/fig1.tex` of Figure 1.
- `verify/tools_interpolation_checks.py` - Section 3: tangent-space ranks 34 and 35 in the polar-rank-two theorem; quaternary and ternary spans (shared binary space, bridges, four squares); the binary-pencil degeneration for d = 1, ..., 4; the square relations of the square-zero smoothing.
- `verify/lowrank_checks.py` - Section 4: the five-term binary relation and its degeneration; four squares for a pencil of conics; the eight-cube construction for eight-variable cubics with Hessian of corank at least two; rank 6 of the exterior map on a product and its universal kernel.
- `verify/rank8_jordan_balance.py` - Section 5: in all 68 marked six-dimensional Jordan configurations with cubic minimal polynomial, the dimension of the partial balance equations is the same before and after separating eigenvalues and agrees with the closed formula.
- `verify/rank8_tangent_cone_rank.py` - Section 5: ranks 51, 51, 45, 42, 6 and at most 48 of the projected exterior flattening on explicit cubics.
- `verify/rank8_grassmann_quadrics.py` - Section 5: the quadrics vanishing on decomposable bivectors in five dimensions form a five-dimensional space; a quaternary span of dimension 20.
- `verify/regular_controls.py` - Section 6, controls only (no proof step depends on them).
- `verify/singular_checks.py` - Section 7: quadrics through the Veronese surface; ranks 3, 4, 6 of the cofactor polars; rank 3 of the exterior map on a product; monomial lists and weights of the nonstable cases.
- `verify/nonstable_laza_table.py`, `verify/nonstable_beta.py`, `verify/nonstable_gamma.py` - Section 8: weight-zero families of Laza's destabilizing one-parameter subgroups; block determinant identities, values of the degree-ten invariant and nonvanishing certificates for the beta and gamma families. `verify/nonstable_lib.py` is their shared module.
- `verify/stress.py` - not part of the proof. Recomputes several values by separately written code (Laza's weight-zero families from exponent vectors; secant dimensions by Terracini's lemma at random points; the quadrics through the Grassmannian and the Veronese surface; the cofactor polar ranks by polarization; the five-term relation; the seventh finite difference; the projected exterior flattening implemented from its definition, and the unprojected map in five variables), checks boundary cases, corrupts each of the ten scripts once (`rank8_jordan_balance.py` twice, once by repeating a root of the deformed operator) and requires a failed assertion, adds two mutations of its own (13 in all), and checks that every script refuses `python3 -O`.
- `PRIOR_WORK_SEARCH_2026-12-24.md` - dated log of the search for earlier work on 24 December 2026 (channels, queries, relevant hits and verdicts).
- `logs/` - logs of a run from a fresh unzip of this archive.
- `SHA256SUMS` - checksums of every file.

The ten verification scripts are the scripts first written as supplementary material for the paper, with two lines added at the top of each so that it refuses to run under `python3 -O`, where Python would skip the assertions. In addition, `rank8_jordan_balance.py` now asserts that every deformed operator has distinct roots, as its docstring states (and prints one more line saying so). `stress.py` was written for this archive.

## How to verify

Requirements: Python 3.8 or later, standard library only. Tested: Python 3.9.6.

```
cd verify
for s in tools_interpolation_checks lowrank_checks rank8_jordan_balance rank8_tangent_cone_rank \
         rank8_grassmann_quadrics regular_controls singular_checks nonstable_laza_table \
         nonstable_beta nonstable_gamma; do python3 $s.py || echo "FAILED: $s"; done
python3 stress.py    # last line: stress: all assertions held; independent recomputations agree; 13 mutations rejected.
```

Expected: each verification script prints one line per check, ends with a line beginning `ALL ASSERTIONS HOLD` and exits with status 0. Every success line is printed after its assertions pass; a failed assertion stops the script with a nonzero exit status. No script reads a saved result. Two scripts use pseudo-random integer data with a fixed seed.

Runtime (wall clock, on an Apple M5 Max (macOS, Python 3.9.6, standard library only, one process; times vary with machine load)): each verification script under 1 s except `rank8_jordan_balance.py` and `nonstable_gamma.py` (1 to 3 s each); `stress.py` 4 to 10 s. Other machines will differ.

## What is checked and what is not

Checked by code: only the identities, ranks and determinants on explicit inputs listed above. All arithmetic is exact, over the rationals or modulo explicit primes; a rank certified modulo a prime is a lower bound for the rank over the rationals.

Not checked by code: the general arguments of the paper, and results quoted from the literature (among them Laza's Table 1 and the computer-assisted inputs of Chiantini, Hauenstein, Ikenmeyer, Landsberg and Ottaviani and of Jelisiejew used through the companion preprint). The preprints of Li (arXiv:2610.24982) and Koide (doi:10.5281/zenodo.24102154) are cited and not used.

## Licence

Text: CC BY 4.0. Code: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
