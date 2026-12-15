# A note on the Bondarenko–Mitin spherical 7-designs for primes p < 29

Companion files for the note in `paper/`.

Bondarenko and Mitin (arXiv:2611.26879) construct antipodal spherical 7-designs on S^(p-1) with 42(p-1)(p+2)^2 points for every prime p >= 29. The construction and its proof are theirs. This record contains:

1. height parameters that give designs of the same size for p = 7, 11, 13, 17, 19, 23;
2. a proof that their polygon ratio 1:1:4 has no solution at p = 5, and a 7-design on S^4 with 2,868 points from the totals (21, 15, 42);
3. other polygon totals with fewer points than 42(p-1)(p+2)^2 for p <= 23 (for example 8,310 instead of 20,412 on S^6).

## How to verify

    python3 verify/verify.py

Python 3 standard library only (SymPy is used for an optional cross-check if installed). Expected last line: `ALL GATES PASSED`. About 30 seconds on an Apple M-series laptop. The data file `verify/parameters_x48.json` must stay beside the script.

Optional, needs NumPy, about two minutes:

    python3 tools/numeric_rebuild.py

It rebuilds eight point sets in floating point and tests the degree-6 moment criterion directly (full frame potential for p <= 13, 300 random directions for p = 17, 19, 23). Expected deviations are below 1e-12.

## Contents

- `paper/` the note (LaTeX and PDF)
- `verify/verify.py`, `verify/parameters_x48.json` exact verifier and its data
- `tools/numeric_rebuild.py` independent numerical rebuild; `tools/generate_tables.py` produced the tables
- `lean/X48Weil7Designs.lean` Lean 4 file (needs Mathlib). It proves that valid heights exist for one equal-height choice per prime (p*h_1 = 123/500, 1/4, 3/10, 7/20, 7/20, 2/5 for p = 7, 11, 13, 17, 19, 23; these differ from the note's table except at p = 11) and the p = 5 non-existence statement. It does not formalise the point sets or the design property. It was not rebuilt for this record; `logs/lean_build_x48.log` is the stored build output.
- `logs/` output of the two scripts on the published files

## What this does not show

- Nothing new about the asymptotic result of Bondarenko and Mitin. The extension is a finite computation for six primes.
- The 7-design property is checked end to end in exact arithmetic only for p <= 13. For p = 17, 19, 23 it relies on their proof plus valid heights, and on the numerical test.
- The reduced point counts are far above the Delsarte–Goethals–Seidel bound (4,600 at d = 23, attained by a known design; the count here for p = 23 is 385,286).
- Neither the authors nor any specialist has seen this note.

## License

Code: MIT (see `LICENSE`). Text of the note: CC BY 4.0.
