# Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 21 (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. Version 2. DOI: 10.5281/zenodo.25592447 (version 1: doi:10.5281/zenodo.24834848). Preprint, not peer reviewed.

Every convex body W of constant width in ℝ⁵ has illumination number I(W) ≤ 21, hence Hadwiger covering number c(W) ≤ 21 by the equivalence of illumination and covering (Bezdek and Khan, doi:10.1007/978-3-319-78434-2_1, Section 1) (Theorem 5 of the paper, new in version 2). Version 1 proved X(W) ≤ 12 and I(W) ≤ 24 (Theorem 1); that result, its proof, its Lean formalisation and its programs are kept unchanged. Before version 1 the best bounds were X(W) ≤ 15 and I(W) ≤ 30 (Bondarenko, Prymak and Radchenko, Canad. Math. Bull. 65 (2022), doi:10.4153/S0008439521001016, arXiv:2011.06398v3, Theorem 1).

For Theorem 5, a Haar-random rotation of an explicit set of 21 directions (`data/D21_rows.txt`, integer rows with scale 100002) illuminates W with probability at least 3/5. The proof is on paper except two finite computations: a facet enumeration of the convex hull of the 21 rows, and upper bounds for the measure of the set of unit vectors that no row approaches within a given angle. Each computation is done by two separately written programs, in exact integer or rational arithmetic. Proposition 10 (also new) shows X(W) = 5 for bodies of constant width in ℝ⁵ with two reflection symmetries.

## What is checked how

- **Lean 4** (version 1): ten statements, including the reduction of Theorem 1 to two hypotheses (`hCov`, `hPosVol`) for any 12 unit vectors. Rebuilt for version 2 (Lean v4.33.1, 2790 jobs, 34 s); its theorems were also replayed through a current Lean kernel: all 73 theorems of the project exported and accepted by the Lean v4.37.0 kernel, also in paranoid mode, and by the independent checkers nanoda, con-ron and con-leche; the checker lean4lean could not load a library built with Lean v4.33.1. Theorem 5 and Proposition 10 are not formalised.
- **On paper:** that the explicit 12 lines satisfy the hypotheses (Theorem 3); Lemmas 6–8 and the proofs of Theorem 5 and Proposition 10.
- **By computation:** the numerical inequalities of Theorem 3 (C99 certifier, two Python programs; version 1) and Computational result 9 for Theorem 5 (two separate checks, version 2).

## Contents

- `paper/` — the paper (Markdown and PDF); `paper/figures/make_fig1.py` draws Figure 1 from the certified values.
- `data/L12_lines.txt` — the 12 lines of Theorem 1 (version 1). `data/D21_rows.txt` — the 21 integer rows of Theorem 5.
- `reproduce.sh` — runs `reproduce_v1.sh` (the version-1 script, unchanged) and then the three programs for Theorem 5.
- `cert/` — version-1 C99 certifier (64/128-bit integers, outward rounding, no floating point) and `test_mutations.sh` (six changed copies that must fail).
- `verify/independent_verifier.py`, `verify/second_verifier.py` — version-1 Python verifiers for Theorem 3 (the second needs `mpmath` and `numpy`).
- `verify/check21.py` + `verify/hole21.c` — first check of Computational result 9 (facets by integer minors; hole bounds by bisection of ten charts of S⁴).
- `verify/check21b.py` + `verify/hole21b.c` — second check, no shared code (facets from the exact rational normal n with n·r = 1; hole bounds by 16-way refinement with an exact area-element bound; exact cap-area formula).
- `verify/stress.py` — agreement of the two checks, base cases, a Monte Carlo sanity check and 12 mutations that must be refused.
- `lean/` — Lean `v4.33.1`, Mathlib `v4.33.1` (version 1, unchanged).
- `PRIOR_WORK_SEARCH_2026-12-24.md` — the dated prior-work search for version 2.
- `logs/` — runs from a fresh unpacking of this archive.

## How to run

```bash
bash reproduce.sh                      # everything except the second version-1 verifier
cd verify && python3 -B check21.py     # Theorem 5, first check (3.5 s)
python3 -B check21b.py                 # Theorem 5, second check (19 s)
python3 -B stress.py                   # stress file (51 s)
pip install mpmath numpy && python3 -B second_verifier.py   # version-1 second verifier
```

The programs need `python3` (standard library only, except `second_verifier.py`) and a C compiler (`cc`/`clang`); the Lean stages need `elan`/`lake` and download Mathlib if `lean/.lake/packages/mathlib` is missing. Times are for an Apple M5 Max (macOS, Apple clang 21, Python 3.15).

Expected results for Theorem 5: squared covering cutoff s_a = 0.378192181… > 189/500 from 156 supporting facet subsets in both checks; on the four bands the hole bounds are below 4/5 of the cap areas (largest ratio below 0.79 in the first check, 0.4914 in the second); 12/12 mutations refused. Every verifier refuses to run under `python3 -O`.

## Changes from version 1

Added Theorem 5, Lemmas 6–8, Computational result 9, Proposition 10, Tables 1–2, Figure 1, `data/D21_rows.txt`, the five new programs and the prior-work search of 24 December 2026; the title now says 21 in place of 24. `reproduce.sh` of version 1 is kept as `reproduce_v1.sh`; each version-1 Python verifier gained two lines that refuse `python3 -O`. Theorems 1–3, Computational result 4, the Lean project and the C99 certifier are unchanged.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
