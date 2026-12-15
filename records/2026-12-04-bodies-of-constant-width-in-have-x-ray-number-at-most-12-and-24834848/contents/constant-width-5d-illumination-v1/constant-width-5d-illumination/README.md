# Bodies of constant width in ℝ⁵ have X-ray number at most 12 and illumination number at most 24 (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 4 December 2026. doi:10.5281/zenodo.24834848. Preprint, not peer reviewed.

Every convex body W of constant width in ℝ⁵ has X-ray number X(W) ≤ 12 and illumination number I(W) ≤ 24, hence Hadwiger covering number c(W) ≤ 24 by Boltyanski's equivalence. The previous bounds were X(W) ≤ 15 and I(W) ≤ 30 (Bondarenko, Prymak and Radchenko, Canad. Math. Bull. 65 (2022), doi:10.4153/S0008439521001016, arXiv:2011.06398v3, Theorem 1). A set of rotations of positive Haar measure moves an explicit set of 12 lines (`data/L12_lines.txt`) to lines that X-ray W.

What is checked how (details in Section 4.1 of the paper):

- **Lean 4** proves ten statements, including the main theorem for any 12 unit vectors satisfying two hypotheses, `hCov` (a covering condition) and `hPosVol` (a volume inequality). The explicit 12 lines do not appear in Lean.
- **On paper:** that the explicit lines satisfy `hCov` and `hPosVol` (Theorem 3 of the paper), using the volume bound of Theorem 2.
- **By computation:** the numerical inequalities used in Theorem 3, checked by a C99 program in integer interval arithmetic and by two Python programs.

The main theorem is therefore not machine-checked as a whole.

## Contents

- `paper/` — the paper (Markdown and PDF).
- `data/L12_lines.txt` — the 12 lines. No certificate data is stored; every bound is recomputed.
- `reproduce.sh` — runs all checks below except the second Python verifier.
- `cert/certify_cw5_x12.c` — C99 certifier using only 64- and 128-bit integers, outward rounding, no floating point and no `libm`.
- `cert/test_mutations.sh` — scans for floating-point code and runs six changed copies of the certifier, each of which must fail.
- `verify/independent_verifier.py` — Python standard library only (`Fraction`, 40-digit `Decimal` with directed rounding); no code shared with the C program; three mutation tests.
- `verify/second_verifier.py` — written separately by an AI referee; needs `mpmath` and `numpy`. Its interval-arithmetic checks are exact bounds; its sampling and floating-point checks are numerical only. Only some printed messages were reworded for this archive; the computations are unchanged.
- `lean/` — Lean 4 `v4.33.1`, Mathlib `v4.33.1`. `ConstantWidth5dX12Challenge.lean` states the ten theorems (with `sorry`); `ConstantWidth5dX12Solution.lean` and `Solution/` prove them; `scripts/check_clean.py` scans the solution files for `sorry`, `admit`, `axiom`, `native_decide` and `set_option`.
- `logs/reproduce.log`, `logs/second_verifier.log` — runs from a fresh unpacking of this archive.

## How to run

```bash
bash reproduce.sh            # C99 certifier, mutations, stdlib Python verifier, Lean build and kernel check
pip install mpmath numpy     # only for the second verifier
cd verify && python3 -B second_verifier.py
```

`reproduce.sh` needs `clang`, `python3` and `elan`/`lake`. If `lean/.lake/packages/mathlib` is missing it runs `lake exe cache get`, which downloads Mathlib (several GB). The last stage checks that each of the ten statements has the same kernel type in the challenge and solution files and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; any failure stops the script with an error.

Expected results: the certifier prints s₀ ≥ 0.382673039 ≥ 38267/100000 > 3/8, a single-interval ratio at most 0.0873 and a worst ratio at most 0.0627 over 16 subintervals; 6/6 mutations rejected; the stdlib Python verifier gives s₀ ≥ 1911/5000, ratios at most 0.1218 and 0.0873, and 3/3 mutations rejected; Lean builds 2790 jobs and prints the axioms above for all ten statements. The second verifier gives s₀ ≥ 3823/10000, ratios at most 0.1133 and 0.0803, and 4/4 mutations rejected.

Runtimes on an Apple M5 Max (macOS, Apple clang 21.0.0, Python 3.9.6): `reproduce.sh` 44 s from a fresh unpacking, with Mathlib linked from a local build; the second verifier 4.3 s.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.

Text and code were produced with substantial help from AI systems; the author directed the work.
