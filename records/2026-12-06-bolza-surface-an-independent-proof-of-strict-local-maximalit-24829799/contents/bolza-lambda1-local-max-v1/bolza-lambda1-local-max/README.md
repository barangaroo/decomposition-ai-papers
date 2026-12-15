# Bolza surface: an independent proof of strict local maximality of λ₁ on genus-2 Teichmüller space (computer-assisted)

Zenodo record 24829799. Preprint, not peer reviewed. Author: Aditya Reddy Pullagurla, Independent researcher, Sydney, Australia
(ORCID 0009-0005-2870-4637), 5 December 2026.
Start with `paper/bolza-lambda1-local-max.pdf`.

## What is claimed

There is a neighbourhood U of the Bolza surface X_0 in the Teichmüller space T_2 such that
`lambda_1(X) < lambda_1(X_0)` for every X in U other than X_0. The proof is computer-assisted.
Certified on the way: `lambda_1(X_0)` in `[3.83756822, 3.8402063]` with multiplicity 3, `lambda_2(X_0)` in
`[5.3507791, 5.3564236]` with multiplicity 4, first-order splitting constant `c_1` in `[1.99160371, 2.01000049]`,
second-order trace `alpha + beta/3 <= -0.10943825`.

Earlier work: local maximality was asserted numerically by Strohmaier–Uski (arXiv:1110.2150) and Strohmaier
(arXiv:1604.02722). **The earlier computer-assisted proof of this theorem is due to G. Speagle**, in the software
`bolzakit` (v0.3.1, 10 October 2026, MIT licence, https://github.com/speagleg/bolzakit); it is conditional on quoted
inputs and not peer reviewed. The proof here was found and written without using bolzakit and uses different methods
(quasimodes, a systole-only heat-trace bound, a conformal chart with Kato reduction; bolzakit uses finite elements with
Lehmann–Goerisch bounds, a trace-formula count and a trace-coordinate chart). The certificate and code here were written
independently. No priority is claimed. `m_1(X_0) = 3` was proved by Fortier Bourque–Petri (arXiv:2111.14699v4,
Thm 7.1). Global maximality is open.

## Contents

| Path | What it is |
|---|---|
| `paper/` | paper (Markdown source and PDF) |
| `data/bolza_certificates.json` | untrusted witness: candidate eigenvalues, polynomial coefficients, cutoffs (3.5 KB) |
| `verify/certify_bolza_core.c` | pure-integer interval certifier (`__int128`, fixed point 2^-56, outward rounding, no floating point, no libm) |
| `verify/verify_bolza_local_max.py` | driver: exact SymPy checks (Theorem 1), runs the C certifier, `mpmath.iv` cross-check of the quadratures, Theorems 2–5 in `mpmath.iv`, 9 mutation tests |
| `verify/reproduce.sh` | compiles the C file, scans it for floating point, runs the driver, prints SHA-256 sums |
| `verify/cleanroom_verify_bolza_algebra_and_geometry.py` | independently written exact/interval checks of the algebra, geometry and heat-trace bound |
| `verify/cleanroom_verify_bolza_intervals.py` | independently written high-precision (non-interval) cross-check of the 10 integrals and overlap bounds; it runs the author's C binary to get the enclosures it compares against |
| `verify/sanity_fem_sign_check.py` | floating-point finite-element check of the sign of alpha + beta/3 and the size of c_1 (sanity check, not part of the proof; needs numpy, scipy) |
| `verify/generate_certificates.py` | floating-point producer of the witness; not part of the proof |
| `logs/` | output of every verifier from a fresh unzip of this archive |

## How to verify

Needs clang and a Python with `sympy` and `mpmath` (tested: Apple clang 21.0.0, Python 3.12.13, SymPy 1.14.0,
mpmath 1.3.0); the sanity check also needs `numpy` and `scipy` (tested: 2.5.5, 1.18.1). Run in this order:

```
PY=python3 bash verify/reproduce.sh                              # ~276 s; ends with ALL 9/9 TARGETED MUTATION TESTS PASSED! and SHA-256 sums
python3 verify/cleanroom_verify_bolza_algebra_and_geometry.py    # ~69 s;  ALL CLEAN-ROOM ALGEBRAIC & GEOMETRIC CHECKS PASSED!
python3 verify/cleanroom_verify_bolza_intervals.py               # ~67 s;  ALL CLEAN-ROOM INTERVAL & GAUSS-LEGENDRE CHECKS PASSED!
python3 verify/sanity_fem_sign_check.py                          # ~33 s;  SANITY CHECK DONE (floating point, not part of the proof) ...
```

The third script uses the binary `verify/certify_bolza_core` built by `reproduce.sh`; run it after `reproduce.sh`
(if the binary is missing it compiles it with the same clang flags).

Times: Apple M5 Max, one thread, wall clock on a machine shared with other jobs (load average about 90); an earlier, less loaded run took 179 s, 27 s and 26 s for the first three. Every PASS line follows an assertion that can fail.

What the code does not check: the analytic framework written in the paper (Lemmas 2.1–2.4, the heat-kernel formula
cited from Grigor'yan–Noguchi, the Cauchy estimate, maximum principle, the perturbation formulas, the Teichmüller
chart and the Kato reduction). Both the main verifier and the second interval script use the same integrand formulas
for c_1 and T_1..T_3, so those formulas are checked only on paper (and non-rigorously by the sanity check). The second
script's integral check uses Gauss–Legendre quadrature without error bounds and compares against the C enclosures, so
the interval enclosures of the integrals rest on the author's certifier.

## Changes relative to the working copies

File locations (the witness moved to `data/`, script paths changed to match); `reproduce.sh` uses `$PY`; docstrings of
the two independent scripts corrected; the interval script builds the C binary if it is missing; the sanity check
`verify/sanity_fem_sign_check.py` was added in this version. All scripts were rerun afterwards from a fresh unzip (`logs/`).

## Licence

Text: CC BY 4.0. Code and data: MIT (see `LICENSE`). Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.
