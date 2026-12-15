# Upper bounds on the first Laplace eigenvalue of closed hyperbolic 3-manifolds and 3-orbifolds, and bounds in terms of the first Betti number

DOI: 10.5281/zenodo.24829795. Preprint, not peer reviewed. Author: Aditya Reddy Pullagurla (decomposition.ai), 4 December 2026.
Start with `paper/hyperbolic-3d-spectral-bounds.pdf`.

## What is claimed

`lambda_1` is the first positive eigenvalue of the Laplacian on functions; M is closed and oriented.

| | Statement | Status | Earlier bound (Bonifacio–Mazáč–Pal, arXiv:2308.11174v1) |
|---|---|---|---|
| A | hyperbolic 3-manifolds: `lambda_1 < 5874/125 = 46.992` | computer-assisted | `193785/4096 = 47.3108...` (Thm 1.2) |
| B | hyperbolic 3-orbifolds: `lambda_1 < 1626/5 = 325.2` | computer-assisted | `400` (Thm 7.3) |
| C | (elementary; may be known) `lambda_1 <= 2 K_p b_p / (b_p - C(n,p))` under `R_p >= -K_p`, `b_p > C(n,p)`; hyperbolic 3-orbifolds: `lambda_1 <= 4 b_1/(b_1 - 3)` for `b_1 >= 4` | proved by hand | — |
| D | hyperbolic 3-orbifolds with `b_1 >= b`: `lambda_1 < 18.816, 14.942, 12.489, 9.854, 7.990, 6.959, 6.305, 5.547` for `b = 2,...,8, 10`; hence `lambda_1 < 4 b_1/(b_1 - 3)` for all `b_1 >= 4` | computer-assisted | `31.569` for `b_1 >= 1` (Thm 1.1) |
| E | exact `O_h` structure of the second-order perturbation of `lambda_1` at the Bolza surface | exact computation | — |

Section 5 of the paper reports floating-point numerical observations at the Bolza surface (scripts in `numerics/`). They are not proofs and were not rerun for this archive.

A and B apply the trace-formula criterion of Bonifacio–Mazáč–Pal (Prop. 7.2) with other Gaussian widths and a patched volume range; D applies their spectral identities (Thm 4.12) to several harmonic 1-forms. These cited results, and the minimum-volume theorems, are inputs and are not checked by the code.

## Contents

| Path | What it is |
|---|---|
| `paper/` | paper (Markdown source and PDF) |
| `data/certs_stf3d/` | rational certificates for A (7 volume patches) and B (6 patches) |
| `data/certs_3d_b1/` | rational certificates for D (`b = 2,...,8,10`, cutoff N = 4) |
| `verify/verify_all_theorems.py` (+ `verify_stf_3d_theorems.py`, `verify_3d_b1_theorems.py`, `verify_analytic_b1_closed_form.py`) | author's verifier: A, B, identity (3.2), D, 23 mutation tests; standard library only |
| `verify/cleanroom_verify_stf.py` | independently written verifier for A and B; standard library only |
| `verify/cleanroom_verify_b1_and_c1.py` | independently written verifier for identity (3.2), D and the linear-algebra inputs of C; standard library only |
| `verify/rep_theory_bolza.py`, `verify/cleanroom_verify_bolza_oh.py` | two exact checks of E; need SymPy |
| `numerics/` | floating-point MPS scripts behind Section 5 (need NumPy, SciPy); not part of any proof |
| `logs/` | output of every verifier from a fresh unzip of this archive |

## How to verify

```
python3 verify/verify_all_theorems.py          # ~23-60 s; last line: ALL 11 EXACT-RATIONAL CHECKS + MUTATION TESTS PASSED (...)
python3 verify/cleanroom_verify_stf.py         # ~115-135 s; last line: ALL CLEAN-ROOM STF CHECKS PASSED (...)
python3 verify/cleanroom_verify_b1_and_c1.py   # ~9 s;   last line: ALL CLEAN-ROOM C1/C2/D CHECKS PASSED (...)
python3 verify/rep_theory_bolza.py             # <1 s, needs sympy
python3 verify/cleanroom_verify_bolza_oh.py    # ~3 s, needs sympy
```

Times are from one run on an Apple M5 Max, one thread, Python 3.12.13, SymPy 1.14.0; they depend on the machine and load (replays took up to 2.5 times as long on the first script). The first three scripts need only the Python standard library. `rep_theory_bolza.py` and `cleanroom_verify_bolza_oh.py` need SymPy (`pip install sympy`, tested with 1.14.0); they fail with ImportError under a Python without it. All arithmetic in the checks is exact (Python `fractions`, integers, SymPy over Q(i, sqrt 2)); positivity on half-lines is certified by Sturm sequences. Every PASS line follows an `assert`.

## Changes relative to the working copies

File locations (certificates moved to `data/`, script paths changed to match); one output line of `verify_all_theorems.py` reworded; two comments in `numerics/` reworded; and, after the independent referee, `verify_stf_3d_theorems.py` / `verify_all_theorems.py` now also assert that each certificate's `V_min` and `lambda_*` equal the constants stated in the paper. All verifiers were rerun after these changes (`logs/`).

## Licence

Text: CC BY 4.0. Code and data: MIT (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
