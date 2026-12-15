# Bring's curve is a strict local maximum of the first Laplace eigenvalue on genus-4 Teichmüller space (computer-assisted)

Version 2, 6 December 2026 (corrects version 1 of 4 December 2026). Preprint, not peer reviewed. Start with `paper/bring-curve-lambda1-local-max.pdf`.

## What is claimed

Let `X_4` be Bring's curve with its hyperbolic metric (area 12π) and `λ1` the first positive Laplace eigenvalue.
There is a neighbourhood `U` of `X_4` in the 18-dimensional Teichmüller space `T_4` with `λ1(X) < λ1(X_4)` for every
`X` in `U` other than `X_4` (paper, Theorem 6). Along the way: `λ1(X_4)` lies in `[1.91569978, 1.91809397]` with
multiplicity exactly 6; the next eigenvalue lies in `[2.78981785, 2.79351452]` with multiplicity exactly 5 (Theorem 2).
Previously `m1 >= 4` was proved (Fortier Bourque–Petri, arXiv:2302.02540v3, §9.2) and 6 and 5 were suggested
by Cook's finite-element computations (arXiv:2108.11825v1, Table E.1).
Along half of the tangent directions the decrease is at least linear (Theorem 4); along the other half the first-order
term vanishes and the decrease is shown at second order through the trace of the reduced matrix (Theorem 5).

Kinds of evidence: exact symbolic algebra (Theorem 1); outward-rounded interval arithmetic in Python (`mpmath.iv`)
and in an integer-only C program (Theorems 2–5); a paper argument for the final step (Kato perturbation theory,
Ahlfors chart, maximum principle, variational bound, two-case argument). Nothing is formalized in a proof
assistant. Global maximality is not claimed.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the paper (Markdown source and PDF) |
| `data/bring_certificates.json` | untrusted witness: candidate eigenvalues and polynomial coefficients (decimal strings) |
| `verify/certify_bring_core.c` | integer-only fixed-point interval certifier (C99, scale 2^56, outward rounding); version 2: corrected cell quadrature, widened representation matrices, `--dump-gens` |
| `verify/check_constants.py` | version 2: regression pins on the printed constants (step 4b) |
| `verify/certify_reps_bring.py`, `verify/rep_stability_bring.py` | new in version 2: stability certificate for the representation matrices (exact integer midpoint-radius arithmetic, scale 2^110) |
| `verify/verify_bring_local_max.py` | main verifier: Theorems 1–6, Python interval cross-check of 17 C integrals, 10 mutation tests; version 2: corrected quadrature, widened matrices |
| `verify/cleanroom/` | independent checks written separately: `part1.py` (algebra, geometry, heat trace) and `part2.cpp` + `driver.py` (separate integer-only C++17 interval certifier, same cell rule as the main certifier, scale 2^52, 8 threads, 6 mutation tests) |
| `verify/run_all.sh` | runs everything |
| `tools/generate_bring_certificates.py` | produced the witness; not part of the proof, not run by `run_all.sh` |
| `CHANGES_V2.md` | every numeric token of the paper replaced in version 2, with old and new value and source log line |
| `logs/` | `run_all.log`: replay of this archive from a fresh copy |

## How to verify

```
bash verify/run_all.sh            # or: PY=/path/to/python3 bash verify/run_all.sh
```

Needs `clang`, `clang++` (C++17, threads) and Python 3 with `sympy` and `mpmath` (not in the standard library; the version 2 replays used
Python 3.9.6, SymPy 1.14.0, mpmath 1.3.0, Apple clang 21.0.0; NumPy is optional in `rep_stability_bring.py` and was not installed). Expected last line:
`run_all.sh: all steps exited 0`. One replay from a fresh copy on an Apple M5 Max (run as `python -I`, other jobs running) took 301 s
for the whole script (author verifier with mutation tests 213 s, second checks 57 s and 27 s); earlier replays of slightly earlier states took 258 to 297 s.
Other machines and loads will differ.

## Changes from version 1

1. **Quadrature rule.** Version 1 computed each cell as the midpoint value plus `c20*int u^2 + c02*int w^2`. This omits the mixed
   Lagrange-remainder term `int c11(xi) u w`, which does not vanish because `xi` depends on `(u,w)`. Version 2 adds `+-sup|c11| hs^2 hv^2`
   per cell (per unit area `c11 * [-hs hv/4, +hs hv/4]`) in `certify_bring_core.c`, in the `mpmath.iv` cross-check in `verify_bring_local_max.py`
   and in `cleanroom_bring_v3_part2.cpp`. The version 1 quadrature was therefore not rigorous. All conclusions of version 1 still certify
   with slightly changed constants (the paper's version 2 paragraph lists them; `CHANGES_V2.md` in the record lists every replaced number).
2. **Representation-matrix stability certificate and widening.** The closed-form generator matrices of `4+` and `5+` are not proved to
   satisfy the group relations exactly. `verify/certify_reps_bring.py` (run as step 2b by `run_all.sh`) proves, in exact integer arithmetic,
   that an exact orthogonal representation lies within `1e-13` of them; the C certifier (`REP_WIDEN_UNITS` = 7206 units of 2^-56) and the Python
   verifier (`OMEGA_REP` = 1e-13) widen every base generator entry by that amount before deriving the other matrices. Python
   checks of the closed forms themselves run before the widening; the invariance, tracelessness, Schur and orthonormality checks on the widened
   objects use tolerance 1e-9 instead of 1e-22. The C certifier gained a `--dump-gens` mode used by the certificate. The paper (3.1) states the lemmas.
3. **Other differences** found by diffing the version 1 and version 2 programs: none besides items 1 and 2, the two new files, and the entry
   script (`verify/run_all.sh` has the new step 2b and lists the new files in the checksum step). The witness `data/bring_certificates.json`,
   `tools/generate_bring_certificates.py`, `verify/cleanroom/cleanroom_bring_v3_part1.py` and `cleanroom_bring_v3_driver.py` are byte-identical to version 1.
4. **Guards added after the version 2 referee.** `verify/check_constants.py` (step 4b) pins the printed slope, tau and lambda_1 values to the
   version 2 numbers; removing the cell-rule mixed term in the C certifier or in the C++ check fails the run there, but removal in the Python
   cross-check does not change the printed constants, so an assertion in `verify_bring_local_max.py` requires its mixed-term half-width to be at
   least hs*hv/4 (a mutation copy with the term removed fails at that assertion). `certify_reps_bring.py` (step 2b) asserts that the three
   hard-wired widening values (its own 1e-13, C `REP_WIDEN_UNITS`, Python `OMEGA_REP`) are all at least omega; this is the only guard of the widening.
   The pins are a regression check, not a proof of the rule. No mutation test of the 10 + 6 targets the cell rule or the widening, and there is
   no unit test integrating a function of known exact integral through the cell rule; the rule is verified by the derivation in the paper (Section 4).
5. **Independence.** The C++ program in `verify/cleanroom/` used the same per-cell rule as the main programs and was corrected in the same way,
   so the two certifiers are not independent on the quadrature rule. The independent checks use the closed-form matrices without widening.

## What the code does not check

The analytic theorems used in the paper (spectral theorem, heat-kernel formulas, mean-value property, maximum
principle, variational resolvent inequality, second-order perturbation formula, Ahlfors chart, Kato's reduction) are
proved or cited in the paper, not checked by code. Correctness of compiler and hardware is assumed.

## Licence

See `LICENSE` (text CC BY 4.0, code and data MIT). Text and code were produced with substantial help from AI systems;
the author directed the work.
