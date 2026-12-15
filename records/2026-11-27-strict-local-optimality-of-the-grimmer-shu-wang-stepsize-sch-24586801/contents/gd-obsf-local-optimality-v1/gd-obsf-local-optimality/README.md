# Strict local optimality of the Grimmer–Shu–Wang stepsize schedules for gradient descent with 3, 4 and 5 steps

Verification files for the note of the same name (A. R. Pullagurla, 2026).

## Setting

Gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with N steps on convex functions with 1-Lipschitz gradient. For a stepsize schedule h, Φ_N(h) is the worst case of (f(x_N) − f(x_*)) / ‖x_0 − x_*‖². Grimmer, Shu and Wang (arXiv:2410.16249) constructed the OBS-F schedules and conjectured that they minimise Φ_N.

## What is proved, what is evidence, what is open

- **Theorem 1 (known rates, re-certified).** For the six schedules in the paper (N = 1, 2, 3, 5 and two schedules h_A, h_B for N = 4), Φ_N(h) equals the rate C_N of Grimmer–Shu–Wang. The rates are theirs. Here they are checked in exact arithmetic over number fields. The upper bounds are also proved in Lean 4.
- **Theorem 2 (new; computer-assisted).** For N = 3, for h_A and h_B (N = 4) and for N = 5, every schedule h ≠ h* with ‖h − h*‖_∞ ≤ ρ has Φ_N(h) > Φ_N(h*), where ρ = 1/256 for N = 3 and ρ = 1/512 for N = 4, 5. The proof uses 32 cone certificates (one per coordinate-sign cone), checked by the two programs, and the interpolation theorem of Taylor–Hendrickx–Glineur (cited). It is not checked in Lean. The worst-case functions used live in dimension N + 1.
- **Evidence only.** At N = 4, a first-order computation and a numerical search suggest that one-dimensional functions alone do not make h_A locally optimal. This is not proved. Two gaps: the slope is computed with a single multiplier vector while the one-dimensional multipliers are not unique; and the eight candidate families ("branches") are hard-coded in both programs, with no check that they contain every one-dimensional worst case. The line "Complete 8-branch K_4 classification" printed by the programs is too strong.
- **Open.** Global optimality, for every N. For N = 4 the certificate file `obsf_n4_compact_cover.json` excludes most of the nonnegative orthant by one-dimensional test functions; what is left is 2230 boxes of side 1/8 (total volume 1115/2048) around h_A and h_B, minus the two balls of Theorem 2.

## Files

| Path | Contents |
|---|---|
| `paper/` | LaTeX source and PDF |
| `data/obsf_exact_gram_certificates.json` | Dual certificates for the six schedules (Theorem 1) |
| `data/obsf_local_cone_collars.json` | The 32 cone certificates (Theorem 2) |
| `data/obsf_n4_1d_gap_and_barrier.json` | N = 4: one-dimensional computation (evidence) and the midpoint value |
| `data/obsf_n4_compact_cover.json` | N = 4: box cover of [0, 4096]^4 (partial information on global optimality) |
| `verify/verify_obsf_py.py` | Verifier 1. Python 3 standard library only, exact rationals |
| `verify/verify_obsf_cpp.cpp` | Verifier 2. C++20, own big integers and number fields, shares no code with verifier 1 |
| `verify/run_verify.sh` | Runs both verifiers, and the Lean step if Lean and Mathlib are available |
| `lean/` | Lean 4 sources (Lean 4.34.1, Mathlib revision pinned in `lake-manifest.json`) |
| `logs/run_verify.log` | Output of a run of `verify/run_verify.sh` |
| `logs/lean_build_and_axiom_audit.log` | Output of `lake build` and of the axiom audit |

All numbers in the JSON files are integers or [numerator, denominator] pairs. Elements of a number field Q[θ]/(P) are lists of such pairs (coefficients of 1, θ, θ², …).

## Running the checks

From the package folder:

```bash
bash verify/run_verify.sh
```

This needs `python3` and a C++20 compiler (`c++`, `clang++` or `g++`; set `CXX` to choose). It takes about two and a half minutes, almost all of it in the Python verifier. The last line should read

```
=== RESULT: V1 (Python) PASSED, V2 (C++) PASSED, Lean step: ... ===
```

The Lean step runs only if `lake` is installed and Mathlib is already fetched under `lean/.lake/packages`; otherwise it is skipped with a message. To run it:

```bash
cd lean && lake exe cache get && lake build && lake env lean --run audit_axioms.lean
```

(`lake exe cache get` downloads Mathlib, several GB.)

## Notes for readers of the code and logs

- "X-55" and "Palomar Gate-1" in file headers, schema names and log lines are internal project labels.
- The programs check more than the two theorems: also the one-dimensional computation at N = 4, the midpoint value and the box cover. Passing those checks does not turn the evidence into a theorem; see the paper, Sections 5 and 6.
- The two programs share no code, but they were written in the same project, read the same files and implement the same model. A modelling error common to both would not be caught by running them. The paper (Section 4) gives the mathematical argument for why a cone certificate implies the theorem.
- Lean proves the upper bounds only, in finite dimension, with "smooth convex" encoded as the interpolation (cocoercivity) inequality. Two module docstrings in `lean/ObsfN4/` mention theorems that do not exist (`pep_primal_witness_lower_bound`, `exterior_Q4_bound`); the audited theorems are the 21 listed in `lean/audit_axioms.lean`.

## Licence

Code is MIT-licensed. The paper, this README and the certificate data are CC BY 4.0. See `LICENSE`.

The certificates, programs, Lean development and paper draft were produced with substantial AI assistance.
