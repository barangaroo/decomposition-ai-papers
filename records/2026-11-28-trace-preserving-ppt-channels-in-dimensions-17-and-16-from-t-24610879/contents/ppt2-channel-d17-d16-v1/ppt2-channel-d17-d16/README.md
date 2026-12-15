# Trace-preserving PPT channels in dimensions 17 and 16 from the dimension-ten pair of OpenAI, with squares that are not entanglement breaking if OpenAI's Theorem 1.2 holds

Paper, programs and logs for the note of the same name (A. R. Pullagurla, 2026).

## Background

An OpenAI preprint (27 September 2026, "Entanglement with zero distillable secret key in local
dimension ten") gives two PPT maps on M_10 whose composition is not entanglement breaking
(its Theorem 1.2), and from them a trace-preserving PPT channel on M_21 whose square is not
entanglement breaking (its Theorem 1.3). The two maps factor through M_6:
M_10 → M_6 → M_10.

## Results

- **Theorem 3 (dimension 17).** The channel completion of the OpenAI preprint, applied to the
  rectangular factors, gives a trace-preserving PPT channel on M_17 (17 = 10 + 6 + 1). With
  unnormalised integer embeddings its Choi matrix is rational.
- **Theorem 6 (dimension 16).** After a rescaling that makes both rectangular maps trace
  preserving, no flag is needed: a trace-preserving PPT channel on M_16 (16 = 10 + 6). Its
  entries are real algebraic, not rational.
- In both cases the square is not entanglement breaking **if** the matrix Z of the OpenAI
  preprint's Theorem 1.2 is not separable.
- **Theorem 8 (realignment).** For PPT maps F, G, the Choi matrix Ω = J(G∘F) satisfies
  ‖Ω^R‖_1 ≤ tr Ω. So the realignment criterion does not detect entanglement of Ω.

## What this paper does not show

- **That Z is not separable.** Theorems 3 and 6 are conditional on Theorem 1.2 of the OpenAI
  preprint. We did not verify that theorem and no program here checks it. The preprint has
  not, as far as we know, been refereed.
- **The channel on M_16 in exact form.** The programs check only that two integer matrices
  are positive definite; the rest of Theorem 6 is a written proof.
- **Any lower bound on the dimension.** The remark about searches below dimension 16 is
  floating-point only.
- **Priority.** The literature search was three web queries on 2026-11-28 (listed in the
  paper); they found no channel in dimension below 21 and no statement of Theorem 8. No
  priority is claimed for dimension 17 or 16 or for Theorem 8.
- **Independent verification.** V1 (Python) and V2 (a C++ port of V1) share one construction
  and are not independent checks. The definition-level script is a single implementation that
  shares only the integer input matrices with them. The note has not been refereed.

What is shown: complete positivity, PPT, trace preservation and the corner identity for the
M_17 channel (written proof, and exact computation by all three programs); the two positive
definite matrices for M_16 (exact computation); Theorem 8 (written proof only).

## Files

| Path | Contents |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `verify/check_from_definitions.py` | Definition-level check: builds every map from the paper's formulas (integers and fractions only). Imports nothing from V1/V2; shares the integer input matrices |
| `verify/verifier_v1_py.py` | Verifier V1 (Python, integers and fractions only); Suite 4 belongs to this note |
| `verify/verifier_v2_cpp.cpp` | Verifier V2: a C++20 port of V1 (own big-integer and rational types), not an independent check; Suite 4 belongs to this note |
| `verify/run_verify.sh` | One command that runs all three |
| `data/exact_certificates_f2.json` | Input file read by V1 and V2 for their Suites 2 and 3 (companion record); Suite 4 needs no data beyond the integer pencil in the programs |
| `logs/run_verify.log` | Log of our run on this archive |

Suites 1–3 (and the related tamper tests in Suite 5) of V1 and V2 belong to the companion
record on NPT bound entanglement, https://doi.org/10.5281/zenodo.24610109. They are left in so
that the programs are the files that were actually run. Suite 4 also recomputes a table of
modular reductions from the OpenAI preprint; that reproduces data used there and is not a
proof of its Theorem 1.2.

## How to verify

    ./verify/run_verify.sh

Needs `python3` (standard library only) and a C++20 compiler. Expected last line of output:

    == ALL CHECKS PASSED ==

Measured runtime: 64 seconds on an Apple M5 Max (18 cores, 128 GB; Python 3.9.6, Apple clang
21.0.0).

## AI disclosure

The constructions were found, and the programs and the paper were produced, with substantial
help from AI assistants, including Claude (Anthropic) and Gemini (Google). The claims rest on
the written proofs and the exact checks.

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
