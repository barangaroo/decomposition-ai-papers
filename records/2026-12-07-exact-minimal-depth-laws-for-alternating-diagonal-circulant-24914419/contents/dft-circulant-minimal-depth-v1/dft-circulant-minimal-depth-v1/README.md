# Exact Minimal-Depth Laws for Alternating Diagonal–Circulant and Diagonal–DFT Matrix Factorizations

Preprint and verification package accompanying `paper.pdf` (2026-12-07; preprint, not peer reviewed).

## Contents

- `paper.md`, `paper.pdf`: Full preprint proving Theorems 1–5.
- `verify/verify_t2_sympy.py`: Independent exact rational, symbolic, and cyclotomic verifier (Python 3.9+ and SymPy 1.14.0), including five built-in tamper checks.
- `verify/verify_t2_stdlib.py`: Zero-dependency pure Python standard-library verifier (`fractions`, `cmath`, `math`, `random`), including five built-in tamper checks.
- `lean/`: Source-only Lean 4 formalization (`leanprover/lean4:v4.34.1`, Mathlib4 commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, 2,347 lines across `T2DftDepth.lean`, `T2DftDepth/Theorem1Core.lean`, `T2DftDepth/Theorem3Identities.lean`, `T2DftDepth/Theorem4And5States.lean`, and `AuditAxioms.lean`).
- `logs/`: Fresh verification logs (`verify_t2_sympy.log`, `verify_t2_stdlib.log`, `lean_build.log`, `lean_axioms.log`, `claim_check.log`, `cite_check.log`).
- `SELF_CHECK.md`: Pre-release checklist recording prior-art checks, review-item justifications, and applied revisions.

## How to Verify

### 1. Python Verifiers

Run from the root of this release directory (tested on Apple M5 Max, macOS Darwin 27.2.0):

```bash
python3 verify/verify_t2_sympy.py      # expected: exit 0 (~13 s)
python3.12 verify/verify_t2_stdlib.py  # expected: exit 0 (~1.5 s)
```

Expected final lines:
- `ALL 6 SYMPY EXACT VERIFICATION SUITES + 5 ADVERSARIAL TAMPER CHECKS COMPLETED`
- `ALL 6 PURE-STDLIB VERIFICATION SUITES + 5 ADVERSARIAL TAMPER CHECKS COMPLETED`

### 2. Lean 4 Formalization and Axiom Check

```bash
cd lean
lake exe cache get
lake build T2DftDepth
lake env lean AuditAxioms.lean
grep -rnE '\b(sorry|axiom|native_decide|admit)\b' T2DftDepth.lean T2DftDepth/
```

Expected results:
- `lake build T2DftDepth`: exit 0, 0 errors, 0 warnings (`~14 s` incremental once prebuilt Mathlib4 oleans are fetched via `lake exe cache get` or supplied in `.lake/packages`).
- `lake env lean AuditAxioms.lean`: exit 0; all 40 audited theorems depend solely on `[propext, Classical.choice, Quot.sound]` (`five_mask_fourier_assembly` depends on `[propext]` alone).
- Source scan: 0 matches.

## AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
