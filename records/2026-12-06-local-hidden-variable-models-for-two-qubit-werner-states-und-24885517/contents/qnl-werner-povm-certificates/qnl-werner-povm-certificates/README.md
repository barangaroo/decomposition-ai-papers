# Certificates for local hidden-variable models of two-qubit Werner states under POVMs, K_G(3), and GHZ3 vs W3

Preprint, not peer reviewed. Paper: `paper/paper.md` (PDF published alongside this archive).

Contents
- `paper/paper.md` manuscript source
- `lean/QuantumNonlocalityProofs.lean` eight structural lemmas, Lean 4.36, no Mathlib, no `sorry`
- `verifiers/` exact C99 Z[phi] orbit cover, 200-bit flint.arb verifiers, independent mpmath/Fraction verifier, `run_all_verifications.sh`
- `witnesses/` the five `.npz` witness bundles
- `logs/run_all_verifications.log` reference run

Run (from this folder): `PYTHON=/path/to/python LEAN=/path/to/lean bash verifiers/run_all_verifications.sh`
Requires: a C99 compiler, Lean 4.36, Python 3 with numpy, python-flint (arb), mpmath, scipy. About 90 s on an Apple M-series laptop.

Licence: paper CC BY 4.0; code MIT.
