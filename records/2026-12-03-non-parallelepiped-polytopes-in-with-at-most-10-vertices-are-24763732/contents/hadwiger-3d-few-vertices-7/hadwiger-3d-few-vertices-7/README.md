# Non-parallelepiped polytopes in R^3 with at most 10 vertices are illuminated by 7 directions (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai), 3 December 2026, v1.

## What this is
Theorem 1: if K = conv(V) in R^3 has nonempty interior, |V| <= 10, and K is not a parallelepiped,
then K is illuminated by 7 directions and covered by 7 smaller homothets rK + v_i with one ratio
0 < r < 1 (c(K) <= 7). The folklore bound c(P) <= #vertices makes |V| <= 7 trivial; the content is
|V| = 8, 9, 10. Also proved in Lean: c(K) <= 6 when a segment-free shadow boundary is planar (Levi's
four directions plus +-w). See paper/ for the proof, prior work, provenance and limits.

## Contents
- `paper/hadwiger-3d-few-vertices-7.{md,pdf}`: the note.
- `lean/`: Lean 4 v4.33.1 + Mathlib v4.33.1 project (source only; no .lake build directory).
  - `Hadwiger7Challenge.lean`: the four statements, Mathlib definitions only, proofs `sorry`.
  - `Hadwiger7Solution.lean`: the same four statements, proved; `Solution/Asym7/` is new for this record.
  - `Solution/Lassak/`: from the author's earlier record doi:10.5281/zenodo.24734558.
  - All other Lean files are the formalization of Aiger, Har-Peled, Zuzic (arXiv:2611.32334,
    ancillary file hadwiger_3d_lean.tar.gz), included byte-identical (incl. the c(K) <= 8 theorem).
  - `audit/Axioms.lean`, `audit/CompareModules.lean`: axiom check and challenge/solution type check.
- `verify/verify_asymmetric_7.py`: floating-point NumPy/SciPy checks on examples. Not part of the proof.
- `logs/`: logs of the runs on 3 December 2026 (Apple Silicon Mac, macOS).

## How to verify
Needs elan (Lean toolchain manager) and Python 3 with numpy, scipy.

    cd lean
    lake exe cache get                                  # downloads Mathlib oleans
    lake build Hadwiger7Challenge Hadwiger7Solution     # about 3 min on an Apple Silicon Mac
    lake env lean audit/Axioms.lean
    lake env lean audit/CompareModules.lean
    python3 scripts/check_clean.py Solution
    cd .. && python3 verify/verify_asymmetric_7.py      # about 2 s

Expected output:
- build: `Build completed successfully`; the only `sorry` warnings are the four in Hadwiger7Challenge.lean.
- Axioms.lean: 11 lines, each `... depends on axioms: [propext, Classical.choice, Quot.sound]`.
- CompareModules.lean: 4 lines, each `...: typesEqual=true solutionIsTheorem=true`.
- check_clean.py: `CLEAN: 37 files, 20144 total lines, 18569 non-comment lines.`
- verify_asymmetric_7.py: ends with `ALL AUDITS PASSED.`

## Limits
Polytopes with at most 10 vertices only; c(K) <= 7 for general non-parallelepiped bodies in R^3 is
open. The proof relies on arXiv:2611.32334, which has not been refereed. Statements of Section 6 of the
paper use project definitions and were not independently audited against the prose. Specialists have
not reviewed this note. Text and the new Lean code were produced with substantial help from AI
systems; the author directed the work.
