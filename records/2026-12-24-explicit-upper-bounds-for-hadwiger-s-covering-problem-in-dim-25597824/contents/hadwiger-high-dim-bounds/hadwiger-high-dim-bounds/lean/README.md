# Lean 4 formalization

Lean v4.33.1 with Mathlib v4.33.1 (see `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`). Source only; no build directories.

- `HighDimHadwigerChallenge.lean`: the 29 audited statements (Theorems 1, 2', 3', Corollaries 2A, 3A, and the 24 explicit bounds). Imports only standard Mathlib modules, defines nothing, every proof is `sorry`.
- `HighDimHadwigerSolution.lean`: the same 29 statements with proofs, using `Solution/`.
- `Solution/Basic.lean`, `Theorem1.lean`, `Theorem2.lean`, `Theorem3.lean`, `Certify.lean`: the proofs. `Certify.lean` contains the natural-number checkers and their soundness theorems (`thm3CertCheck_sound`, line 244; `thm2CertCheck_sound`, line 773).
- `scripts/check_clean.py`, `scripts/audit.sh`, `scripts/mutation.sh`: see Section 6 of the paper.

Docstrings mention `PROOF.md`: this was an earlier draft of the paper and is not included; the paper in `../paper/` replaces it. The theorem numbering of the docstrings agrees with the paper (Lemma numbers inside `Solution/` follow the earlier draft and may differ).

Build and check (from this folder):

    lake exe cache get
    lake build HighDimHadwigerChallenge Solution HighDimHadwigerSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh
    bash scripts/mutation.sh
