# Real-rank-5 census and circulant non-uniqueness: verification archive

Companion to the preprint "Non-uniqueness of the circulant C_{2k} for every even n >= 8, and a census of {0,1} matrices of real rank 5 (computer-assisted)" (Zenodo, 2026-12-06; not peer reviewed). The paper PDF is distributed beside this archive.

Run every command from this directory (Python 3, `python-sat` for the SAT cross-checks; clang++ with C++20 for the enumerators).

```bash
python3 verify/tests/test_verifier_and_solvers.py     # calibration, zero-float audit, tamper tests
python3 proofs/verify_tournament_family.py            # Theorem 4
python3 proofs/verify_minima_and_table.py             # Proposition 14
clang++ -O3 -std=c++20 -pthread verify/cleanroom_enum.cpp -o verify/cleanroom_enum && ./verify/cleanroom_enum
clang++ -O3 -std=c++20 -pthread verify/cleanroom_no2sum.cpp -o verify/cleanroom_no2sum && ./verify/cleanroom_no2sum
python3 verify/audit_cleanroom.py
python3 verify/cross_verify_rank5.py                  # 7/43/661 bases, 3/16/213 maximal classes
python3 verify/cross_verify_ranks.py                  # (i, rank_B, rank_bin) of all classes, Theorems 7-8
python3 verify/cross_verify_higher_d.py               # d >= 6 witnesses, LP duals, families
python3 verify/verify_b6_b7_independent.py            # Theorem 9, Lemma 10, Theorem 11 dependencies
```

Lean 4 (Lean v4.33.1 with Mathlib; LP is a LEAN_PATH that contains a Mathlib build for that version, e.g. from `lake env printenv LEAN_PATH` in a Mathlib project):

```bash
LEAN_PATH="$LP:$PWD/verify/lean" lean -o verify/lean/TournamentAndBordering.olean verify/lean/TournamentAndBordering.lean
LEAN_PATH="$LP:$PWD/verify/lean" lean -o verify/lean/TwistedCyclicFamilies.olean verify/lean/TwistedCyclicFamilies.lean
```

The 17 exported theorems are listed with `#print axioms` at the end of the two files: `isolation_le_boolean_rank`, `isolation_le_binary_rank`, `tournamentMatrix_rank`, `tournamentMatrix_diag_isolation`, `not_equiv_C2k_of_ge_four`, `borderingMatrix_rank`, `borderingMatrix_isolation`, `borderingMatrix_not_equiv_tournament` (first file) and `iteratedTwisted_zero_one`, `iteratedTwisted_diag_isolation`, `iteratedTwisted_rank`, `mPlusMat_zero_one`, `mPlusMat_diag_isolation`, `mPlusMat_rank`, `mPlusPlusMat_zero_one`, `mPlusPlusMat_diag_isolation`, `mPlusPlusMat_rank` (second file).

Layout: `proofs/` (certificates and checks), `rank5/` and `ranks/` (catalog and rank solvers with results), `higher_d/` (d >= 6 searches and certificates), `verify/` (separately written verifiers, Lean files), `logs/` (replay logs of 2026-12-06).

Scope and limits are stated in section 11 of the paper. The `rank5/`, `ranks/` and `higher_d/` search programs are included as source; compiled binaries are omitted and can be rebuilt from the `.cpp` files. Scripts that wrote output used absolute paths on the author's machine; in this archive those paths were replaced by `.`, so run from the archive root.

License: code and data MIT; text CC BY 4.0.
