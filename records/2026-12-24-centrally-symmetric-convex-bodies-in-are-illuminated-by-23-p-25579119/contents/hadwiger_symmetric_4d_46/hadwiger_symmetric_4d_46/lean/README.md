# Lean 4 formalisation

Lean 4 v4.33.1 with Mathlib (tag v4.33.1, rev 0df444a360eaa60ab8c11dca51a86af692955474,
pinned in lake-manifest.json). Source only; no build directories.

## Statements

`Hadwiger4DChallenge.lean` imports only `Mathlib.Analysis.InnerProductSpace.PiL2`, defines
nothing, and states four theorems with proof `sorry`. `Hadwiger4DSolution.lean` proves the same
four statements. `scripts/audit.sh` checks that each statement has the same kernel type in both
files and prints the axioms.

1. `hadwiger_4d_origin_symmetric_covering`: K in EuclideanSpace R (Fin 4), IsCompact, Convex,
   nonempty interior, K = -K. Then there are r in (0,1) and v_1..v_23 with
   K contained in the union of (r K + v_i) and (r K - v_i).
2. `hadwiger_4d_centrally_symmetric_covering`: same hypotheses with an arbitrary centre c
   (c + x in K iff c - x in K); K is covered by 46 copies r K + v_i, one ratio r in (0,1).
3. `hadwiger_4d_opposite_pairs_illumination`: same hypotheses; there are nonzero d_1..d_23 such
   that every x in the frontier of K has some i and t > 0 with x + t d_i or x - t d_i in the
   interior of K. (This "exists t > 0" form is the standard notion of illumination for convex K.)
4. `quadratic_john_cone_bound_nd`: for n >= 3, a lemma about isotropic decompositions: unit
   vectors v_s and weights c_s > 0 with sum c_s = n and <x,y> = sum c_s <v_s,x><v_s,y> are
   taken as a hypothesis. It is not John's theorem. It gives the inequality of Lemma 3 of the
   paper (for n = 4).

Internal results (not part of the audited interface, statements not audited against the prose):
John's theorem for symmetric bodies (`Solution/JohnNd.lean`, `john_decomposition_symm_nd`),
alignment of a longest vector (`exists_john_aligned_max`), I_h folding (`Solution/Icosahedral.lean`,
`exists_ih_fold`), the spindle and its interior criterion (`Solution/Spindle.lean`), the box
certificate checker and its soundness (`Solution/BoxCert.lean`, `checkTree_sound`), and the
certificate tree (`Solution/CertData.lean`: 231 leaves, 51 over R in [1, 37/20] and 180 over
[37/20, 2]; `cert_lo_valid`, `cert_hi_valid` are closed by `decide`, no `native_decide`).

Docstrings that mention "the paper" refer to the lemma numbers of the paper in `paper/`.
Version 3 changed only docstrings (references to unpublished notes replaced by references to the
paper); every statement and proof is byte-identical to version 2.

## How to verify

    cd lean
    lake exe cache get          # optional: downloads Mathlib build files
    lake build Hadwiger4DChallenge Solution Hadwiger4DSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh

Expected: build succeeds (only `sorry` warnings, from the challenge file); check_clean prints
`CLEAN: 12 files, ...`; audit prints `MATCH:` for the four theorems, axioms
`[propext, Classical.choice, Quot.sound]` for them and `[propext]` for the two certificate lemmas.

Logs in `../logs/lean_*.log` and `../logs/axioms.log` come from a fresh unpack of this archive
on an Apple M5 Max (macOS 27.2.1). Mathlib build files were reused from an existing local build of
the same Mathlib revision, so the wall time in `lean_build.log` covers only this project's files. `lean_mutation_tests.log`
shows two mutations rejected: a weakened challenge statement (audit reports a mismatch) and a
corrupted certificate leaf (`decide` fails).

`scripts/check_clean.py` is a text scan for forbidden tokens (sorry outside the challenge file,
axiom, native_decide, set_option, #eval, ...); it is a sanity check, the kernel audit is the
authoritative check.
