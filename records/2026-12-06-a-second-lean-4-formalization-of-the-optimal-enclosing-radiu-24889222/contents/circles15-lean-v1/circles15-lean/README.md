# circles15-lean: a second Lean 4 formalization of the optimal radius for 15 equal circles in a circle

This is a formalization of a known result, not a new theorem. Pirl's 1969 packing of 15 unit circles in a circle of radius R15 = 1 + sqrt(6 + 2/sqrt5 + 4 sqrt(1 + 2/sqrt5)) ≈ 4.5214 was announced as proved optimal in October 2026 by `nor` (computer-assisted, exact arithmetic), and Lean 4 proofs with custom statements are in the GitHub repositories peleg773/circle-packing-lean and ziifave/unequal-circle-proof (by their own documentation they use `native_decide`; not checked by us). A Lean proof of the formal-conjectures statement itself, without `native_decide`, was merged on 2026-12-05 in the third-party registry lefttosolve2/open-math-agents (PR 176398). This package is a second proof of that statement. Its structure differs from what we know of the others (we did not read their proofs line by line): the finite case analysis is a certificate (1,815 canonical compositions, 23,200 leaves) checked by `decide` in the Lean kernel, and the same certificate is replayed by three exact checkers outside Lean (C99; SymPy/mpmath; a second Python/mpmath checker written without shared code). All three read the same certificate file.

## What is proved
`lean/Circles15/Main.lean` proves `SquarePacking.fifteen_circle_packing_in_circle_bound` and `SquarePacking.least_fifteen_circle_packing_in_circle`. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`. The definitions and statements are re-declared in `Defs.lean`, `UpperBound.lean` and `Main.lean`, copied from `FormalConjectures/Wikipedia/SquarePacking.lean` at formal-conjectures commit b1ab51f67039b7e5a8a2836ebc23b9bb90705369 (the match is checked textually by `verify/check_fc_match.py` and by elaborated `example`s in `lean/VerifyAxioms.lean`). The package does not import formal-conjectures, so its theorem is a different constant from the upstream one. Upstream's `.answer` is `sorry`; here it is the radius R15.

## Pins
Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the revision pinned by that formal-conjectures commit).

## Trust
Trusted: the Lean kernel, Mathlib, the copied definitions. The three checkers are outside the Lean trust chain; they corroborate the certificate from which the Lean shards are generated. Mutated certificates are rejected by the C99 checker (`verify/test_mutations.py`, 14 of 14) and by the second Python checker (6 of 6).

## Contents
- `lean/Circles15/` 25 Lean files (16 generated certificate shards), `lean/VerifyAxioms.lean`, `lean/emit_lean_shards.py`, `lean/build_all.sh`, `lean/run_lean.sh`.
- `certs/c15_proof.cert` certificate.
- `verify/` C99 checker (no libm), generator, SymPy/mpmath checker, statement-match check, mutation tests.
- `verify_independent/indep_c15_audit.py` second checker, no shared code.

## Replay
Needs elan with Lean v4.33.1 and a built formal-conjectures checkout at the pinned commit (Mathlib prebuilt); memory use was not measured (a comparable Lean proof of this statement needed about 11 GB).

    export FC_ROOT=/path/to/formal-conjectures
    bash lean/build_all.sh --clean
    cc -std=c99 -O3 -Wall -Wextra -Werror -Iverify -o certify verify/certify_c15.c && ./certify certs/c15_proof.cert
    python3 verify/cleanroom_verify.py certs/c15_proof.cert
    python3 verify_independent/indep_c15_audit.py certs/c15_proof.cert
    python3 lean/emit_lean_shards.py   # regenerate shards; diff against lean/Circles15/CertShard*.lean

## Licence
MIT (LICENSE), except the copied definitions, which stay under Apache-2.0 (NOTICE).
