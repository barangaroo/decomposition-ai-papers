# Sixty-interval counterexample to Weak Tiling Problem 4.2 (Kolountzakis–Lev–Matolcsi)

Preprint, not peer reviewed. Contents:

- `paper/weak-tiling-problem-4-2.pdf` (and `.md` source): statement, construction, proofs, scope.
- `lean/`: Lean 4 (v4.33.1) + Mathlib (v4.33.1) project. `Challenge.lean` is the statement
  `WeakTiling.problem_4_2` (negated) copied from google-deepmind/formal-conjectures; `Solution/` proves it.
- `reproduce.sh`: exact rational checks of the weak-tiling identities (Python standard library),
  `lake build`, static cleanliness check, kernel statement/axiom check, SHA-256 check.
- `verify/`: audit scripts used by the author (`audit_stage2.py`: rational audit with mutation tests).

Run (needs Lean via elan; Mathlib v4.33.1 is fetched by `lake`, a cache download is advisable):

    bash ./reproduce.sh

Expected last line `=== ALL REPRODUCE CHECKS PASSED ===`. Every success line follows an assertion
or a failing-capable command; see the paper, section 5, for what is and is not checked.

Licence: CC BY 4.0. The Lean files import Mathlib (Apache 2.0). Prepared with substantial help from
AI assistants (Claude, Anthropic); the author directed the work.
