# Lean 4 Audit Logs for the Upstream Input (`OAI.Dynamics.TriangleBilliards`)

This archive does not contain a Lean 4 formalization of Theorem 1, Corollary 2, or Appendix A proved in this paper (all of which are unformalized proofs on paper). To document our independent local verification of the upstream triangle-billiards ($N = 3$, ergodicity only) Lean 4 engine in `github.com/openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache-2.0, 2026-12-12), this directory preserves:

- `check_billiards.lean`: standalone `#check` and `#print axioms` driver importing `OAI.Dynamics.TriangleBilliards.Main`.
- `axioms.log`: verbatim output of `lake env lean check_billiards.lean` under Lean `v4.34.1`, confirming that all six audited `OAI.TriangularBilliards.*` declarations (`bounded_invariant_spatial_constancy`, `bounded_invariant_rigidity`, `bounded_billiard_invariant_constant`, `irrational_triangle_invariant_set`, `irrational_triangle_billiard`, `irrational_triangle_nullMeasurable_set`) depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, or `native_decide` across all 39 modules (12,363 LOC).
- `leanchecker_billiards.log`: verbatim output of `lake env leanchecker OAI.Dynamics.TriangleBilliards.Main` (Lean `v4.34.1`, exit code `0`, `32.21 s` wall clock on Apple M5 Max).
