import ObsfN4.PepSoundness
import ObsfN4.ExteriorAnd1DGap
import ObsfN4.AlgebraicCerts

/-!
# X-55 (`ObsfN4`): Root Module & Standard-Axiom Audit

Verifies via `#print axioms` that every formal theorem in `ObsfN4` relies exclusively on
Lean 4's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with
`0 sorry` and `0 native_decide`.
-/

#print axioms ObsfN4.pep_rank1_upper_bound
#print axioms ObsfN4.quad_isOneSmoothConvex
#print axioms ObsfN4.asymHuber_isOneSmoothConvex
#print axioms ObsfN4.symHuber_rate_n4
#print axioms ObsfN4.exterior_4096_excluded
#print axioms ObsfN4.exists_theta4_real
#print axioms ObsfN4.obsf_n1_upper_bound
#print axioms ObsfN4.obsf_n2_upper_bound
#print axioms ObsfN4.obsf_n3_upper_bound
#print axioms ObsfN4.obsf_n4_twin_upper_bounds
#print axioms ObsfN4.obsf_n4_midpoint_barrier
#print axioms ObsfN4.exists_theta5_real
#print axioms ObsfN4.obsf_n5_upper_bound
