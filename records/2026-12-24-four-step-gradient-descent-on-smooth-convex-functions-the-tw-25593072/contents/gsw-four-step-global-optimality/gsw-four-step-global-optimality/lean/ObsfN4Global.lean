import ObsfN4Global.PepSoundness
import ObsfN4Global.AlgebraicN4
import ObsfN4Global.TheoremB1D
import ObsfN4Global.TheoremBCerts
import ObsfN4Global.TheoremASoundness

/-!
# Root Verification & Axiom Audit for 4-Step OBS-F Global Minimax & 1D Separation

Audits EVERY main theorem across both Theorem A (Global Minimax Optimality of `N = 4` OBS-F)
and Theorem B (Unconditional 1D-vs-5D Minimax Separation at `N = 4`).
Every `#print axioms` output must contain ONLY standard Lean axioms:
`[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`).
-/

#print axioms ObsfN4Global.pep_rank1_upper_bound
#print axioms ObsfN4Global.exists_theta4_real
#print axioms ObsfN4Global.obsf_n4_twin_upper_bounds
#print axioms ObsfN4Global.U1D_lt_C4
#print axioms ObsfN4Global.C4_lt_qStar
#print axioms ObsfN4Global.exterior_4096_excluded
#print axioms ObsfN4Global.theorem_b_1d_separation
#print axioms ObsfN4Global.rank5_box_cert_sound
#print axioms ObsfN4Global.bernstein_cone_cert_sound
#print axioms ObsfN4Global.collar_covered_by_8_faces
#print axioms ObsfN4Global.lift_1d_witness_to_d
#print axioms ObsfN4Global.theorem_a_global_optimality_assembly
