import T2DftDepth

/-!
# Axiom Audit for `T2DftDepth`

Prints the transitive axioms of every main theorem in `Theorem1Core`, `Theorem3Identities`,
and `Theorem4And5States`. Every theorem must depend exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms, zero
`Lean.ofReduceBool` (`native_decide`).
-/

-- Theorem 1 Core
#print axioms T2DftDepth.sherman_morrison_circulant
#print axioms T2DftDepth.det_QMat
#print axioms T2DftDepth.det_QMat_ne_zero_charZero
#print axioms T2DftDepth.det_QMat_ne_zero_charP
#print axioms T2DftDepth.det_bidiagSlice
#print axioms T2DftDepth.bidiagSlice_cancel_sum
#print axioms T2DftDepth.det_diagAMat
#print axioms T2DftDepth.arcPos_bounds_and_succ
#print axioms T2DftDepth.zetaQuotient_eq_QMat
#print axioms T2DftDepth.det_block_reduction_allN
#print axioms T2DftDepth.det_M2_exact
#print axioms T2DftDepth.det_M2_ne_zero
#print axioms T2DftDepth.det_M3_symbolic
#print axioms T2DftDepth.det_M3_at_123
#print axioms T2DftDepth.det_M3_at_123_ne_zero

-- Theorem 3 Core
#print axioms T2DftDepth.sum_cos_arith
#print axioms T2DftDepth.sum_abs_cos_le
#print axioms T2DftDepth.sum_abs_cos_attained
#print axioms T2DftDepth.N_mul_sin_pi_div_two_N_ge
#print axioms T2DftDepth.depth4_obstruction_pos
#print axioms T2DftDepth.depth4_obstruction_N3
#print axioms T2DftDepth.depth4_row_comparison
#print axioms T2DftDepth.doubly_stochastic_eq_diag_circulant
#print axioms T2DftDepth.circulant_modulus_rigidity_phase_elim
#print axioms T2DftDepth.circulant_modulus_rigidity_assembly
#print axioms T2DftDepth.circulant_orthogonality_param
#print axioms T2DftDepth.cube_root_ray_z2
#print axioms T2DftDepth.cube_root_ray_neg
#print axioms T2DftDepth.degenerate_straight_line_orth
#print axioms T2DftDepth.degenerate_y0_neg
#print axioms T2DftDepth.five_mask_fourier_assembly

-- Theorems 4 and 5 (Complete End-to-End Proofs)
#print axioms T2DftDepth.twoDft_fidelity_upper_bound
#print axioms T2DftDepth.twoDft_fidelity_attained
#print axioms T2DftDepth.twoDft_ceiling_eq_one_at_2
#print axioms T2DftDepth.twoDft_ceiling_le_eight_ninths
#print axioms T2DftDepth.twoDft_not_universal_ge_3
#print axioms T2DftDepth.threeDft_N3_discriminant
#print axioms T2DftDepth.threeDft_state_universal_N3
#print axioms T2DftDepth.threeDft_N4_inequality
#print axioms T2DftDepth.threeDft_state_universal_N4
