import HKZ5.RealBridge

/-!
# Certified 5D HKZ-Reduced Basis Attaining Squared Orthogonality Defect `328125 / 32768`

This module instantiates the general bridge in `HKZ5.RealBridge` with the kernel-checked
5D witness `championWitness` (`r = (1, 4/5, 4/5, 3/5, 8/15)`, `μ_{i,j} = -1/2` for all `j < i`
except `μ_{4,3} = -1/3`) and proves:
- Full textbook HKZ-reducedness (`champion_isHKZReduced`),
- Exact squared basis norms `(1, 21/20, 5/4, 5/4, 5/4)` and product `525 / 256`,
- Exact squared GSO norms `(1, 4/5, 4/5, 3/5, 8/15)` and `det(Gram) = covolume² = 128 / 625`,
- Exact squared orthogonality defect `Δ(b) = 328125 / 32768 > 625 / 64 > 8`,
- Completely self-contained Mathlib-only headline theorem `exists_hkz_basis_5d_literal`.
-/

namespace HKZ5

open scoped RealInnerProductSpace
open Finset Submodule Module

/-- The explicit 5D HKZ-reduced basis in `EuclideanSpace ℝ (Fin 5)` for the exact witness
`r = (1, 4/5, 4/5, 3/5, 8/15)`, `μ_{i,j} = -1/2` (`j < i`, `(i,j) ≠ (4,3)`), `μ_{4,3} = -1/3`. -/
noncomputable def championBasis : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
  witnessBasis championWitness 15

private lemma champion_dR_pos : (0 : Int) < 15 := by decide

private lemma champion_dMu_pos : 0 < championWitness.dMu :=
  (checkHKZ_sound champion_checkHKZ_kernel).1

private lemma champion_R_pos : ∀ m : Fin 5, 0 < championWitness.R m :=
  (checkHKZ_sound champion_checkHKZ_kernel).2.1

/-- `championBasis` as an `ℝ`-basis of `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def championModuleBasis : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  witnessModuleBasis champion_dMu_pos champion_dR_pos champion_R_pos

/-- The `ℤ`-lattice `Λ = span ℤ {b₀, b₁, b₂, b₃, b₄}` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def championLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) :=
  Submodule.span ℤ (Set.range championModuleBasis)

/-! ### Exact Basis Norms Squared and GSO Norms Squared -/

private lemma champion_rReal_vals :
    rReal championWitness 15 0 = 1 ∧
    rReal championWitness 15 1 = 4 / 5 ∧
    rReal championWitness 15 2 = 4 / 5 ∧
    rReal championWitness 15 3 = 3 / 5 ∧
    rReal championWitness 15 4 = 8 / 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ) = 1; norm_num
  · change ((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ) = 4 / 5; norm_num
  · change ((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ) = 4 / 5; norm_num
  · change ((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ) = 3 / 5; norm_num
  · change ((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ) = 8 / 15; norm_num

private lemma champion_norm_sq_expand (i : Fin 5) :
    ‖championBasis i‖ ^ 2 =
      ∑ j : Fin 5, (muReal championWitness i j) ^ 2 * rReal championWitness 15 j := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [championBasis, witnessBasis_ofLp, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (rReal_nonneg champion_dR_pos champion_R_pos j)]

theorem champion_norm_sq_0 : ‖championBasis 0‖ ^ 2 = 1 := by
  rw [champion_norm_sq_expand, Fin.sum_univ_five]
  change (((6 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) = 1
  norm_num

theorem champion_norm_sq_1 : ‖championBasis 1‖ ^ 2 = 21 / 20 := by
  rw [champion_norm_sq_expand, Fin.sum_univ_five]
  change (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((6 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) = 21 / 20
  norm_num

theorem champion_norm_sq_2 : ‖championBasis 2‖ ^ 2 = 5 / 4 := by
  rw [champion_norm_sq_expand, Fin.sum_univ_five]
  change (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((6 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) = 5 / 4
  norm_num

theorem champion_norm_sq_3 : ‖championBasis 3‖ ^ 2 = 5 / 4 := by
  rw [champion_norm_sq_expand, Fin.sum_univ_five]
  change (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((6 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((0 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) = 5 / 4
  norm_num

theorem champion_norm_sq_4 : ‖championBasis 4‖ ^ 2 = 5 / 4 := by
  rw [champion_norm_sq_expand, Fin.sum_univ_five]
  change (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((15 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-3 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((12 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((-2 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((9 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) +
    (((6 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) ^ 2 * (((8 : ℤ) : ℝ) / ((15 : ℤ) : ℝ)) = 5 / 4
  norm_num

theorem champion_prod_norm_sq :
    ∏ i : Fin 5, ‖championBasis i‖ ^ 2 = 525 / 256 := by
  rw [Fin.prod_univ_five, champion_norm_sq_0, champion_norm_sq_1, champion_norm_sq_2,
    champion_norm_sq_3, champion_norm_sq_4]
  norm_num

theorem champion_gso_norm_sq (i : Fin 5) :
    ‖InnerProductSpace.gramSchmidt ℝ championBasis i‖ ^ 2 = rReal championWitness 15 i :=
  witnessBasis_gramSchmidt_norm_sq champion_dMu_pos champion_dR_pos champion_R_pos i

theorem champion_prod_gso_norm_sq :
    ∏ i : Fin 5, ‖InnerProductSpace.gramSchmidt ℝ championBasis i‖ ^ 2 = 128 / 625 := by
  rw [Fin.prod_univ_five]
  simp only [champion_gso_norm_sq]
  obtain ⟨h0, h1, h2, h3, h4⟩ := champion_rReal_vals
  rw [h0, h1, h2, h3, h4]
  norm_num

theorem champion_det_gram : (gramMatrix championBasis).det = 128 / 625 := by
  rw [championBasis, det_gramMatrix_eq_prod_gramSchmidt champion_dMu_pos champion_dR_pos
    champion_R_pos]
  exact champion_prod_gso_norm_sq

theorem champion_det_basis_sq : (basisMatrix championBasis).det ^ 2 = 128 / 625 := by
  rw [championBasis, det_basisMatrix_sq_eq_prod_gramSchmidt champion_dMu_pos champion_dR_pos
    champion_R_pos]
  exact champion_prod_gso_norm_sq

theorem champion_covolume_sq : (ZLattice.covolume championLattice) ^ 2 = 128 / 625 := by
  rw [championLattice, championModuleBasis,
    covolume_sq_eq_prod_gramSchmidt champion_dMu_pos champion_dR_pos champion_R_pos]
  exact champion_prod_gso_norm_sq

/-! ### Full Textbook HKZ-Reducedness and Exact Squared Orthogonality Defect -/

theorem champion_isHKZReduced : IsHKZReduced championBasis :=
  witnessBasis_isHKZReduced champion_dR_pos champion_checkHKZ_kernel

theorem champion_linearIndependent : LinearIndependent ℝ championBasis :=
  champion_isHKZReduced.linearIndependent

theorem champion_sizeReduced :
    ∀ i j : Fin 5, j < i →
      |inner ℝ (championBasis i) (InnerProductSpace.gramSchmidt ℝ championBasis j) /
        ‖InnerProductSpace.gramSchmidt ℝ championBasis j‖ ^ 2| ≤ 1 / 2 :=
  champion_isHKZReduced.sizeReduced

theorem champion_projectedSVP :
    ∀ (k : Fin 5) (x : Fin 5 → ℤ),
      projOrtho championBasis k (∑ i : Fin 5, (x i : ℝ) • championBasis i) ≠ 0 →
      ‖InnerProductSpace.gramSchmidt ℝ championBasis k‖ ^ 2 ≤
        ‖projOrtho championBasis k (∑ i : Fin 5, (x i : ℝ) • championBasis i)‖ ^ 2 :=
  champion_isHKZReduced.projectedSVP

theorem champion_projectedSVP_tail :
    ∀ (k : Fin 5) (x : Fin 5 → ℤ),
      (∃ i : Fin 5, k ≤ i ∧ x i ≠ 0) →
      ‖InnerProductSpace.gramSchmidt ℝ championBasis k‖ ^ 2 ≤
        ‖projOrtho championBasis k
          (∑ i : Fin 5, if k ≤ i then (x i : ℝ) • championBasis i else 0)‖ ^ 2 :=
  witnessBasis_projectedSVP_tail champion_dR_pos champion_checkHKZ_kernel

theorem champion_sqOrthogonalityDefect :
    sqOrthogonalityDefect championBasis = 328125 / 32768 := by
  unfold sqOrthogonalityDefect
  rw [champion_prod_norm_sq, champion_prod_gso_norm_sq]
  norm_num

theorem champion_sqOrthogonalityDefect_via_gram :
    (∏ i : Fin 5, ‖championBasis i‖ ^ 2) / (gramMatrix championBasis).det = 328125 / 32768 := by
  rw [champion_prod_norm_sq, champion_det_gram]
  norm_num

theorem champion_sqOrthogonalityDefect_via_covolume :
    (∏ i : Fin 5, ‖championBasis i‖ ^ 2) / (ZLattice.covolume championLattice) ^ 2 =
      328125 / 32768 := by
  rw [champion_prod_norm_sq, champion_covolume_sq]
  norm_num

theorem champion_beats_D5_star : sqOrthogonalityDefect championBasis > 625 / 64 := by
  rw [champion_sqOrthogonalityDefect]
  norm_num

theorem champion_beats_gamma5_pow5 : sqOrthogonalityDefect championBasis > 8 := by
  rw [champion_sqOrthogonalityDefect]
  norm_num

/-! ### Self-Contained Headline Theorems -/

/-- **Headline Theorem**: There exists a 5D HKZ-reduced basis in `EuclideanSpace ℝ (Fin 5)` with
exact squared orthogonality defect `328125 / 32768 > 625 / 64 > 8`. -/
theorem exists_hkz_reduced_fin5_defect_eq :
    ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5),
      IsHKZReduced b ∧
      sqOrthogonalityDefect b = 328125 / 32768 ∧
      (∏ i : Fin 5, ‖b i‖ ^ 2) / (gramMatrix b).det = 328125 / 32768 ∧
      sqOrthogonalityDefect b > 625 / 64 ∧
      sqOrthogonalityDefect b > 8 :=
  ⟨championBasis, champion_isHKZReduced, champion_sqOrthogonalityDefect,
    champion_sqOrthogonalityDefect_via_gram, champion_beats_D5_star, champion_beats_gamma5_pow5⟩

/-- **Literal Mathlib-only Headline Theorem**: Unfolds every custom definition (`IsHKZReduced`,
`projOrtho`, `gsoCoeff`, `sqOrthogonalityDefect`, `gramMatrix`) so that every symbol in the
theorem statement is pure Mathlib. -/
theorem exists_hkz_basis_5d_literal :
    ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5),
      LinearIndependent ℝ b ∧
      (∀ i j : Fin 5, j < i →
        |inner ℝ (b i) (InnerProductSpace.gramSchmidt ℝ b j) /
          ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2| ≤ 1 / 2) ∧
      (∀ (k : Fin 5) (x : Fin 5 → ℤ),
        (Submodule.span ℝ (b '' Set.Iio k))ᗮ.starProjection
          (∑ i : Fin 5, (x i : ℝ) • b i) ≠ 0 →
        ‖InnerProductSpace.gramSchmidt ℝ b k‖ ^ 2 ≤
          ‖(Submodule.span ℝ (b '' Set.Iio k))ᗮ.starProjection
            (∑ i : Fin 5, (x i : ℝ) • b i)‖ ^ 2) ∧
      (∏ i : Fin 5, ‖b i‖ ^ 2) /
          (∏ i : Fin 5, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) = 328125 / 32768 ∧
      (328125 / 32768 : ℝ) > 625 / 64 ∧
      (625 / 64 : ℝ) > 8 :=
  ⟨championBasis, champion_linearIndependent, champion_sizeReduced, champion_projectedSVP,
    champion_sqOrthogonalityDefect, by norm_num, by norm_num⟩

end HKZ5
