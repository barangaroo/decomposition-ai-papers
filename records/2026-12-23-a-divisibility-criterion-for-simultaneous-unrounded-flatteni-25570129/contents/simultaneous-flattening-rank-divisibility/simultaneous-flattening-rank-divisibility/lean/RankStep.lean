import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# An exact rank identity used in the mixed-radix construction

The two smaller matrices can be unrelated. On the last digit the two
matrices need only add to a unit and have ranks adding to the dimension.
-/

open Matrix
open scoped Kronecker

namespace SharedCuts

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

private theorem splitFactor (A : Matrix I I K) :
    ∃ (L : Matrix I (Fin A.rank) K) (R : Matrix (Fin A.rank) I K)
      (S : Matrix (Fin A.rank) I K) (T : Matrix I (Fin A.rank) K),
        L * R = A ∧ S * L = 1 ∧ R * T = 1 := by
  obtain ⟨V, U, e, hv, hu, h⟩ := A.exists_rank_normal_form
  let F := Fin (Fintype.card I - A.rank)
  let P := fromRows (1 : Matrix (Fin A.rank) (Fin A.rank) K) (0 : Matrix F (Fin A.rank) K)
  let Q := fromCols (1 : Matrix (Fin A.rank) (Fin A.rank) K) (0 : Matrix (Fin A.rank) F K)
  let X := P.submatrix e id
  let Y := Q.submatrix id e
  have hyx : Y * X = 1 := by
    unfold Y X
    rw [submatrix_mul_equiv]
    simp [Q, P, fromCols_mul_fromRows]
  have hxy : X * Y = V * A * U := by
    rw [h]
    have e1 := submatrix_mul P Q e id e Function.bijective_id
    unfold X Y
    rw [← e1]
    unfold P Q
    rw [fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hv' := (isUnit_iff_isUnit_det V).mp hv
  have hu' := (isUnit_iff_isUnit_det U).mp hu
  refine ⟨V⁻¹ * X, Y * U⁻¹, Y * V, U * X, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hxy, Matrix.mul_assoc (V * A),
      mul_nonsing_inv U hu', Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul V hv',
      Matrix.one_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, mul_nonsing_inv V hv', Matrix.one_mul, hyx]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹, nonsing_inv_mul U hu', Matrix.one_mul, hyx]

omit [DecidableEq I] in
private theorem rankFactor {D : Type} [Fintype D] [DecidableEq D]
    (L : Matrix I D K) (R S : Matrix D I K) (T : Matrix I D K)
    (hL : S * L = 1) (hR : R * T = 1) : (L * R).rank = Fintype.card D := by
  apply le_antisymm ((rank_mul_le_left L R).trans L.rank_le_card_width)
  have key : S * (L * R) * T = 1 := by
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul, hR]
  rw [← rank_one (R := K) (n := D), ← key]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Two complementary last-digit factors make the two ranks add with multiplicities. -/
theorem rankStep (A B : Matrix I I K) (M N : Matrix J J K)
    (hu : IsUnit (M + N)) (hr : M.rank + N.rank = Fintype.card J) :
    (A ⊗ₖ M + B ⊗ₖ N).rank = A.rank * M.rank + B.rank * N.rank := by
  obtain ⟨a, b, c, d, hab, hca, hbd⟩ := splitFactor A
  obtain ⟨e, f, g, h, hef, hge, hfh⟩ := splitFactor B
  obtain ⟨u, v, _, _, huv, _, _⟩ := splitFactor M
  obtain ⟨x, y, _, _, hxy, _, _⟩ := splitFactor N
  let W := (M + N)⁻¹
  have hw := (isUnit_iff_isUnit_det _).mp hu
  have equiv : J ≃ Fin M.rank ⊕ Fin N.rank := Fintype.equivOfCardEq (by simp [hr])
  have hblocks := (fromCols_mul_fromRows_eq_one_comm equiv u x (v * W) (y * W)).mp
    (by rw [fromCols_mul_fromRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc, huv, hxy,
      ← Matrix.add_mul, mul_nonsing_inv _ hw])
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at hblocks
  obtain ⟨h11, h12, h21, h22⟩ := hblocks
  have leftInv : fromRows (c ⊗ₖ (v * W)) (g ⊗ₖ (y * W)) * fromCols (a ⊗ₖ u) (e ⊗ₖ x) = 1 := by
    rw [fromRows_mul_fromCols]
    simp only [← mul_kronecker_mul, hca, hge, h11, h12, h21, h22, kronecker_zero,
      one_kronecker_one, fromBlocks_one]
  have rightInv : fromRows (b ⊗ₖ v) (f ⊗ₖ y) * fromCols (d ⊗ₖ (W * u)) (h ⊗ₖ (W * x)) = 1 := by
    rw [fromRows_mul_fromCols]
    simp only [← mul_kronecker_mul, ← Matrix.mul_assoc, hbd, hfh, h11, h12, h21, h22,
      kronecker_zero, one_kronecker_one, fromBlocks_one]
  have rr := rankFactor _ _ _ _ leftInv rightInv
  rw [fromCols_mul_fromRows, ← mul_kronecker_mul, ← mul_kronecker_mul, hab, hef, huv, hxy] at rr
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using rr

#print axioms rankStep

end SharedCuts
