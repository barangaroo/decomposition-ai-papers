import TensorFit.Symmetry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A lower bound on the number of exact rational output terms

Restrict to r rows per mode. A covector over the coefficient field can
annihilate any r - 1 proposed first columns. If every nonzero covector over
that field gives a nonsingular contraction, at least r further terms remain.
-/

noncomputable section
namespace TensorFit.Lower
open Matrix Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Coefficients of a contraction in the first mode. -/
def coeff (X : Matrix I J ℝ) (z : I → ℝ) (j : J) := ∑ i, z i * X i j

omit [DecidableEq I] [DecidableEq J] in
lemma annihilator (K : Subfield ℝ) (X : Matrix I J ℝ) (hX : ∀ i j, X i j ∈ K)
    (s : Finset J) (hs : #s < Fintype.card I) :
    ∃ z : I → ℝ, z ≠ 0 ∧ (∀ i, z i ∈ K) ∧ ∀ j ∈ s, coeff X z j = 0 := by
  let U : Matrix s I K := of fun j i ↦ ⟨X i j, hX i j⟩
  have hdim : Module.finrank K (s → K) < Module.finrank K (I → K) := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hs
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := U.mulVecLin) hdim)
  refine ⟨fun i ↦ z i, ?_, fun i ↦ (z i).property, ?_⟩
  · intro he
    apply hn
    ext i
    exact congrFun he i
  intro j hj
  have h := congrFun (LinearMap.mem_ker.mp hz) ⟨j, hj⟩
  have he := congrArg K.subtype h
  simp only [mulVecLin_apply, mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply,
    map_zero, U, of_apply] at he
  unfold coeff
  rw [← he]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

omit [DecidableEq I] in
lemma contraction_entry (X Y Z : Matrix I J ℝ) (z : I → ℝ) (a b : I) :
    (Y * diagonal (coeff X z) * Zᵀ) a b = ∑ i, z i * target X Y Z b i a := by
  rw [mul_apply]
  simp only [target_entry, mul_diagonal, transpose_apply, coeff]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq I] in
lemma small_rank (Y Z : Matrix I J ℝ) {v : J → ℝ} (s : Finset J)
    (hs : ∀ j ∈ s, v j = 0) :
    (Y * diagonal v * Zᵀ).rank ≤ Fintype.card J - #s := by
  refine le_trans (rank_mul_le_left _ _) (le_trans (rank_mul_le_right _ _) ?_)
  classical
  rw [rank_diagonal, ← card_compl, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun j : {j // v j ≠ 0} ↦ (⟨j.val, mem_compl.mpr fun hj ↦ j.property (hs _ hj)⟩ : ↥sᶜ))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun a : ↥sᶜ ↦ a.val) h))

/-- The contraction bound needs the coefficient restriction only in the first mode. -/
theorem count (K : Subfield ℝ) (A B C : Matrix I I ℝ) (X Y Z : Matrix I J ℝ)
    (hr : 0 < Fintype.card I)
    (hB : IsUnit B.det) (hC : IsUnit C.det)
    (hA : ∀ z, z ≠ 0 → (∀ i, z i ∈ K) → ∀ i, coeff A z i ≠ 0)
    (hX : ∀ i j, X i j ∈ K) (he : target A B C = target X Y Z) :
    2 * Fintype.card I - 1 ≤ Fintype.card J := by
  let b := min (Fintype.card I - 1) (Fintype.card J)
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := b)
    (by rw [card_univ]; exact min_le_right _ _)
  have hlt : #s < Fintype.card I := by unfold b at hs; omega
  obtain ⟨z, hn, hz, zero⟩ := annihilator K X hX s hlt
  have eq : B * diagonal (coeff A z) * Cᵀ = Y * diagonal (coeff X z) * Zᵀ := by
    ext i k
    rw [contraction_entry, contraction_entry, he]
  have unit : IsUnit (B * diagonal (coeff A z) * Cᵀ) := by
    rw [isUnit_iff_isUnit_det]
    exact unit_mul (unit_mul hB (Witness.Regular.det (hA z hn hz))) (by rwa [det_transpose])
  have h := small_rank Y Z s zero
  rw [← eq, rank_of_isUnit _ unit] at h
  unfold b at hs
  omega

end TensorFit.Lower
