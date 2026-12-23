import TensorFit.RadicalRank

/-!
# The ordinary real rank, without arithmetic restrictions

After restriction in the first two modes, one slice is invertible.
This also bounds every exact output length over every subfield below.
-/

noncomputable section
namespace TensorFit
open Matrix MeasureTheory Four Lower

variable {N I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C : Matrix N I ℝ} (idx : I → N)

omit [Fintype I] [DecidableEq I] in
lemma trim_slice (A B C : Matrix N J ℝ) (k : N) :
    (target A B C k).submatrix idx idx = target (trim idx A) (trim idx B) C k := by
  ext i j
  rw [submatrix_apply, target_entry, target_entry]
  rfl

lemma slice_unit (k : N) (hA : IsUnit (trim idx A).det) (hB : IsUnit (trim idx B).det)
    (hC : ∀ i, C k i ≠ 0) : IsUnit ((target A B C k).submatrix idx idx) := by
  rw [trim_slice, target, isUnit_iff_isUnit_det]
  exact unit_mul (unit_mul hA (Witness.Regular.det hC)) (by rwa [det_transpose])

lemma terms_ge (k : N) (hA : IsUnit (trim idx A).det) (hB : IsUnit (trim idx B).det)
    (hC : ∀ i, C k i ≠ 0) (X Y Z : Matrix N J ℝ) (he : target A B C = target X Y Z) :
    Fintype.card I ≤ Fintype.card J := by
  have h := rank_of_isUnit _ (slice_unit idx k hA hB hC)
  rw [he, trim_slice, target] at h
  rw [← h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

variable {n r : ℕ}

theorem real_lower (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, ∀ k : ℕ, ∀ X Y Z : Matrix (Fin n) (Fin k) ℝ,
      Start.tensor w = target X Y Z → r ≤ k := by
  obtain ⟨S⟩ := exists_start hn
  have minors := (smoothed_ac base hv).ae_le (ae_all_iff.mpr (ae_trim S))
  have ht (j) : 0 < (standard hr).t j := by simp only [standard]; positivity
  filter_upwards [minors, S.regular _ ht base hv] with w h g k X Y Z he
  have hC : ∀ i, Start.factor w 2 S.g i ≠ 0 := g.2.2.hu
  simpa using terms_ge S.idx S.g (h 0) (h 1) hC X Y Z he

theorem real_rank (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, IsLeast (lengths ⊤ (Start.tensor w)) r := by
  filter_upwards [real_lower hr hn base hv] with w h
  refine ⟨⟨Start.factor w 0, Start.factor w 1, Start.factor w 2, ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact fun _ _ ↦ trivial
  · exact fun _ _ ↦ trivial
  · exact fun _ _ ↦ trivial
  rintro k ⟨X, Y, Z, _, _, _, he⟩
  exact h k X Y Z he

end TensorFit
