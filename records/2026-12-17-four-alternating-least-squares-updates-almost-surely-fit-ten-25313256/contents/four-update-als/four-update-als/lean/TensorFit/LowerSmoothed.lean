import TensorFit.Lower

/-!
# Almost-sure lower bound for exact output using field operations
-/

noncomputable section
namespace TensorFit.Lower
open Matrix MeasureTheory Symmetry

variable {N I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] (S : Start N I) {w : Draw N I} {K : Subfield ℝ}

/-- Restrict the rows to the selected r coordinates. -/
def trim (idx : I → N) (X : Matrix N J ℝ) : Matrix I J ℝ := X.submatrix idx id

omit [DecidableEq N] [Fintype N] [DecidableEq I] [Fintype I] in
lemma trim_entry (X Y Z : Matrix N J ℝ) (idx : I → N) (i j k : I) :
    target (trim idx X) (trim idx Y) (trim idx Z) k i j =
      target X Y Z (idx k) (idx i) (idx j) := by
  rw [target_entry, target_entry]
  rfl

lemma ae_trim (mode : Fin 3) :
    ∀ᵐ w : Draw N I, IsUnit (trim S.idx (Start.factor w mode)).det := by
  let z : Draw N I := fun (_, n, i) ↦ S.W n i
  have hz : (Start.factor z mode)ᵀ * S.W = 1 := S.gram
  have hu := (S.lines z mode).ae_unit (by simp [hz]) volume
  filter_upwards [hu] with w hw
  have hs : trim S.idx (Start.factor w mode) = ((Start.factor w mode)ᵀ * S.W)ᵀ := by
    ext i j
    rw [transpose_apply, S.selected]
    rfl
  rwa [hs, det_transpose]

omit [DecidableEq N] [Fintype N] in
lemma nonsingular (hw : AlgebraicIndependent K w)
    (hu : IsUnit (trim S.idx (Start.factor w 0)).det)
    (z : I → ℝ) (hn : z ≠ 0) (hz : ∀ i, z i ∈ generated K (Start.tensor w)) (i : I) :
    coeff (trim S.idx (Start.factor w 0)) z i ≠ 0 := by
  intro h
  have all (j : I) : coeff (trim S.idx (Start.factor w 0)) z j = 0 :=
    transfer hw S.idx z (fun l ↦ fixed hw (hz l)) i j h
  have hv : IsUnit (trim S.idx (Start.factor w 0))ᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose]
  apply hn
  apply mulVec_injective_of_isUnit hv
  rw [mulVec_zero]
  ext j
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
  rw [← all j, coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [DecidableEq N] [Fintype N] in
lemma count_entries (hw : AlgebraicIndependent K w) (hr : 0 < Fintype.card I)
    (h : ∀ d, IsUnit (trim S.idx (Start.factor w d)).det)
    (X Y Z : Matrix N J ℝ) (hX : ∀ i j, X i j ∈ generated K (Start.tensor w))
    (he : Start.tensor w = target X Y Z) : 2 * Fintype.card I - 1 ≤ Fintype.card J := by
  refine count (generated K (Start.tensor w)) _ _ _ (trim S.idx X) (trim S.idx Y) (trim S.idx Z)
    hr (h 1) (h 2) (nonsingular S hw (h 0)) (fun i j ↦ hX (S.idx i) j) ?_
  ext k i j
  rw [trim_entry, trim_entry]
  exact congrArg (fun T ↦ T (S.idx k) (S.idx i) (S.idx j)) he

include S in
/-- Every exact decomposition whose first factors are in the field of the tensor
and countably many fixed constants has at least 2r - 1 columns, almost surely. -/
theorem lower [Countable K] (hr : 0 < Fintype.card I) (base : Draw N I)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, ∀ k : ℕ, ∀ X Y Z : Matrix N (Fin k) ℝ,
      (∀ i j, X i j ∈ generated K (Start.tensor w)) →
      Start.tensor w = target X Y Z → 2 * Fintype.card I - 1 ≤ k := by
  have minors := (smoothed_ac base hv).ae_le (ae_all_iff.mpr (ae_trim S))
  filter_upwards [minors, ae_algebraicIndependent K base hv] with w hm hw k X Y Z hX he
  simpa only [Fintype.card_fin] using count_entries S hw hr hm X Y Z hX he

end TensorFit.Lower
