import TensorFit.Pencil

/-!
# The two alternating frame updates

The active columns live in the two component spaces. In their respective
bases a square support solves the equation X Yᵀ = D. The analysis below
tracks which column is preserved when the updates use the same target.
-/

noncomputable section

namespace TensorFit

open Matrix

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- A weighted group of columns in a basic solution. -/
def frame (D : Matrix I I K) (c : K) (Y : Matrix I I K) : Matrix I I K :=
  c • (D * Yᵀ⁻¹)

lemma frame_fit (D : Matrix I I K) (c : K) {Y : Matrix I I K} (h : IsUnit Y.det) :
    frame D c Y * Yᵀ = c • D := by
  unfold frame
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rwa [det_transpose]),
    Matrix.mul_one]

lemma restore_frame {D A : Matrix I I K} {c b s : K}
    (ha : IsUnit A.det) (hf : IsUnit (frame Dᵀ c A).det) (hs : b = s * c) :
    frame D b (frame Dᵀ c A) = s • A := by
  have h : A * (frame Dᵀ c A)ᵀ = c • D := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul] using
      congrArg Matrix.transpose (frame_fit Dᵀ c ha)
  calc
    frame D b (frame Dᵀ c A) = (b • D) * (frame Dᵀ c A)ᵀ⁻¹ :=
      (Matrix.smul_mul ..).symm
    _ = (s • (A * (frame Dᵀ c A)ᵀ)) * (frame Dᵀ c A)ᵀ⁻¹ := by rw [h, smul_smul, hs]
    _ = s • A := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rwa [det_transpose]),
        Matrix.mul_one]

/-- Delete the column which belongs to the mark instead of its group. -/
def omitColumn (M : Matrix I I K) (e : I) : Matrix I I K := M.updateCol e 0

/-- The basic solution on the support with the mark in position e. -/
def swapped (H Y : Matrix I I K) (e : I) (v : I → K) : Matrix I I K :=
  H * (Y.updateCol e v)ᵀ⁻¹

/-- A column of an inverse transpose annihilates all the other columns of Y,
even when the column at index e has been replaced. -/
lemma replaced_dual (Y : Matrix I I K) (e : I) (v : I → K)
    (he : IsUnit (Y.updateCol e v).det) :
    ∃ c : K, Yᵀ *ᵥ ((Y.updateCol e v)ᵀ⁻¹.col e) = c • Pi.single e 1 := by
  let u := (Y.updateCol e v)ᵀ⁻¹.col e
  have hid : (Y.updateCol e v)ᵀ *ᵥ u = Pi.single e 1 := by
    unfold u
    rw [← mulVec_single_one, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (by rwa [det_transpose]), one_mulVec]
  refine ⟨(Yᵀ *ᵥ u) e, ?_⟩
  ext i
  by_cases hi : i = e
  · subst i
    simp [u]
  have h := congrFun hid i
  simpa only [mulVec, dotProduct, transpose_apply, updateCol_ne hi, Pi.single_apply,
    ite_eq_right hi, Pi.smul_apply, smul_eq_mul, mul_zero, u] using h

/-- The mark equation follows from a weighted fit and a column replacement. -/
theorem extract_from_frames {G H A Y : Matrix I I K} {x v : I → K} {e : I} {t b c : K}
    (hfit : H - t • G = b • (A * Yᵀ)) (he : IsUnit (Y.updateCol e v).det)
    (hx : x = c • (swapped H Y e v).col e) (hn : x ≠ 0) :
    Extract G H (A.col e) t x := by
  obtain ⟨s, hs⟩ := replaced_dual Y e v he
  refine ⟨hn, (Y.updateCol e v)ᵀ⁻¹.col e, b * s, c, ?_, ?_⟩
  · rw [hfit, smul_mulVec, ← mulVec_mulVec, hs, mulVec_smul, mulVec_single_one, smul_smul]
  · simp only [hx, swapped, ← mulVec_single_one, mulVec_mulVec]

end TensorFit
