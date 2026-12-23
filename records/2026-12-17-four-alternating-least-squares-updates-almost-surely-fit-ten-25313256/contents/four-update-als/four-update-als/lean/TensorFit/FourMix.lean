import TensorFit.FourFirst

/-!
# Basic least squares after fixed changes of coordinates

Each mixed support uses the distinguished mark and one linear combination
of two equally labelled slots at each other position. Contributions to the
original factor matrix are distributed with exactly the same coefficients.
-/

noncomputable section
namespace TensorFit.Four.Config
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Replace the distinguished column after the fixed changes of coordinates. -/
def design (C : Config I J) (U V : Matrix N I ℝ) (v : J → N → ℝ) (j : J) :=
  ((1 - C.t j) • U + C.t j • V).updateCol C.e (v j)

omit [Fintype J] in
lemma omit_fit (Y W : Matrix N I ℝ) (v : N → ℝ) (e : I) :
    Y * (W.updateCol e v)ᵀ = Y.updateCol e 0 * Wᵀ + vecMulVec (Y.col e) v := by
  ext i k
  simp only [mul_apply, transpose_apply, Matrix.add_apply, vecMulVec_apply]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [hj]
  simp

variable (C : Config I J) (F : J → Matrix N I ℝ) (b : ℝ)

/-- Contribution to the first group in the plane change. -/
def part₁ := ∑ j, (b * (1 - C.t j)) • (F j).updateCol C.e 0

/-- Contribution to the second group in the plane change. -/
def part₂ := ∑ j, (b * C.t j) • (F j).updateCol C.e 0

/-- The column contributed to each mark. -/
def partM (j : J) := b • (F j).col C.e

omit [Fintype J] in
lemma distribute (U V : Matrix N I ℝ) (v : J → N → ℝ) (j : J) :
    b • (F j * (C.design U V v j)ᵀ) =
      (b * (1 - C.t j)) • (F j).updateCol C.e 0 * Uᵀ +
      (b * C.t j) • (F j).updateCol C.e 0 * Vᵀ +
      vecMulVec (C.partM F b j) (v j) := by
  rw [design, omit_fit, transpose_add, transpose_smul, transpose_smul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add, smul_smul, smul_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  ext i k
  simp [partM, vecMulVec_apply, mul_assoc]

lemma mean_fit {U V : Matrix N I ℝ} {v : J → N → ℝ} {T : Matrix N N ℝ}
    (he : ∀ j, F j * (C.design U V v j)ᵀ = T) :
    C.part₁ F b * Uᵀ + C.part₂ F b * Vᵀ +
      ∑ j, vecMulVec (C.partM F b j) (v j) = (C.m * b) • T := by
  rw [part₁, part₂, Matrix.sum_mul, Matrix.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : J, b • T := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← C.distribute, he]
    _ = (C.m * b) • T := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, m, smul_smul]

omit [Fintype J] in
lemma lift_design (U V : Matrix I I ℝ) (v : J → I → ℝ) (A : Matrix N I ℝ) (j : J) :
    C.design (A * U) (A * V) (fun i ↦ A *ᵥ v i) j = A * C.design U V v j := by
  rw [design, design, lift_update, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

end TensorFit.Four.Config
