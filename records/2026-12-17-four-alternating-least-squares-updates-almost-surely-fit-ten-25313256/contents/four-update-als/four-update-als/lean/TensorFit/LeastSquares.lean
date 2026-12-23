import TensorFit.Projection

/-!
# Completing any candidate to an ordinary least-squares minimizer

The correction is zero for every minimizer, including those in a
positive-dimensional affine set. It provides a total rule on singular inputs.
-/

noncomputable section
namespace TensorFit.Project
open Matrix

variable {N I R : Type*} [Fintype N] [Fintype R] [Fintype I] [DecidableEq I]

def squared (E : Matrix R N ℝ) : ℝ := ∑ i, ∑ j, E i j ^ 2

def cost (T : Matrix R N ℝ) (Y : Matrix N I ℝ) (X : Matrix R I ℝ) :=
  squared (T - X * Yᵀ)

def repair [Sweep I] (T : Matrix R N ℝ) (Y : Matrix N I ℝ) (X : Matrix R I ℝ) :=
  X + (T - X * Yᵀ) * Y * gramSolver Y

variable (T : Matrix R N ℝ) (Y : Matrix N I ℝ) (X : Matrix R I ℝ)

omit [Fintype R] in
lemma normal [Sweep I] : (T - repair T Y X * Yᵀ) * Y = 0 := by
  let E := T - X * Yᵀ
  rw [repair, Matrix.add_mul, ← sub_sub]
  change (E - E * Y * gramSolver Y * Yᵀ) * Y = 0
  rw [Matrix.sub_mul, Matrix.mul_assoc E Y, Matrix.mul_assoc E,
    Matrix.mul_assoc E, project, sub_self]

omit [Fintype I] [DecidableEq I] in
lemma squared_nonneg (E : Matrix R N ℝ) : 0 ≤ squared E :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype I] [DecidableEq I] in
lemma squared_eq_zero {E : Matrix R N ℝ} (h : squared E = 0) : E = 0 := by
  ext i j
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h₁ j
    (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp h₂

omit [DecidableEq I] in
lemma orthogonal_sum {E : Matrix R N ℝ} (h : E * Y = 0) (B : Matrix R I ℝ) :
    squared (E + B * Yᵀ) = squared E + squared (B * Yᵀ) := by
  have cross (i : R) : ∑ j, E i j * (B * Yᵀ) i j = 0 := by
    simp only [mul_apply, transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have eq := congrArg (fun A ↦ A i l) h
    simp only [mul_apply, Matrix.zero_apply] at eq
    simpa only [Finset.mul_sum, mul_left_comm, mul_zero] using congrArg (B i l * ·) eq
  unfold squared
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    cross i, mul_zero, add_zero]

lemma pythagoras [Sweep I] (B : Matrix R I ℝ) :
    cost T Y B = cost T Y (repair T Y X) + squared ((repair T Y X - B) * Yᵀ) := by
  have h := orthogonal_sum Y (normal T Y X) (repair T Y X - B)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at h
  simpa only [cost, Matrix.sub_mul] using h

theorem minimizes [Sweep I] (B : Matrix R I ℝ) : cost T Y (repair T Y X) ≤ cost T Y B := by
  rw [pythagoras T Y X B]
  exact le_add_of_nonneg_right (squared_nonneg _)

theorem unchanged [Sweep I] (h : ∀ B, cost T Y X ≤ cost T Y B) : repair T Y X = X := by
  have h₁ := h (repair T Y X)
  have he : squared ((repair T Y X - X) * Yᵀ) = 0 := by
    rw [pythagoras T Y X X] at h₁
    apply le_antisymm _ (squared_nonneg _)
    exact le_of_add_le_add_left (h₁.trans (add_zero _).symm.le)
  have hs := squared_eq_zero he
  rw [Matrix.sub_mul, sub_eq_zero] at hs
  have hn := normal T Y X
  rw [hs] at hn
  rw [repair, hn, Matrix.zero_mul, add_zero]

end TensorFit.Project
