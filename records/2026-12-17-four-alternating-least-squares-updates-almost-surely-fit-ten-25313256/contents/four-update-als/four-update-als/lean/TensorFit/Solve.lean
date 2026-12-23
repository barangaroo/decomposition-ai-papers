import TensorFit.Tensor
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rectangular least squares and exact representation

A full-column-rank design has the indicated Gram inverse. Its normal
equations return the unique solution whenever the target is in its image.
-/

noncomputable section
namespace TensorFit
open Matrix

variable {N I J : Type*} [Fintype I] [DecidableEq I] [Fintype N]

/-- Ordinary full-column-rank least squares, with rows of the response in parallel. -/
def solve (T : Matrix J N ℝ) (Y : Matrix N I ℝ) : Matrix J I ℝ :=
  T * Y * (Yᵀ * Y)⁻¹

lemma gram_unit {Y : Matrix N I ℝ} (h : Function.Injective Y.mulVec) :
    IsUnit (Yᵀ * Y).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  change Function.Injective (Yᵀ * Y).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact h

lemma solve_mul {Y : Matrix N I ℝ} (h : Function.Injective Y.mulVec) (X : Matrix J I ℝ) :
    solve (X * Yᵀ) Y = X := by
  rw [solve, Matrix.mul_assoc X, Matrix.mul_assoc X,
    Matrix.mul_nonsing_inv _ (gram_unit h), Matrix.mul_one]

omit [Fintype N] in
lemma injective_mul {A : Matrix N I ℝ} {U : Matrix I I ℝ}
    (h : Function.Injective A.mulVec) (u : IsUnit U.det) :
    Function.Injective (A * U).mulVec := by
  intro x y hxy
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
  exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr u) (h hxy)

lemma solve_lift {A : Matrix N I ℝ} {Y : Matrix I I ℝ}
    (h : Function.Injective A.mulVec) (hy : IsUnit Y.det) (X : Matrix J I ℝ) :
    solve (X * Aᵀ) (A * Y) = X * Yᵀ⁻¹ := by
  have hh : X * Yᵀ⁻¹ * (A * Y)ᵀ = X * Aᵀ := by
    rw [transpose_mul, Matrix.mul_assoc X, ← Matrix.mul_assoc Yᵀ⁻¹,
      Matrix.nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.one_mul]
  rw [← hh, solve_mul (injective_mul h hy)]

omit [Fintype N] in
lemma lift_update (A : Matrix N I ℝ) (Y : Matrix I I ℝ) (e : I) (v : I → ℝ) :
    A * Y.updateCol e v = (A * Y).updateCol e (A *ᵥ v) := by
  ext i j
  by_cases hj : j = e
  · simp [hj, mul_apply, mulVec, dotProduct]
  simp [hj, mul_apply]

omit [Fintype N] [DecidableEq I] in
lemma lift_col (A : Matrix N I ℝ) (Y : Matrix I I ℝ) (e : I) :
    (A * Y).col e = A *ᵥ Y.col e := rfl

lemma unit_mul {Y Z : Matrix I I ℝ}
    (hy : IsUnit Y.det) (hz : IsUnit Z.det) : IsUnit (Y * Z).det := by
  rw [det_mul]
  exact hy.mul hz

lemma unit_smul {Y : Matrix I I ℝ} {c : ℝ}
    (hc : c ≠ 0) (hy : IsUnit Y.det) : IsUnit (c • Y).det := by
  rw [det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hc) hy.ne_zero

lemma unit_inv {Y : Matrix I I ℝ} (hy : IsUnit Y.det) : IsUnit Y⁻¹.det := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, isUnit_iff_ne_zero]
  exact inv_ne_zero hy.ne_zero

lemma unit_frame {Y D : Matrix I I ℝ} {c : ℝ}
    (hc : c ≠ 0) (hd : IsUnit D.det) (hy : IsUnit Y.det) : IsUnit (frame D c Y).det :=
  unit_smul hc (unit_mul hd (unit_inv (by rwa [det_transpose])))

end TensorFit
