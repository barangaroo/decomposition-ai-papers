import TensorFit.Solve
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A rank-independent least-squares solve by field operations

A scan of design columns builds F with Y F Yᵀ the orthogonal projector
onto their span. Every zero denominator uses the real inverse of zero,
which can be implemented by a comparison. No pivot assumption is needed.
-/

noncomputable section
namespace TensorFit.Project
open Matrix

variable {N I : Type*} [Fintype I] [Fintype N] [DecidableEq I]

/-- Vector action of the current projection. -/
def applyP (Y : Matrix N I ℝ) (F : Matrix I I ℝ) (v : N → ℝ) :=
  Y *ᵥ F *ᵥ Yᵀ *ᵥ v

/-- Coefficient vector representing a new orthogonal direction. -/
def direction (Y : Matrix N I ℝ) (F : Matrix I I ℝ) (i : I) :=
  Pi.single i 1 - F *ᵥ Yᵀ *ᵥ Y.col i

def next (Y : Matrix N I ℝ) (F : Matrix I I ℝ) (i : I) :=
  let x := direction Y F i
  let v := Y *ᵥ x
  F + (v ⬝ᵥ v)⁻¹ • vecMulVec x x

/-- Processing the list in reverse order is immaterial to the fitted response. -/
def scan (Y : Matrix N I ℝ) : List I → Matrix I I ℝ
  | [] => 0
  | i :: t => next Y (scan Y t) i

/-- A prescribed scan order, independent of all matrix entries. -/
class Sweep (I : Type*) [Fintype I] where
  order : List I
  covers : ∀ i, i ∈ order
  length : order.length = Fintype.card I

instance (n : ℕ) : Sweep (Fin n) where
  order := List.finRange n
  covers := by simp
  length := by simp

instance {I J : Type*} [Fintype I] [Fintype J] [Sweep I] [Sweep J] : Sweep (I ⊕ J) where
  order := (Sweep.order (I := I)).map Sum.inl ++ (Sweep.order (I := J)).map Sum.inr
  covers := by rintro (i|j) <;> simp [Sweep.covers]
  length := by simp [Sweep.length]

/-- The recursion processes the tail first, hence the reversal. -/
def gramSolver [Sweep I] (Y : Matrix N I ℝ) := scan Y (Sweep.order (I := I)).reverse

/-- Orthogonal projection in vector form. -/
structure Orthogonal (P : (N → ℝ) → N → ℝ) : Prop where
  adj : ∀ x y, P x ⬝ᵥ y = x ⬝ᵥ P y
  idem : ∀ x, P (P x) = P x
  plus : ∀ x y, P (x + y) = P x + P y
  scale : ∀ (c : ℝ) x, P (c • x) = c • P x

def enlarge (P : (N → ℝ) → N → ℝ) (a x : N → ℝ) :=
  let v := a - P a
  P x + ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ x)) • v

namespace Orthogonal

variable {P : (N → ℝ) → N → ℝ} (h : Orthogonal P) (a : N → ℝ)

include h

omit [Fintype I] [DecidableEq I] in
lemma perp (x : N → ℝ) : (a - P a) ⬝ᵥ P x = 0 := by
  rw [sub_dotProduct, h.adj, h.idem, sub_self]

lemma residual_zero : P (a - P a) = 0 := by
  have h' := h.plus (a - P a) (P a)
  rw [sub_add_cancel, h.idem] at h'
  exact add_right_cancel (h'.symm.trans (zero_add _).symm)

lemma enlarge_fixes : enlarge P a a = a := by
  let v := a - P a
  by_cases hv : v = 0
  · have he := sub_eq_zero.mp hv
    simp [enlarge, ← he]
  have hne := mt dotProduct_self_eq_zero.mp hv
  have e : v ⬝ᵥ v = v ⬝ᵥ a := by
    conv_lhs => rhs; unfold v
    rw [dotProduct_sub, h.perp, sub_zero]
  change P a + ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ a)) • v = a
  rw [← e, inv_mul_cancel₀ hne, one_smul]
  exact add_sub_cancel _ _

lemma keep {x : N → ℝ} (hx : P x = x) : enlarge P a x = x := by
  have he := h.perp a x
  rw [hx] at he
  simp [enlarge, he, hx]

lemma extend : Orthogonal (enlarge P a) := by
  constructor
  · intro x y
    simp only [enlarge, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h.adj, dotProduct_comm x (a - P a)]
    ring
  · intro x
    let v := a - P a
    have he : P (enlarge P a x) = P x := by
      simp only [enlarge, h.plus, h.idem, h.scale, h.residual_zero, smul_zero, add_zero]
    have hd : v ⬝ᵥ enlarge P a x = v ⬝ᵥ x := by
      by_cases hv : v = 0
      · simp [hv]
      have hne := mt dotProduct_self_eq_zero.mp hv
      change v ⬝ᵥ (P x + ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ x)) • v) = _
      rw [dotProduct_add, h.perp, zero_add, dotProduct_smul, smul_eq_mul,
        mul_comm _ (v ⬝ᵥ x), mul_assoc, inv_mul_cancel₀ hne, mul_one]
    change P (enlarge P a x) + ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ enlarge P a x)) • v = _
    rw [he, hd]
    rfl
  · intro x y
    simp only [enlarge, h.plus, dotProduct_add, mul_add, add_smul]
    abel
  · intro c x
    simp only [enlarge, h.scale, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]
    rw [mul_left_comm]

end Orthogonal

variable (Y : Matrix N I ℝ) (F : Matrix I I ℝ)

lemma next_apply (i : I) : applyP Y (next Y F i) = enlarge (applyP Y F) (Y.col i) := by
  let x := direction Y F i
  have hx : Y *ᵥ x = Y.col i - applyP Y F (Y.col i) := by
    simp [x, direction, mulVec_sub, applyP]
  funext w
  have hw : vecMulVec x x *ᵥ Yᵀ *ᵥ w = ((Y *ᵥ x) ⬝ᵥ w) • x := by
    rw [vecMulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    ext j
    exact mul_comm _ _
  change Y *ᵥ (F + (Y *ᵥ x ⬝ᵥ Y *ᵥ x)⁻¹ • vecMulVec x x) *ᵥ Yᵀ *ᵥ w = _
  rw [add_mulVec, smul_mulVec, hw, mulVec_add, mulVec_smul, mulVec_smul, smul_smul, hx]
  rfl

theorem scan_spec (t : List I) :
    Orthogonal (applyP Y (scan Y t)) ∧
    ∀ i ∈ t, applyP Y (scan Y t) (Y.col i) = Y.col i := by
  induction t with
  | nil =>
    constructor
    · constructor <;> intros <;> simp [scan, applyP]
    simp
  | cons i t ih =>
    rw [scan, next_apply]
    refine ⟨ih.1.extend _, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · subst j
      exact ih.1.enlarge_fixes _
    exact ih.1.keep _ (ih.2 j h)

theorem project [Sweep I] : Y * gramSolver Y * Yᵀ * Y = Y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have he := (scan_spec Y (Sweep.order (I := I)).reverse).2 i (by simp [Sweep.covers])
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]
  exact he

theorem sandwich [Sweep I] :
    Yᵀ * Y * gramSolver Y * (Yᵀ * Y) = Yᵀ * Y := by
  simpa only [Matrix.mul_assoc] using congrArg (Yᵀ * ·) (project Y)

def defect (M : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j - (1 : Matrix I I ℝ) i j) ^ 2

omit [Fintype N] in
lemma defect_eq_zero {M : Matrix I I ℝ} : defect M = 0 ↔ M = 1 := by
  constructor
  · intro h
    ext i j
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h₁ j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)
  rintro rfl
  simp [defect]

/-- On a singular Gram matrix Lean's matrix inverse is zero. This identity
computes that convention using only scalar arithmetic and the scan. -/
theorem inverse [Sweep I] :
    (Yᵀ * Y)⁻¹ =
      (1 - defect (Yᵀ * Y * gramSolver Y) * (defect (Yᵀ * Y * gramSolver Y))⁻¹) •
        gramSolver Y := by
  by_cases h : IsUnit (Yᵀ * Y).det
  · have hm : Yᵀ * Y * gramSolver Y = 1 := by
      have e := congrArg (· * (Yᵀ * Y)⁻¹) (sandwich Y)
      rwa [Matrix.mul_assoc (Yᵀ * Y * gramSolver Y), Matrix.mul_nonsing_inv _ h,
        Matrix.mul_one] at e
    rw [defect_eq_zero.mpr hm, zero_mul, sub_zero, one_smul]
    exact Matrix.inv_eq_right_inv hm
  have hd : defect (Yᵀ * Y * gramSolver Y) ≠ 0 := by
    intro hzero
    have he := congrArg Matrix.det (defect_eq_zero.mp hzero)
    rw [det_mul, det_one] at he
    simp only [isUnit_iff_ne_zero, ne_eq, not_not] at h
    rw [h, zero_mul] at he
    exact zero_ne_one he
  rw [Matrix.nonsing_inv_apply_not_isUnit _ h, mul_inv_cancel₀ hd, sub_self, zero_smul]

end TensorFit.Project
