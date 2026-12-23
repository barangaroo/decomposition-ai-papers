import TensorFit.FourMix

/-!
# Second- and first-mode updates on the actual tensor

These equations use only the current factors and the two matrix slices of
the data. Solvability of the selected designs implies optimality over the
entire mode, including every unused slot.
-/

noncomputable section
namespace TensorFit.Four
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]

/-- Independent columns with exact fit of a matrix right-hand side. -/
structure Solvable (T : Matrix N N ℝ) (Y : Matrix N I ℝ) : Prop where
  inj : Function.Injective Y.mulVec
  fit : solve T Y * Yᵀ = T

lemma solvable_lift {A : Matrix N I ℝ} {Y : Matrix I I ℝ}
    (h : Function.Injective A.mulVec) (hy : IsUnit Y.det) (X : Matrix N I ℝ) :
    Solvable (X * Aᵀ) (A * Y) := by
  refine ⟨injective_mul h hy, ?_⟩
  rw [solve_lift h hy, transpose_mul, Matrix.mul_assoc X, ← Matrix.mul_assoc Yᵀ⁻¹,
    Matrix.nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.one_mul]

namespace Config

variable (C : Config I J) (S : Start N I) (T : Array3 N)
    (X Y : Slots N I J)

/-- Individual h-slice solves used in the second-mode update. -/
def stepY (j : J) := solve (T S.h)ᵀ (C.design X.u X.v X.mark j)

/-- Second-mode update, averaging the R+J, S+K and mixed bases. -/
def second : Slots N I J where
  u := C.part₁ (C.stepY S T X) C.a
  v := C.part₂ (C.stepY S T X) C.a
  r := C.a • solve (T S.h)ᵀ X.r
  s := C.a • solve ((T S.h)ᵀ - (T S.g)ᵀ) X.s
  g := ((C.m + 1) * C.a) • solve (T S.g)ᵀ X.g
  k := C.a • solve (T S.g)ᵀ X.k
  mark := C.partM (C.stepY S T X) C.a

/-- Individual h-slice solves used in the next first-mode update. -/
def stepX (j : J) := solve (T S.h) (C.design Y.r Y.s Y.mark j)

/-- First-mode update with equal weight on every mixed basis. -/
def third : Slots N I J where
  u := 0
  v := 0
  r := C.part₁ (C.stepX S T Y) C.l
  s := C.part₂ (C.stepX S T Y) C.l
  g := solve (T S.g) Y.g
  k := 0
  mark := C.partM (C.stepX S T Y) C.l

/-- The checks for the second-mode solves. -/
structure SecondOK : Prop where
  g : Solvable (T S.g)ᵀ X.g
  k : Solvable (T S.g)ᵀ X.k
  r : Solvable (T S.h)ᵀ X.r
  s : Solvable ((T S.h)ᵀ - (T S.g)ᵀ) X.s
  mix : ∀ j, Solvable (T S.h)ᵀ (C.design X.u X.v X.mark j)

/-- The checks for the third update. -/
structure ThirdOK : Prop where
  g : Solvable (T S.g) Y.g
  mix : ∀ j, Solvable (T S.h) (C.design Y.r Y.s Y.mark j)

omit [Fintype I] [Fintype N] [DecidableEq I] in
lemma a_cancel : (C.m + 2) * C.a = 1 :=
  mul_inv_cancel₀ (add_pos_of_nonneg_of_pos C.m_nonneg (by norm_num)).ne'

variable {C S T X Y}

lemma SecondOK.g_fit (h : C.SecondOK S T X) :
    X.G (C.second S T X) = T S.g := by
  apply Matrix.transpose_injective
  rw [Slots.G_swap, Slots.G, second]
  simp only [Matrix.smul_mul, h.g.fit, h.k.fit, ← add_smul]
  rw [show (C.m + 1) * C.a + C.a = 1 by linear_combination C.a_cancel, one_smul]

lemma SecondOK.h_fit (h : C.SecondOK S T X) :
    X.H (C.second S T X) = T S.h := by
  have mix := C.mean_fit (C.stepY S T X) C.a
    (U := X.u) (V := X.v) (v := X.mark) (T := (T S.h)ᵀ) (fun j ↦ (h.mix j).fit)
  apply Matrix.transpose_injective
  rw [Slots.H_swap, Slots.H, second]
  simp only [Matrix.smul_mul, h.r.fit, h.s.fit, h.k.fit, smul_sub]
  have sum : (C.m * C.a) • (T S.h)ᵀ + C.a • (T S.h)ᵀ + C.a • (T S.h)ᵀ = (T S.h)ᵀ := by
    rw [← add_smul, ← add_smul,
      show C.m * C.a + C.a + C.a = 1 by linear_combination C.a_cancel, one_smul]
  exact Eq.trans (by rw [← mix]; abel) sum

lemma ThirdOK.g_fit (h : C.ThirdOK S T Y) : (C.third S T Y).G Y = T S.g := by
  simp [Slots.G, third, h.g.fit]

lemma ThirdOK.h_fit [Nonempty J] (h : C.ThirdOK S T Y) :
    (C.third S T Y).H Y = T S.h := by
  have mix := C.mean_fit (C.stepX S T Y) C.l
    (U := Y.r) (V := Y.s) (v := Y.mark) (T := T S.h) (fun j ↦ (h.mix j).fit)
  rw [l, mul_inv_cancel₀ C.m_pos.ne', one_smul] at mix
  simpa only [Slots.H, third, Matrix.zero_mul, add_zero, zero_add, l] using mix

end Config
end TensorFit.Four
