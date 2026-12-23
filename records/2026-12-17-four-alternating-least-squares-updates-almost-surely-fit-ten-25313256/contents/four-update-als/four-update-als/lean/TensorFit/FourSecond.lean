import TensorFit.FourUpdates

/-!
# Coupling of the first two updates to the latent equations
-/

noncomputable section
namespace TensorFit.Four
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
    [DecidableEq N]

/-- The two data slices and the starting projection in component coordinates. -/
structure Model (C : Config I J) (S : Start N I) (T : Array3 N)
    (A B : Matrix N I ℝ) (F : Input I) : Prop where
  g : T S.g = A * diagonal F.u * Bᵀ
  h : T S.h = A * diagonal F.v * Bᵀ
  proj : Bᵀ * S.W = F.U
  left : Function.Injective A.mulVec
  right : Function.Injective B.mulVec
  reg : C.Regular F

namespace Config

def g₁ (C : Config I J) (F : Input I) := ((C.m + 3) * C.c) • (diagonal F.u * F.U)

def k₁ (C : Config I J) (F : Input I) := C.c • (diagonal F.u * F.U)

def g₂ (C : Config I J) (F : Input I) :=
  frame (diagonal F.u) ((C.m + 1) * C.a) (C.g₁ F)

end Config

namespace Model

variable {C : Config I J} {S : Start N I} {T : Array3 N}
    {A B : Matrix N I ℝ} {F : Input I}
    (h : Model C S T A B F)

include h

lemma gt : (T S.g)ᵀ = B * diagonal F.u * Aᵀ := by
  rw [h.g, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

lemma ht : (T S.h)ᵀ = B * diagonal F.v * Aᵀ := by
  rw [h.h, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

lemma g₁ : (C.first S T).g = A * C.g₁ F := by
  simp only [Config.first, Config.g₁, h.g, Matrix.mul_smul, Matrix.mul_assoc, h.proj]

lemma k₁ : (C.first S T).k = A * C.k₁ F := by
  simp only [Config.first, Config.k₁, h.g, Matrix.mul_smul, Matrix.mul_assoc, h.proj]

lemma r₁ : (C.first S T).r = A * C.P F := by
  simp only [Config.first, Config.P, h.h, Matrix.mul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᵀ, h.proj]

lemma s₁ : (C.first S T).s = A * C.P F := h.r₁

lemma mark₁ (j : J) : (C.first S T).mark j = A *ᵥ (C.P F).col C.e := by
  rw [← lift_col, ← h.r₁]
  ext i
  simp [Config.first, mul_diagonal, Config.w]

lemma first_design (j : J) :
    C.design (C.first S T).u (C.first S T).v (C.first S T).mark j = A * C.mixU F j := by
  rw [Config.design, Config.mixU, lift_update, h.mark₁, C.fromU_eq F h.reg.hU]
  congr 1
  simp only [Config.first, Config.D, h.g, h.h, Matrix.mul_smul, Matrix.mul_assoc, h.proj,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring

lemma unit_g₁ : IsUnit (C.g₁ F).det :=
  unit_smul (mul_pos (add_pos_of_nonneg_of_pos C.m_nonneg (by norm_num)) C.c_pos).ne'
    (unit_mul (Witness.Regular.det h.reg.hu) h.reg.hU)

lemma unit_k₁ : IsUnit (C.k₁ F).det :=
  unit_smul C.c_pos.ne' (unit_mul (Witness.Regular.det h.reg.hu) h.reg.hU)

lemma secondOK : C.SecondOK S T (C.first S T) := by
  constructor
  · rw [h.gt, h.g₁]
    exact solvable_lift h.left h.unit_g₁ _
  · rw [h.gt, h.k₁]
    exact solvable_lift h.left h.unit_k₁ _
  · rw [h.ht, h.r₁]
    exact solvable_lift h.left h.reg.P _
  · rw [h.ht, h.gt, ← Matrix.sub_mul, h.s₁]
    exact solvable_lift h.left h.reg.P _
  intro j
  rw [h.ht, h.first_design]
  exact solvable_lift h.left (h.reg.huMix j) _

lemma g₂ : (C.second S T (C.first S T)).g = B * C.g₂ F := by
  simp only [Config.second, h.gt, h.g₁, solve_lift h.left h.unit_g₁]
  simp only [Config.g₂,
    frame, Matrix.mul_smul, Matrix.mul_assoc]

lemma r₂ : (C.second S T (C.first S T)).r = B * frame (diagonal F.v) C.a (C.P F) := by
  simp only [Config.second, h.ht, h.r₁, solve_lift h.left h.reg.P]
  simp only [
    frame, Matrix.mul_smul, Matrix.mul_assoc]

lemma s₂ : (C.second S T (C.first S T)).s =
    B * frame (diagonal F.v - diagonal F.u) C.a (C.P F) := by
  simp only [Config.second, h.ht, h.gt, h.s₁]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, solve_lift h.left h.reg.P, frame, Matrix.mul_smul,
    Matrix.mul_assoc B]

lemma mark₂ (j : J) :
    (C.second S T (C.first S T)).mark j = B *ᵥ C.y F j := by
  simp only [Config.second, Config.partM, Config.stepY, h.ht, h.first_design,
    solve_lift h.left (h.reg.huMix j)]
  simp only [Config.y, Matrix.mul_assoc, lift_col, mulVec_smul]

end Model
end TensorFit.Four
