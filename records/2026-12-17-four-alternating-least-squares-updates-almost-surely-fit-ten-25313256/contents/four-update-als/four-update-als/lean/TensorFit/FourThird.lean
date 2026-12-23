import TensorFit.FourSecond

/-!
# Coupling of the third update to the latent equations
-/

noncomputable section
namespace TensorFit.Four.Model
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
    [DecidableEq N] {C : Config I J} {S : Start N I} {T : Array3 N}
    {A B : Matrix N I ℝ} {F : Input I}
    (h : Model C S T A B F)

include h

lemma unit_g₂ : IsUnit (C.g₂ F).det :=
  unit_frame (mul_pos (add_pos_of_nonneg_of_pos C.m_nonneg one_pos) C.a_pos).ne'
    (Witness.Regular.det h.reg.hu) h.unit_g₁

lemma second_design (j : J) :
    let Y := C.second S T (C.first S T)
    C.design Y.r Y.s Y.mark j = B * C.mixR F j := by
  dsimp only
  rw [Config.design, Config.mixR, lift_update, h.mark₂, h.r₂, h.s₂]
  congr 1
  simp only [Config.fromR, Config.D, frame, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring

lemma thirdOK : C.ThirdOK S T (C.second S T (C.first S T)) := by
  constructor
  · rw [h.g, h.g₂]
    exact solvable_lift h.right h.unit_g₂ _
  intro j
  rw [h.h, h.second_design]
  exact solvable_lift h.right (h.reg.hrMix j) _

lemma mark₃ (j : J) :
    (C.third S T (C.second S T (C.first S T))).mark j = A *ᵥ C.x F j := by
  simp only [Config.third, Config.partM, Config.stepX, h.h, h.second_design,
    solve_lift h.right (h.reg.hrMix j)]
  simp only [Config.x, Matrix.mul_assoc, lift_col, mulVec_smul]

lemma full_minima [Nonempty J] :
    let X := C.first S T
    let Y := C.second S T X
    let X' := C.third S T Y
    (∀ U : Slots N I J, loss T (X.cp (C.initial S) (Slots.tags S)) ≤
      loss T (U.cp (C.initial S) (Slots.tags S))) ∧
    (∀ V : Slots N I J, loss T (X.cp Y (Slots.tags S)) ≤ loss T (X.cp V (Slots.tags S))) ∧
    (∀ U : Slots N I J, loss T (X'.cp Y (Slots.tags S)) ≤ loss T (U.cp Y (Slots.tags S))) := by
  simp only [Slots.cp_tags]
  exact ⟨C.first_min S T, fun V ↦ two_slice_min S h.secondOK.g_fit h.secondOK.h_fit (C.first S T) V,
    fun U ↦ two_slice_min S h.thirdOK.g_fit h.thirdOK.h_fit U (C.second S T (C.first S T))⟩

end TensorFit.Four.Model
