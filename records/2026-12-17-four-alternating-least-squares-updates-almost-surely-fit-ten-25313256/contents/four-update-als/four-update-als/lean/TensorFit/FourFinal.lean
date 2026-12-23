import TensorFit.FourThird
import TensorFit.Independent

/-!
# The last solve on the marked columns
-/

noncomputable section
namespace TensorFit.Four
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype N] [Fintype J]
    [DecidableEq I] [DecidableEq J]

/-- The design on the retained pairs. -/
def products (x y : J → N → ℝ) : Matrix (N × N) J ℝ :=
  of fun ab j ↦ x j ab.1 * y j ab.2

/-- The unfolding for the last solve. -/
def unfold3 (T : Array3 N) : Matrix N (N × N) ℝ :=
  of fun k ab ↦ T k ab.1 ab.2

def coefficients (T : Array3 N) (x y : J → N → ℝ) : Matrix N J ℝ :=
  solve (unfold3 T) (products x y)

omit [DecidableEq J] [Fintype N] in
lemma unfold_paired (x y : J → N → ℝ) (z : N → J → ℝ) :
    unfold3 (paired x y z) = of z * (products x y)ᵀ := by
  ext k ab
  simp only [unfold3, paired, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, of_apply, products, mul_apply, transpose_apply]

lemma exact_coefficients {x y : J → N → ℝ} {T : Array3 N}
    (h : Function.Injective (products x y).mulVec) (he : ∃ z, paired x y z = T) :
    paired x y (coefficients T x y) = T := by
  obtain ⟨z, rfl⟩ := he
  rw [coefficients, unfold_paired, solve_mul h]
  rfl

omit [DecidableEq J] [Fintype N] in
lemma ker_products {x y : J → N → ℝ} {z : J → ℝ} :
    products x y *ᵥ z = 0 ↔ ∑ j, z j • vecMulVec (x j) (y j) = 0 := by
  rw [funext_iff, ← Matrix.ext_iff]
  simp only [products, mulVec, dotProduct, of_apply, Matrix.sum_apply, Pi.zero_apply,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, vecMulVec_apply, Prod.forall]
  simp_rw [mul_comm (z _)]

omit [DecidableEq J] in
/-- Full column rank of physical component matrices preserves independence. -/
lemma lift_independent {x y : J → I → ℝ} {A B : Matrix N I ℝ}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    (h : ∀ z : J → ℝ, (∀ i k, ∑ j, z j * (x j i * y j k) = 0) → z = 0) :
    Function.Injective (products (fun j ↦ A *ᵥ x j) (fun j ↦ B *ᵥ y j)).mulVec := by
  intro u v he
  have hz : products (fun j ↦ A *ᵥ x j) (fun j ↦ B *ᵥ y j) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, he, sub_self]
  let L (M : Matrix N I ℝ) := (Mᵀ * M)⁻¹ * Mᵀ
  have left (M : Matrix N I ℝ) (hm : Function.Injective M.mulVec) : L M * M = 1 := by
    unfold L
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram_unit hm)]
  have hz' := congrArg (fun W ↦ L A * W * (L B)ᵀ) (ker_products.mp hz)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, mulVec_mulVec, left A hA, left B hB,
    one_mulVec, Matrix.mul_zero, Matrix.zero_mul] at hz'
  apply sub_eq_zero.mp
  apply h
  intro i k
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Matrix.zero_apply] using congrArg (fun M ↦ M i k) hz'

namespace Model

variable [DecidableEq N] [Nonempty J]
    {C : Config I J} {S : Start N I} {T : Array3 N}
    {A B : Matrix N I ℝ} {F : Input I} (h : Model C S T A B F)

include h

lemma independent (ht : Function.Injective C.t)
    (hm : Fintype.card J = 2 * (Fintype.card I - 1) + 1) :
    Function.Injective (products (fun j ↦ A *ᵥ C.x F j) (fun j ↦ B *ᵥ C.y F j)).mulVec := by
  apply lift_independent h.left h.right
  intro z hz
  refine independent_pairs h.reg.hd ht h.reg.hsep hm (Fintype.card_pos_iff.mpr ⟨C.e⟩)
    (a := F.d * (C.P F).col C.e) (b := F.d * (C.Q F).col C.e) ?_ ?_ ?_ ?_ hz
  · exact fun i ↦ mul_ne_zero (div_ne_zero (h.reg.hv i) (h.reg.hu i)) (h.reg.hp i)
  · exact fun i ↦ mul_ne_zero (div_ne_zero (h.reg.hv i) (h.reg.hu i)) (h.reg.hq i)
  · exact fun j ↦ h.reg.extract C.a_pos.ne' C.l_pos.ne' h.reg.P
      (v := C.y F j) (j := j) rfl (h.reg.hrMix j) rfl
  exact fun j ↦ h.reg.extract C.c_pos.ne' C.a_pos.ne' h.reg.Q
    (v := (C.P F).col C.e) (j := j) rfl (h.reg.huMix j) rfl

lemma last_fit (ht : Function.Injective C.t)
    (hm : Fintype.card J = 2 * (Fintype.card I - 1) + 1)
    {Z : Matrix N I ℝ} (he : T = target A B Z) :
    let X := C.first S T
    let Y := C.second S T X
    let X' := C.third S T Y
    X'.cp Y (Slots.finalTags (coefficients T X'.mark Y.mark)) = T := by
  dsimp only
  let Y := C.second S T (C.first S T)
  let X := C.third S T Y
  refine (Slots.cp_final X Y (coefficients T X.mark Y.mark)).trans ?_
  unfold X Y
  rw [funext h.mark₃, funext h.mark₂]
  apply exact_coefficients (h.independent ht hm)
  rw [he]
  exact (h.reg.spans ht (by omega)).fit A B Z

end Model
end TensorFit.Four
