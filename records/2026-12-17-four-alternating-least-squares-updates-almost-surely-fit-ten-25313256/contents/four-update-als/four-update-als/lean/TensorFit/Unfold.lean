import TensorFit.Theorem
import TensorFit.LeastSquares

/-!
# All three unfoldings of the same squared tensor loss

Flatten the slot groups to a single matrix. This includes all unused
positions and makes the number of working columns explicit.
-/

noncomputable section
namespace TensorFit.Four
open Matrix Project

abbrev Index (I J : Type*) := I ⊕ I ⊕ I ⊕ I ⊕ I ⊕ I ⊕ J

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    [DecidableEq I] [DecidableEq J]

namespace Slots

def flat (X : Slots N I J) : Matrix N (Index I J) ℝ :=
  of fun a ↦ Sum.elim (X.u a) <| Sum.elim (X.v a) <| Sum.elim (X.r a) <|
    Sum.elim (X.s a) <| Sum.elim (X.g a) <| Sum.elim (X.k a) (fun i ↦ X.mark i a)

def pack (M : Matrix N (Index I J) ℝ) : Slots N I J :=
  ⟨of fun a i ↦ M a (.inl i),
   of fun a i ↦ M a (.inr (.inl i)),
   of fun a i ↦ M a (.inr (.inr (.inl i))),
   of fun a i ↦ M a (.inr (.inr (.inr (.inl i)))),
   of fun a i ↦ M a (.inr (.inr (.inr (.inr (.inl i))))),
   of fun a i ↦ M a (.inr (.inr (.inr (.inr (.inr (.inl i)))))),
   fun i a ↦ M a (.inr (.inr (.inr (.inr (.inr (.inr i))))))⟩

omit [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J] in
@[simp] lemma flat_pack (M : Matrix N (Index I J) ℝ) : (pack M).flat = M := by
  ext a i
  rcases i with (i|i|i|i|i|i|i) <;> rfl

omit [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J] in
@[simp] lemma pack_flat (X : Slots N I J) : pack X.flat = X := by
  cases X
  rfl

variable (X Y Z : Slots N I J)

omit [Fintype N] [DecidableEq J] in
lemma entry (i j k : N) :
    X.cp Y Z k i j = ∑ s, X.flat i s * Y.flat j s * Z.flat k s := by
  have term (A B : Matrix N I ℝ) (c : I → ℝ) :
      (A * diagonal c * Bᵀ) i j = ∑ l, A i l * B j l * c l :=
    target_entry A B (fun _ : N ↦ c) i j k
  simp only [cp, Matrix.add_apply, term, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Index, Fintype.sum_sum_type, flat, of_apply, Sum.elim_inl, Sum.elim_inr]
  simp only [← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Two-factor design on every working slot. -/
def fullDesign : Matrix (N × N) (Index I J) ℝ :=
  of fun ab s ↦ X.flat ab.1 s * Y.flat ab.2 s

end Slots

def unfold1 (T : Array3 N) : Matrix N (N × N) ℝ := of fun a bc ↦ T bc.2 a bc.1

def unfold2 (T : Array3 N) : Matrix N (N × N) ℝ := of fun b ac ↦ T ac.2 ac.1 b

variable (T : Array3 N) (X Y Z : Slots N I J)

omit [DecidableEq J] in
lemma cost₁ : cost (unfold1 T) (Y.fullDesign Z) X.flat = loss T (X.cp Y Z) := by
  simp only [Project.cost, squared, loss, Fintype.sum_prod_type, Matrix.sub_apply, unfold1,
    of_apply, mul_apply, transpose_apply, Slots.fullDesign, Slots.entry, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [DecidableEq J] in
lemma cost₂ : cost (unfold2 T) (X.fullDesign Z) Y.flat = loss T (X.cp Y Z) := by
  simp only [Project.cost, squared, loss, Fintype.sum_prod_type, Matrix.sub_apply, unfold2,
    of_apply, mul_apply, transpose_apply, Slots.fullDesign, Slots.entry, mul_assoc,
    show ∀ y x z : ℝ, y * (x * z) = x * (y * z) from mul_left_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [DecidableEq J] in
lemma cost₃ : cost (unfold3 T) (X.fullDesign Y) Z.flat = loss T (X.cp Y Z) := by
  simp only [Project.cost, squared, loss, Fintype.sum_prod_type, Matrix.sub_apply, unfold3,
    of_apply, mul_apply, transpose_apply, Slots.fullDesign, Slots.entry,
    mul_comm (Z.flat _ _) (X.flat _ _ * Y.flat _ _)]

end TensorFit.Four
