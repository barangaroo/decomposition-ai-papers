import TensorFit.Draw

/-!
# The complete squared residual before the third-mode update

The third factors are coordinate vectors h, g or their sum. All columns
in a mode are variable in the comparison defining a least-squares minimum.
-/

noncomputable section
namespace TensorFit.Four
open Matrix

/-- Six groups and the individual columns of a mode. -/
structure Slots (N I J : Type*) where
  u : Matrix N I ℝ
  v : Matrix N I ℝ
  r : Matrix N I ℝ
  s : Matrix N I ℝ
  g : Matrix N I ℝ
  k : Matrix N I ℝ
  mark : J → N → ℝ

abbrev Array3 (N : Type*) := N → Matrix N N ℝ

variable {I N J : Type*} [Fintype I] [Fintype J] [Fintype N]
    [DecidableEq N] [DecidableEq I]

namespace Slots

variable (X Y : Slots N I J)

/-- Contribution on the g slice. -/
def G := X.g * Y.gᵀ + X.k * Y.kᵀ

/-- Contribution on the h slice. -/
def H := X.u * Y.uᵀ + X.v * Y.vᵀ + X.r * Y.rᵀ + X.s * Y.sᵀ +
    X.k * Y.kᵀ + ∑ j, vecMulVec (X.mark j) (Y.mark j)

/-- Current CP tensor, as a list of third-mode matrix slices. -/
def pred (S : Start N I) (k : N) : Matrix N N ℝ :=
  if k = S.g then X.G Y else if k = S.h then X.H Y else 0

omit [Fintype N] [DecidableEq N] [DecidableEq I] [Fintype J] in
lemma G_swap : (X.G Y)ᵀ = Y.G X := by simp [G, transpose_add, transpose_mul]

omit [Fintype N] [DecidableEq N] [DecidableEq I] in
lemma H_swap : (X.H Y)ᵀ = Y.H X := by
  simp only [H, transpose_add, transpose_mul, transpose_transpose, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext i k
  simp [vecMulVec_apply, mul_comm]

/-- Assignment of all third-mode factors, with the same seven lists as mode one or two. -/
def cp (Z : Slots N I J) (k : N) : Matrix N N ℝ :=
  X.u * diagonal (fun i ↦ Z.u k i) * Y.uᵀ + X.v * diagonal (fun i ↦ Z.v k i) * Y.vᵀ +
  X.r * diagonal (fun i ↦ Z.r k i) * Y.rᵀ + X.s * diagonal (fun i ↦ Z.s k i) * Y.sᵀ +
  X.g * diagonal (fun i ↦ Z.g k i) * Y.gᵀ + X.k * diagonal (fun i ↦ Z.k k i) * Y.kᵀ +
  ∑ j, Z.mark j k • vecMulVec (X.mark j) (Y.mark j)

def tags (S : Start N I) : Slots N I J :=
  let g := of fun n (_ : I) ↦ if n = S.g then (1 : ℝ) else 0
  let h := of fun n (_ : I) ↦ if n = S.h then (1 : ℝ) else 0
  ⟨h, h, h, h, g, g + h, fun _ n ↦ if n = S.h then 1 else 0⟩

omit [Fintype N] in
theorem cp_tags (S : Start N I) : X.cp Y (tags S) = X.pred Y S := by
  ext z a b
  have zero : diagonal (fun _ : I ↦ (0 : ℝ)) = 0 := diagonal_zero
  by_cases eg : z = S.g
  · simp [cp, tags, pred, G, eg, S.distinct, zero, diagonal_one]
  by_cases eh : z = S.h
  · simp [cp, tags, pred, H, eh, S.distinct.symm, zero, diagonal_one]
  simp [cp, tags, pred, eg, eh, zero]

def finalTags (z : N → J → ℝ) : Slots N I J :=
  ⟨0, 0, 0, 0, 0, 0, fun j k ↦ z k j⟩

omit [Fintype N] [DecidableEq N] in
lemma cp_final (z : N → J → ℝ) :
    X.cp Y (finalTags z) = paired X.mark Y.mark z := by
  ext k a b
  simp [cp, finalTags, paired]

end Slots

/-- The squared Frobenius objective on all entries. -/
def loss (T U : Array3 N) : ℝ := ∑ k, ∑ i, ∑ j, (T k i j - U k i j) ^ 2

omit [DecidableEq N] in
lemma exact_min (T U : Array3 N) : loss T T ≤ loss T U := by
  simp only [loss, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq N] in
lemma loss_le {T P Q : Array3 N} (h : ∀ k i j, P k i j = T k i j ∨ P k i j = Q k i j) :
    loss T P ≤ loss T Q := by
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_
  rcases h k i j with he | he
  · rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [he]

omit [DecidableEq I] in
/-- The first two modes can only affect the g and h slices. -/
theorem two_slice_min (S : Start N I) {T : Array3 N} {X Y : Slots N I J}
    (hg : X.G Y = T S.g) (hh : X.H Y = T S.h) (U V : Slots N I J) :
    loss T (X.pred Y S) ≤ loss T (U.pred V S) := by
  apply loss_le
  intro k i j
  by_cases eg : k = S.g
  · exact Or.inl (by simp [Slots.pred, eg, hg])
  by_cases eh : k = S.h
  · exact Or.inl (by simp [Slots.pred, eh, S.distinct.symm, hh])
  exact Or.inr (by simp [Slots.pred, eg, eh])

end TensorFit.Four
