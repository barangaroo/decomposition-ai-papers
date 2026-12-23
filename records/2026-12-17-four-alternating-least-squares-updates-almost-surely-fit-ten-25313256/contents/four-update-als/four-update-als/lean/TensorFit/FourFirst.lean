import TensorFit.Objective

/-!
# Initial frame, first solve and its full-mode optimality
-/

noncomputable section
namespace TensorFit.Four.Config
open Matrix

variable {I N J : Type*} [Fintype I] [Fintype J] [Fintype N]
    [DecidableEq N] [DecidableEq I]
    (C : Config I J) (S : Start N I) (T : Array3 N)

/-- The second factors before any updates. -/
def initial : Slots N I J := ⟨S.W, S.W, S.W, S.W, S.W, S.W, fun _ ↦ S.W.col C.e⟩

/-- First-mode update, written as the combined average of the basic projections. -/
def first : Slots N I J where
  u := C.c • (T S.h * S.W)
  v := C.c • (T S.h * S.W - T S.g * S.W)
  r := C.c • (T S.h * S.W * diagonal C.w)
  s := C.c • (T S.h * S.W * diagonal C.w)
  g := ((C.m + 3) * C.c) • (T S.g * S.W)
  k := C.c • (T S.g * S.W)
  mark := fun _ ↦ C.c • (T S.h * S.W).col C.e

omit [Fintype J] [Fintype N] [DecidableEq I] in
lemma selected_col (X : Matrix N I ℝ) (a : N) (i : I) :
    (X * S.Wᵀ) a (S.idx i) = X a i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · simp [Start.W]
  · intro j _ hji
    have hn : S.idx i ≠ S.idx j := fun h ↦ hji (S.idx.injective h.symm)
    simp [Start.W, hn]
  · simp

omit [Fintype J] [Fintype N] [DecidableEq I] in
lemma outside_col (X : Matrix N I ℝ) (a b : N) (hb : b ∉ Set.range S.idx) :
    (X * S.Wᵀ) a b = 0 := by
  have ne (i : I) : b ≠ S.idx i := fun eq ↦ hb ⟨i, eq.symm⟩
  simp [mul_apply, Start.W, ne]

omit [Fintype I] [Fintype N] [DecidableEq N] [DecidableEq I] in
lemma c_cancel : (C.m + 4) * C.c = 1 :=
  mul_inv_cancel₀ (add_pos_of_nonneg_of_pos C.m_nonneg (by norm_num)).ne'

lemma first_g (a : N) (i : I) :
    ((C.first S T).G (C.initial S)) a (S.idx i) = T S.g a (S.idx i) := by
  simp only [Slots.G, first, initial, Matrix.add_apply, selected_col, Matrix.smul_apply,
    smul_eq_mul, S.select]
  linear_combination (T S.g a (S.idx i)) * C.c_cancel

lemma first_h (a : N) (i : I) :
    ((C.first S T).H (C.initial S)) a (S.idx i) = T S.h a (S.idx i) := by
  simp only [Slots.H, first, initial, Matrix.add_apply, selected_col, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, mul_diagonal, S.select, Matrix.sum_apply, vecMulVec_apply,
    Pi.smul_apply, Matrix.col, transpose_apply]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have eq : S.W (S.idx i) C.e = if i = C.e then 1 else 0 := by simp [Start.W]
  rw [eq, ← show C.m = (Fintype.card J : ℝ) from rfl, w]
  by_cases he : i = C.e
  · subst i
    simp only [ite_true]
    linear_combination (T S.h a (S.idx C.e)) * C.c_cancel
  simp only [ite_eq_right he, mul_zero]
  linear_combination (T S.h a (S.idx i)) * C.c_cancel

omit [Fintype N] [DecidableEq I] in
lemma outside (X : Slots N I J) (k a b : N) (hb : b ∉ Set.range S.idx) :
    X.pred (C.initial S) S k a b = 0 := by
  have ne : b ≠ S.idx C.e := fun eq ↦ hb ⟨_, eq.symm⟩
  have zero (Y : Matrix N I ℝ) := outside_col S Y a b hb
  have mark : S.W b C.e = 0 := by simp [Start.W, ne]
  unfold Slots.pred
  split_ifs <;> simp [Slots.G, Slots.H, initial, zero, Matrix.sum_apply, vecMulVec_apply, mark]

theorem first_min (X : Slots N I J) :
    loss T ((C.first S T).pred (C.initial S) S) ≤ loss T (X.pred (C.initial S) S) := by
  apply loss_le
  intro k a b
  by_cases hb : b ∈ Set.range S.idx
  · obtain ⟨i, rfl⟩ := hb
    by_cases eg : k = S.g
    · exact Or.inl (by simp [Slots.pred, eg, first_g])
    by_cases eh : k = S.h
    · exact Or.inl (by simp [Slots.pred, eh, S.distinct.symm, first_h])
    exact Or.inr (by simp [Slots.pred, eg, eh])
  exact Or.inr ((C.outside S _ _ _ _ hb).trans (C.outside S X _ _ _ hb).symm)

end TensorFit.Four.Config
