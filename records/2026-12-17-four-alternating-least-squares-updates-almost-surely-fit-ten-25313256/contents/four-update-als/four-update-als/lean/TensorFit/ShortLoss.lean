import TensorFit.ShortFit

/-!
# Three complete least-squares comparisons

Every slot of the updated mode is free in the competing loss. The
additional selection equations limit which minimizer the method takes.
-/

noncomputable section
namespace TensorFit.Three
open Matrix Four

variable {N : Type*} [Fintype N] [DecidableEq N] {m r : ℕ} {t : Fin m → ℝ}
    {g h a : N} {T : Array3 N} {A B : Matrix N (Fin r) ℝ} {d : Fin r → ℝ}

def initial (m : ℕ) (a : N) : Matrix N (Fin m) ℝ :=
  of fun i _ ↦ if i = a then 1 else 0

def tags (t : Fin m → ℝ) (g h : N) : Matrix N (Fin m) ℝ :=
  of fun k j ↦ if k = g then 1 else if k = h then t j else 0

omit [Fintype N] in
lemma two_slices (X Y : Matrix N (Fin m) ℝ) (k : N) :
    target X Y (tags t g h) k =
      if k = g then X * Yᵀ else if k = h then X * diagonal t * Yᵀ else 0 := by
  change X * diagonal (fun j ↦ if k = g then 1 else if k = h then t j else 0) * Yᵀ = _
  by_cases eg : k = g
  · simp [eg, diagonal_one]
  by_cases eh : k = h
  · subst k
    simp [eg]
  have zero : diagonal (fun _ : Fin m ↦ (0 : ℝ)) = 0 := diagonal_zero
  simp [eg, eh, zero]

omit [Fintype N] in
lemma start_entry (X : Matrix N (Fin m) ℝ) (k i j : N) :
    target X (initial m a) (tags t g h) k i j =
      if j = a then (if k = g then moment t X 0 i else if k = h then moment t X 1 i else 0)
      else 0 := by
  rw [two_slices]
  split_ifs <;> simp [mul_apply, initial, moment, mulVec, dotProduct, *,
    diagonal_apply, mul_ite]

lemma first_min {X : Matrix N (Fin m) ℝ} (hf : First r t g h a T X)
    (U : Matrix N (Fin m) ℝ) :
    loss T (target X (initial m a) (tags t g h)) ≤
      loss T (target U (initial m a) (tags t g h)) := by
  apply loss_le
  intro k i j
  rw [start_entry, start_entry]
  by_cases hj : j = a
  · subst j
    by_cases eg : k = g
    · exact Or.inl (by simp [eg, hf.1, Matrix.col, transpose_apply])
    by_cases eh : k = h
    · subst k
      exact Or.inl (by simp [eg, hf.2.1, Matrix.col, transpose_apply])
    exact Or.inr (by simp [eg, eh])
  exact Or.inr (by simp [hj])

lemma second_min {X Y : Matrix N (Fin m) ℝ} (hg : X * Yᵀ = T g)
    (hh : X * diagonal t * Yᵀ = T h) (V : Matrix N (Fin m) ℝ) :
    loss T (target X Y (tags t g h)) ≤ loss T (target X V (tags t g h)) := by
  apply loss_le
  intro k i j
  rw [two_slices, two_slices]
  by_cases eg : k = g
  · exact Or.inl (by simp [eg, hg])
  by_cases eh : k = h
  · subst k
    exact Or.inl (by simp [eg, hh])
  exact Or.inr (by simp [eg, eh])

/-- The three tensor-only maps, all success tests, global minimization
in each whole mode, and exact equality after the third update. -/
def Success (r : ℕ) (t : Fin m → ℝ) (g h a : N) (T : Array3 N) : Prop :=
  let Y₀ := initial m a
  let Z₀ := tags t g h
  let X := first r t g h a T
  let Y := second r t g T X
  let Z := third T X Y
  First r t g h a T X ∧
  (∀ U, First r t g h a T U → U = X) ∧
  Function.Injective (X * powers t r).mulVec ∧
  X * Yᵀ = T g ∧ X * diagonal t * Yᵀ = T h ∧
  Function.Injective (products X.col Y.col).mulVec ∧
  (∀ U, loss T (target X Y₀ Z₀) ≤ loss T (target U Y₀ Z₀)) ∧
  (∀ V, loss T (target X Y Z₀) ≤ loss T (target X V Z₀)) ∧
  (∀ W, loss T (target X Y Z) ≤ loss T (target X Y W)) ∧
  target X Y Z = T

theorem Model.success (q : Model t g h a T A B d) : Success r t g h a T := by
  refine ⟨q.first_ok, fun _ hu ↦ q.unique hu q.first_ok, q.sample_injective,
    q.g_eq, q.h_eq, q.mark_independent, first_min q.first_ok,
    second_min q.g_eq q.h_eq, ?_, q.fits⟩
  intro W
  rw [q.fits]
  exact exact_min _ _

end TensorFit.Three
