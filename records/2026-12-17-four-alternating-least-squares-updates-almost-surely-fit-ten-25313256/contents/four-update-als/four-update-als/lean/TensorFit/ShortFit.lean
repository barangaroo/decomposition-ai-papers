import TensorFit.ShortFirst

/-!
# The second and third solves at width twice the rank minus one
-/

noncomputable section
namespace TensorFit.Three
open Matrix Four

variable {N : Type*} [Fintype N] {m r : ℕ} {t : Fin m → ℝ}
    {g h a : N} {T : Array3 N} {A B : Matrix N (Fin r) ℝ} {d : Fin r → ℝ}

/-- Solve on a fixed r-dimensional subspace of the coefficients. On
success both slices fit. Solving the first one alone on this subspace
suffices because its matrix already has independent columns. -/
def second (r : ℕ) (t : Fin m → ℝ) (g : N) (T : Array3 N) (X : Matrix N (Fin m) ℝ) :=
  solve (T g)ᵀ (X * powers t r) * (powers t r)ᵀ

/-- Last full-mode solve with all slots. -/
def third (T : Array3 N) (X Y : Matrix N (Fin m) ℝ) :=
  coefficients T X.col Y.col

omit [Fintype N] in
lemma physical (X Y : Matrix N (Fin m) ℝ) (Z : Matrix N (Fin m) ℝ) :
    target X Y Z = paired X.col Y.col Z := by
  ext k i j
  rw [target_entry]
  exact (paired_entry X.col Y.col Z i j k).symm

namespace Model

variable (q : Model t g h a T A B d)
include q

lemma samples :
    first r t g h a T * powers t r = A * (diagonal (B a) * vandermonde d) := by
  rw [q.first_eq, Matrix.mul_assoc, left, Matrix.mul_assoc,
    grid_powers d q.ht q.size.le]
  rfl

lemma sample_injective :
    Function.Injective (first r t g h a T * powers t r).mulVec := by
  rw [q.samples]
  exact injective_mul q.hA (sample_rank q.hp q.hd)

lemma second_eq : second r t g T (first r t g h a T) = B * right d (B a) t := by
  rw [second, q.samples, q.tg, transpose_mul, transpose_transpose,
    solve_lift q.hA (sample_rank q.hp q.hd), Matrix.mul_assoc, right_space q.hp q.hd]

lemma g_eq : first r t g h a T * (second r t g T (first r t g h a T))ᵀ = T g := by
  rw [q.second_eq, q.first_eq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (left d (B a) t), unshifted q.ht q.hp q.hd q.size.le, Matrix.one_mul, q.tg]

lemma h_eq : first r t g h a T * diagonal t * (second r t g T (first r t g h a T))ᵀ = T h := by
  rw [q.second_eq, q.first_eq, transpose_mul, Matrix.mul_assoc A, Matrix.mul_assoc A,
    ← Matrix.mul_assoc (left d (B a) t * diagonal t),
    shift q.ht q.hp q.hd q.size, q.th, Matrix.mul_assoc]

lemma mark_independent :
    Function.Injective (products (first r t g h a T).col
      (second r t g T (first r t g h a T)).col).mulVec := by
  rw [q.second_eq, q.first_eq]
  change Function.Injective (products
    (fun j ↦ A *ᵥ (left d (B a) t).col j) (fun j ↦ B *ᵥ (right d (B a) t).col j)).mulVec
  apply lift_independent q.hA q.hfull
  intro z hz
  exact independent_pairs q.hd q.ht q.hs (by simpa using q.hm)
    (by simp only [Fintype.card_fin]; have := q.hr; omega)
    (alpha_ne q.hp q.hs) (beta_ne q.hp q.hd) (left_dir q.ht q.hs) (right_dir q.hs) hz

lemma fits :
    let X := first r t g h a T
    let Y := second r t g T X
    target X Y (third T X Y) = T := by
  dsimp only
  rw [physical]
  apply exact_coefficients q.mark_independent
  rw [q.second_eq, q.first_eq]
  have hs : Spans (left d (B a) t).col (right d (B a) t).col := by
    apply fit_diagonal q.hd q.ht q.hs _ (alpha_ne q.hp q.hs) (beta_ne q.hp q.hd)
      (left_dir q.ht q.hs) (right_dir q.hs)
    simp only [Fintype.card_fin]
    have := q.hm
    omega
  obtain ⟨Z, he⟩ := q.tensor
  rw [he]
  exact hs.fit A B Z

end Model
end TensorFit.Three
