import TensorFit.Independent
import TensorFit.Solve

/-!
# Two lists of fundamental polynomials evaluated on each other's nodes

The three-step selection uses the powers of the slot labels. No poles are
supplied to the algorithm. This file analyzes the resulting matrices.
-/

noncomputable section
namespace TensorFit.Three
open Matrix Finset Polynomial

variable {m r : ℕ} {t : Fin m → ℝ} {d p : Fin r → ℝ}

/-- Rectangular Vandermonde matrix with powers starting at zero. -/
def powers (t : Fin m → ℝ) (l : ℕ) : Matrix (Fin m) (Fin l) ℝ :=
  of fun i j ↦ t i ^ j.val

/-- Evaluation on the first list of the cardinal basis for the second. -/
def grid (d : Fin r → ℝ) (t : Fin m → ℝ) : Matrix (Fin r) (Fin m) ℝ :=
  of fun i j ↦ cardEval t (d i) j

def left (d p : Fin r → ℝ) (t : Fin m → ℝ) :=
  diagonal p * grid d t

def right (d p : Fin r → ℝ) (t : Fin m → ℝ) :=
  diagonal (fun i ↦ (p i)⁻¹) * (grid t d)ᵀ

lemma left_apply (i : Fin r) (j : Fin m) :
    left d p t i j = p i * cardEval t (d i) j := by
  simp [left, diagonal_mul, grid]

lemma right_apply (i : Fin r) (j : Fin m) :
    right d p t i j = (p i)⁻¹ * cardEval d (t j) i := by
  simp [right, diagonal_mul, grid]

lemma interp {f : ℝ[X]} (ht : Function.Injective t) (hf : f.natDegree < m) (x : ℝ) :
    ∑ j, cardEval t x j * f.eval (t j) = f.eval x := by
  have hdeg : f.degree < ↑(#(univ : Finset (Fin m))) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_univ, Fintype.card_fin, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact hf
  have h := congrArg (eval x) (Lagrange.eq_interpolate ht.injOn hdeg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at h
  exact (sum_congr rfl fun j _ ↦ mul_comm _ _).trans h.symm

lemma grid_power (ht : Function.Injective t) {l : ℕ} (hl : l < m) (x : ℝ) :
    ∑ j, cardEval t x j * t j ^ l = x ^ l := by
  simpa using interp (f := X ^ l) ht (by simpa) x

lemma grid_powers (d : Fin r → ℝ) (ht : Function.Injective t) {l : ℕ} (hl : l ≤ m) :
    grid d t * powers t l = powers d l := by
  ext i j
  exact grid_power ht (lt_of_lt_of_le j.isLt hl) (d i)

lemma unit_vander (ht : Function.Injective t) : IsUnit (vandermonde t).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ht)

lemma right_space (hp : ∀ i, p i ≠ 0) (hd : Function.Injective d) :
    right d p t = (diagonal p * vandermonde d)ᵀ⁻¹ * (powers t r)ᵀ := by
  have e : grid t d * vandermonde d = powers t r := grid_powers t hd le_rfl
  have h₁ : grid t d = powers t r * (vandermonde d)⁻¹ := by
    rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (unit_vander hd), Matrix.mul_one]
  rw [right, h₁, transpose_mul, transpose_mul, Matrix.mul_inv_rev]
  have hD : (diagonal p)⁻¹ = diagonal (fun i ↦ (p i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp [hp, diagonal_one]
  simp [Matrix.mul_assoc, transpose_nonsing_inv, hD]

lemma left_power (p : Fin r → ℝ) (ht : Function.Injective t)
    {l : ℕ} (hl : l < m) :
    left d p t *ᵥ (fun j ↦ t j ^ l) = fun i ↦ p i * d i ^ l := by
  funext i
  simp only [mulVec, dotProduct, left_apply, mul_assoc, ← mul_sum, grid_power ht hl]

lemma weighted_eval (ht : Function.Injective t) (hp : ∀ i, p i ≠ 0)
    (hd : Function.Injective d) (hm : r < m) (i k : Fin r) :
    ∑ j, left d p t i j * t j * right d p t k j =
      if i = k then d i else 0 := by
  let f := X * Lagrange.basis univ d k
  have hf : f.natDegree < m := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X, Lagrange.natDegree_basis hd.injOn (mem_univ _), card_univ,
      Fintype.card_fin]
    have := k.isLt
    omega
  have h := interp ht hf (d i)
  simp only [f, eval_mul, eval_X] at h
  change ∑ j, cardEval t (d i) j * (t j * cardEval d (t j) k) =
    d i * cardEval d (d i) k at h
  rw [cardEval_self hd] at h
  calc
    _ = p i * (p k)⁻¹ * ∑ j, cardEval t (d i) j * (t j * cardEval d (t j) k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [left_apply, right_apply]
      ring
    _ = _ := by
      rw [h]
      by_cases hh : i = k
      · subst k
        simp [mul_inv_cancel₀ (hp i)]
      simp [hh, Ne.symm hh]

lemma shift (ht : Function.Injective t) (hp : ∀ i, p i ≠ 0)
    (hd : Function.Injective d) (hm : r < m) :
    left d p t * diagonal t * (right d p t)ᵀ = diagonal d := by
  ext i k
  rw [mul_apply, diagonal_apply]
  simp only [mul_diagonal, transpose_apply]
  exact weighted_eval ht hp hd hm i k


lemma sample_rank (hp : ∀ i, p i ≠ 0) (hd : Function.Injective d) :
    IsUnit (diagonal p * vandermonde d).det :=
  unit_mul (Witness.Regular.det hp) (unit_vander hd)

lemma unshifted (ht : Function.Injective t) (hp : ∀ i, p i ≠ 0)
    (hd : Function.Injective d) (hm : r ≤ m) :
    left d p t * (right d p t)ᵀ = 1 := by
  rw [right_space hp hd, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_transpose, left, ← Matrix.mul_assoc, Matrix.mul_assoc (diagonal p), grid_powers _ ht hm]
  exact Matrix.mul_nonsing_inv _ (sample_rank hp hd)

def alpha (d p : Fin r → ℝ) (t : Fin m → ℝ) :=
  fun i ↦ p i * eval (d i) (Lagrange.nodal univ t)

def beta (d p : Fin r → ℝ) :=
  fun i ↦ (p i)⁻¹ * Lagrange.nodalWeight univ d i

lemma alpha_ne (hp : ∀ i, p i ≠ 0) (hs : ∀ j i, t j ≠ d i) (i : Fin r) :
    alpha d p t i ≠ 0 :=
  mul_ne_zero (hp i) (Lagrange.eval_nodal_not_at_node (fun j _ ↦ (hs j i).symm))

lemma beta_ne (hp : ∀ i, p i ≠ 0) (hd : Function.Injective d) (i : Fin r) :
    beta d p i ≠ 0 :=
  mul_ne_zero (inv_ne_zero (hp i)) (Lagrange.nodalWeight_ne_zero hd.injOn (mem_univ i))

lemma left_dir (ht : Function.Injective t) (hs : ∀ j i, t j ≠ d i) (j : Fin m) :
    Direction d (alpha d p t) (t j) ((left d p t).col j) := by
  refine ⟨-Lagrange.nodalWeight univ t j,
    neg_ne_zero.mpr (Lagrange.nodalWeight_ne_zero ht.injOn (mem_univ _)), fun i ↦ ?_⟩
  simp only [Matrix.col, transpose_apply, left_apply, cardEval, alpha]
  rw [Lagrange.eval_basis_not_at_node (mem_univ _) (hs j i).symm]
  have h := sub_ne_zero.mpr (hs j i).symm
  field_simp
  ring

lemma right_dir (hs : ∀ j i, t j ≠ d i) (j : Fin m) :
    Direction d (beta d p) (t j) ((right d p t).col j) := by
  refine ⟨eval (t j) (Lagrange.nodal univ d),
    Lagrange.eval_nodal_not_at_node (fun i _ ↦ hs j i), fun i ↦ ?_⟩
  simp only [Matrix.col, transpose_apply, right_apply, cardEval, beta]
  rw [Lagrange.eval_basis_not_at_node (mem_univ _) (hs j i)]
  have h := sub_ne_zero.mpr (hs j i)
  field_simp

end TensorFit.Three
