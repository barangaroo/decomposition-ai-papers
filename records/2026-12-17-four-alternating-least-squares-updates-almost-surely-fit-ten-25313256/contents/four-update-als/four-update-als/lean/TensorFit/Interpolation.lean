import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# From a family of directions to all diagonal slices

The vectors have entries proportional to the reciprocals of the distances
from a common parameter to the pole list, with fixed row weights.
Lagrange interpolation computes a linear combination for every diagonal.
-/

namespace TensorFit

open Finset Polynomial

variable {I J K : Type*} [Field K]

/-- The direction at a parameter, including an arbitrary nonzero scale. -/
def Direction (d a : I → K) (t : K) (x : I → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ i, (t - d i) * x i = c * a i

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Evaluation of the fundamental polynomials on the pole list. -/
noncomputable def cardEval (d : I → K) (t : K) (i : I) : K :=
  eval t (Lagrange.basis univ d i)

/-- Fixed rescaling for converting the reciprocal form to fundamental polynomials. -/
noncomputable def rowWeight (d a : I → K) (i : I) : K :=
  a i / Lagrange.nodalWeight univ d i

lemma rowWeight_ne {d a : I → K} (hd : Function.Injective d)
    (ha : ∀ i, a i ≠ 0) (i : I) : rowWeight d a i ≠ 0 :=
  div_ne_zero (ha i) (Lagrange.nodalWeight_ne_zero hd.injOn (mem_univ i))

lemma Direction.factor {d a x : I → K} {t : K}
    (h : Direction d a t x) (hd : Function.Injective d) (ht : ∀ i, t ≠ d i) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, x i = c * rowWeight d a i * cardEval d t i := by
  obtain ⟨s, hs, hx⟩ := h
  have hN := Lagrange.eval_nodal_not_at_node (s := univ) (v := d) (x := t) (fun i _ ↦ ht i)
  refine ⟨s / eval t (Lagrange.nodal univ d), div_ne_zero hs hN, fun i ↦ ?_⟩
  have hw := Lagrange.nodalWeight_ne_zero hd.injOn (mem_univ i)
  have hi := sub_ne_zero.mpr (ht i)
  unfold rowWeight cardEval
  rw [Lagrange.eval_basis_not_at_node (mem_univ i) (ht i)]
  field_simp
  linear_combination hx i

lemma product_eval {d : I → K} {t : J → K}
    (hd : Function.Injective d) (ht : Function.Injective t)
    (hsize : 2 * (Fintype.card I - 1) < Fintype.card J) (i k : I) (z : K) :
    ∑ j, cardEval t z j * (cardEval d (t j) i * cardEval d (t j) k) =
      cardEval d z i * cardEval d z k := by
  let f := Lagrange.basis univ d i * Lagrange.basis univ d k
  have hdeg : f.degree < ↑(#(univ : Finset J)) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [Lagrange.natDegree_basis hd.injOn (mem_univ i),
        Lagrange.natDegree_basis hd.injOn (mem_univ k), card_univ, card_univ, ← two_mul]
    exact hsize
  have h := congrArg (eval z) (Lagrange.eq_interpolate ht.injOn hdeg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, f, eval_mul, eval_C] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

lemma cardEval_self {d : I → K} (hd : Function.Injective d) (i k : I) :
    cardEval d (d k) i = if i = k then 1 else 0 := by
  by_cases e : i = k
  · subst i
    exact (Lagrange.eval_basis_self hd.injOn (mem_univ k)).trans (ite_eq_left rfl).symm
  exact (Lagrange.eval_basis_of_ne e (mem_univ k)).trans (ite_eq_right e).symm

/-- Interpolate a diagonal from the products of two lists of matched directions. -/
theorem fit_diagonal {d a b : I → K} {t : J → K} {x y : J → I → K}
    (hd : Function.Injective d) (ht : Function.Injective t)
    (hsep : ∀ j i, t j ≠ d i) (hsize : 2 * (Fintype.card I - 1) < Fintype.card J)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hx : ∀ j, Direction d a (t j) (x j)) (hy : ∀ j, Direction d b (t j) (y j))
    (w : I → K) : ∃ c : J → K, ∀ i k, ∑ j, c j * (x j i * y j k) =
      if i = k then w i else 0 := by
  choose u hu ex using fun j ↦ (hx j).factor hd (hsep j)
  choose v hv ey using fun j ↦ (hy j).factor hd (hsep j)
  let z := fun l ↦ w l / (rowWeight d a l * rowWeight d b l)
  refine ⟨fun j ↦ ∑ l, z l * cardEval t (d l) j / (u j * v j), fun i k ↦ ?_⟩
  simp only [sum_mul]
  rw [sum_comm]
  have oneTerm (l : I) :
      ∑ j, z l * cardEval t (d l) j / (u j * v j) * (x j i * y j k) =
        z l * (rowWeight d a i * rowWeight d b k) *
          (cardEval d (d l) i * cardEval d (d l) k) := by
    rw [← product_eval hd ht hsize i k (d l), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [ex, ey]
    have uj := hu j
    have vj := hv j
    field_simp
  simp_rw [oneTerm, cardEval_self hd]
  rw [sum_eq_single i]
  · by_cases e : i = k
    · subst k
      have hi := rowWeight_ne hd ha i
      have hk := rowWeight_ne hd hb i
      simp only [ite_true, mul_one, z]
      field_simp
    simp [e, Ne.symm e]
  · intro l _ hl
    simp [Ne.symm hl]
  simp

end TensorFit
