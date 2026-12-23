import TensorFit.RealTower

/-!
# A symmetry of order dividing three through a tower of real radicals

An existing real root is unique up to sign, so an action of odd order
must fix it. Otherwise a prime-degree binomial is irreducible, allowing
an extension of the action which fixes the new root.
-/

noncomputable section
namespace TensorFit.Radical
open Polynomial

/-- An abstract field embedded in ℝ, with an action whose cube is the identity. -/
structure Action where
  F : Type
  [field : Field F]
  val : F →+* ℝ
  act : F →+* F
  cube : ∀ x, act (act (act x)) = x

attribute [instance] Action.field

namespace Action

variable (A : Action)

/-- The image in ℝ of the fixed field. -/
def fixed : Subfield ℝ where
  carrier := {x | ∃ a, A.val a = x ∧ A.act a = a}
  one_mem' := ⟨1, map_one _, map_one _⟩
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, map_add _ _ _, by rw [map_add, ha, hb]⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, map_neg _ _, by rw [map_neg, ha]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, map_mul _ _ _, by rw [map_mul, ha, hb]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨a⁻¹, map_inv₀ _ _, by rw [map_inv₀, ha]⟩

/-- A larger field and an action agreeing on the original field. -/
def Lifts (B : Action) :=
  ∃ j : A.F →+* B.F, (∀ x, B.val (j x) = A.val x) ∧ ∀ x, B.act (j x) = j (A.act x)

theorem refl : A.Lifts A := ⟨RingHom.id _, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {A} {B C : Action}

theorem Lifts.trans (a : A.Lifts B) (b : B.Lifts C) : A.Lifts C := by
  obtain ⟨i, hi, ha⟩ := a
  obtain ⟨j, hj, hb⟩ := b
  exact ⟨j.comp i, fun x ↦ (hj (i x)).trans (hi x),
    fun x ↦ (hb (i x)).trans (congrArg j (ha x))⟩

theorem Lifts.le (h : A.Lifts B) : A.fixed ≤ B.fixed := by
  obtain ⟨i, hi, ha⟩ := h
  rintro _ ⟨x, rfl, hx⟩
  exact ⟨i x, hi x, (ha x).trans (congrArg i hx)⟩

variable (A) {p : ℕ} {a : A.F} {x : ℝ}

lemma signs (hp : p.Prime) {x y : ℝ} (he : x ^ p = y ^ p) : x = y ∨ x = -y := by
  rcases hp.eq_two_or_odd with h | h
  · subst p
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  exact Or.inl ((Nat.odd_iff.mpr h).pow_injective he)

lemma existing (hp : p.Prime) (h : A.act (a ^ p) = a ^ p) : A.act a = a := by
  have eq : A.val (A.act a) ^ p = A.val a ^ p := by
    rw [← map_pow, ← map_pow, ← map_pow, h]
  rcases signs hp eq with he | he
  · exact A.val.injective he
  have e : A.act a = -a := A.val.injective (by rw [map_neg, he])
  have hc := A.cube a
  rw [e, map_neg, e, neg_neg] at hc
  exact hc

lemma adjoin (hp : p.Prime) (ha : A.act a = a) (hx : x ^ p = A.val a)
    (hn : ∀ b, b ^ p ≠ a) :
    ∃ B : Action, A.Lifts B ∧ x ∈ B.fixed := by
  let f := X ^ p - Polynomial.C a
  have : Fact (Irreducible f) := ⟨X_pow_sub_C_irreducible_of_prime hp hn⟩
  have h₁ : f.eval₂ A.val x = 0 := by
    unfold f
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hx, sub_self]
  let j := AdjoinRoot.of f
  let z := AdjoinRoot.root f
  have h₂ : f.eval₂ (j.comp A.act) z = 0 := by
    unfold f
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, ha]
    exact sub_eq_zero.mpr (root_X_pow_sub_C_pow p a)
  let val := AdjoinRoot.lift A.val x h₁
  let act := AdjoinRoot.lift (j.comp A.act) z h₂
  have act_j (b : A.F) : act (j b) = j (A.act b) := AdjoinRoot.lift_of h₂
  have act_z : act z = z := AdjoinRoot.lift_root h₂
  have cube : act.comp (act.comp act) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change act (act (act (j b))) = j b
      rw [act_j, act_j, act_j, A.cube]
    change act (act (act z)) = z
    rw [act_z, act_z, act_z]
  let B : Action := ⟨AdjoinRoot f, val, act, fun b ↦ DFunLike.congr_fun cube b⟩
  exact ⟨B, ⟨j, fun _ ↦ AdjoinRoot.lift_of h₁, act_j⟩,
    ⟨z, AdjoinRoot.lift_root h₁, act_z⟩⟩

theorem step (hp : p.Prime) (hx : x ^ p ∈ A.fixed) :
    ∃ B : Action, A.Lifts B ∧ x ∈ B.fixed := by
  obtain ⟨a, he, ha⟩ := hx
  by_cases h : ∃ b, b ^ p = a
  · obtain ⟨b, rfl⟩ := h
    have hb := A.existing hp ha
    rw [map_pow] at he
    refine ⟨A, A.refl, ?_⟩
    rcases signs hp he.symm with h | h
    · exact ⟨b, h.symm, hb⟩
    exact ⟨-b, by rw [map_neg, ← h], by rw [map_neg, hb]⟩
  exact A.adjoin hp ha he.symm (not_exists.mp h)

theorem tower {L F : Subfield ℝ} (h : L ≤ A.fixed) (t : Tower L F) :
    ∃ B : Action, A.Lifts B ∧ F ≤ B.fixed := by
  induction t with
  | base => exact ⟨A, A.refl, h⟩
  | step _ hp hx ih =>
    obtain ⟨B, u, hb⟩ := ih
    obtain ⟨C, v, hc⟩ := B.step hp (hb hx)
    exact ⟨C, u.trans v, Subfield.closure_le.mpr (Set.insert_subset hc (hb.trans v.le))⟩

end Action
end TensorFit.Radical
