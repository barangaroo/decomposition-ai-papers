import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A local law for odd independence on a graph times an odd cycle.
The off-diagonal entries of the square of the adjacency matrix vanish mod two.
The layer hypotheses record exactly the parity equations used at neighbours of
a selected vertex, and vertical independence. -/
namespace CycleSpacing

variable {V : Type*} [Fintype V] {n : ℕ}
local notation "F" => ZMod 2

def act (a : V → V → F) (v : V → F) (x : V) : F := ∑ y, a x y * v y

structure Layers (a : V → V → F) (s : ZMod n → V → F) : Prop where
  symm : ∀ x y, a x y = a y x
  common : ∀ x z, x ≠ z → ∑ y, a x y * a y z = 0
  separate : ∀ i x, s i x = 1 → s (i + 1) x ≠ 1
  counted : ∀ i x,
    s (i - 1) x = 1 ∨ s (i + 1) x = 1 ∨ (∃ y, a x y ≠ 0 ∧ s i y = 1) →
    s (i - 1) x + s (i + 1) x + act a (s i) x = 1

variable {a : V → V → F} {s : ZMod n → V → F}

theorem Layers.vertical (h : Layers a s) (i : ZMod n) (x : V) (hx : s i x = 1) :
    s (i - 2) x + act a (s (i - 1)) x = 0 ∧
    s (i + 2) x + act a (s (i + 1)) x = 0 := by
  have l := h.counted (i-1) x (Or.inr (Or.inl (by simpa)))
  have r := h.counted (i+1) x (Or.inl (by simpa))
  rw [sub_sub, one_add_one_eq_two, sub_add_cancel, hx, add_right_comm] at l
  rw [add_sub_cancel_right, hx, add_assoc i 1 1, one_add_one_eq_two, add_assoc, add_comm 1] at r
  exact ⟨add_right_cancel (l.trans (zero_add _).symm),
    add_right_cancel (r.trans (zero_add _).symm)⟩

theorem diagonal (h : Layers a s) (i : ZMod n) (x : V) (hx : s i x = 1) :
    act a (act a (s i)) x = ∑ y, a x y := by
  unfold act
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_eq_single x, hx, mul_one]
  · apply Finset.sum_congr rfl
    intro y _
    rw [h.symm y x]
    exact (by decide : ∀ z : F, z * z = z) _
  · intro z _ he
    rw [h.common x z (Ne.symm he), zero_mul]
  · simp

theorem conserved (h : Layers a s) (i : ZMod n) (x : V) (hx : s i x = 1) :
    s (i - 2) x = s (i + 2) x := by
  have step : act a (s (i - 1)) x + act a (s (i + 1)) x + act a (act a (s i)) x =
      ∑ y, a x y := by
    unfold act
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : a x y = 0
    · simp [hy]
    have he := h.counted i y (Or.inr (Or.inr ⟨x, by rw [h.symm]; exact hy, hx⟩))
    unfold act at he
    rw [← mul_add, ← mul_add, he, mul_one]
  rw [diagonal h i x hx] at step
  have hz := add_right_cancel (step.trans (zero_add _).symm)
  obtain ⟨l,r⟩ := h.vertical i x hx
  exact (by decide : ∀ u v p q : F, u + p = 0 → v + q = 0 → p + q = 0 → u = v)
    _ _ _ _ l r hz

theorem spacing (h : Layers a s) (hn : Odd n) (i : ZMod n) (x : V) (hi : s i x = 1) :
    s (i + 2) x ≠ 1 := by
  intro hj
  have advance (k : ℕ) : s (i + 2 * k) x = 1 ∧ s (i + 2 * k + 2) x = 1 := by
    induction k with
    | zero => simpa using And.intro hi hj
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨ih.2, ?_⟩
      rw [← conserved h _ x ih.2, add_sub_cancel_right]
      exact ih.1
  obtain ⟨k, hk⟩ := hn
  have e : i + 2 * (k : ZMod n) + 1 = i := by
    rw [add_assoc, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hk]
    simp
  exact h.separate _ x (advance k).1 (by rw [e]; exact hi)

def flag (s : ZMod n → V → F) (i : ZMod n) (x : V) : ℕ :=
  if s i x = 1 then 1 else 0

theorem bound [NeZero n] (h : Layers a s) (hn : Odd n) :
    (∑ i, ∑ x, flag s i x) ≤ Fintype.card V * (n / 3) := by
  have column (x : V) : (∑ i, flag s i x) ≤ n / 3 := by
    have localBound (i : ZMod n) : flag s i x + flag s (i + 1) x + flag s (i + 2) x ≤ 1 := by
      by_cases hi : s i x = 1
      · simp [flag, hi, h.separate _ _ hi, spacing h hn i x hi]
      by_cases hj : s (i + 1) x = 1
      · have hk := h.separate _ _ hj
        rw [add_assoc, one_add_one_eq_two] at hk
        simp [flag, hi, hj, hk]
      simp [flag, hi, hj]
      split <;> decide
    have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => localBound i
    have perm (t : ZMod n) : (∑ i, flag s (i+t) x) = ∑ i, flag s i x :=
      Equiv.sum_comp (Equiv.addRight t) (fun i => flag s i x)
    simp only [Finset.sum_add_distrib, perm, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one] at total
    omega
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ => column x)

end CycleSpacing

#print axioms CycleSpacing.bound
