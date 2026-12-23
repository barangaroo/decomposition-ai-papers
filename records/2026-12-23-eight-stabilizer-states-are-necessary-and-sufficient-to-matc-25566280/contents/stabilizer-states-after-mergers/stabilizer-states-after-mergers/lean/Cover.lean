import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A small separating cut for each simulator

A signed cut inequality can have many terms. If the large terms have suitably tight
submodular inequalities at the target, one small cut separates all pairs covered by a
single simulator. We allow uniform error on accessible cuts.

The hypotheses are statements about real-valued set functions. The mathematical note
derives them for stabilizer states and checks the finite target table separately.
-/

open Finset
namespace MergerCover

variable {V : Type*} [DecidableEq V]

/-- The simulator agrees to tolerance ε on all cuts that keep x and y together. -/
def Matches (h s : Finset V → ℝ) (ε : ℝ) (x y : V) : Prop :=
  ∀ A, (x ∈ A ↔ y ∈ A) → h A - ε ≤ s A ∧ s A ≤ h A + ε

omit [DecidableEq V] in
theorem Matches.symm {h s : Finset V → ℝ} {ε : ℝ} {x y : V}
    (m : Matches h s ε x y) : Matches h s ε y x :=
  fun A a ↦ m A a.symm

/-- A positive term contributes +s(A), a negative one contributes -s(A). -/
structure Term (V : Type*) where
  cut : Finset V
  pos : Bool

noncomputable def Term.value (t : Term V) (s : Finset V → ℝ) : ℝ :=
  if t.pos then s t.cut else -s t.cut

/-- The terms affected by the three other corners of a submodular square cost 3ε. -/
noncomputable def Term.loss (t : Term V) (ε : ℝ) : ℝ :=
  if t.cut.card ≤ 3 then ε else 3 * ε

def Submod (s : Finset V → ℝ) : Prop :=
  ∀ A B, s (A ∩ B) + s (A ∪ B) ≤ s A + s B

/-- Only the sign relevant to the inequality needs a tight square. -/
def Tight (h : Finset V → ℝ) (t : Term V) : Prop :=
  3 < t.cut.card →
    if t.pos then
      ∀ y ∉ t.cut, ∀ z ∉ t.cut, y ≠ z →
        h (insert y t.cut) + h (insert z t.cut) =
          h t.cut + h (insert y (insert z t.cut))
    else
      ∀ x ∈ t.cut, ∀ z ∉ t.cut,
        h t.cut + h (insert z (t.cut.erase x)) =
          h (t.cut.erase x) + h (insert z t.cut)

variable {h s : Finset V → ℝ} {ε : ℝ}

/-- A large positive term cannot be too high if two outside endpoints are revealed. -/
theorem upper_square (hs : Submod s) {A : Finset V} {x y w z : V} (hx : x ∈ A)
    (hw : w ∈ A) (_hy : y ∉ A) (_hz : z ∉ A) (hne : y ≠ z)
    (m : Matches h s ε x y) (m' : Matches h s ε w z)
    (eq : h (insert y A) + h (insert z A) = h A + h (insert y (insert z A))) :
    s A ≤ h A + 3 * ε := by
  have u := (m (insert y A) (by simp [hx])).2
  have v := (m' (insert z A) (by simp [hw])).2
  have t := (m (insert y (insert z A)) (by simp [hx])).1
  have sub := hs (insert y A) (insert z A)
  have hi : insert y A ∩ insert z A = A := by
    ext i
    simp only [mem_inter, mem_insert]
    grind
  have hu : insert y A ∪ insert z A = insert y (insert z A) := by
    ext i
    simp only [mem_union, mem_insert]
    tauto
  rw [hi, hu] at sub
  linarith

/-- A large negative term cannot be too low under the opposite tightness condition. -/
theorem lower_square (hs : Submod s) {A : Finset V} {x y w z : V} (hx : x ∈ A)
    (hw : w ∈ A) (hy : y ∉ A) (hz : z ∉ A) (hne : y ≠ z)
    (m : Matches h s ε x y) (m' : Matches h s ε w z)
    (eq : h A + h (insert z (A.erase x)) = h (A.erase x) + h (insert z A)) :
    h A - 3 * ε ≤ s A := by
  have u := (m (A.erase x) (by simp [hy])).1
  have v := (m' (insert z A) (by simp [hw])).1
  have t := (m (insert z (A.erase x)) (by grind)).2
  have sub := hs A (insert z (A.erase x))
  rw [inter_insert_of_notMem hz, inter_eq_right.mpr (erase_subset x A), union_insert,
    union_eq_left.mpr (erase_subset x A)] at sub
  linarith

variable [Fintype V]

/-- If one term exceeds its allowance, all matched pairs split one set of size at most 3.
For a large cut even a singleton (or the empty set if there are no matches) suffices. -/
theorem term_separator (hε : 0 ≤ ε) (hs : Submod s) (t : Term V) (ht : Tight h t)
    (gap : t.value h + t.loss ε < t.value s) :
    ∃ D : Finset V, D.card ≤ 3 ∧ ∀ x y, Matches h s ε x y → ¬ (x ∈ D ↔ y ∈ D) := by
  classical
  let A := t.cut
  have cross : ∀ x y, Matches h s ε x y → ¬ (x ∈ A ↔ y ∈ A) := by
    intro x y m heq
    obtain ⟨lo, hi⟩ := m A heq
    unfold A at lo hi
    unfold Term.value Term.loss at gap
    split_ifs at gap <;> linarith
  by_cases small : A.card ≤ 3
  · exact ⟨A, small, cross⟩
  have tight := ht (lt_of_not_ge small)
  let D := univ.filter (fun y ↦ y ∉ A ∧ ∃ x ∈ A, Matches h s ε x y)
  have lone : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro y h1 z h2
    obtain ⟨hy, x, hx, m⟩ := (mem_filter.mp h1).2
    obtain ⟨hz, w, hw, m'⟩ := (mem_filter.mp h2).2
    by_contra hne
    unfold Term.loss Term.value at gap
    rw [ite_eq_right small] at gap
    by_cases hp : t.pos = true
    · rw [ite_eq_left hp] at tight
      rw [ite_eq_left hp, ite_eq_left hp] at gap
      exact gap.not_ge (upper_square hs hx hw hy hz hne m m' (tight y hy z hz hne))
    · rw [ite_eq_right hp] at tight
      rw [ite_eq_right hp, ite_eq_right hp] at gap
      have lo := lower_square hs hx hw hy hz hne m m' (tight x hx z hz)
      unfold A at lo
      linarith
  refine ⟨D, by omega, ?_⟩
  intro x y m eq
  have ne := cross x y m
  by_cases hx : x ∈ A
  · have hy : y ∉ A := fun h' ↦ ne (iff_of_true hx h')
    have yD : y ∈ D := mem_filter.mpr ⟨mem_univ _, hy, x, hx, m⟩
    exact (mem_filter.mp (eq.mpr yD)).2.1 hx
  · have hy : y ∈ A := by tauto
    have xD : x ∈ D := mem_filter.mpr ⟨mem_univ _, hx, y, hy, m.symm⟩
    exact (mem_filter.mp (eq.mp xD)).2.1 hy

variable {I K : Type*} [Fintype I] [Fintype K]

/-- If the signed sum has a larger gap than the error budget, one term must exceed it. -/
theorem score_separator (hε : 0 ≤ ε) (hs : Submod s) (T : I → Term V)
    (ht : ∀ i, Tight h (T i))
    (gap : (∑ i, (T i).value h) + (∑ i, (T i).loss ε) < ∑ i, (T i).value s) :
    ∃ D : Finset V, D.card ≤ 3 ∧ ∀ x y, Matches h s ε x y → ¬ (x ∈ D ↔ y ∈ D) := by
  have ex : ∃ i, (T i).value h + (T i).loss ε < (T i).value s := by
    by_contra! hall
    apply gap.not_ge
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ hall i
  obtain ⟨i, hi⟩ := ex
  exact term_separator hε hs _ (ht i) hi

/-- Different signatures require at least two ones apiece except at the empty
signature and the singleton signatures. Each exception can occur at most once. -/
theorem separating_count (D : K → Finset V) (hd : ∀ k, (D k).card ≤ 3)
    (sep : ∀ x y : V, x ≠ y → ∃ k, ¬ (x ∈ D k ↔ y ∈ D k)) :
    2 * Fintype.card V ≤ 2 + 4 * Fintype.card K := by
  classical
  let σ : V → Finset K := fun x ↦ univ.filter fun k ↦ x ∈ D k
  have inj : Function.Injective σ := by
    intro x y heq
    by_contra ne
    obtain ⟨k, hk⟩ := sep x y ne
    exact hk (by simpa [σ] using (show k ∈ σ x ↔ k ∈ σ y by rw [heq]))
  have one (A : Finset K) : (∑ x, if σ x = A then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    exact card_le_one.mpr fun x hx y hy ↦
      inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have count : (∑ x, (σ x).card) ≤ 3 * Fintype.card K := by
    simp only [σ, card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : K, 3 := by
        apply sum_le_sum
        intro k _
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
        exact hd k
      _ = _ := by simp [Nat.mul_comm]
  have zero : (∑ x, if σ x = ∅ then 2 else 0) ≤ 2 := by
    calc
      _ = 2 * (∑ x, if σ x = ∅ then 1 else 0) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        split <;> simp
      _ ≤ 2 := by have := one ∅; omega
  have singles :
      (∑ x, ∑ k, if σ x = {k} then 1 else 0) ≤ Fintype.card K := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : K, 1 := sum_le_sum fun k _ ↦ one {k}
      _ = _ := by simp
  have per (x : V) :
      2 ≤ (σ x).card + (if σ x = ∅ then 2 else 0) + ∑ k, if σ x = {k} then 1 else 0 := by
    by_cases h0 : σ x = ∅
    · simp [h0]
    by_cases h1 : (σ x).card = 1
    · obtain ⟨k, hk⟩ := card_eq_one.mp h1
      have he : 1 ≤ ∑ j, if σ x = {j} then 1 else 0 := by
        rw [← card_filter]
        exact card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      omega
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega
  have main := sum_le_sum (s := univ) (fun x _ ↦ per x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at main
  omega

/-- Robust covering bound for any family of real submodular profiles on 16 labels.
The input list may repeat terms. The budget is ε for a small term and 3ε otherwise. -/
theorem eight_le (n : Fintype.card V = 16) (hε : 0 ≤ ε) (T : I → Term V)
    (ht : ∀ i, Tight h (T i))
    (neg : (∑ i, (T i).value h) + (∑ i, (T i).loss ε) < 0)
    (sims : K → Finset V → ℝ) (hs : ∀ k, Submod (sims k))
    (valid : ∀ k, 0 ≤ ∑ i, (T i).value (sims k))
    (cover : ∀ x y, x ≠ y → ∃ k, Matches h (sims k) ε x y) :
    8 ≤ Fintype.card K := by
  classical
  have localCut (k : K) :=
    score_separator hε (hs k) T ht (lt_of_lt_of_le neg (valid k))
  choose D hD hm using localCut
  have bound := separating_count D hD (by
    intro x y hxy
    obtain ⟨k, hk⟩ := cover x y hxy
    exact ⟨k, hm k x y hk⟩)
  omega

end MergerCover

#print axioms MergerCover.eight_le
