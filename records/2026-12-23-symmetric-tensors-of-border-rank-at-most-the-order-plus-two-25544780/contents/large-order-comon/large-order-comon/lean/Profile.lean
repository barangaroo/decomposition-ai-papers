import Mathlib.Data.Fintype.Card

/-!
# Dimension counting on the slots

Here A is a set of omissions and B a set of further specializations.
The hypotheses are properties of their generic image dimensions. This file
proves the coverage and connectivity assertions from those properties.
-/

namespace SlotTransfer

open Finset

structure Profile (I : Type*) [Fintype I] [DecidableEq I] where
  a : ℕ
  q : ℕ
  r : ℕ
  ρ : ℕ
  pos : 0 < a
  qpos : 0 < q
  size : a + q < Fintype.card I
  bound : r < q + ρ
  rank : Finset I → Finset I → ℕ
  reg : Finset I → I → Prop
  outside : ∀ {A i}, reg A i → i ∉ A
  mono : ∀ {A B i}, A ⊆ B → reg B i → reg A i
  upper : ∀ A : Finset I, A.card = a → rank A ∅ ≤ r
  lower : ∀ A B : Finset I, A.card = a → Disjoint A B → B.card = q → ρ ≤ rank A B
  loss : ∀ {A B : Finset I} {i : I}, A.card = a → Disjoint A B →
    i ∉ A → i ∉ B → ¬reg A i → rank A (insert i B) < rank A B
  exchange : ∀ {i j : I}, i ≠ j → reg ∅ i → reg ∅ j → ∀ B : Finset I,
    i ∉ B → j ∉ B → rank {i} (insert j B) = rank {j} (insert i B)

namespace Profile

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Profile I)

private theorem loses (A : Finset I) (ha : A.card = P.a)
    (none : ∀ i, ¬ P.reg A i) (B : Finset I) (hd : Disjoint A B) :
    P.rank A B + B.card ≤ P.r := by
  induction B using Finset.induction_on with
  | empty => simpa using P.upper A ha
  | @insert i B h ih =>
    obtain ⟨hi, he⟩ := disjoint_insert_right.mp hd
    have hl := P.loss ha he hi h (none i)
    have hs := ih he
    rw [card_insert_of_notMem h]
    omega

theorem available (A : Finset I) (ha : A.card = P.a) : ∃ i, P.reg A i := by
  have hq : P.q ≤ (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, ha]
    have := P.size
    omega
  obtain ⟨B, hs, hb⟩ := exists_subset_card_eq hq
  have hd : Disjoint A B := disjoint_left.mpr fun i hi h => (mem_sdiff.mp (hs h)).2 hi
  by_contra hn
  have ht := P.loses A ha (fun i h => hn ⟨i, h⟩) B hd
  have hlow := P.lower A B ha hd hb
  have := P.bound
  omega

private theorem extend (H : Finset I) (hh : H.card ≤ P.a) : ∃ i, P.reg H i := by
  have h : P.a ≤ (univ : Finset I).card := by
    rw [card_univ]
    have := P.size
    omega
  obtain ⟨A, hs, _, ha⟩ := exists_subsuperset_card_eq (subset_univ H) hh h
  obtain ⟨i, hi⟩ := P.available A ha
  exact ⟨i, P.mono hs hi⟩

theorem cover (j : I) : ∃ i, P.reg {j} i := P.extend {j} (by rw [card_singleton]; exact P.pos)

private theorem two_losses (ha : P.a = 1) {i j : I} (h : i ≠ j)
    (hi : P.reg ∅ i) (hj : P.reg ∅ j) (bad : ¬P.reg {i} j)
    (none : ¬∃ k, P.reg {i} k ∧ P.reg {j} k)
    (B : Finset I) (ib : i ∉ B) (jb : j ∉ B) :
    P.rank {i} (insert j B) + B.card + 1 ≤ P.r := by
  have h1 : ({i} : Finset I).card = P.a := by simp [ha]
  have h2 : ({j} : Finset I).card = P.a := by simp [ha]
  induction B using Finset.induction_on with
  | empty =>
    have hl := P.loss (B := ∅) h1 (by simp) (by simpa using h.symm) (by simp) bad
    have hu := P.upper {i} h1
    simp only [card_empty]
    omega
  | @insert k B hk ih =>
    have ik : i ≠ k := fun he => ib (he ▸ mem_insert_self k B)
    have ib' : i ∉ B := fun h' => ib (mem_insert_of_mem h')
    have jk : j ≠ k := fun he => jb (he ▸ mem_insert_self k B)
    have jb' : j ∉ B := fun h' => jb (mem_insert_of_mem h')
    have bound := ih ib' jb'
    have dec : P.rank {i} (insert j (insert k B)) < P.rank {i} (insert j B) := by
      by_cases ok : P.reg {i} k
      · have no : ¬ P.reg {j} k := fun x => none ⟨k, ok, x⟩
        rw [P.exchange h hi hj _ ib jb, P.exchange h hi hj _ ib' jb', insert_comm]
        exact P.loss h2 (by simp [h.symm, jb']) (by simpa using jk.symm)
          (by simp [ik.symm, hk]) no
      · rw [insert_comm]
        exact P.loss h1 (by simp [h, ib']) (by simpa using ik.symm)
          (by simp [jk.symm, hk]) ok
    rw [card_insert_of_notMem hk]
    omega

theorem connect {i j : I} (hi : P.reg ∅ i) (hj : P.reg ∅ j) :
    i = j ∨ P.reg {j} i ∨ P.reg {i} j ∨ ∃ k, P.reg {i} k ∧ P.reg {j} k := by
  by_cases h : i = j
  · exact Or.inl h
  right
  right
  by_cases bad : P.reg {i} j
  · exact Or.inl bad
  right
  by_cases ha : P.a = 1
  · have hq : P.q - 1 ≤ (univ \ ({i, j} : Finset I)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair h]
      have := P.size
      omega
    obtain ⟨B, hs, hb⟩ := exists_subset_card_eq hq
    have ib : i ∉ B := fun m => (mem_sdiff.mp (hs m)).2 (by simp)
    have jb : j ∉ B := fun m => (mem_sdiff.mp (hs m)).2 (by simp)
    by_contra none
    have ht := P.two_losses ha h hi hj bad none B ib jb
    have he : (insert j B).card = P.q := by
      rw [card_insert_of_notMem jb]
      have := P.qpos
      omega
    have hl := P.lower {i} (insert j B) (by simp [ha]) (by simp [h, ib]) he
    have := P.bound
    omega
  · have hc : ({i, j} : Finset I).card ≤ P.a := by
      rw [card_pair h]
      have := P.pos
      omega
    obtain ⟨k, hk⟩ := P.extend {i, j} hc
    exact ⟨k, P.mono (by simp) hk, P.mono (by simp) hk⟩

end Profile

end SlotTransfer
