import Subsets

/-! # The Boolean-support tensor and the rank of its slices -/

noncomputable section
namespace DisjointPowers
open Finset Function
variable {d : ℕ}
abbrev Word (d : ℕ) := D d → Side d

theorem realize (s : Finset (D d)) (A : Finset (B d)) (ha : A.Nonempty)
    (hc : A.card ≤ s.card) : ∃ f : D d → B d, s.image f = A := by
  let : Nonempty (↥A) := ⟨⟨_, ha.choose_spec⟩⟩
  obtain ⟨ι⟩ := Embedding.nonempty_of_card_le (α := ↥A) (β := ↥s) (by simpa using hc)
  let f (i : D d) := if hi : i ∈ s then (invFun ι ⟨i,hi⟩).val else ha.choose
  refine ⟨f,?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [show f i = (invFun ι ⟨i,hi⟩).val by simp [f,hi]]
    exact Subtype.property _
  · intro hb
    let a : ↥A := ⟨b,hb⟩
    refine mem_image.mpr ⟨(ι a).val,(ι a).property,?_⟩
    simpa [f,a] using congrArg Subtype.val (leftInverse_invFun ι.injective a)

theorem other (hd : 4 ≤ d) (i : D d) : ∃ j : D d, j ≠ i := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i}) (t := univ) (by simp; omega)
  exact ⟨j,by simpa using hj⟩

theorem third (hd : 4 ≤ d) (i j : D d) : ∃ e : D d, e ≠ i ∧ e ≠ j := by
  obtain ⟨e,_,he⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by
      have := card_insert_le i {j}
      rw [card_singleton] at this
      rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨e,by simpa using he⟩

theorem fourth (hd : 4 ≤ d) (i j e : D d) : ∃ k : D d, k ≠ i ∧ k ≠ j ∧ k ≠ e := by
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j,e}) (t := univ) (by
      have h1 := card_insert_le j {e}
      have h2 := card_insert_le i {j,e}
      rw [card_singleton] at h1
      rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨k,by simpa using hk⟩

def supp (p : Word d) := (univ : Finset (B d)).filter fun b => ∃ i, p i = .inl b

@[simp] theorem mem_supp (p : Word d) (b : B d) : b ∈ supp p ↔ ∃ i, p i = .inl b := by
  simp [supp]

def OldAway (p : Word d) (j : D d) := ∀ i, i ≠ j → ∃ b, p i = .inl b

open scoped Classical in
def T (p : Word d) : ℂ :=
  if ∃ j h, p j = .inr h ∧ OldAway p j ∧ supp p = h.val then 1 else 0

theorem T_bit (p : Word d) : T p = 0 ∨ T p = 1 := by unfold T; split <;> simp

theorem T_old {p : Word d} (h : ∀ i, ∃ b, p i = .inl b) : T p = 0 := by
  apply ite_eq_right
  rintro ⟨j,a,hj,_⟩
  obtain ⟨_,hb⟩ := h j
  simp [hj] at hb

open scoped Classical in
theorem T_at {p : Word d} {j : D d} {h : H d} (hj : p j = .inr h) :
    T p = if OldAway p j ∧ supp p = h.val then 1 else 0 := by
  unfold T
  congr 1
  apply propext
  constructor
  · rintro ⟨k,z,hk,ha,hs⟩
    have : j = k := by
      by_contra hn
      obtain ⟨_,hb⟩ := ha j hn
      simp [hj] at hb
    subst k
    obtain rfl := Sum.inr.inj (hk.symm.trans hj)
    exact ⟨ha,hs⟩
  · exact fun ht => ⟨j,h,hj,ht⟩

theorem T_two {p : Word d} {i j : D d} {h a : H d} (hne : i ≠ j)
    (hi : p i = .inr h) (hj : p j = .inr a) : T p = 0 := by
  rw [T_at hi]
  apply ite_eq_right
  intro h0
  obtain ⟨_,hb⟩ := h0.1 j hne.symm
  simp [hj] at hb

theorem T_symm (p : Word d) (σ : Equiv.Perm (D d)) : T (p ∘ σ) = T p := by
  have hs : supp (p ∘ σ) = supp p := by
    ext b
    rw [mem_supp,mem_supp]
    exact (σ.surjective.exists (p := fun i => p i = .inl b)).symm
  unfold T
  rw [hs]
  congr 1
  apply propext
  constructor
  · rintro ⟨j,h,hj,ha,hb⟩
    refine ⟨σ j,h,hj,?_,hb⟩
    intro i hi
    obtain ⟨l,rfl⟩ := σ.surjective i
    exact ha l (fun he => hi (congrArg σ he))
  · rintro ⟨j,h,hj,ha,hb⟩
    obtain ⟨l,rfl⟩ := σ.surjective j
    exact ⟨l,h,hj,fun i hi => ha (σ i) (σ.injective.ne hi),hb⟩

def slice (e : D d) (a : Side d) (p : Word d) := T (update p e a)

theorem T_mark (e : D d) (f : D d → B d) (h : H d) :
    slice e (.inr h) (fun i => .inl (f i)) =
    if (univ.erase e).image f = h.val then 1 else 0 := by
  let p : Word d := update (fun i => Sum.inl (f i)) e (.inr h)
  have hs : supp p = (univ.erase e).image f := by
    ext b
    rw [mem_supp,mem_image]
    constructor
    · rintro ⟨i,hi⟩
      by_cases he : i = e
      · simp [p,he] at hi
      exact ⟨i,by simp [he],by simpa [p,he] using hi⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i, update_of_ne (mem_erase.mp hi).1 _ _⟩
  have ho : OldAway p e := fun i hi => ⟨f i,update_of_ne hi _ _⟩
  change T p = _
  rw [T_at (show p e = .inr h from update_self _ _ _),hs]
  simp [ho]

def mono (b : B d) : Word d := fun _ => .inl b
def singleZ (b : B d) (j : D d) (z : H d) : Word d := update (mono b) j (.inr z)

theorem T_star (hd : 4 ≤ d) (e j : D d) (he : e ≠ j) (b c : B d) (z : H d) :
    slice e (.inl c) (singleZ b j z) =
    if insert c {b} = z.val then 1 else 0 := by
  let p := update (singleZ b j z) e (Sum.inl c)
  have hj : p j = .inr z := by simp [p,singleZ,he.symm]
  have hcb : ∀ i, i ≠ j → p i = .inl c ∨ p i = .inl b := by
    intro i hi
    by_cases h : i = e
    · left; simp [p,h]
    right; simp [p,singleZ,mono,h,hi]
  have ho : OldAway p j := by
    intro i hi
    rcases hcb i hi with hc|hb
    · exact ⟨_,hc⟩
    · exact ⟨_,hb⟩
  have hs : supp p = insert c {b} := by
    ext x
    simp only [mem_supp,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi⟩
      by_cases heq : i = j
      · simp [heq,hj] at hi
      exact (hcb i heq).imp (fun h => Sum.inl.inj (hi.symm.trans h))
        (fun h => Sum.inl.inj (hi.symm.trans h))
    · rintro (rfl|rfl)
      · exact ⟨e,update_self _ _ _⟩
      obtain ⟨k,hk,hl⟩ := third hd e j
      exact ⟨k,by simp [p,singleZ,mono,hk,hl]⟩
  change T p = _
  rw [T_at hj, hs]
  simp [ho]

def singletonH (hd : 4 ≤ d) (b : B d) : H d :=
  ⟨{b},singleton_nonempty _,by rw [card_singleton]; omega⟩

def pairH (hd : 4 ≤ d) (b c : B d) : H d :=
  ⟨insert b {c}, insert_nonempty _ _, by
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega⟩

theorem T_pivots (hd : 4 ≤ d) (e : D d) : ∃ p, Pivots (slice e) p := by
  classical
  suffices h : ∀ t : Side d, ∃ p, ∀ x, slice e x p = if x = t then 1 else 0 by
    choose p hp using h
    exact ⟨p,fun i j => hp j i⟩
  rintro (b|a)
  · obtain ⟨j,hj⟩ := other hd e
    refine ⟨singleZ b j (singletonH hd b),?_⟩
    rintro (c|z)
    · rw [T_star hd e j hj.symm]
      simp [singletonH]
    · rw [ite_eq_right (by simp)]
      exact T_two (a := singletonH hd b) hj.symm (update_self _ _ _) (by simp [singleZ,hj])
  · obtain ⟨f,hf⟩ := realize (univ.erase e) a.val a.property.1 (by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      have := a.property.2
      omega)
    refine ⟨fun i => .inl (f i),?_⟩
    rintro (c|z)
    · rw [ite_eq_right (by simp)]
      apply T_old
      intro i
      by_cases he : i = e
      · exact ⟨c,by simp [he]⟩
      exact ⟨f i,update_of_ne he _ _⟩
    · rw [T_mark,hf]
      simp [Subtype.ext_iff,eq_comm]

end DisjointPowers
