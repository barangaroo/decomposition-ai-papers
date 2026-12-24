import Slices
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

/-! # The alphabet, the label count and the subset transform -/
noncomputable section
namespace DisjointPowers
open Finset
abbrev D (d : ℕ) := Fin d
abbrev B (d : ℕ) := Fin (d+1)
abbrev H (d : ℕ) := {s : Finset (B d) // s.Nonempty ∧ s.card < d}
abbrev Side (d : ℕ) := B d ⊕ H d
abbrev Lab (d : ℕ) := {s : Finset (B d) // s.Nonempty}
variable {d : ℕ}

def top (d : ℕ) : Lab d := ⟨univ, univ_nonempty⟩

theorem num_lab (d : ℕ) : Fintype.card (Lab d) + 1 = 2^(d+1) := by
  let p := fun s : Finset (B d) => s.Nonempty
  have h := card_filter_add_card_filter_not (s := univ) p
  have he : univ.filter (fun s : Finset (B d) => ¬p s) = {∅} := by
    ext s
    simp [p,Finset.not_nonempty_iff_eq_empty]
  rw [he,card_singleton,card_univ,Fintype.card_finset,Fintype.card_fin] at h
  rw [Fintype.card_subtype]
  exact h

def label (hd : 0 < d) : Option (Side d) → Lab d
  | none => top d
  | some (.inl i) => ⟨({i} : Finset (B d))ᶜ,card_pos.mp (by
      rw [card_compl,Fintype.card_fin,card_singleton]; omega)⟩
  | some (.inr s) => ⟨s.val,s.property.1⟩

theorem num_side (hd : 0 < d) :
    Fintype.card (Side d) + 1 = Fintype.card (Lab d) := by
  have inj : Function.Injective (label hd) := by
    have hc (i : B d) : (({i} : Finset (B d))ᶜ).card = d := by
      rw [card_compl,Fintype.card_fin,card_singleton]; omega
    have hu : (univ : Finset (B d)).card = d + 1 := by simp
    rintro (_|i|a) (_|j|b) he
    all_goals first | rfl | skip
    all_goals
      have hs := congrArg (fun z : Lab d => z.val) he
      simp only [label, top] at hs
    all_goals first
      | solve | simp [show i = j from Finset.singleton_inj.mp (compl_injective hs)]
      | solve | simp [show a = b from Subtype.ext hs]
      | skip
    all_goals
      have h := congrArg Finset.card hs
      simp only [hc,hu] at h
      try have ha := a.property.2
      try have hb := b.property.2
      omega
  have surj : Function.Surjective (label hd) := by
    rintro ⟨s,hs⟩
    by_cases h : s.card < d
    · exact ⟨some (.inr ⟨s,hs,h⟩), rfl⟩
    by_cases he : s = univ
    · subst s; exact ⟨none,rfl⟩
    have hc : sᶜ.card = 1 := by
      have hl : s.card < d+1 := by
        by_contra! hn
        exact he (eq_of_subset_of_card_le (subset_univ _) (by simpa using hn))
      rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    refine ⟨some (.inl i), Subtype.ext ?_⟩
    simp only [label, ← hi, compl_compl]
  simpa only [Fintype.card_option] using Fintype.card_congr
    (Equiv.ofBijective (label hd) ⟨inj,surj⟩)

def wt (s : Finset (B d)) : ℂ := -((-1:ℂ)^s.card)

theorem wt_sq (s : Finset (B d)) : wt s * wt s = 1 := by
  rw [wt, neg_mul_neg, ← mul_pow]
  simp

theorem wt_ne (s : Finset (B d)) : wt s ≠ 0 := by
  exact left_ne_zero_of_mul ((wt_sq s).symm ▸ one_ne_zero)

theorem interval (A H : Finset (B d)) :
    (∑ S : Finset (B d), if A ⊆ S ∧ S ⊆ H then wt S else 0) =
    if A = H then wt H else 0 := by
  by_cases h : A ⊆ H
  · let f (S : Finset (B d)) := if A ⊆ S ∧ S ⊆ H then wt S else 0
    have hx : (∑ S, f S) = ∑ R ∈ (H \ A).powerset, wt A * (-1:ℂ)^R.card := by
      rw [← sum_filter]
      refine (sum_bij (fun R _ => A ∪ R) ?_ ?_ ?_ ?_).symm
      · intro R hR
        rw [mem_powerset] at hR
        exact mem_filter.mpr ⟨mem_univ _,subset_union_left,
          union_subset h (hR.trans sdiff_subset)⟩
      · intro R hR T hT he
        rw [mem_powerset] at hR hT
        have rr : ∀ i ∈ R, i ∉ A := fun i hi => (mem_sdiff.mp (hR hi)).2
        have tt : ∀ i ∈ T, i ∉ A := fun i hi => (mem_sdiff.mp (hT hi)).2
        ext i
        by_cases ha : i ∈ A
        · simp [show i ∉ R from fun hr => rr i hr ha,show i ∉ T from fun ht => tt i ht ha]
        have := Finset.ext_iff.mp he i
        simpa [ha] using this
      · intro S hS
        obtain ⟨ha,hb⟩ := (mem_filter.mp hS).2
        refine ⟨S \ A, mem_powerset.mpr (sdiff_subset_sdiff hb (Subset.refl A)), ?_⟩
        exact union_sdiff_of_subset ha
      · intro R hR
        have hd : Disjoint A R := disjoint_left.mpr fun _ ha hr =>
          (mem_sdiff.mp ((mem_powerset.mp hR) hr)).2 ha
        rw [wt,wt,card_union_of_disjoint hd,pow_add,neg_mul]
    have sum : (∑ R ∈ (H \ A).powerset, (-1:ℂ)^R.card) =
        if H \ A = ∅ then (1:ℂ) else 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := H \ A))
    change (∑ S, f S) = _
    rw [hx,← mul_sum,sum]
    by_cases e : A = H
    · subst A; simp
    have hh : H \ A ≠ ∅ := fun hz => e (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp hz))
    simp [e,hh]
  · have ne : A ≠ H := fun e => h (by rw [e])
    rw [ite_eq_right ne]
    exact sum_eq_zero fun S _ => ite_eq_right fun t => h (t.1.trans t.2)

theorem interval' (A H : Finset (B d)) (ha : A.Nonempty) :
    (∑ S : Lab d, if A ⊆ S.val ∧ S.val ⊆ H then wt S.val else 0) =
    if A = H then wt H else 0 := by
  rw [← interval]
  refine Fintype.sum_of_injective (fun s : Lab d => s.val)
    Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  exact ite_eq_right fun h => hi ⟨⟨i,ha.mono h.1⟩,rfl⟩

theorem total_weight (d : ℕ) : ∑ S : Lab d, wt S.val = 1 := by
  have e : (∑ S : Finset (B d), wt S) = 0 := by
    simpa [show (∅ : Finset (B d)) ≠ univ from
      fun e => by have := congrArg Finset.card e; simp at this] using
      interval (∅ : Finset (B d)) univ
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Finset (B d) => s.Nonempty)] at e
  have hx : (∑ S : {s : Finset (B d) // ¬s.Nonempty}, wt S.val) = -1 := by
    let a : {s : Finset (B d) // ¬s.Nonempty} := ⟨∅,by simp⟩
    rw [sum_eq_single_of_mem a (mem_univ _) (fun t _ ht =>
      (ht (Subtype.ext (not_nonempty_iff_eq_empty.mp t.property))).elim)]
    simp [a,wt]
  rw [hx,← sub_eq_add_neg, sub_eq_zero] at e
  exact e

/-- Every proper subfamily of the last-degree evaluation rows is free.
The omitted label may be arbitrary. -/
theorem label_free {J : Type} [Fintype J] {L : J → Lab d}
    (hin : Function.Injective L) (hc : Fintype.card J < Fintype.card (Lab d))
    (x : J → ℂ) (hx : ∀ A : Lab d, A ≠ top d →
      (∑ j, if A.val ⊆ (L j).val then x j else 0) = 0) :
    ∀ i, x i = 0 := by
  classical
  let a (S : Lab d) := ∑ j, if S.val ⊆ (L j).val then x j else 0
  have aux (P : Lab d) :
      (∑ j, if P = L j then wt (L j).val * x j else 0) =
      wt (top d).val * a (top d) := by
    calc
      _ = ∑ j, ∑ S : Lab d, (if P.val ⊆ S.val then wt S.val else 0) *
        (if S.val ⊆ (L j).val then x j else 0) := by
        refine sum_congr rfl fun j _ => ?_
        have he := congrArg (fun y => y * x j) (interval' P.val (L j).val P.property)
        simp only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,← ite_and] at he ⊢
        simpa only [Subtype.ext_iff,and_comm] using he.symm
      _ = ∑ S : Lab d, (if P.val ⊆ S.val then wt S.val else 0) * a S := by
        rw [sum_comm]
        simp only [a,mul_sum]
      _ = _ := by
        rw [sum_eq_single_of_mem (top d) (mem_univ _) (fun t _ ht => by
          rw [show a t = 0 from hx t ht,mul_zero])]
        simp [top]
  have hmiss : ∃ P, ∀ j, P ≠ L j := by
    by_contra! h
    exact hc.not_ge (Fintype.card_le_of_surjective L fun i => by
      obtain ⟨j,hj⟩ := h i
      exact ⟨j,hj.symm⟩)
  obtain ⟨P,hP⟩ := hmiss
  have h0 := aux P
  simp only [hP, ↓reduceIte,sum_const_zero] at h0
  intro i
  have hi := (aux (L i)).trans h0.symm
  simpa [hin.eq_iff,wt_ne] using hi

end DisjointPowers
