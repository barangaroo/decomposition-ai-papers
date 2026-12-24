import Mathlib

/-!
# Odd targets between 3N/2 and 2N for an odd cutoff N (Theorem 8 of the paper)

`SS A t` : `t` is a sum of distinct elements of `A`.

This file is self-contained: it repeats, with their proofs, the definitions and lemmas of
`Erdos361OddN.lean` (Lemma U, the main case, Lemmas P1 and L2, Theorems O and E) and of
`Erdos361E2.lean` (Lemmas T, R6, R and Theorem E2) in its own namespace, and then proves Lemma S
(`oneStruct`), Lemma NA (`mainCase2`, `caseNA`), Lemmas Te, To, Q (`lemmaTeven`, `lemmaTodd`,
`lemmaQ`), Theorem 8 (`theoremOH`), Corollary 9 for odd N (`theoremFull`, `exact_value`) and
Corollary 10 (`conj94`).
-/

namespace Erdos361OddHigh

open Finset

def SS (A : Finset ℕ) (t : ℕ) : Prop := ∃ S ⊆ A, S.sum id = t

lemma SS.mono {A B : Finset ℕ} {t : ℕ} (h : A ⊆ B) (hs : SS A t) : SS B t := by
  obtain ⟨S, hS, rfl⟩ := hs
  exact ⟨S, hS.trans h, rfl⟩

lemma ss2 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    SS A (a + b) := by
  refine ⟨{a, b}, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.sum_pair hab]; rfl

lemma ss3 {A : Finset ℕ} {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : SS A (a + b + c) := by
  refine ⟨{a, b, c}, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; simp; ring

/-- Add one more element outside the witness. -/
lemma ss_add {A : Finset ℕ} {s y : ℕ} (S : Finset ℕ) (hS : S ⊆ A) (hs : S.sum id = s)
    (hy : y ∈ A) (hyS : y ∉ S) : SS A (s + y) := by
  refine ⟨insert y S, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_insert] at hx; rcases hx with rfl | hx
    · exact hy
    · exact hS hx
  · rw [Finset.sum_insert hyS, ← hs]; simp; ring

/-! ## Lemma U -/

/-- Lemma U. `L` has least element `d`, contains `h`, meets every pair `{x, 2h-x}` (`1 ≤ x < h`),
lies in `[1, 2h-1]`, and `2h` is not a subset sum. Then every `2h+j`, `1 ≤ j ≤ d`, is a subset
sum, except possibly when `h = 4` and `2, 5, 7 ∈ L`. -/
theorem lemmaU (L : Finset ℕ) (h d : ℕ) (h3 : 3 ≤ h) (hh : h ∈ L) (hd : d ∈ L)
    (hdmin : ∀ x ∈ L, d ≤ x) (hpos : ∀ x ∈ L, 1 ≤ x)
    (hcov : ∀ x, 1 ≤ x → x < h → x ∈ L ∨ 2 * h - x ∈ L)
    (hfree : ¬ SS L (2 * h)) :
    (∀ j, 1 ≤ j → j ≤ d → SS L (2 * h + j)) ∨ (h = 4 ∧ 2 ∈ L ∧ 5 ∈ L ∧ 7 ∈ L) := by
  have hdh : d ≤ h := hdmin h hh
  have hd1 : 1 ≤ d := hpos d hd
  -- F1: below d nothing is in L, so the partners are
  have F1 : ∀ x, 1 ≤ x → x < d → 2 * h - x ∈ L := by
    intro x hx1 hxd
    rcases hcov x hx1 (by omega) with hx | hx
    · exact absurd (hdmin x hx) (by omega)
    · exact hx
  -- part (i): j < d
  have partI : ∀ j, 1 ≤ j → j < d → SS L (2 * h + j) := by
    intro j hj1 hjd
    have hm : 2 * h - (d - j) ∈ L := F1 (d - j) (by omega) (by omega)
    have := ss2 hd hm (by omega)
    have e : d + (2 * h - (d - j)) = 2 * h + j := by omega
    rwa [e] at this
  -- part (ii): j = d, or the exception
  have partII : SS L (2 * h + d) ∨ (h = 4 ∧ 2 ∈ L ∧ 5 ∈ L ∧ 7 ∈ L) := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · -- d = 1
      have hd1' : d = 1 := by omega
      subst hd1'
      rcases hcov (h - 1) (by omega) (by omega) with hx | hx
      · exfalso; apply hfree
        have := ss3 hd hx hh (by omega) (by omega) (by omega)
        have e : 1 + (h - 1) + h = 2 * h := by omega
        rwa [e] at this
      · left
        have e : 2 * h - (h - 1) = h + 1 := by omega
        rw [e] at hx
        have := ss2 hh hx (by omega)
        have e2 : h + (h + 1) = 2 * h + 1 := by omega
        rwa [e2] at this
    rcases Nat.lt_or_ge d h with hdlt | hdge
    · -- 2 ≤ d < h
      rcases hcov (h - d) (by omega) (by omega) with hx | hx
      · -- h - d ∈ L
        have hle : d ≤ h - d := hdmin _ hx
        rcases Nat.lt_or_ge d (h - d) with hlt | hge
        · exfalso; apply hfree
          have := ss3 hd hx hh (by omega) (by omega) (by omega)
          have e : d + (h - d) + h = 2 * h := by omega
          rwa [e] at this
        · -- h = 2 d
          have h2d : h = 2 * d := by omega
          have h4 : 4 * d - 1 ∈ L := by
            have := F1 1 (le_refl 1) (by omega)
            have e : 2 * h - 1 = 4 * d - 1 := by omega
            rwa [e] at this
          rcases Nat.lt_or_ge d 3 with hd3 | hd3
          · -- d = 2, h = 4
            have hd2' : d = 2 := by omega
            subst hd2'
            have hh4 : h = 4 := by omega
            subst hh4
            rcases hcov 3 (by omega) (by omega) with h3L | h5L
            · left
              have := ss2 h3L h4 (by omega)
              simpa using this
            · right
              refine ⟨rfl, hd, by simpa using h5L, by simpa using h4⟩
          · left
            rcases hcov (d + 1) (by omega) (by omega) with hy | hy
            · have := ss2 hy h4 (by omega)
              have e : d + 1 + (4 * d - 1) = 2 * h + d := by omega
              rwa [e] at this
            · have hy' : 3 * d - 1 ∈ L := by
                have e : 2 * h - (d + 1) = 3 * d - 1 := by omega
                rwa [e] at hy
              rcases hcov (2 * d - 1) (by omega) (by omega) with hz | hz
              · have hw : 3 * d + 1 ∈ L := by
                  have := F1 (d - 1) (by omega) (by omega)
                  have e : 2 * h - (d - 1) = 3 * d + 1 := by omega
                  rwa [e] at this
                have := ss2 hz hw (by omega)
                have e : 2 * d - 1 + (3 * d + 1) = 2 * h + d := by omega
                rwa [e] at this
              · have hz' : 2 * d + 1 ∈ L := by
                  have e : 2 * h - (2 * d - 1) = 2 * d + 1 := by omega
                  rwa [e] at hz
                have := ss2 hz' hy' (by omega)
                have e : 2 * d + 1 + (3 * d - 1) = 2 * h + d := by omega
                rwa [e] at this
      · -- h + d ∈ L
        left
        have e : 2 * h - (h - d) = h + d := by omega
        rw [e] at hx
        have := ss2 hh hx (by omega)
        have e2 : h + (h + d) = 2 * h + d := by omega
        rwa [e2] at this
    · -- d = h
      have hdh' : d = h := by omega
      subst hdh'
      left
      have ha := F1 (d - 1) (by omega) (by omega)
      have hb := F1 1 (le_refl 1) (by omega)
      have e1 : 2 * d - (d - 1) = d + 1 := by omega
      rw [e1] at ha
      have := ss2 ha hb (by omega)
      have e : d + 1 + (2 * d - 1) = 2 * d + d := by omega
      rwa [e] at this
  rcases partII with hII | hII
  · left
    intro j hj1 hjd
    rcases Nat.lt_or_ge j d with hjd' | hjd'
    · exact partI j hj1 hjd'
    · have : j = d := by omega
      subst this; exact hII
  · right; exact hII

/-! ## The main case (Steps 3–5 of the proof) -/

/-- The main case is impossible. Here `u = 2h`, `t = N + 2h`, `m = (t-1)/2`. Hypotheses: `A ⊆ [1,N]`,
`N ∈ A`, `h ∈ A`, `A` meets every pair `{x, 2h-x}` (`1 ≤ x < h`) and every pair `{y, t-y}` in `[2h, N]`,
`2h ∉ A`, and `t` is not a subset sum. -/
theorem mainCase (A : Finset ℕ) (N h : ℕ) (h3 : 3 ≤ h) (hN : 4 * h + 1 ≤ N) (hNodd : N % 2 = 1)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hNA : N ∈ A) (hhA : h ∈ A)
    (hLcov : ∀ x, 1 ≤ x → x < h → x ∈ A ∨ 2 * h - x ∈ A)
    (hHcov : ∀ y, 2 * h ≤ y → y ≤ N → y ∈ A ∨ N + 2 * h - y ∈ A)
    (huA : 2 * h ∉ A) (havoid : ¬ SS A (N + 2 * h)) : False := by
  set m := (N + 2 * h - 1) / 2 with hm
  have hm2 : 2 * m + 1 = N + 2 * h := by omega
  have hm3 : 3 * h ≤ m := by omega
  have hmN : m < N := by omega
  -- closure of the lower half (Step 3)
  have C : ∀ s, 2 * h ≤ s → s ≤ m → ∀ S ⊆ A, (∀ x ∈ S, x ≤ m) → S.sum id = s → s ∈ A := by
    intro s hs1 hs2 S hSA hSm hSs
    by_contra hsA
    rcases hHcov s hs1 (by omega) with h' | hy
    · exact hsA h'
    · apply havoid
      have hyS : N + 2 * h - s ∉ S := by
        intro hin; have := hSm _ hin; omega
      have := ss_add S hSA hSs hy hyS
      have e : s + (N + 2 * h - s) = N + 2 * h := by omega
      rwa [e] at this
  have P : ∀ a b, a ∈ A → b ∈ A → a ≠ b → a ≤ m → b ≤ m → 2 * h ≤ a + b → a + b ≤ m →
      a + b ∈ A := by
    intro a b ha hb hab ham hbm h1 h2
    refine C (a + b) h1 h2 {a, b} ?_ ?_ ?_
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hab]; rfl
  -- the small part L
  set L := A.filter (· < 2 * h) with hLdef
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hhL : h ∈ L := by rw [Finset.mem_filter]; exact ⟨hhA, by omega⟩
  have hLne : L.Nonempty := ⟨h, hhL⟩
  set d := L.min' hLne with hddef
  have hdL : d ∈ L := Finset.min'_mem L hLne
  have hdmin : ∀ x ∈ L, d ≤ x := fun x hx => Finset.min'_le L x hx
  have hdA : d ∈ A := hLA hdL
  have hd2h : d < 2 * h := (Finset.mem_filter.mp hdL).2
  have hpos : ∀ x ∈ L, 1 ≤ x := fun x hx => (hA x (hLA hx)).1
  have hd1 : 1 ≤ d := hpos d hdL
  have hcovL : ∀ x, 1 ≤ x → x < h → x ∈ L ∨ 2 * h - x ∈ L := by
    intro x hx1 hxh
    rcases hLcov x hx1 hxh with hx | hx
    · left; rw [Finset.mem_filter]; exact ⟨hx, by omega⟩
    · right; rw [Finset.mem_filter]; exact ⟨hx, by omega⟩
  have hfree : ¬ SS L (2 * h) := by
    rintro ⟨S, hSL, hSs⟩
    apply havoid
    have hNS : N ∉ S := by
      intro hin; have := (Finset.mem_filter.mp (hSL hin)).2; omega
    have := ss_add S (hSL.trans hLA) hSs hNA hNS
    rwa [add_comm] at this
  have Csmall : ∀ s, 2 * h ≤ s → s ≤ m → SS L s → s ∈ A := by
    rintro s hs1 hs2 ⟨S, hSL, hSs⟩
    refine C s hs1 hs2 S (hSL.trans hLA) ?_ hSs
    intro x hx; have := (Finset.mem_filter.mp (hSL hx)).2; omega
  rcases lemmaU L h d h3 hhL hdL hdmin hpos hcovL hfree with hU | ⟨h4, h2L, h5L, h7L⟩
  · -- general case: every integer of [2h+1, m] is in A (Step 5)
    have hall : ∀ k, 2 * h + 1 + k ≤ m → 2 * h + 1 + k ∈ A := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.lt_or_ge k d with hkd | hkd
        · have hs := hU (k + 1) (by omega) (by omega)
          rw [show 2 * h + (k + 1) = 2 * h + 1 + k by omega] at hs
          exact Csmall _ (by omega) hk hs
        · have hprev := ih (k - d) (by omega) (by omega)
          have := P (2 * h + 1 + (k - d)) d hprev hdA (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have e : 2 * h + 1 + (k - d) + d = 2 * h + 1 + k := by omega
          rwa [e] at this
    have hmA : m ∈ A := by
      have := hall (m - (2 * h + 1)) (by omega)
      have e : 2 * h + 1 + (m - (2 * h + 1)) = m := by omega
      rwa [e] at this
    have hm'A : m + 1 - h ∈ A := by
      have := hall (m + 1 - h - (2 * h + 1)) (by omega)
      have e : 2 * h + 1 + (m + 1 - h - (2 * h + 1)) = m + 1 - h := by omega
      rwa [e] at this
    apply havoid
    have := ss3 hmA hm'A hhA (by omega) (by omega) (by omega)
    have e : m + (m + 1 - h) + h = N + 2 * h := by omega
    rwa [e] at this
  · -- the exception h = 4, L ⊇ {2,4,5,7}
    subst h4
    have h2 := hLA h2L; have h5 := hLA h5L; have h7 := hLA h7L
    have h9 : 9 ∈ A := P 2 7 h2 h7 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h11 : 11 ∈ A := P 4 7 hhA h7 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h12 : 12 ∈ A := P 5 7 h5 h7 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hall : ∀ k, 11 + k ≤ m → 11 + k ∈ A := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · interval_cases k
          · exact h11
          · exact h12
        · have hprev := ih (k - 2) (by omega) (by omega)
          have := P (11 + (k - 2)) 2 hprev h2 (by omega) (by omega) (by omega) (by omega)
            (by omega)
          have e : 11 + (k - 2) + 2 = 11 + k := by omega
          rwa [e] at this
    apply havoid
    rcases Nat.lt_or_ge m 14 with hm14 | hm14
    · rcases Nat.lt_or_ge m 13 with hm13 | hm13
      · have hm12 : m = 12 := by omega
        have := ss3 h12 h9 hhA (by omega) (by omega) (by omega)
        have e : 12 + 9 + 4 = N + 2 * 4 := by omega
        rwa [e] at this
      · have hm13' : m = 13 := by omega
        have h13 := hall 2 (by omega)
        have := ss3 h13 h9 h5 (by omega) (by omega) (by omega)
        have e : 11 + 2 + 9 + 5 = N + 2 * 4 := by omega
        rwa [e] at this
    · have hmA := hall (m - 11) (by omega)
      have hm3A := hall (m - 14) (by omega)
      have := ss3 hmA hm3A hhA (by omega) (by omega) (by omega)
      have e : 11 + (m - 11) + (11 + (m - 14)) + 4 = N + 2 * 4 := by omega
      rwa [e] at this

/-! ## Reflection counting (the pairing argument of P1) -/

/-- `X ⊆ [a,b]` with no two distinct elements summing to `a+b`; `Z ⊆ [a,b]` is a set of points `z`
with `z ∉ X` and `a+b-z ∉ X`. Then `2|X| + |Z| ≤ (b+1-a) + #{x ∈ X : 2x = a+b}`. -/
lemma refl_main (X Z : Finset ℕ) (a b : ℕ) (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b)
    (hfree : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ a + b)
    (hZ : ∀ z ∈ Z, a ≤ z ∧ z ≤ b) (hZX : ∀ z ∈ Z, z ∉ X ∧ a + b - z ∉ X) :
    2 * X.card + Z.card ≤ (b + 1 - a) + (X.filter (fun x => 2 * x = a + b)).card := by
  set I := X.image (fun x => a + b - x) with hI
  have hIcard : I.card = X.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have := hX x hx; have := hX y hy; simp only at hxy; omega
  have hinter : X ∩ I ⊆ X.filter (fun x => 2 * x = a + b) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    obtain ⟨hxX, hxI⟩ := hx
    rw [Finset.mem_image] at hxI
    obtain ⟨y, hyX, hyx⟩ := hxI
    rw [Finset.mem_filter]
    refine ⟨hxX, ?_⟩
    have hy := hX y hyX
    by_contra hne
    exact hfree x hxX y hyX (by omega) (by omega)
  have hdisj : Disjoint (X ∪ I) Z := by
    rw [Finset.disjoint_left]
    intro z hz hzZ
    obtain ⟨h1, h2⟩ := hZX z hzZ
    rw [Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact h1 hz
    · rw [Finset.mem_image] at hz
      obtain ⟨y, hyX, hyz⟩ := hz
      have hy := hX y hyX
      have : a + b - z = y := by omega
      exact h2 (this ▸ hyX)
  have hsub : (X ∪ I) ∪ Z ⊆ Finset.Icc a b := by
    intro z hz
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact hX z hz
      · rw [Finset.mem_image] at hz
        obtain ⟨y, hyX, rfl⟩ := hz
        have := hX y hyX; omega
    · exact hZ z hz
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at h1
  have h2 := Finset.card_union_add_card_inter X I
  have h3 := Finset.card_le_card hinter
  omega

lemma fixed_card_le_one (X : Finset ℕ) (c : ℕ) : (X.filter (fun x => 2 * x = c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  omega

lemma fixed_card_odd (X : Finset ℕ) (c : ℕ) (hc : c % 2 = 1) :
    (X.filter (fun x => 2 * x = c)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _; omega

/-! ## Lemma P1 -/

/-- Lemma P1: `t` odd, `A ⊆ [1,M]`, `M ∈ A`, `M+1 ≤ t ≤ 2M`, `M + 2 ≤ 2|A|`. Then `t ∈ Σ(A)`. -/
theorem lemmaP1 (A : Finset ℕ) (M t : ℕ) (htodd : t % 2 = 1) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M)
    (hMA : M ∈ A) (ht1 : M + 1 ≤ t) (ht2 : t ≤ 2 * M) (hcard : M + 2 ≤ 2 * A.card) :
    SS A t := by
  by_contra hav
  set u := t - M with hu
  set H := A.filter (fun x => u ≤ x) with hH
  set Lw := A.filter (fun x => ¬ u ≤ x) with hLw
  have hsplit : H.card + Lw.card = A.card := Finset.card_filter_add_card_filter_not (s := A) (fun x => u ≤ x)
  have hH2 : 2 * H.card ≤ (M + 1 - u) := by
    have := refl_main H ∅ u M
      (fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hA x (Finset.mem_filter.mp hx).1).2⟩)
      (by
        intro x hx y hy hxy hsum
        apply hav
        have := ss2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        rwa [show x + y = t by omega] at this)
      (by simp) (by simp)
    rw [fixed_card_odd _ _ (by omega)] at this
    simpa using this
  have hL2 : 2 * Lw.card ≤ u := by
    have := refl_main Lw ∅ 1 (u - 1)
      (fun x hx => ⟨(hA x (Finset.mem_filter.mp hx).1).1, by
        have := (Finset.mem_filter.mp hx).2; omega⟩)
      (by
        intro x hx y hy hxy hsum
        apply hav
        have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
        have := ss3 hx'.1 hy'.1 hMA hxy (by omega) (by omega)
        rwa [show x + y + M = t by
          have := (hA x hx'.1).1; omega] at this)
      (by simp) (by simp)
    have h1 := fixed_card_le_one Lw (1 + (u - 1))
    simp at this
    omega
  omega

/-! ## Lemma L2 -/

/-- Lemma L2: `t` odd, `A ⊆ [1,M]`, `M ∈ A`, `2M+1 ≤ t`, `M + 4 ≤ 2|A|`, and if `t ≥ 2M+3` also
`t - M + 1 < 2|A|`. Then `t ∈ Σ(A)`. -/
theorem lemmaL2 (A : Finset ℕ) (M t : ℕ) (htodd : t % 2 = 1) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M)
    (hMA : M ∈ A) (ht : 2 * M + 1 ≤ t) (hcard : M + 4 ≤ 2 * A.card)
    (hcard2 : 2 * M + 3 ≤ t → t - M + 1 < 2 * A.card) : SS A t := by
  -- an even element z with t - 2M ≤ z ≤ min (M-1) (t-M-3)
  have hsubA : A ⊆ Finset.Icc 1 M := fun x hx => Finset.mem_Icc.mpr (hA x hx)
  have hAM : A.card ≤ M := by
    have := Finset.card_le_card hsubA; simpa using this
  set lo := t - 2 * M with hlo
  set hi := min (M - 1) (t - M - 3) with hhi
  set E := (Finset.Icc ((lo + 1) / 2) (hi / 2)).image (fun k => 2 * k) with hE
  have hEcard : E.card = hi / 2 + 1 - (lo + 1) / 2 := by
    rw [hE, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Nat.card_Icc]
  have hexists : ∃ z ∈ A, z % 2 = 0 ∧ lo ≤ z ∧ z ≤ hi := by
    by_contra hno
    push Not at hno
    have hEsub : E ⊆ Finset.Icc 1 M \ A := by
      intro z hz
      rw [hE, Finset.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_sdiff, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hkA
      have := hno (2 * k) hkA (by omega) (by omega)
      omega
    have h1 := Finset.card_le_card hEsub
    rw [Finset.card_sdiff_of_subset hsubA, Nat.card_Icc] at h1
    rw [hEcard] at h1
    rcases Nat.lt_or_ge t (2 * M + 3) with ht3 | ht3
    · have : t = 2 * M + 1 := by omega
      omega
    · have := hcard2 ht3
      omega
  obtain ⟨z, hzA, hzeven, hzlo, hzhi⟩ := hexists
  have hzM : z ≠ M := by omega
  set A' := A.erase z with hA'
  have hP1 := lemmaP1 A' M (t - z) (by omega)
    (fun x hx => hA x (Finset.mem_of_mem_erase hx))
    (Finset.mem_erase.mpr ⟨hzM.symm, hMA⟩) (by omega) (by omega)
    (by rw [Finset.card_erase_of_mem hzA]; omega)
  obtain ⟨S, hSA', hSs⟩ := hP1
  have hzS : z ∉ S := fun hz => by
    have := hSA' hz; rw [Finset.mem_erase] at this; exact this.1 rfl
  have := ss_add S (hSA'.trans (Finset.erase_subset z A)) hSs hzA hzS
  rwa [show t - z + z = t by omega] at this

/-! ## Theorem O -/

/-- **Theorem O.** For odd `N`, odd `t` with `N + 6 ≤ t` and `2t ≤ 3N - 1`, every `A ⊆ [1,N]` with
`|A| ≥ (N+1)/2` has `t` as a sum of distinct elements. -/
theorem theoremO (A : Finset ℕ) (N t : ℕ) (hNodd : N % 2 = 1) (htodd : t % 2 = 1)
    (h6 : N + 6 ≤ t) (hup : 2 * t + 1 ≤ 3 * N) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hcard : N + 1 ≤ 2 * A.card) : SS A t := by
  by_contra hav
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]; omega
  set M := A.max' hne with hMdef
  have hMA : M ∈ A := Finset.max'_mem A hne
  have hle : ∀ x ∈ A, x ≤ M := fun x hx => Finset.le_max' A x hx
  have hAM : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := fun x hx => ⟨(hA x hx).1, hle x hx⟩
  have hMN : M ≤ N := (hA M hMA).2
  have hcardM : A.card ≤ M := by
    have := Finset.card_le_card (show A ⊆ Finset.Icc 1 M from
      fun x hx => Finset.mem_Icc.mpr (hAM x hx))
    simpa using this
  rcases Nat.lt_or_ge M N with hMlt | hMge
  · rcases Nat.lt_or_ge t (2 * M) with h2M | h2M
    · exact hav (lemmaP1 A M t htodd hAM hMA (by omega) (by omega) (by omega))
    · exact hav (lemmaL2 A M t htodd hAM hMA (by omega) (by omega) (fun _ => by omega))
  · -- the main case: M = N
    have hMN' : M = N := by omega
    rw [hMN'] at hMA
    set u := t - N with hu
    set h := u / 2 with hh
    have hu2 : u = 2 * h := by omega
    set H := A.filter (fun x => u ≤ x) with hH
    set Lw := A.filter (fun x => ¬ u ≤ x) with hLw
    have hsplit : H.card + Lw.card = A.card := Finset.card_filter_add_card_filter_not (s := A) (fun x => u ≤ x)
    have hHA : ∀ x ∈ H, u ≤ x ∧ x ≤ N := fun x hx =>
      ⟨(Finset.mem_filter.mp hx).2, (hA x (Finset.mem_filter.mp hx).1).2⟩
    have hHfree : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → x + y ≠ u + N := by
      intro x hx y hy hxy hsum
      apply hav
      have := ss2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
      rwa [show x + y = t by omega] at this
    have hLA : ∀ x ∈ Lw, 1 ≤ x ∧ x ≤ u - 1 := fun x hx =>
      ⟨(hA x (Finset.mem_filter.mp hx).1).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
    have hLfree : ∀ x ∈ Lw, ∀ y ∈ Lw, x ≠ y → x + y ≠ 1 + (u - 1) := by
      intro x hx y hy hxy hsum
      apply hav
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have := ss3 hx'.1 hy'.1 hMA hxy (by omega) (by omega)
      rwa [show x + y + N = t by have := (hA x hx'.1).1; omega] at this
    have hH0 : 2 * H.card ≤ N + 1 - u := by
      have := refl_main H ∅ u N hHA hHfree (by simp) (by simp)
      rw [fixed_card_odd _ _ (by omega)] at this
      simpa using this
    have hL0 : 2 * Lw.card ≤ u := by
      have := refl_main Lw ∅ 1 (u - 1) hLA hLfree (by simp) (by simp)
      have h1 := fixed_card_le_one Lw (1 + (u - 1))
      simp at this; omega
    have hHcov : ∀ y, 2 * h ≤ y → y ≤ N → y ∈ A ∨ N + 2 * h - y ∈ A := by
      intro y hy1 hy2
      by_contra hno
      push Not at hno
      have := refl_main H {y} u N hHA hHfree (by simp; omega)
        (by
          simp only [Finset.mem_singleton]
          rintro z rfl
          exact ⟨fun hz => hno.1 (Finset.mem_filter.mp hz).1,
            fun hz => hno.2 (by rw [show N + 2 * h - z = u + N - z by omega]; exact
              (Finset.mem_filter.mp hz).1)⟩)
      rw [fixed_card_odd _ _ (by omega)] at this
      simp at this
      omega
    have hLcov : ∀ x, 1 ≤ x → x < h → x ∈ A ∨ 2 * h - x ∈ A := by
      intro x hx1 hxh
      by_contra hno
      push Not at hno
      have := refl_main Lw {x, 2 * h - x} 1 (u - 1) hLA hLfree
        (by intro z hz; simp at hz; omega)
        (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨fun hz => hno.1 (Finset.mem_filter.mp hz).1,
              fun hz => hno.2 (by rw [show 2 * h - z = 1 + (u - 1) - z by omega]; exact
                (Finset.mem_filter.mp hz).1)⟩
          · exact ⟨fun hz => hno.2 (Finset.mem_filter.mp hz).1,
              fun hz => hno.1 (by
                rw [show x = 1 + (u - 1) - (2 * h - x) by omega]; exact
                (Finset.mem_filter.mp hz).1)⟩)
      rw [Finset.card_pair (by omega)] at this
      have h1 := fixed_card_le_one Lw (1 + (u - 1))
      omega
    have hhA : h ∈ A := by
      by_contra hno
      have := refl_main Lw {h} 1 (u - 1) hLA hLfree (by simp; omega)
        (by
          simp only [Finset.mem_singleton]
          rintro z rfl
          exact ⟨fun hz => hno (Finset.mem_filter.mp hz).1,
            fun hz => hno (by rw [show h = 1 + (u - 1) - h by omega]; exact
              (Finset.mem_filter.mp hz).1)⟩)
      have h0 : (Lw.filter (fun x => 2 * x = 1 + (u - 1))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hx2
        exact hno (by rw [show h = x by omega]; exact (Finset.mem_filter.mp hx).1)
      rw [h0] at this
      simp at this
      omega
    have huA : 2 * h ∉ A := by
      intro hu
      apply hav
      have := ss2 hMA hu (by omega)
      rwa [show N + 2 * h = t by omega] at this
    exact mainCase A N h (by omega) (by omega) hNodd hA hMA hhA hLcov hHcov huA
      (by rwa [show N + 2 * h = t by omega])

/-- The lower bound: the even numbers of `[1,N]` (there are `N/2` of them) avoid every odd `t`. -/
theorem evens_avoid (N t : ℕ) (htodd : t % 2 = 1) :
    ((Finset.Icc 1 (N / 2)).image (fun k => 2 * k)).card = N / 2 ∧
    (∀ x ∈ (Finset.Icc 1 (N / 2)).image (fun k => 2 * k), 1 ≤ x ∧ x ≤ N) ∧
    ¬ SS ((Finset.Icc 1 (N / 2)).image (fun k => 2 * k)) t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Nat.card_Icc]; omega
  · intro x hx; rw [Finset.mem_image] at hx; obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_Icc] at hk; omega
  · rintro ⟨S, hS, hSs⟩
    have hev : Even (S.sum id) := by
      apply Finset.even_sum
      intro x hx
      have := hS hx; rw [Finset.mem_image] at this
      obtain ⟨k, _, rfl⟩ := this
      exact ⟨k, by simp; ring⟩
    rw [hSs] at hev
    obtain ⟨r, hr⟩ := hev; omega

/-- **Theorem E** (even cutoff), re-proved here from P1 and L2: for even `N` and odd `t` with
`N < t ≤ 3N/2`, every `A ⊆ [1,N]` with `|A| ≥ N/2 + 1` has `t` as a sum of distinct elements. -/
theorem theoremE (A : Finset ℕ) (N t : ℕ) (hNeven : N % 2 = 0) (htodd : t % 2 = 1)
    (h1 : N + 1 ≤ t) (hup : 2 * t ≤ 3 * N) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hcard : N + 2 ≤ 2 * A.card) : SS A t := by
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]; omega
  set M := A.max' hne with hMdef
  have hMA : M ∈ A := Finset.max'_mem A hne
  have hAM : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := fun x hx => ⟨(hA x hx).1, Finset.le_max' A x hx⟩
  have hMN : M ≤ N := (hA M hMA).2
  have hcardM : A.card ≤ M := by
    have := Finset.card_le_card (show A ⊆ Finset.Icc 1 M from
      fun x hx => Finset.mem_Icc.mpr (hAM x hx))
    simpa using this
  rcases Nat.lt_or_ge t (2 * M) with h2M | h2M
  · exact lemmaP1 A M t htodd hAM hMA (by omega) (by omega) (by omega)
  · exact lemmaL2 A M t htodd hAM hMA (by omega) (by omega) (fun _ => by omega)


/-! ## Lemmas T, R6, R (as in `Erdos361E2.lean`) -/
/-! ## New lemmas for the range `2M + 1 ≤ t` -/

lemma card_le_of_bound (A : Finset ℕ) (M : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M) : A.card ≤ M := by
  have : A ⊆ Finset.Icc 1 M := fun x hx => Finset.mem_Icc.mpr (hA x hx)
  have := Finset.card_le_card this
  rw [Nat.card_Icc] at this; omega

/-- A subset sum of `A.erase y` plus `y` is a subset sum of `A`. -/
lemma ss_of_erase {A : Finset ℕ} {y s : ℕ} (hy : y ∈ A) (hs : SS (A.erase y) s) : SS A (s + y) := by
  obtain ⟨S, hS, rfl⟩ := hs
  exact ss_add S (hS.trans (Finset.erase_subset y A)) rfl hy
    (fun h => by have := hS h; simp at this)

lemma ss4 {A : Finset ℕ} {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    SS A (a + b + c + d) := by
  have h3 : SS (A.erase d) (a + b + c) :=
    ss3 (Finset.mem_erase.mpr ⟨had, ha⟩) (Finset.mem_erase.mpr ⟨hbd, hb⟩)
      (Finset.mem_erase.mpr ⟨hcd, hc⟩) hab hac hbc
  exact ss_of_erase hd h3

/-- Some even element `e ≥ 4` lies in `A` when `A ⊆ [1,M]` and `M + 5 ≤ 2|A|`. -/
lemma exists_even_ge4 (A : Finset ℕ) (M : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M)
    (hcard : M + 5 ≤ 2 * A.card) : ∃ e ∈ A, e % 2 = 0 ∧ 4 ≤ e := by
  by_contra hno
  push Not at hno
  have hOcard : (A.filter (fun x => x % 2 = 1)).card ≤ (M + 1) / 2 := by
    have hmaps : ∀ x ∈ A.filter (fun x => x % 2 = 1),
        (fun x => (x + 1) / 2) x ∈ Finset.Icc 1 ((M + 1) / 2) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have := hA x hx'.1
      rw [Finset.mem_Icc]; dsimp only; constructor <;> omega
    have hinj : Set.InjOn (fun x => (x + 1) / 2) (A.filter (fun x => x % 2 = 1) : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      simp only at hxy; omega
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Icc] at this; omega
  have hE : (A.filter (fun x => ¬ x % 2 = 1)) ⊆ {2} := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have := hA x hx'.1
    have h2 := hno x hx'.1 (by omega)
    rw [Finset.mem_singleton]; omega
  have hEc : (A.filter (fun x => ¬ x % 2 = 1)).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 1)
  omega

/-- **Lemma T.** `M` odd, `M ≥ 7`, `A ⊆ [1,M]`, `M ∈ A`, `|A| ≥ (M+3)/2`. Then `2M+1 ∈ Σ(A)`. -/
theorem lemmaT (A : Finset ℕ) (M : ℕ) (hModd : M % 2 = 1) (h7 : 7 ≤ M)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M) (hMA : M ∈ A) (hcard : M + 3 ≤ 2 * A.card) :
    SS A (2 * M + 1) := by
  by_contra hav
  set h := (M + 1) / 2 with hh
  have hM : M = 2 * h - 1 := by omega
  set B := A.erase M with hB
  have hBA : B ⊆ A := Finset.erase_subset M A
  have hBcard : B.card + 1 = A.card := Finset.card_erase_add_one hMA
  have hBb : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 2 * h - 2 := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have := hA x hx'.2; omega
  have hMB : ∀ x ∈ B, x ≠ M := fun x hx => (Finset.mem_erase.mp hx).1
  -- no two distinct elements of B sum to 2h
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ 2 * h := by
    intro x hx y hy hxy hsum
    apply hav
    have := ss3 (hBA hx) (hBA hy) hMA hxy (hMB x hx) (hMB y hy)
    rwa [show x + y + M = 2 * M + 1 by omega] at this
  set X := B.filter (fun x => 2 ≤ x) with hX
  have hXb : ∀ x ∈ X, 2 ≤ x ∧ x ≤ 2 * h - 2 := by
    intro x hx; have hx' := Finset.mem_filter.mp hx
    exact ⟨hx'.2, (hBb x hx'.1).2⟩
  have hXfree : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ 2 + (2 * h - 2) := by
    intro x hx y hy hxy
    have := hpair x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    omega
  have hBX : B.card ≤ X.card + 1 := by
    have hsub : B.filter (fun x => ¬ 2 ≤ x) ⊆ {1} := by
      intro x hx; have hx' := Finset.mem_filter.mp hx
      have := hBb x hx'.1; rw [Finset.mem_singleton]; omega
    have h1 : (B.filter (fun x => ¬ 2 ≤ x)).card ≤ 1 := by
      simpa only [Finset.card_singleton] using Finset.card_le_card hsub
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun x => 2 ≤ x)
    have hXc : X.card = (B.filter (fun x => 2 ≤ x)).card := by rw [hX]
    omega
  -- every class {y, 2h - y} with 2 ≤ y ≤ 2h-2 meets B
  have hcov : ∀ y, 2 ≤ y → y ≤ 2 * h - 2 → y ∈ B ∨ 2 * h - y ∈ B := by
    intro y hy1 hy2
    by_contra hn
    push Not at hn
    have := refl_main X {y} 2 (2 * h - 2) hXb hXfree
      (by intro z hz; rw [Finset.mem_singleton] at hz; omega)
      (by
        intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]
        refine ⟨fun hzX => hn.1 (Finset.mem_filter.mp hzX).1, fun hzX => hn.2 ?_⟩
        have := (Finset.mem_filter.mp hzX).1
        rwa [show 2 + (2 * h - 2) - y = 2 * h - y by omega] at this)
    have h1 := fixed_card_le_one X (2 + (2 * h - 2))
    simp at this
    omega
  -- no element of [2, h-1] lies in B
  have hlow : ∀ j x, x + j = h - 1 → 2 ≤ x → x ∉ B := by
    intro j
    induction j with
    | zero =>
      intro x hxj hx2 hxB
      have hhB : h ∈ B := by
        rcases hcov h (by omega) (by omega) with h1 | h1
        · exact h1
        · rwa [show 2 * h - h = h by omega] at h1
      have h1B : 1 ∈ B := by
        by_contra h1n
        have := refl_main X ∅ 2 (2 * h - 2) hXb hXfree (by simp) (by simp)
        have hfx := fixed_card_le_one X (2 + (2 * h - 2))
        have hBX' : B.card ≤ X.card := by
          have hsub : B ⊆ X := by
            intro z hz
            rw [Finset.mem_filter]; refine ⟨hz, ?_⟩
            have := hBb z hz
            by_contra hlt; apply h1n; rwa [show z = 1 by omega] at hz
          exact Finset.card_le_card hsub
        simp at this; omega
      apply hav
      have := ss4 (hBA hxB) (hBA h1B) (hBA hhB) hMA (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rwa [show x + 1 + h + M = 2 * M + 1 by omega] at this
    | succ j ih =>
      intro x hxj hx2 hxB
      have hx1 : x + 1 ∉ B := ih (x + 1) (by omega) (by omega)
      have hp : 2 * h - (x + 1) ∈ B := by
        rcases hcov (x + 1) (by omega) (by omega) with h1 | h1
        · exact absurd h1 hx1
        · exact h1
      have h1B : 1 ∈ B := by
        by_contra h1n
        have := refl_main X ∅ 2 (2 * h - 2) hXb hXfree (by simp) (by simp)
        have hfx := fixed_card_le_one X (2 + (2 * h - 2))
        have hBX' : B.card ≤ X.card := by
          have hsub : B ⊆ X := by
            intro z hz
            rw [Finset.mem_filter]; refine ⟨hz, ?_⟩
            have := hBb z hz
            by_contra hlt; apply h1n; rwa [show z = 1 by omega] at hz
          exact Finset.card_le_card hsub
        simp at this; omega
      apply hav
      have := ss4 (hBA hxB) (hBA h1B) (hBA hp) hMA (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rwa [show x + 1 + (2 * h - (x + 1)) + M = 2 * M + 1 by omega] at this
  have hhB : h ∈ B := by
    rcases hcov h (by omega) (by omega) with h1 | h1
    · exact h1
    · rwa [show 2 * h - h = h by omega] at h1
  have hh1 : h + 1 ∈ B := by
    rcases hcov (h + 1) (by omega) (by omega) with h1 | h1
    · exact h1
    · exact absurd (show h - 1 ∈ B by rwa [show 2 * h - (h + 1) = h - 1 by omega] at h1)
        (hlow 0 (h - 1) (by omega) (by omega))
  have hh2 : 2 * h - 2 ∈ B := by
    rcases hcov 2 (by omega) (by omega) with h1 | h1
    · exact absurd h1 (hlow (h - 3) 2 (by omega) (by omega))
    · exact h1
  apply hav
  have := ss3 (hBA hhB) (hBA hh1) (hBA hh2) (by omega) (by omega) (by omega)
  rwa [show h + (h + 1) + (2 * h - 2) = 2 * M + 1 by omega] at this

/-- **Lemma R6.** `t` odd, `A ⊆ [1,M]`, `M ∈ A`, `2M + 1 ≤ t`, `t + 6 ≤ 4|A|`. Then `t ∈ Σ(A)`.
(No lower bound on `M`.) -/
theorem lemmaR6 : ∀ (t : ℕ) (A : Finset ℕ) (M : ℕ), t % 2 = 1 → (∀ x ∈ A, 1 ≤ x ∧ x ≤ M) →
    M ∈ A → 2 * M + 1 ≤ t → t + 6 ≤ 4 * A.card → SS A t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro A M htodd hA hMA ht hcard
  have hcM := card_le_of_bound A M hA
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- M even: remove M
    set A' := A.erase M with hA'
    have hA'card : A'.card + 1 = A.card := Finset.card_erase_add_one hMA
    have hne : A'.Nonempty := by
      rw [← Finset.card_pos]; omega
    set M' := A'.max' hne with hM'
    have hM'A' : M' ∈ A' := Finset.max'_mem A' hne
    have hA'b : ∀ x ∈ A', 1 ≤ x ∧ x ≤ M' := by
      intro x hx
      exact ⟨(hA x (Finset.mem_erase.mp hx).2).1, Finset.le_max' A' x hx⟩
    have hM'lt : M' < M := by
      have h1 := Finset.mem_erase.mp hM'A'
      have := (hA M' h1.2).2; omega
    have hsub : SS A' (t - M) := by
      by_cases hc : t - M ≤ 2 * M'
      · exact lemmaP1 A' M' (t - M) (by omega) hA'b hM'A' (by omega) hc (by omega)
      · exact ih (t - M) (by omega) A' M' (by omega) hA'b hM'A' (by omega) (by omega)
    have := ss_of_erase hMA hsub
    rwa [show t - M + M = t by omega] at this
  · -- M odd
    by_cases hteq : t = 2 * M + 1
    · subst hteq
      by_cases h7 : 7 ≤ M
      · exact lemmaT A M (by omega) h7 hA hMA (by omega)
      · -- M = 5 (M = 1, 3 impossible by cardinality): A = [1,5]
        have hM5 : M = 5 := by omega
        subst hM5
        have hAeq : A = Finset.Icc 1 5 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact Finset.mem_Icc.mpr (hA x hx)
          · simp; omega
        rw [hAeq]
        exact ⟨{2, 4, 5}, by decide, by decide⟩
    · obtain ⟨e, heA, heven, he4⟩ := exists_even_ge4 A M hA (by omega)
      have heM : e ≠ M := by omega
      have he_le : e ≤ M := (hA e heA).2
      set A'' := A.erase e with hA''
      have hA''card : A''.card + 1 = A.card := Finset.card_erase_add_one heA
      have hMA'' : M ∈ A'' := Finset.mem_erase.mpr ⟨heM.symm, hMA⟩
      have hA''b : ∀ x ∈ A'', 1 ≤ x ∧ x ≤ M := fun x hx => hA x (Finset.mem_erase.mp hx).2
      have hsub : SS A'' (t - e) := by
        by_cases hc : t - e ≤ 2 * M
        · exact lemmaP1 A'' M (t - e) (by omega) hA''b hMA'' (by omega) hc (by omega)
        · exact ih (t - e) (by omega) A'' M (by omega) hA''b hMA'' (by omega) (by omega)
      have := ss_of_erase heA hsub
      rwa [show t - e + e = t by omega] at this

/-- **Lemma R.** `M ≥ 6`, `t` odd, `A ⊆ [1,M]`, `M ∈ A`, `2M + 1 ≤ t`, `t + 5 ≤ 4|A|`.
Then `t ∈ Σ(A)`. -/
theorem lemmaR : ∀ (t : ℕ) (A : Finset ℕ) (M : ℕ), 6 ≤ M → t % 2 = 1 → (∀ x ∈ A, 1 ≤ x ∧ x ≤ M) →
    M ∈ A → 2 * M + 1 ≤ t → t + 5 ≤ 4 * A.card → SS A t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro A M h6 htodd hA hMA ht hcard
  have hcM := card_le_of_bound A M hA
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · set A' := A.erase M with hA'
    have hA'card : A'.card + 1 = A.card := Finset.card_erase_add_one hMA
    have hne : A'.Nonempty := by
      rw [← Finset.card_pos]; omega
    set M' := A'.max' hne with hM'
    have hM'A' : M' ∈ A' := Finset.max'_mem A' hne
    have hA'b : ∀ x ∈ A', 1 ≤ x ∧ x ≤ M' := by
      intro x hx
      exact ⟨(hA x (Finset.mem_erase.mp hx).2).1, Finset.le_max' A' x hx⟩
    have hM'lt : M' < M := by
      have h1 := Finset.mem_erase.mp hM'A'
      have := (hA M' h1.2).2; omega
    have hsub : SS A' (t - M) := by
      by_cases hc : t - M ≤ 2 * M'
      · exact lemmaP1 A' M' (t - M) (by omega) hA'b hM'A' (by omega) hc (by omega)
      · exact lemmaR6 (t - M) A' M' (by omega) hA'b hM'A' (by omega) (by omega)
    have := ss_of_erase hMA hsub
    rwa [show t - M + M = t by omega] at this
  · by_cases hteq : t = 2 * M + 1
    · subst hteq
      exact lemmaT A M (by omega) (by omega) hA hMA (by omega)
    · obtain ⟨e, heA, heven, he4⟩ := exists_even_ge4 A M hA (by omega)
      have heM : e ≠ M := by omega
      have he_le : e ≤ M := (hA e heA).2
      set A'' := A.erase e with hA''
      have hA''card : A''.card + 1 = A.card := Finset.card_erase_add_one heA
      have hMA'' : M ∈ A'' := Finset.mem_erase.mpr ⟨heM.symm, hMA⟩
      have hA''b : ∀ x ∈ A'', 1 ≤ x ∧ x ≤ M := fun x hx => hA x (Finset.mem_erase.mp hx).2
      have hsub : SS A'' (t - e) := by
        by_cases hc : t - e ≤ 2 * M
        · exact lemmaP1 A'' M (t - e) (by omega) hA''b hMA'' (by omega) hc (by omega)
        · exact ih (t - e) (by omega) A'' M h6 (by omega) hA''b hMA'' (by omega) (by omega)
      have := ss_of_erase heA hsub
      rwa [show t - e + e = t by omega] at this


/-! ## Section 7 of the paper: the range `(3N+1)/2 ≤ t ≤ 2N-1` -/

/-- If `1 ∈ L` (and the hypotheses of Lemma U hold) then `[h+1, 2h-2] ⊆ L`. -/
theorem oneStruct (L : Finset ℕ) (h : ℕ) (h3 : 3 ≤ h) (hh : h ∈ L) (h1 : 1 ∈ L)
    (hcov : ∀ x, 1 ≤ x → x < h → x ∈ L ∨ 2 * h - x ∈ L)
    (hfree : ¬ SS L (2 * h)) : ∀ y, h + 1 ≤ y → y ≤ 2 * h - 2 → y ∈ L := by
  have hno : ∀ k x, x + k = h - 1 → 2 ≤ x → x ∉ L := by
    intro k
    induction k with
    | zero =>
      intro x hx hx2 hxL
      apply hfree
      have := ss3 h1 hxL hh (by omega) (by omega) (by omega)
      rwa [show 1 + x + h = 2 * h by omega] at this
    | succ k ih =>
      intro x hx hx2 hxL
      have hx1 : x + 1 ∉ L := ih (x + 1) (by omega) (by omega)
      rcases hcov (x + 1) (by omega) (by omega) with h' | h'
      · exact hx1 h'
      · apply hfree
        have := ss3 h1 hxL h' (by omega) (by omega) (by omega)
        rwa [show 1 + x + (2 * h - (x + 1)) = 2 * h by omega] at this
  intro y hy1 hy2
  rcases hcov (2 * h - y) (by omega) (by omega) with h' | h'
  · exact absurd h' (hno (h - 1 - (2 * h - y)) (2 * h - y) (by omega) (by omega))
  · rwa [show 2 * h - (2 * h - y) = y by omega] at h'

/-- The main case for `u = 2h ≥ (N+1)/2` (so `m < 3h`) is impossible. -/
theorem mainCase2 (A : Finset ℕ) (N h : ℕ) (h13 : 13 ≤ N) (hN1 : N + 1 ≤ 4 * h)
    (hN2 : 2 * h + 1 ≤ N) (hNodd : N % 2 = 1)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hNA : N ∈ A) (hhA : h ∈ A)
    (hLcov : ∀ x, 1 ≤ x → x < h → x ∈ A ∨ 2 * h - x ∈ A)
    (hHcov : ∀ y, 2 * h ≤ y → y ≤ N → y ∈ A ∨ N + 2 * h - y ∈ A)
    (huA : 2 * h ∉ A) (havoid : ¬ SS A (N + 2 * h)) : False := by
  have h3 : 4 ≤ h := by omega
  set m := (N + 2 * h - 1) / 2 with hm
  have hm2 : 2 * m + 1 = N + 2 * h := by omega
  have hm1 : 2 * h ≤ m := by omega
  have hm3 : m + 1 ≤ 3 * h := by omega
  have hmN : m < N := by omega
  have C : ∀ s, 2 * h ≤ s → s ≤ m → ∀ S ⊆ A, (∀ x ∈ S, x ≤ m) → S.sum id = s → s ∈ A := by
    intro s hs1 hs2 S hSA hSm hSs
    by_contra hsA
    rcases hHcov s hs1 (by omega) with h' | hy
    · exact hsA h'
    · apply havoid
      have hyS : N + 2 * h - s ∉ S := by
        intro hin; have := hSm _ hin; omega
      have := ss_add S hSA hSs hy hyS
      have e : s + (N + 2 * h - s) = N + 2 * h := by omega
      rwa [e] at this
  have P : ∀ a b, a ∈ A → b ∈ A → a ≠ b → a ≤ m → b ≤ m → 2 * h ≤ a + b → a + b ≤ m →
      a + b ∈ A := by
    intro a b ha hb hab ham hbm h1 h2
    refine C (a + b) h1 h2 {a, b} ?_ ?_ ?_
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.sum_pair hab]; rfl
  set L := A.filter (· < 2 * h) with hLdef
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hhL : h ∈ L := by rw [Finset.mem_filter]; exact ⟨hhA, by omega⟩
  have hLne : L.Nonempty := ⟨h, hhL⟩
  set d := L.min' hLne with hddef
  have hdL : d ∈ L := Finset.min'_mem L hLne
  have hdmin : ∀ x ∈ L, d ≤ x := fun x hx => Finset.min'_le L x hx
  have hdA : d ∈ A := hLA hdL
  have hpos : ∀ x ∈ L, 1 ≤ x := fun x hx => (hA x (hLA hx)).1
  have hd1 : 1 ≤ d := hpos d hdL
  have hdh : d ≤ h := hdmin h hhL
  have hcovL : ∀ x, 1 ≤ x → x < h → x ∈ L ∨ 2 * h - x ∈ L := by
    intro x hx1 hxh
    rcases hLcov x hx1 hxh with hx | hx
    · left; rw [Finset.mem_filter]; exact ⟨hx, by omega⟩
    · right; rw [Finset.mem_filter]; exact ⟨hx, by omega⟩
  have hfree : ¬ SS L (2 * h) := by
    rintro ⟨S, hSL, hSs⟩
    apply havoid
    have hNS : N ∉ S := by
      intro hin; have := (Finset.mem_filter.mp (hSL hin)).2; omega
    have := ss_add S (hSL.trans hLA) hSs hNA hNS
    rwa [add_comm] at this
  -- partners of the integers below d
  have F1 : ∀ x, 1 ≤ x → x < d → 2 * h - x ∈ A := by
    intro x hx1 hxd
    rcases hcovL x hx1 (by omega) with hx | hx
    · exact absurd (hdmin x hx) (by omega)
    · exact hLA hx
  -- adding an element of [2h+1, m] to a subset sum of L
  have addTop : ∀ s b, SS L s → b ∈ A → 2 * h ≤ b → SS A (s + b) := by
    rintro s b ⟨S, hSL, hSs⟩ hb hb2
    have hbS : b ∉ S := by
      intro hin; have := (Finset.mem_filter.mp (hSL hin)).2; omega
    exact ss_add S (hSL.trans hLA) hSs hb hbS
  rcases lemmaU L h d (by omega) hhL hdL hdmin hpos hcovL hfree with hU | ⟨h4, h2L, h5L, h7L⟩
  · have Csmall : ∀ s, 2 * h ≤ s → s ≤ m → SS L s → s ∈ A := by
      rintro s hs1 hs2 ⟨S, hSL, hSs⟩
      refine C s hs1 hs2 S (hSL.trans hLA) ?_ hSs
      intro x hx; have := (Finset.mem_filter.mp (hSL hx)).2; omega
    have hall : ∀ k, 2 * h + 1 + k ≤ m → 2 * h + 1 + k ∈ A := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.lt_or_ge k d with hkd | hkd
        · have hs := hU (k + 1) (by omega) (by omega)
          rw [show 2 * h + (k + 1) = 2 * h + 1 + k by omega] at hs
          exact Csmall _ (by omega) hk hs
        · have hprev := ih (k - d) (by omega) (by omega)
          have := P (2 * h + 1 + (k - d)) d hprev hdA (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have e : 2 * h + 1 + (k - d) + d = 2 * h + 1 + k := by omega
          rwa [e] at this
    have hB : ∀ b, 2 * h + 1 ≤ b → b ≤ m → b ∈ A := by
      intro b hb1 hb2
      have := hall (b - (2 * h + 1)) (by omega)
      rwa [show 2 * h + 1 + (b - (2 * h + 1)) = b by omega] at this
    apply havoid
    rcases Nat.lt_or_ge m (2 * h + 1) with hr0 | hr1
    · -- r = 0: N = 2h + 1, t = 4h + 1
      have hN : N = 2 * h + 1 := by omega
      have h6 : 6 ≤ h := by omega
      have e1 : N + 2 * h = 4 * h + 1 := by omega
      rw [e1]
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · have hd1' : d = 1 := by omega
        have h1L : 1 ∈ L := hd1' ▸ hdL
        have hS := oneStruct L h (by omega) hhL h1L hcovL hfree
        have := ss3 (hLA (hS (h + 1) (by omega) (by omega))) (hLA (hS (h + 2) (by omega) (by omega)))
          (hLA (hS (2 * h - 2) (by omega) (by omega))) (by omega) (by omega) (by omega)
        rwa [show h + 1 + (h + 2) + (2 * h - 2) = 4 * h + 1 by omega] at this
      rcases Nat.lt_or_ge d 4 with hd4 | hd4
      · rcases Nat.lt_or_ge d 3 with hd3 | hd3
        · -- d = 2
          have hd2' : d = 2 := by omega
          have hA1 := F1 1 (by omega) (by omega)
          have hh2 : h + 2 ∈ A := by
            rcases hcovL (h - 2) (by omega) (by omega) with h' | h'
            · exfalso; apply hfree
              have := ss3 (hd2' ▸ hdL : 2 ∈ L) h' hhL (by omega) (by omega) (by omega)
              rwa [show 2 + (h - 2) + h = 2 * h by omega] at this
            · rw [show 2 * h - (h - 2) = h + 2 by omega] at h'; exact hLA h'
          have := ss3 hA1 hh2 hhA (by omega) (by omega) (by omega)
          rwa [show 2 * h - 1 + (h + 2) + h = 4 * h + 1 by omega] at this
        · -- d = 3
          have hd3' : d = 3 := by omega
          have hA1 := F1 1 (by omega) (by omega)
          have hA2 := F1 2 (by omega) (by omega)
          rcases Nat.lt_or_ge h 7 with h7 | h7
          · have hh6 : h = 6 := by omega
            subst hh6
            rcases hcovL 4 (by omega) (by omega) with h' | h'
            · have := ss3 hA1 hA2 (hLA h') (by omega) (by omega) (by omega)
              rwa [show 2 * 6 - 1 + (2 * 6 - 2) + 4 = 4 * 6 + 1 by omega] at this
            · have := ss3 hA1 (hLA h') hhA (by omega) (by omega) (by omega)
              rwa [show 2 * 6 - 1 + (2 * 6 - 4) + 6 = 4 * 6 + 1 by omega] at this
          · have hh3 : h + 3 ∈ A := by
              rcases hcovL (h - 3) (by omega) (by omega) with h' | h'
              · exfalso; apply hfree
                have := ss3 (hd3' ▸ hdL : 3 ∈ L) h' hhL (by omega) (by omega) (by omega)
                rwa [show 3 + (h - 3) + h = 2 * h by omega] at this
              · rw [show 2 * h - (h - 3) = h + 3 by omega] at h'; exact hLA h'
            have := ss3 hA2 hh3 hhA (by omega) (by omega) (by omega)
            rwa [show 2 * h - 2 + (h + 3) + h = 4 * h + 1 by omega] at this
      · rcases Nat.lt_or_ge d h with hdh' | hdh'
        · -- 4 ≤ d < h
          have hA1 := F1 1 (by omega) (by omega)
          have hA2 := F1 (d - 2) (by omega) (by omega)
          have := ss3 hdA hA1 hA2 (by omega) (by omega) (by omega)
          rwa [show d + (2 * h - 1) + (2 * h - (d - 2)) = 4 * h + 1 by omega] at this
        · -- d = h
          have hA1 := F1 1 (by omega) (by omega)
          have hA2 := F1 (h - 2) (by omega) (by omega)
          have := ss3 hhA hA2 hA1 (by omega) (by omega) (by omega)
          rwa [show h + (2 * h - (h - 2)) + (2 * h - 1) = 4 * h + 1 by omega] at this
    · have htop : m ∈ A := hB m hr1 le_rfl
      rcases Nat.lt_or_ge m (2 * h + 2) with hr1' | hr2
      · -- r = 1: t = 4h + 3, m = 2h + 1
        have hm' : m = 2 * h + 1 := by omega
        rcases Nat.lt_or_ge d 2 with hd2 | hd2
        · have h1L : 1 ∈ L := (show d = 1 by omega) ▸ hdL
          have hS := oneStruct L h (by omega) hhL h1L hcovL hfree
          have := ss4 (hLA h1L) hhA (hLA (hS (h + 1) (by omega) (by omega))) htop
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [show 1 + h + (h + 1) + m = N + 2 * h by omega] at this
        · have := addTop _ m (hU 2 (by omega) hd2) htop (by omega)
          rwa [show 2 * h + 2 + m = N + 2 * h by omega] at this
      · -- r ≥ 2, r = m - 2h ≤ h - 1
        rcases Nat.lt_or_ge (m - 2 * h) d with hrd | hrd
        · have := addTop _ m (hU (m - 2 * h + 1) (by omega) (by omega)) htop (by omega)
          rwa [show 2 * h + (m - 2 * h + 1) + m = N + 2 * h by omega] at this
        · rcases Nat.lt_or_ge d 2 with hd2 | hd2
          · have h1L : 1 ∈ L := (show d = 1 by omega) ▸ hdL
            have hS := oneStruct L h (by omega) hhL h1L hcovL hfree
            rcases Nat.lt_or_ge (m - 2 * h) (h - 1) with hrh | hrh
            · have := ss4 (hLA h1L) hhA (hLA (hS (h + (m - 2 * h)) (by omega) (by omega))) htop
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              rwa [show 1 + h + (h + (m - 2 * h)) + m = N + 2 * h by omega] at this
            · have hb1 := hB (3 * h - 2) (by omega) (by omega)
              have hb2 := hB (2 * h + 1) (by omega) (by omega)
              have := ss3 hhA hb1 hb2 (by omega) (by omega) (by omega)
              rwa [show h + (3 * h - 2) + (2 * h + 1) = N + 2 * h by omega] at this
          · have hb := hB (m + 1 - d) (by omega) (by omega)
            have := ss3 hdA htop hb (by omega) (by omega) (by omega)
            rwa [show d + m + (m + 1 - d) = N + 2 * h by omega] at this
  · -- the exception h = 4, L ⊇ {2,4,5,7}; then N ∈ {13, 15}
    subst h4
    have h2 := hLA h2L; have h5 := hLA h5L; have h7 := hLA h7L
    apply havoid
    rcases Nat.lt_or_ge N 15 with hN15 | hN15
    · have hN : N = 13 := by omega
      have h9 : 9 ∈ A := P 2 7 h2 h7 (by omega) (by omega) (by omega) (by omega) (by omega)
      have := ss3 h9 h7 h5 (by omega) (by omega) (by omega)
      rwa [show 9 + 7 + 5 = N + 2 * 4 by omega] at this
    · have hN : N = 15 := by omega
      have h11 : 11 ∈ A := P 4 7 hhA h7 (by omega) (by omega) (by omega) (by omega) (by omega)
      have := ss3 h11 h7 h5 (by omega) (by omega) (by omega)
      rwa [show 11 + 7 + 5 = N + 2 * 4 by omega] at this


/-- `N ∈ A`, odd `N ≥ 13`, odd `t` with `N + 6 ≤ t ≤ 2N - 1`, `|A| ≥ (N+1)/2`: then `t ∈ Σ(A)`. -/
theorem caseNA (A : Finset ℕ) (N t : ℕ) (hNodd : N % 2 = 1) (htodd : t % 2 = 1) (h13 : 13 ≤ N)
    (h6 : N + 6 ≤ t) (hup : t + 1 ≤ 2 * N) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hMA : N ∈ A)
    (hcard : N + 1 ≤ 2 * A.card) : SS A t := by
  by_cases hlow : 2 * t + 1 ≤ 3 * N
  · exact theoremO A N t hNodd htodd h6 hlow hA hcard
  by_contra hav
  set u := t - N with hu
  set h := u / 2 with hh
  have hu2 : u = 2 * h := by omega
  set H := A.filter (fun x => u ≤ x) with hH
  set Lw := A.filter (fun x => ¬ u ≤ x) with hLw
  have hsplit : H.card + Lw.card = A.card := Finset.card_filter_add_card_filter_not (s := A) (fun x => u ≤ x)
  have hHA : ∀ x ∈ H, u ≤ x ∧ x ≤ N := fun x hx =>
    ⟨(Finset.mem_filter.mp hx).2, (hA x (Finset.mem_filter.mp hx).1).2⟩
  have hHfree : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → x + y ≠ u + N := by
    intro x hx y hy hxy hsum
    apply hav
    have := ss2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    rwa [show x + y = t by omega] at this
  have hLA : ∀ x ∈ Lw, 1 ≤ x ∧ x ≤ u - 1 := fun x hx =>
    ⟨(hA x (Finset.mem_filter.mp hx).1).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
  have hLfree : ∀ x ∈ Lw, ∀ y ∈ Lw, x ≠ y → x + y ≠ 1 + (u - 1) := by
    intro x hx y hy hxy hsum
    apply hav
    have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
    have := ss3 hx'.1 hy'.1 hMA hxy (by omega) (by omega)
    rwa [show x + y + N = t by have := (hA x hx'.1).1; omega] at this
  have hH0 : 2 * H.card ≤ N + 1 - u := by
    have := refl_main H ∅ u N hHA hHfree (by simp) (by simp)
    rw [fixed_card_odd _ _ (by omega)] at this
    simpa using this
  have hL0 : 2 * Lw.card ≤ u := by
    have := refl_main Lw ∅ 1 (u - 1) hLA hLfree (by simp) (by simp)
    have h1 := fixed_card_le_one Lw (1 + (u - 1))
    simp at this; omega
  have hHcov : ∀ y, 2 * h ≤ y → y ≤ N → y ∈ A ∨ N + 2 * h - y ∈ A := by
    intro y hy1 hy2
    by_contra hno
    push Not at hno
    have := refl_main H {y} u N hHA hHfree (by simp; omega)
      (by
        simp only [Finset.mem_singleton]
        rintro z rfl
        exact ⟨fun hz => hno.1 (Finset.mem_filter.mp hz).1,
          fun hz => hno.2 (by rw [show N + 2 * h - z = u + N - z by omega]; exact
            (Finset.mem_filter.mp hz).1)⟩)
    rw [fixed_card_odd _ _ (by omega)] at this
    simp at this
    omega
  have hLcov : ∀ x, 1 ≤ x → x < h → x ∈ A ∨ 2 * h - x ∈ A := by
    intro x hx1 hxh
    by_contra hno
    push Not at hno
    have := refl_main Lw {x, 2 * h - x} 1 (u - 1) hLA hLfree
      (by intro z hz; simp at hz; omega)
      (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨fun hz => hno.1 (Finset.mem_filter.mp hz).1,
            fun hz => hno.2 (by rw [show 2 * h - z = 1 + (u - 1) - z by omega]; exact
              (Finset.mem_filter.mp hz).1)⟩
        · exact ⟨fun hz => hno.2 (Finset.mem_filter.mp hz).1,
            fun hz => hno.1 (by
              rw [show x = 1 + (u - 1) - (2 * h - x) by omega]; exact
              (Finset.mem_filter.mp hz).1)⟩)
    rw [Finset.card_pair (by omega)] at this
    have h1 := fixed_card_le_one Lw (1 + (u - 1))
    omega
  have hhA : h ∈ A := by
    by_contra hno
    have := refl_main Lw {h} 1 (u - 1) hLA hLfree (by simp; omega)
      (by
        simp only [Finset.mem_singleton]
        rintro z rfl
        exact ⟨fun hz => hno (Finset.mem_filter.mp hz).1,
          fun hz => hno (by rw [show h = 1 + (u - 1) - h by omega]; exact
            (Finset.mem_filter.mp hz).1)⟩)
    have h0 : (Lw.filter (fun x => 2 * x = 1 + (u - 1))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hx2
      exact hno (by rw [show h = x by omega]; exact (Finset.mem_filter.mp hx).1)
    rw [h0] at this
    simp at this
    omega
  have huA : 2 * h ∉ A := by
    intro hu
    apply hav
    have := ss2 hMA hu (by omega)
    rwa [show N + 2 * h = t by omega] at this
  exact mainCase2 A N h h13 (by omega) (by omega) hNodd hA hMA hhA hLcov hHcov huA
    (by rwa [show N + 2 * h = t by omega])


/-! ### Counting odd and even elements -/

/-- Odd elements of `A ⊆ [1,M]`, together with a set `D` of odd numbers of `[1,M]` missing from `A`,
number at most `(M+1)/2`. -/
lemma odd_card_le (A D : Finset ℕ) (M : ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M)
    (hD : ∀ o ∈ D, o % 2 = 1 ∧ 1 ≤ o ∧ o ≤ M ∧ o ∉ A) :
    (A.filter (fun x => x % 2 = 1)).card + D.card ≤ (M + 1) / 2 := by
  have hdisj : Disjoint (A.filter (fun x => x % 2 = 1)) D := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    exact (hD x hxD).2.2.2 (Finset.mem_filter.mp hx).1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hmaps : ∀ x ∈ A.filter (fun x => x % 2 = 1) ∪ D,
      (fun x => (x + 1) / 2) x ∈ Finset.Icc 1 ((M + 1) / 2) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_Icc]; dsimp only
    rcases hx with hx | hx
    · have hx' := Finset.mem_filter.mp hx
      have := hA x hx'.1
      constructor <;> omega
    · have := hD x hx
      constructor <;> omega
  have hodd : ∀ x ∈ A.filter (fun x => x % 2 = 1) ∪ D, x % 2 = 1 := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact (Finset.mem_filter.mp hx).2
    · exact (hD x hx).1
  have hinj : Set.InjOn (fun x => (x + 1) / 2) ((A.filter (fun x => x % 2 = 1) ∪ D : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hodd x hx; have h2 := hodd y hy
    simp only at hxy; omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at this; omega

lemma even_card_le (A E : Finset ℕ) (hE : ∀ x ∈ A, x % 2 = 0 → x ∈ E) :
    (A.filter (fun x => ¬ x % 2 = 1)).card ≤ E.card := by
  apply Finset.card_le_card
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  exact hE x hx'.1 (by omega)

lemma card_split_parity (A : Finset ℕ) :
    (A.filter (fun x => x % 2 = 1)).card + (A.filter (fun x => ¬ x % 2 = 1)).card = A.card :=
  Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 1)

/-! ### The tight lemmas at the boundary `t = 2N - 1` -/

/-- **Lemma T (even).** `M` even, `M ≥ 10`, `A ⊆ [1,M]`, `M ∈ A`, `|A| ≥ M/2 + 1`. Then `2M+1 ∈ Σ(A)`. -/
theorem lemmaTeven (A : Finset ℕ) (M : ℕ) (hMeven : M % 2 = 0) (h10 : 10 ≤ M)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M) (hMA : M ∈ A) (hcard : M + 2 ≤ 2 * A.card) :
    SS A (2 * M + 1) := by
  by_contra hav
  set h := M / 2 with hh
  have hM : M = 2 * h := by omega
  have h5 : 5 ≤ h := by omega
  set B := A.erase M with hBdef
  have hBA : B ⊆ A := Finset.erase_subset M A
  have hBcard : B.card + 1 = A.card := Finset.card_erase_add_one hMA
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 2 * h - 1 := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    have := hA x h1.2; omega
  have hfree : ¬ SS B (2 * h + 1) := by
    intro hs; apply hav
    have := ss_of_erase hMA hs
    rwa [show 2 * h + 1 + M = 2 * M + 1 by omega] at this
  have hfree2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ 2 * h + 1 := by
    intro x hx y hy hxy hs
    exact hfree (hs ▸ ss2 hx hy hxy)
  set X := B.filter (fun x => 2 ≤ x) with hXdef
  have hXB : ∀ x ∈ X, x ∈ B := fun x hx => (Finset.mem_filter.mp hx).1
  have hXr : ∀ x ∈ X, 2 ≤ x ∧ x ≤ 2 * h - 1 := fun x hx =>
    ⟨(Finset.mem_filter.mp hx).2, (hB x (hXB x hx)).2⟩
  have hXfree : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ 2 + (2 * h - 1) := by
    intro x hx y hy hxy hs
    exact hfree2 x (hXB x hx) y (hXB y hy) hxy (by omega)
  have hBX : B.card ≤ X.card + 1 := by
    have hsub : B ⊆ X ∪ {1} := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_singleton]
      by_cases h2 : 2 ≤ x
      · left; exact Finset.mem_filter.mpr ⟨hx, h2⟩
      · right; have := (hB x hx).1; omega
    have := Finset.card_le_card hsub
    have h2 : (X ∪ {1}).card ≤ X.card + 1 := by
      have := Finset.card_union_le X {1}; rwa [Finset.card_singleton] at this
    omega
  have hX0 : 2 * X.card ≤ 2 * h - 2 := by
    have := refl_main X ∅ 2 (2 * h - 1) hXr hXfree (by simp) (by simp)
    rw [fixed_card_odd _ _ (by omega)] at this
    simp at this; omega
  have h1B : 1 ∈ B := by
    by_contra h1
    have hBX' : B.card ≤ X.card := by
      apply Finset.card_le_card
      intro x hx
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have := (hB x hx).1
      by_contra hlt
      exact h1 (by rwa [show x = 1 by omega] at hx)
    omega
  have hcov : ∀ x, 2 ≤ x → x ≤ 2 * h - 1 → x ∈ B ∨ 2 * h + 1 - x ∈ B := by
    intro x hx1 hx2
    by_contra hno
    push Not at hno
    have := refl_main X {x} 2 (2 * h - 1) hXr hXfree (by simp; omega)
      (by
        simp only [Finset.mem_singleton]
        rintro z rfl
        exact ⟨fun hz => hno.1 (hXB z hz),
          fun hz => hno.2 (by rw [show 2 * h + 1 - z = 2 + (2 * h - 1) - z by omega]; exact hXB _ hz)⟩)
    rw [fixed_card_odd _ _ (by omega)] at this
    simp at this; omega
  have up : ∀ x, 2 ≤ x → x + 1 ≤ h → x ∈ B → x + 1 ∈ B := by
    intro x hx1 hx2 hxB
    by_contra hx1B
    rcases hcov (x + 1) (by omega) (by omega) with h' | h'
    · exact hx1B h'
    · apply hfree
      have := ss3 h1B hxB h' (by omega) (by omega) (by omega)
      rwa [show 1 + x + (2 * h + 1 - (x + 1)) = 2 * h + 1 by omega] at this
  have upk : ∀ a, 2 ≤ a → a ∈ B → ∀ k, a + k ≤ h → a + k ∈ B := by
    intro a ha haB k
    induction k with
    | zero => intro _; simpa using haB
    | succ k ih =>
      intro hk
      have := up (a + k) (by omega) (by omega) (ih (by omega))
      rwa [show a + k + 1 = a + (k + 1) by omega] at this
  have hfin : SS B (2 * M + 1) := by
    by_cases h2 : 2 ∈ B
    · exfalso; apply hfree
      have hh1 := upk 2 le_rfl h2 (h - 3) (by omega)
      have hh0 := upk 2 le_rfl h2 (h - 2) (by omega)
      have := ss3 h2 hh1 hh0 (by omega) (by omega) (by omega)
      rwa [show 2 + (2 + (h - 3)) + (2 + (h - 2)) = 2 * h + 1 by omega] at this
    have htop : 2 * h - 1 ∈ B := by
      rcases hcov 2 le_rfl (by omega) with h' | h'
      · exact absurd h' h2
      · rwa [show 2 * h + 1 - 2 = 2 * h - 1 by omega] at h'
    by_cases h3 : 3 ∈ B
    · have hh1 := upk 3 (by omega) h3 (h - 4) (by omega)
      have hh0 := upk 3 (by omega) h3 (h - 3) (by omega)
      have := ss4 htop hh0 hh1 h3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [show 2 * h - 1 + (3 + (h - 3)) + (3 + (h - 4)) + 3 = 2 * M + 1 by omega] at this
    have htop2 : 2 * h - 2 ∈ B := by
      rcases hcov 3 (by omega) (by omega) with h' | h'
      · exact absurd h' h3
      · rwa [show 2 * h + 1 - 3 = 2 * h - 2 by omega] at h'
    by_cases hhB : h ∈ B
    · have hex : ∃ j, 4 ≤ j ∧ j ∈ B := ⟨h, by omega, hhB⟩
      classical
      set j := Nat.find hex with hj
      have hjspec := Nat.find_spec hex
      have hjle : j ≤ h := Nat.find_min' hex ⟨by omega, hhB⟩
      have hjm1 : j - 1 ∉ B := by
        intro hin
        rcases Nat.lt_or_ge (j - 1) 4 with hlt | hge
        · have : j - 1 = 3 := by omega
          exact h3 (this ▸ hin)
        · exact Nat.find_min hex (show j - 1 < j by omega) ⟨hge, hin⟩
      have hpart : 2 * h + 2 - j ∈ B := by
        rcases hcov (j - 1) (by omega) (by omega) with h' | h'
        · exact absurd h' hjm1
        · rwa [show 2 * h + 1 - (j - 1) = 2 * h + 2 - j by omega] at h'
      have := ss3 htop hjspec.2 hpart (by omega) (by omega) (by omega)
      rwa [show 2 * h - 1 + j + (2 * h + 2 - j) = 2 * M + 1 by omega] at this
    · have hh1 : h + 1 ∈ B := by
        rcases hcov h (by omega) (by omega) with h' | h'
        · exact absurd h' hhB
        · rwa [show 2 * h + 1 - h = h + 1 by omega] at h'
      have hhm1 : h - 1 ∉ B := by
        intro hin
        exact hhB (by have := up (h - 1) (by omega) (by omega) hin; rwa [show h - 1 + 1 = h by omega] at this)
      have hh2 : h + 2 ∈ B := by
        rcases hcov (h - 1) (by omega) (by omega) with h' | h'
        · exact absurd h' hhm1
        · rwa [show 2 * h + 1 - (h - 1) = h + 2 by omega] at h'
      have := ss3 hh1 hh2 htop2 (by omega) (by omega) (by omega)
      rwa [show h + 1 + (h + 2) + (2 * h - 2) = 2 * M + 1 by omega] at this
  exact hav (SS.mono hBA hfin)

/-- **Lemma T (odd, +2).** `M` odd, `M ≥ 13`, `A ⊆ [1,M]`, `M ∈ A`, `|A| ≥ (M+3)/2`. Then `2M+3 ∈ Σ(A)`. -/
theorem lemmaTodd (A : Finset ℕ) (M : ℕ) (hModd : M % 2 = 1) (h13 : 13 ≤ M)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M) (hMA : M ∈ A) (hcard : M + 3 ≤ 2 * A.card) :
    SS A (2 * M + 3) := by
  by_cases hex : ∃ e ∈ A, e % 2 = 0 ∧ 4 ≤ e ∧ e + 3 ≤ M
  · obtain ⟨e, heA, he0, he4, heM⟩ := hex
    have heM' : e ≠ M := by omega
    have hcardE : (A.erase e).card + 1 = A.card := Finset.card_erase_add_one heA
    have hs := caseNA (A.erase e) M (2 * M + 3 - e) hModd (by omega) h13 (by omega) (by omega)
      (fun x hx => hA x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mpr ⟨heM'.symm, hMA⟩)
      (by omega)
    have := ss_of_erase heA hs
    rwa [show 2 * M + 3 - e + e = 2 * M + 3 by omega] at this
  · push Not at hex
    have hev : ∀ x ∈ A, x % 2 = 0 → x ∈ ({2, M - 1} : Finset ℕ) := by
      intro x hx hx0
      have := hA x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.lt_or_ge x 4 with h4 | h4
      · left; omega
      · have := hex x hx hx0 h4; right; omega
    have hE := even_card_le A {2, M - 1} hev
    have hE2 : ({2, M - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hsp := card_split_parity A
    by_cases hp1 : M - 2 ∈ A ∧ 5 ∈ A
    · have := ss3 hMA hp1.1 hp1.2 (by omega) (by omega) (by omega)
      rwa [show M + (M - 2) + 5 = 2 * M + 3 by omega] at this
    by_cases hp2 : M - 4 ∈ A ∧ 7 ∈ A
    · have := ss3 hMA hp2.1 hp2.2 (by omega) (by omega) (by omega)
      rwa [show M + (M - 4) + 7 = 2 * M + 3 by omega] at this
    exfalso
    obtain ⟨o1, ho1, ho1A⟩ : ∃ o1, (o1 = M - 2 ∨ o1 = 5) ∧ o1 ∉ A := by
      by_cases h : M - 2 ∈ A
      · exact ⟨5, Or.inr rfl, fun h5 => hp1 ⟨h, h5⟩⟩
      · exact ⟨M - 2, Or.inl rfl, h⟩
    obtain ⟨o2, ho2, ho2A⟩ : ∃ o2, (o2 = M - 4 ∨ o2 = 7) ∧ o2 ∉ A := by
      by_cases h : M - 4 ∈ A
      · exact ⟨7, Or.inr rfl, fun h7 => hp2 ⟨h, h7⟩⟩
      · exact ⟨M - 4, Or.inl rfl, h⟩
    have hne : o1 ≠ o2 := by omega
    have hO := odd_card_le A {o1, o2} M hA (by
      intro o ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact ⟨by omega, by omega, by omega, ho1A⟩
      · exact ⟨by omega, by omega, by omega, ho2A⟩)
    rw [Finset.card_pair hne] at hO
    omega

/-- **Lemma Q.** Odd `N ≥ 15`, `A ⊆ [1, N-1]`, `|A| ≥ (N+1)/2`. Then `2N - 1 ∈ Σ(A)`. -/
theorem lemmaQ (A : Finset ℕ) (N : ℕ) (hNodd : N % 2 = 1) (h15 : 15 ≤ N)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N - 1) (hcard : N + 1 ≤ 2 * A.card) : SS A (2 * N - 1) := by
  have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
  set M := A.max' hne with hMdef
  have hMA : M ∈ A := Finset.max'_mem A hne
  have hAb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := fun x hx => ⟨(hA x hx).1, Finset.le_max' A x hx⟩
  have hMN : M ≤ N - 1 := (hA M hMA).2
  have hcM := card_le_of_bound A M hAb
  rcases Nat.lt_or_ge M (N - 1) with hlt | hge
  · rcases Nat.lt_or_ge M (N - 2) with hlt2 | hge2
    · -- M ≤ N - 3
      rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
      · set A' := A.erase M with hA'
        have hA'card : A'.card + 1 = A.card := Finset.card_erase_add_one hMA
        have hne' : A'.Nonempty := by rw [← Finset.card_pos]; omega
        set M' := A'.max' hne' with hM'
        have hM'A' : M' ∈ A' := Finset.max'_mem A' hne'
        have hA'b : ∀ x ∈ A', 1 ≤ x ∧ x ≤ M' := by
          intro x hx
          exact ⟨(hAb x (Finset.mem_erase.mp hx).2).1, Finset.le_max' A' x hx⟩
        have hM'lt : M' < M := by
          have h1 := Finset.mem_erase.mp hM'A'
          have := (hAb M' h1.2).2; omega
        have hsub : SS A' (2 * N - 1 - M) := by
          by_cases hc : 2 * N - 1 - M ≤ 2 * M'
          · exact lemmaP1 A' M' (2 * N - 1 - M) (by omega) hA'b hM'A' (by omega) hc (by omega)
          · exact lemmaR6 (2 * N - 1 - M) A' M' (by omega) hA'b hM'A' (by omega) (by omega)
        have := ss_of_erase hMA hsub
        rwa [show 2 * N - 1 - M + M = 2 * N - 1 by omega] at this
      · by_cases hex : ∃ e ∈ A, e % 2 = 0 ∧ 6 ≤ e
        · obtain ⟨e, heA, he0, he6⟩ := hex
          have heM : e ≠ M := by omega
          have he_le : e ≤ M := (hAb e heA).2
          set A'' := A.erase e with hA''
          have hA''card : A''.card + 1 = A.card := Finset.card_erase_add_one heA
          have hMA'' : M ∈ A'' := Finset.mem_erase.mpr ⟨heM.symm, hMA⟩
          have hA''b : ∀ x ∈ A'', 1 ≤ x ∧ x ≤ M := fun x hx => hAb x (Finset.mem_erase.mp hx).2
          have hsub : SS A'' (2 * N - 1 - e) := by
            by_cases hc : 2 * N - 1 - e ≤ 2 * M
            · exact lemmaP1 A'' M (2 * N - 1 - e) (by omega) hA''b hMA'' (by omega) hc (by omega)
            · exact lemmaR (2 * N - 1 - e) A'' M (by omega) (by omega) hA''b hMA'' (by omega)
                (by omega)
          have := ss_of_erase heA hsub
          rwa [show 2 * N - 1 - e + e = 2 * N - 1 by omega] at this
        · push Not at hex
          have hev : ∀ x ∈ A, x % 2 = 0 → x ∈ ({2, 4} : Finset ℕ) := by
            intro x hx hx0
            have := hex x hx hx0
            have := (hAb x hx).1
            rw [Finset.mem_insert, Finset.mem_singleton]; omega
          have hsp := card_split_parity A
          have hO0 := odd_card_le A ∅ M hAb (by simp)
          simp only [Finset.card_empty, add_zero] at hO0
          have h4A : 4 ∈ A := by
            by_contra h4
            have hev' : ∀ x ∈ A, x % 2 = 0 → x ∈ ({2} : Finset ℕ) := by
              intro x hx hx0
              have := hev x hx hx0
              rw [Finset.mem_insert, Finset.mem_singleton] at this
              rw [Finset.mem_singleton]
              rcases this with h | h
              · exact h
              · exact absurd (h ▸ hx) h4
            have := even_card_le A {2} hev'
            rw [Finset.card_singleton] at this; omega
          have hE := even_card_le A {2, 4} hev
          have hE2 : ({2, 4} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          have hMeq : M = N - 4 := by omega
          have hmiss : ∀ o, o % 2 = 1 → 1 ≤ o → o ≤ M → o ∈ A := by
            intro o ho1 ho2 ho3
            by_contra hoA
            have := odd_card_le A {o} M hAb (by
              intro x hx; rw [Finset.mem_singleton] at hx; subst hx
              exact ⟨ho1, ho2, ho3, hoA⟩)
            simp at this; omega
          have h5 := hmiss 5 (by omega) (by omega) (by omega)
          have hM2 := hmiss (M - 2) (by omega) (by omega) (by omega)
          have := ss4 hMA hM2 h4A h5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [show M + (M - 2) + 4 + 5 = 2 * N - 1 by omega] at this
    · -- M = N - 2
      have hMeq : M = N - 2 := by omega
      have := lemmaTodd A M (by omega) (by omega) hAb hMA (by omega)
      rwa [show 2 * M + 3 = 2 * N - 1 by omega] at this
  · -- M = N - 1
    have hMeq : M = N - 1 := by omega
    have := lemmaTeven A M (by omega) (by omega) hAb hMA (by omega)
    rwa [show 2 * M + 1 = 2 * N - 1 by omega] at this


/-! ### The main theorem -/

/-- **Theorem OH.** For odd `N ≥ 15` and odd `t` with `(3N+1)/2 ≤ t ≤ 2N - 1`, every `A ⊆ [1,N]`
with `|A| ≥ (N+1)/2` has `t` as a sum of distinct elements. -/
theorem theoremOH (A : Finset ℕ) (N t : ℕ) (hNodd : N % 2 = 1) (htodd : t % 2 = 1)
    (h15 : 15 ≤ N) (hlo : 3 * N + 1 ≤ 2 * t) (hup : t + 1 ≤ 2 * N)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hcard : N + 1 ≤ 2 * A.card) : SS A t := by
  have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
  set M := A.max' hne with hMdef
  have hMA : M ∈ A := Finset.max'_mem A hne
  have hAb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := fun x hx => ⟨(hA x hx).1, Finset.le_max' A x hx⟩
  have hMN : M ≤ N := (hA M hMA).2
  have hcM := card_le_of_bound A M hAb
  rcases Nat.lt_or_ge M N with hlt | hge
  · by_cases hc : t ≤ 2 * M
    · exact lemmaP1 A M t htodd hAb hMA (by omega) hc (by omega)
    · rcases Nat.lt_or_ge (t + 3) (2 * N + 1) with ht3 | ht3
      · exact lemmaR t A M (by omega) htodd hAb hMA (by omega) (by omega)
      · have htq : t = 2 * N - 1 := by omega
        rw [htq]
        exact lemmaQ A N hNodd h15 (fun x hx => ⟨(hAb x hx).1, by have := (hAb x hx).2; omega⟩)
          hcard
  · have hMeq : M = N := by omega
    rw [hMeq] at hMA
    exact caseNA A N t hNodd htodd (by omega) (by omega) hup hA hMA hcard

/-- Theorems O and OH together: odd `N ≥ 15`, odd `t` with `N + 6 ≤ t ≤ 2N - 1`. -/
theorem theoremFull (A : Finset ℕ) (N t : ℕ) (hNodd : N % 2 = 1) (htodd : t % 2 = 1)
    (h15 : 15 ≤ N) (h6 : N + 6 ≤ t) (hup : t + 1 ≤ 2 * N)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hcard : N + 1 ≤ 2 * A.card) : SS A t := by
  by_cases hlow : 2 * t + 1 ≤ 3 * N
  · exact theoremO A N t hNodd htodd h6 hlow hA hcard
  · exact theoremOH A N t hNodd htodd h15 (by omega) hup hA hcard

/-- **The exact value.** For odd `N ≥ 15` and odd `t` with `N + 6 ≤ t ≤ 2N - 1`, the largest
`A ⊆ [1,N]` with `t ∉ Σ(A)` has exactly `(N-1)/2` elements: the even numbers attain it, and every
`A` with `(N+1)/2` elements has `t ∈ Σ(A)`. -/
theorem exact_value (N t : ℕ) (hNodd : N % 2 = 1) (htodd : t % 2 = 1)
    (h15 : 15 ≤ N) (h6 : N + 6 ≤ t) (hup : t + 1 ≤ 2 * N) :
    (∃ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧ A.card = (N - 1) / 2 ∧ ¬ SS A t) ∧
    (∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) → (N - 1) / 2 < A.card → SS A t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hc, hb, hav⟩ := evens_avoid N t htodd
    exact ⟨_, hb, by rw [hc]; omega, hav⟩
  · intro A hA hlt
    exact theoremFull A N t hNodd htodd h15 h6 hup hA (by omega)

/-! ### Theorem E2 (as in `Erdos361E2.lean`) -/

/-- **Theorem E2.** For even `N ≥ 10` and odd `t` with `N < t < 2N`, every `A ⊆ [1,N]` with
`|A| ≥ N/2 + 1` has `t` as a sum of distinct elements. With `evens_avoid`, `F(N,t) = N/2`. -/
theorem theoremE2 (A : Finset ℕ) (N t : ℕ) (hNeven : N % 2 = 0) (h10 : 10 ≤ N) (htodd : t % 2 = 1)
    (h1 : N + 1 ≤ t) (hup : t + 1 ≤ 2 * N) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hcard : N + 2 ≤ 2 * A.card) : SS A t := by
  have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
  set M := A.max' hne with hM
  have hMA : M ∈ A := Finset.max'_mem A hne
  have hAb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M := fun x hx => ⟨(hA x hx).1, Finset.le_max' A x hx⟩
  have hMN : M ≤ N := (hA M hMA).2
  have hcM := card_le_of_bound A M hAb
  by_cases hc : t ≤ 2 * M
  · exact lemmaP1 A M t htodd hAb hMA (by omega) hc (by omega)
  · exact lemmaR t A M (by omega) htodd hAb hMA (by omega) (by omega)


/-- **Conjecture 9.4 of arXiv:2611.17205 for every `1/2 < c < 1`, with an explicit threshold.**
For odd `n` with `(2c-1)n ≥ 1`, `(1-c)n > 4` and `cn ≥ 16`, put `N = ⌊cn⌋`. The largest
`A ⊆ [1,N]` with no subset summing to `n` has exactly `⌊N/2⌋` elements. -/
theorem conj94 (c : ℝ) (hc1 : 1 / 2 < c) (hc2 : c < 1) (n : ℕ) (hnodd : n % 2 = 1)
    (hn1 : 1 ≤ (2 * c - 1) * n) (hn2 : 4 < (1 - c) * n) (hn3 : 16 ≤ c * n) :
    (∃ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ ⌊c * n⌋₊) ∧ A.card = ⌊c * n⌋₊ / 2 ∧ ¬ SS A n) ∧
    (∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ ⌊c * n⌋₊) → ⌊c * n⌋₊ / 2 < A.card → SS A n) := by
  set N := ⌊c * n⌋₊ with hNdef
  have hcn0 : 0 ≤ c * n := by positivity
  have hfl : (N : ℝ) ≤ c * n := Nat.floor_le hcn0
  have hfl2 : c * n < (N : ℝ) + 1 := Nat.lt_floor_add_one (c * n)
  have hNn : N < n := by
    have : (N : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hn5 : N + 5 ≤ n := by
    have : (N : ℝ) + 4 < n := by nlinarith
    have : N + 4 < n := by exact_mod_cast this
    omega
  have hN16 : 16 ≤ N := by
    have : (16 : ℝ) < N + 1 := by linarith
    have : 16 < N + 1 := by exact_mod_cast this
    omega
  have hn2N : n + 1 ≤ 2 * N := by
    have h1 : ((n : ℝ) + 1) / 2 ≤ c * n := by nlinarith
    have h2 : (n : ℝ) + 1 < 2 * N + 2 := by linarith
    have h3 : n + 1 < 2 * N + 2 := by exact_mod_cast h2
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨hc, hb, hav⟩ := evens_avoid N n hnodd
    exact ⟨_, hb, hc, hav⟩
  · intro A hA hlt
    rcases Nat.even_or_odd N with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact theoremE2 A N n (by omega) (by omega) hnodd (by omega) (by omega) hA (by omega)
    · exact theoremFull A N n (by omega) hnodd (by omega) (by omega) (by omega) hA (by omega)

end Erdos361OddHigh

#print axioms Erdos361OddHigh.oneStruct
#print axioms Erdos361OddHigh.mainCase2
#print axioms Erdos361OddHigh.caseNA
#print axioms Erdos361OddHigh.lemmaTeven
#print axioms Erdos361OddHigh.lemmaTodd
#print axioms Erdos361OddHigh.lemmaQ
#print axioms Erdos361OddHigh.theoremOH
#print axioms Erdos361OddHigh.theoremFull
#print axioms Erdos361OddHigh.exact_value
#print axioms Erdos361OddHigh.theoremE2
#print axioms Erdos361OddHigh.conj94
