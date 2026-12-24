import Mathlib

/-!
# Odd targets above a cutoff: Lemmas P1, L2, U and Theorems E, O of the accompanying paper

`SS A t` : `t` is a sum of distinct elements of `A`.
-/

namespace Erdos361OddN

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

end Erdos361OddN

#print axioms Erdos361OddN.theoremO
#print axioms Erdos361OddN.evens_avoid
#print axioms Erdos361OddN.mainCase
#print axioms Erdos361OddN.lemmaU
#print axioms Erdos361OddN.lemmaP1
#print axioms Erdos361OddN.lemmaL2
#print axioms Erdos361OddN.theoremE
