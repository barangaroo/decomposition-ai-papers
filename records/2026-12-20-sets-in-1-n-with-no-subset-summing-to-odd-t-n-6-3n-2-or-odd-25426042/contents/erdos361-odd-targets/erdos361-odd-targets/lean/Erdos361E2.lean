import Mathlib

/-!
# Odd targets below twice an even cutoff (Theorem E2 of the paper). The prelude (SS, ss2, ss3, ss_add, refl_main, fixed_card_*, lemmaP1, evens_avoid) is copied from Erdos361OddN.lean in this folder, in its own namespace.

`SS A t` : `t` is a sum of distinct elements of `A`.
-/

namespace Erdos361E2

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
  push_neg at hno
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
    push_neg at hn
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

end Erdos361E2

#print axioms Erdos361E2.lemmaT
#print axioms Erdos361E2.lemmaR6
#print axioms Erdos361E2.lemmaR
#print axioms Erdos361E2.theoremE2
#print axioms Erdos361E2.evens_avoid
