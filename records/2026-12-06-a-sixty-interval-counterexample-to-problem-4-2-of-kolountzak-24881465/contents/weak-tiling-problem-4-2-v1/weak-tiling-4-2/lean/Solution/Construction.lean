import Solution.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring

open MeasureTheory Set

namespace WeakTiling.Counterexample

/-- The 30-element CRT product tile `A₁ ⊂ {0, ..., 899}` with signature `{2, 3, 25}`. -/
def A1List : List ℕ :=
  [0, 20, 45, 65, 100, 145, 180, 200, 225, 245, 280, 325, 360, 380, 405,
   425, 460, 505, 540, 560, 585, 605, 640, 685, 720, 740, 765, 785, 820, 865]

/-- The 30-element CRT product tile `A₂ ⊂ {0, ..., 899}` with signature `{4, 9, 5}`. -/
def A2List : List ℕ :=
  [0, 54, 78, 102, 126, 150, 204, 228, 252, 276, 300, 354, 378, 402, 426,
   450, 504, 528, 552, 576, 600, 654, 678, 702, 726, 750, 804, 828, 852, 876]

/-- The 60-element counterexample set `A = 2 A₁ ∪ (2 A₂ + 1801) ⊂ {0, ..., 3553}` in ascending order. -/
def AList : List ℕ :=
  A1List.map (fun x ↦ 2 * x) ++ A2List.map (fun y ↦ 2 * y + 1801)

/-- The 60-element set `A` as a `Finset ℕ`. -/
def ANat : Finset ℕ := AList.toFinset

/-- The 60-element set `A` as a `Finset ℤ`. -/
def AInt : Finset ℤ := ANat.image (fun n : ℕ ↦ (n : ℤ))

/-- The 30-element set `A₁` as a `Finset ℕ`. -/
def A1Nat : Finset ℕ := A1List.toFinset

/-- The 30-element set `A₂` as a `Finset ℕ`. -/
def A2Nat : Finset ℕ := A2List.toFinset

/-- The 60-interval counterexample set `Ω = ⋃_{a ∈ A} (a, a + 1) ⊂ (0, 3554)`. -/
def Omega : Set ℝ := ⋃ a ∈ ANat, Set.Ioo (a : ℝ) ((a : ℝ) + 1)

lemma A1List_length : A1List.length = 30 := by decide
lemma A2List_length : A2List.length = 30 := by decide
lemma AList_length : AList.length = 60 := by decide

lemma A1List_nodup : A1List.Nodup := by decide
lemma A2List_nodup : A2List.Nodup := by decide
lemma AList_nodup : AList.Nodup := by decide

lemma A1Nat_card : A1Nat.card = 30 := by decide
lemma A2Nat_card : A2Nat.card = 30 := by decide
lemma ANat_card : ANat.card = 60 := by decide

lemma AInt_card : AInt.card = 60 := by
  rw [AInt, Finset.card_image_of_injective _ Nat.cast_injective, ANat_card]

lemma AList_pairwise_gap : AList.Pairwise (fun x y ↦ x + 40 ≤ y) := by decide

lemma zero_mem_ANat : (0 : ℕ) ∈ ANat := by decide
lemma max_mem_ANat : (3553 : ℕ) ∈ ANat := by decide

lemma zero_mem_AInt : (0 : ℤ) ∈ AInt :=
  Finset.mem_image.mpr ⟨0, zero_mem_ANat, rfl⟩

lemma max_mem_AInt : (3553 : ℤ) ∈ AInt :=
  Finset.mem_image.mpr ⟨3553, max_mem_ANat, rfl⟩

lemma ANat_le_3553 : ∀ a ∈ ANat, a ≤ 3553 := by decide

lemma AInt_nonneg : ∀ a ∈ AInt, (0 : ℤ) ≤ a := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨n, _, rfl⟩
  exact Int.natCast_nonneg n

lemma AInt_le_3553 : ∀ a ∈ AInt, a ≤ 3553 := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
  exact_mod_cast ANat_le_3553 n hn

lemma mem_AInt_iff_even_or_odd (k : ℤ) :
    k ∈ AInt ↔
      (∃ x ∈ A1Nat, k = 2 * (x : ℤ)) ∨ (∃ y ∈ A2Nat, k = 2 * (y : ℤ) + 1801) := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    rw [ANat, List.mem_toFinset, AList, List.mem_append, List.mem_map, List.mem_map] at hn
    rcases hn with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · left; refine ⟨x, List.mem_toFinset.mpr hx, ?_⟩; push_cast; ring
    · right; refine ⟨y, List.mem_toFinset.mpr hy, ?_⟩; push_cast; ring
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine Finset.mem_image.mpr ⟨2 * x, ?_, ?_⟩
      · rw [ANat, List.mem_toFinset, AList, List.mem_append]
        left; exact List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩
      · push_cast; ring
    · refine Finset.mem_image.mpr ⟨2 * y + 1801, ?_, ?_⟩
      · rw [ANat, List.mem_toFinset, AList, List.mem_append]
        right; exact List.mem_map.mpr ⟨y, List.mem_toFinset.mp hy, rfl⟩
      · push_cast; ring

lemma even_mem_AInt_iff (q : ℤ) :
    2 * q ∈ AInt ↔ ∃ x ∈ A1Nat, q = (x : ℤ) := by
  rw [mem_AInt_iff_even_or_odd]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨y, _, h⟩)
    · exact ⟨x, hx, by omega⟩
    · omega
  · rintro ⟨x, hx, rfl⟩
    left; exact ⟨x, hx, rfl⟩

lemma odd_mem_AInt_iff (q : ℤ) :
    2 * q + 1 ∈ AInt ↔ ∃ y ∈ A2Nat, q - 900 = (y : ℤ) := by
  rw [mem_AInt_iff_even_or_odd]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨y, hy, h⟩)
    · omega
    · exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, h⟩
    right; exact ⟨y, hy, by omega⟩

lemma ANat_sep {a₁ a₂ : ℕ} (h1 : a₁ ∈ ANat) (h2 : a₂ ∈ ANat) (hne : a₁ ≠ a₂) :
    40 ≤ (a₁ : ℤ) - (a₂ : ℤ) ∨ 40 ≤ (a₂ : ℤ) - (a₁ : ℤ) := by
  have h1' : a₁ ∈ AList := List.mem_toFinset.mp h1
  have h2' : a₂ ∈ AList := List.mem_toFinset.mp h2
  rcases List.getElem_of_mem h1' with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem h2' with ⟨j, hj, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp AList_pairwise_gap
  rcases lt_trichotomy i j with hij | rfl | hji
  · right; have := hpw i j hi hj hij; omega
  · exact absurd rfl hne
  · left; have := hpw j i hj hi hji; omega

lemma Omega_isUnionOfNIntervals : IsUnionOfNIntervals 60 Omega := by
  let a : Fin 60 → ℝ := fun i ↦ (AList[i.1]'(by rw [AList_length]; exact i.2) : ℝ)
  let b : Fin 60 → ℝ := fun i ↦ a i + 1
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i; dsimp [b]; linarith
  · intro i j hij
    have hpw := List.pairwise_iff_getElem.mp AList_pairwise_gap
    have hi : i.1 < AList.length := by rw [AList_length]; exact i.2
    have hj : j.1 < AList.length := by rw [AList_length]; exact j.2
    have hgap : AList[i.1]'hi + 40 ≤ AList[j.1]'hj := hpw i.1 j.1 hi hj hij
    have hgapR : (AList[i.1]'hi : ℝ) + 40 ≤ (AList[j.1]'hj : ℝ) := by exact_mod_cast hgap
    dsimp [a, b]; linarith
  · ext x
    simp only [Omega, Set.mem_iUnion, Set.mem_Ioo, a, b]
    constructor
    · rintro ⟨n, hn, h1, h2⟩
      have hn' : n ∈ AList := List.mem_toFinset.mp hn
      rcases List.getElem_of_mem hn' with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by rwa [AList_length] at hi⟩, h1, h2⟩
    · rintro ⟨i, h1, h2⟩
      have hi : i.1 < AList.length := by rw [AList_length]; exact i.2
      exact ⟨AList[i.1]'hi, List.mem_toFinset.mpr (List.getElem_mem hi), h1, h2⟩

lemma Omega_subset_Icc : Omega ⊆ Set.Icc (0 : ℝ) 3554 := by
  intro x hx
  simp only [Omega, Set.mem_iUnion, Set.mem_Ioo] at hx
  rcases hx with ⟨n, hn, h1, h2⟩
  have hle : (n : ℝ) ≤ 3553 := by exact_mod_cast ANat_le_3553 n hn
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨by linarith, by linarith⟩

lemma Omega_isBounded : Bornology.IsBounded Omega :=
  (Metric.isBounded_Icc (0 : ℝ) 3554).subset Omega_subset_Icc

lemma Omega_measurableSet : MeasurableSet Omega :=
  Finset.measurableSet_biUnion ANat (fun _ _ ↦ measurableSet_Ioo)

lemma mem_Omega_iff_AInt (x : ℝ) :
    x ∈ Omega ↔ ∃ a ∈ AInt, (a : ℝ) < x ∧ x < (a : ℝ) + 1 := by
  simp only [Omega, Set.mem_iUnion, Set.mem_Ioo, AInt, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨(n : ℤ), ⟨n, hn, rfl⟩, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨a, ⟨n, hn, rfl⟩, h1, h2⟩
    exact ⟨n, hn, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- For any non-integer real `x` and integer shift `t`, `x - t ∈ Ω ↔ ⌊x⌋ - t ∈ AInt`. -/
lemma sub_int_mem_Omega_iff {x : ℝ} (hx : x ∉ Set.range ((↑) : ℤ → ℝ)) (t : ℤ) :
    x - (t : ℝ) ∈ Omega ↔ ⌊x⌋ - t ∈ AInt := by
  have hfl_lt : (⌊x⌋ : ℝ) < x := by
    rcases lt_or_eq_of_le (Int.floor_le x) with h | h
    · exact h
    · exact absurd ⟨⌊x⌋, h⟩ hx
  have hlt_fl1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rw [mem_Omega_iff_AInt]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    have hlt1 : (a + t : ℤ) < ⌊x⌋ + 1 := by
      have : ((a + t : ℤ) : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlt2 : ⌊x⌋ < a + t + 1 := by
      have : (⌊x⌋ : ℝ) < ((a + t + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have heq : a = ⌊x⌋ - t := by omega
    rwa [← heq]
  · intro h
    refine ⟨⌊x⌋ - t, h, ?_, ?_⟩ <;> (push_cast; linarith)

lemma mem_Omega_iff_floor {x : ℝ} (hx : x ∉ Set.range ((↑) : ℤ → ℝ)) :
    x ∈ Omega ↔ ⌊x⌋ ∈ AInt := by
  have := sub_int_mem_Omega_iff hx 0
  simpa using this

end WeakTiling.Counterexample
