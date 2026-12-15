import Mathlib

open scoped BigOperators
open Filter Topology

namespace CompactAbelianHaralambis

/-! ### 1. Distance to the nearest integer on `ℝ` and `AddCircle (1 : ℝ)` -/

/-- Distance from a real number to the nearest integer. -/
noncomputable def circDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma circDist_nonneg (x : ℝ) : 0 ≤ circDist x := abs_nonneg _

lemma circDist_le_half (x : ℝ) : circDist x ≤ 1 / 2 := by
  simpa [circDist] using abs_sub_round x

lemma circDist_le_abs_sub_int (x : ℝ) (n : ℤ) : circDist x ≤ |x - (n : ℝ)| := by
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  rcases eq_or_ne n (round x) with rfl | hne
  · exact le_rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (n : ℝ) ≤ (round x : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have h2 : 1 / 2 ≤ x - (n : ℝ) := by linarith [(abs_le.mp hhalf).1]
      calc circDist x ≤ 1 / 2 := hhalf
        _ ≤ x - (n : ℝ) := h2
        _ ≤ |x - (n : ℝ)| := le_abs_self _
    · have h1 : (round x : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have h2 : 1 / 2 ≤ (n : ℝ) - x := by linarith [(abs_le.mp hhalf).2]
      calc circDist x ≤ 1 / 2 := hhalf
        _ ≤ (n : ℝ) - x := h2
        _ = -(x - (n : ℝ)) := by ring
        _ ≤ |x - (n : ℝ)| := neg_le_abs _

lemma exists_int_circDist_eq (x : ℝ) : ∃ n : ℤ, circDist x = |x - (n : ℝ)| :=
  ⟨round x, rfl⟩

lemma circDist_eq_of_sub_int {x y : ℝ} {n : ℤ} (h : x - y = (n : ℝ)) :
    circDist x = circDist y := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_int_circDist_eq y
    calc circDist x ≤ |x - ((m + n : ℤ) : ℝ)| := circDist_le_abs_sub_int x (m + n)
      _ = |y - (m : ℝ)| := by push_cast; congr 1; linarith
      _ = circDist y := hm.symm
  · obtain ⟨m, hm⟩ := exists_int_circDist_eq x
    calc circDist y ≤ |y - ((m - n : ℤ) : ℝ)| := circDist_le_abs_sub_int y (m - n)
      _ = |x - (m : ℝ)| := by push_cast; congr 1; linarith
      _ = circDist x := hm.symm

lemma circDist_add_int (x : ℝ) (n : ℤ) : circDist (x + (n : ℝ)) = circDist x :=
  circDist_eq_of_sub_int (n := n) (by ring)

lemma circDist_neg (x : ℝ) : circDist (-x) = circDist x := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_int_circDist_eq x
    calc circDist (-x) ≤ |-x - ((-m : ℤ) : ℝ)| := circDist_le_abs_sub_int (-x) (-m)
      _ = |-(x - (m : ℝ))| := by push_cast; congr 1; ring
      _ = |x - (m : ℝ)| := abs_neg _
      _ = circDist x := hm.symm
  · obtain ⟨m, hm⟩ := exists_int_circDist_eq (-x)
    calc circDist x ≤ |x - ((-m : ℤ) : ℝ)| := circDist_le_abs_sub_int x (-m)
      _ = |-(-x - (m : ℝ))| := by push_cast; congr 1; ring
      _ = |-x - (m : ℝ)| := abs_neg _
      _ = circDist (-x) := hm.symm

lemma circDist_zero : circDist 0 = 0 := by
  have h1 : circDist 0 ≤ |(0 : ℝ) - ((0 : ℤ) : ℝ)| := circDist_le_abs_sub_int 0 0
  have h2 : 0 ≤ circDist 0 := circDist_nonneg 0
  simp at h1
  linarith

lemma circDist_half : circDist (1 / 2 : ℝ) = 1 / 2 := by
  apply le_antisymm (circDist_le_half _)
  obtain ⟨n, hn⟩ := exists_int_circDist_eq (1 / 2 : ℝ)
  rw [hn]
  rcases le_or_gt n 0 with hle | hgt
  · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- If `|x - 1/2| ≤ 1/2 - δ` (with `0 ≤ δ`), then `circDist x ≥ δ`. -/
lemma circDist_ge_of_abs_sub_half_le {x δ : ℝ} (hδ : 0 ≤ δ) (h : |x - 1 / 2| ≤ 1 / 2 - δ) :
    δ ≤ circDist x := by
  have hx1 : δ ≤ x := by linarith [(abs_le.mp h).1]
  have hx2 : x ≤ 1 - δ := by linarith [(abs_le.mp h).2]
  obtain ⟨n, hn⟩ := exists_int_circDist_eq x
  rw [hn]
  rcases le_or_gt n 0 with hle | hgt
  · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- If `|1 + 2 * a| ≤ 1 - 2 * δ` (with `0 ≤ δ`), then `circDist a ≥ δ`. -/
lemma circDist_ge_of_abs_one_add_two_mul_le {a δ : ℝ} (hδ : 0 ≤ δ)
    (h : |1 + 2 * a| ≤ 1 - 2 * δ) : δ ≤ circDist a := by
  have h1 : |(-a) - 1 / 2| ≤ 1 / 2 - δ := by
    have heq : (-a) - 1 / 2 = -(1 + 2 * a) / 2 := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [← circDist_neg a]
  exact circDist_ge_of_abs_sub_half_le hδ h1

/-- Distance to `0` on the circle `AddCircle (1 : ℝ) = ℝ ⧸ ℤ`. -/
noncomputable def circDistT : AddCircle (1 : ℝ) → ℝ :=
  Quotient.lift circDist (by
    intro a b hab
    change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) a b at hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hsub : b - a = (n : ℝ) := by
      have : -a + b = (n : ℝ) := by simpa [zsmul_eq_mul] using hn.symm
      linarith
    exact (circDist_eq_of_sub_int hsub).symm)

@[simp]
lemma circDistT_coe (x : ℝ) : circDistT (x : AddCircle (1 : ℝ)) = circDist x := rfl

lemma circDistT_nonneg (z : AddCircle (1 : ℝ)) : 0 ≤ circDistT z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => exact circDist_nonneg x

lemma circDistT_le_half (z : AddCircle (1 : ℝ)) : circDistT z ≤ 1 / 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x => exact circDist_le_half x

lemma circDistT_neg (z : AddCircle (1 : ℝ)) : circDistT (-z) = circDistT z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    change circDistT ((-x : ℝ) : AddCircle (1 : ℝ)) = circDist x
    exact circDist_neg x

lemma circDistT_zero : circDistT (0 : AddCircle (1 : ℝ)) = 0 := by
  change circDistT ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
  exact circDist_zero

lemma circDist_lip (x y : ℝ) : |circDist x - circDist y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq x
    have hle : circDist y ≤ |y - (n : ℝ)| := circDist_le_abs_sub_int y n
    have htri : |y - (n : ℝ)| ≤ |x - (n : ℝ)| + |y - x| := by
      have : y - (n : ℝ) = (x - (n : ℝ)) + (y - x) := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_sub_comm y x] at htri
    linarith
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq y
    have hle : circDist x ≤ |x - (n : ℝ)| := circDist_le_abs_sub_int x n
    have htri : |x - (n : ℝ)| ≤ |y - (n : ℝ)| + |x - y| := by
      have : x - (n : ℝ) = (y - (n : ℝ)) + (x - y) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith

lemma continuous_circDist : Continuous circDist := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (circDist_lip y x) hy

/-! ### 2. D-avoiding sets, Følner sequences, and the character parameter `κ` -/

/-- A subset `A` of an abelian group `Γ` is `D`-avoiding if `(A - A) ∩ D = ∅`. -/
def Avoids {Γ : Type*} [AddCommGroup Γ] (D : Finset Γ) (A : Set Γ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a - b ∉ D

/-- A finite subset `A : Finset Γ` is `D`-avoiding if `(A - A) ∩ D = ∅`. -/
def AvoidsFin {Γ : Type*} [AddCommGroup Γ] (D A : Finset Γ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a - b ∉ D

lemma avoidsFin_iff_avoids {Γ : Type*} [AddCommGroup Γ] (D A : Finset Γ) :
    AvoidsFin D A ↔ Avoids D (A : Set Γ) := by
  rfl

/-- A Følner sequence in an abelian group `Γ`. -/
def IsFolner {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (F : ℕ → Finset Γ) : Prop :=
  (∀ N, 0 < (F N).card) ∧
  ∀ g : Γ, Tendsto
    (fun N => (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) / ((F N).card : ℝ))
    atTop (nhds 0)

/-- Minimum circle distance of a character `χ` on a finite set `D`. -/
noncomputable def charMinDist {Γ : Type*} [AddCommGroup Γ]
    (D : Finset Γ) (χ : Γ →+ AddCircle (1 : ℝ)) : ℝ :=
  if h : D.Nonempty then D.inf' h (fun g => circDistT (χ g)) else 1 / 2

lemma charMinDist_le {Γ : Type*} [AddCommGroup Γ]
    {D : Finset Γ} {χ : Γ →+ AddCircle (1 : ℝ)} {g : Γ} (hg : g ∈ D) :
    charMinDist D χ ≤ circDistT (χ g) := by
  have hne : D.Nonempty := ⟨g, hg⟩
  simp only [charMinDist, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hg

lemma le_charMinDist {Γ : Type*} [AddCommGroup Γ]
    {D : Finset Γ} {χ : Γ →+ AddCircle (1 : ℝ)} {c : ℝ}
    (hD : D.Nonempty) (hc : ∀ g ∈ D, c ≤ circDistT (χ g)) :
    c ≤ charMinDist D χ := by
  simp only [charMinDist, hD, ↓reduceDIte]
  exact Finset.le_inf' hD _ hc

lemma charMinDist_nonneg {Γ : Type*} [AddCommGroup Γ]
    (D : Finset Γ) (χ : Γ →+ AddCircle (1 : ℝ)) : 0 ≤ charMinDist D χ := by
  by_cases hD : D.Nonempty
  · exact le_charMinDist hD (fun g _ => circDistT_nonneg _)
  · simp [charMinDist, hD]

lemma charMinDist_le_half {Γ : Type*} [AddCommGroup Γ]
    (D : Finset Γ) (χ : Γ →+ AddCircle (1 : ℝ)) : charMinDist D χ ≤ 1 / 2 := by
  by_cases hD : D.Nonempty
  · obtain ⟨g, hg⟩ := hD
    exact le_trans (charMinDist_le hg) (circDistT_le_half _)
  · simp [charMinDist, hD]

/-- The character parameter `κ_Γ(D) = sup_{χ : Γ →+ 𝕋} min_{g ∈ D} ‖χ(g)‖`. -/
noncomputable def kappa {Γ : Type*} [AddCommGroup Γ] (D : Finset Γ) : ℝ :=
  sSup (Set.range (charMinDist D))

lemma charMinDist_le_kappa {Γ : Type*} [AddCommGroup Γ]
    (D : Finset Γ) (χ : Γ →+ AddCircle (1 : ℝ)) : charMinDist D χ ≤ kappa D := by
  apply le_csSup
  · refine ⟨1 / 2, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact charMinDist_le_half D ψ
  · exact ⟨χ, rfl⟩

lemma kappa_le {Γ : Type*} [AddCommGroup Γ] {D : Finset Γ} {c : ℝ}
    (hc : ∀ χ : Γ →+ AddCircle (1 : ℝ), charMinDist D χ ≤ c) : kappa D ≤ c := by
  apply csSup_le
  · exact ⟨charMinDist D 0, 0, rfl⟩
  · rintro _ ⟨χ, rfl⟩
    exact hc χ

lemma kappa_nonneg {Γ : Type*} [AddCommGroup Γ] (D : Finset Γ) : 0 ≤ kappa D :=
  le_trans (charMinDist_nonneg D 0) (charMinDist_le_kappa D 0)

lemma kappa_le_half {Γ : Type*} [AddCommGroup Γ] (D : Finset Γ) : kappa D ≤ 1 / 2 :=
  kappa_le (fun χ => charMinDist_le_half D χ)

lemma kappa_congr_neg {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (D₁ D₂ : Finset Γ)
    (h1 : ∀ g ∈ D₁, g ∈ D₂ ∨ -g ∈ D₂)
    (h2 : ∀ g ∈ D₂, g ∈ D₁ ∨ -g ∈ D₁) : kappa D₁ = kappa D₂ := by
  have hchar : ∀ χ : Γ →+ AddCircle (1 : ℝ), charMinDist D₁ χ = charMinDist D₂ χ := by
    intro χ
    by_cases hne1 : D₁.Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne1
      have hne2 : D₂.Nonempty := by
        rcases h1 g₀ hg₀ with h | h
        · exact ⟨g₀, h⟩
        · exact ⟨-g₀, h⟩
      apply le_antisymm
      · apply le_charMinDist hne2
        intro g hg
        rcases h2 g hg with h | h
        · exact charMinDist_le h
        · calc charMinDist D₁ χ ≤ circDistT (χ (-g)) := charMinDist_le h
            _ = circDistT (-χ g) := by rw [map_neg]
            _ = circDistT (χ g) := circDistT_neg _
      · apply le_charMinDist ⟨g₀, hg₀⟩
        intro g hg
        rcases h1 g hg with h | h
        · exact charMinDist_le h
        · calc charMinDist D₂ χ ≤ circDistT (χ (-g)) := charMinDist_le h
            _ = circDistT (-χ g) := by rw [map_neg]
            _ = circDistT (χ g) := circDistT_neg _
    · have hne2 : ¬ D₂.Nonempty := by
        rintro ⟨g, hg⟩
        rcases h2 g hg with h | h
        · exact hne1 ⟨g, h⟩
        · exact hne1 ⟨-g, h⟩
      simp [charMinDist, hne1, hne2]
  simp only [kappa]
  congr 1
  ext r
  simp [hchar]

/-! ### 3. Elementary extension of characters across finite-index subgroups -/

/-- `AddCircle (1 : ℝ)` is divisible by every positive natural number. -/
lemma addCircle_divisible (n : ℕ) (hn : 0 < n) (z : AddCircle (1 : ℝ)) :
    ∃ y : AddCircle (1 : ℝ), n • y = z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((x / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (((n : ℕ) • (x / (n : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [nsmul_eq_mul, mul_div_cancel₀ x hnR]

lemma quotientAddGroup_mk_eq_zero {G : Type*} [AddCommGroup G]
    {K : AddSubgroup G} {x : G} :
    (QuotientAddGroup.mk x : G ⧸ K) = 0 ↔ x ∈ K := by
  change (QuotientAddGroup.mk x : G ⧸ K) = QuotientAddGroup.mk 0 ↔ x ∈ K
  rw [QuotientAddGroup.eq, add_zero, neg_mem_iff]

/-- Extending a character from a subgroup `K ≤ G` by one torsion element over `K`. -/
lemma extend_char_one_step {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) (ψ : K →+ AddCircle (1 : ℝ))
    (x : G) (hx : ∃ n : ℕ, 0 < n ∧ n • x ∈ K) :
    ∃ ψ' : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) →+ AddCircle (1 : ℝ),
      ∀ k : K, ψ' ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ = ψ k := by
  classical
  let n : ℕ := Nat.find hx
  have hn_pos : 0 < n := (Nat.find_spec hx).1
  have hnx : n • x ∈ K := (Nat.find_spec hx).2
  have hn_min : ∀ m : ℕ, 0 < m → m < n → m • x ∉ K := fun m hm hlt => by
    intro hmem
    exact Nat.find_min hx hlt ⟨hm, hmem⟩
  have hdvd : ∀ m : ℤ, m • x ∈ K → (n : ℤ) ∣ m := by
    intro m hm
    let r : ℤ := m % (n : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast hn_pos.ne')
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hn_pos)
    have hrx : r • x ∈ K := by
      have hdiv : (n : ℤ) * (m / (n : ℤ)) + r = m := Int.mul_ediv_add_emod m (n : ℤ)
      have h1 : ((n : ℤ) * (m / (n : ℤ))) • x ∈ K := by
        rw [mul_comm, mul_zsmul, natCast_zsmul]
        exact K.zsmul_mem hnx _
      have h2 : r • x = (m - (n : ℤ) * (m / (n : ℤ))) • x := by
        congr 1; linarith
      rw [h2, sub_zsmul, ← sub_eq_add_neg]
      exact K.sub_mem hm h1
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < n := by omega
      have hnat : r.toNat • x ∈ K := by
        have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        rw [← natCast_zsmul, this]
        exact hrx
      exact hn_min r.toNat hr_pos hr_lt_nat hnat
  obtain ⟨y, hy⟩ := addCircle_divisible n hn_pos (ψ ⟨n • x, hnx⟩)
  have hmem_iff : ∀ g : G, g ∈ (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) ↔
      ∃ k : K, ∃ m : ℤ, k.1 + m • x = g := by
    intro g
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
      exact ⟨⟨a, ha⟩, m, rfl⟩
    · rintro ⟨⟨a, ha⟩, m, rfl⟩
      exact ⟨a, ha, m • x, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩, rfl⟩
  have hval_wd : ∀ (k₁ k₂ : K) (m₁ m₂ : ℤ),
      k₁.1 + m₁ • x = k₂.1 + m₂ • x → ψ k₁ + m₁ • y = ψ k₂ + m₂ • y := by
    intro k₁ k₂ m₁ m₂ heq
    have hdiff : (m₁ - m₂) • x = k₂.1 - k₁.1 := by
      rw [sub_zsmul, ← sub_eq_add_neg]
      calc m₁ • x - m₂ • x = (k₁.1 + m₁ • x) - k₁.1 - m₂ • x := by abel
        _ = (k₂.1 + m₂ • x) - k₁.1 - m₂ • x := by rw [heq]
        _ = k₂.1 - k₁.1 := by abel
    have hmemK : (m₁ - m₂) • x ∈ K := by
      rw [hdiff]
      exact K.sub_mem k₂.2 k₁.2
    obtain ⟨q, hq⟩ := hdvd (m₁ - m₂) hmemK
    have hpsi : ψ k₂ - ψ k₁ = q • ψ ⟨n • x, hnx⟩ := by
      rw [← map_sub, ← map_zsmul]
      congr 1
      ext
      change k₂.1 - k₁.1 = q • (n • x)
      rw [← hdiff, hq, mul_comm, mul_zsmul, natCast_zsmul]
    have hyq : (m₁ - m₂) • y = q • ψ ⟨n • x, hnx⟩ := by
      rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hy]
    have hsub : (ψ k₁ + m₁ • y) - (ψ k₂ + m₂ • y) = 0 := by
      calc (ψ k₁ + m₁ • y) - (ψ k₂ + m₂ • y)
          = (m₁ - m₂) • y - (ψ k₂ - ψ k₁) := by rw [sub_zsmul]; abel
        _ = q • ψ ⟨n • x, hnx⟩ - q • ψ ⟨n • x, hnx⟩ := by rw [hyq, hpsi]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp hsub
  let f : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G) → AddCircle (1 : ℝ) := fun g =>
    let p := (hmem_iff g.1).mp g.2
    ψ p.choose + p.choose_spec.choose • y
  have hf_eq : ∀ (g : (K ⊔ AddSubgroup.zmultiples x : AddSubgroup G)) (k : K) (m : ℤ),
      k.1 + m • x = g.1 → f g = ψ k + m • y := by
    intro g k m hkm
    dsimp only [f]
    exact hval_wd _ k _ m (((hmem_iff g.1).mp g.2).choose_spec.choose_spec.trans hkm.symm)
  refine ⟨{
    toFun := f
    map_zero' := by
      rw [hf_eq 0 0 0 (by simp)]
      simp
    map_add' := fun g₁ g₂ => by
      obtain ⟨k₁, m₁, h₁⟩ := (hmem_iff g₁.1).mp g₁.2
      obtain ⟨k₂, m₂, h₂⟩ := (hmem_iff g₂.1).mp g₂.2
      rw [hf_eq g₁ k₁ m₁ h₁, hf_eq g₂ k₂ m₂ h₂]
      rw [hf_eq (g₁ + g₂) (k₁ + k₂) (m₁ + m₂) (by
        change (k₁.1 + k₂.1) + (m₁ + m₂) • x = g₁.1 + g₂.1
        rw [add_zsmul, ← h₁, ← h₂]; abel)]
      rw [map_add, add_zsmul]
      abel
  }, fun k => ?_⟩
  change f ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ = ψ k
  rw [hf_eq ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ k 0 (by simp)]
  simp

/-- Any character on a finite-index subgroup `K ≤ G` extends to `G`. -/
lemma extend_char_of_finite_quotient {G : Type*} [AddCommGroup G]
    (K : AddSubgroup G) [Finite (G ⧸ K)] (ψ : K →+ AddCircle (1 : ℝ)) :
    ∃ χ : G →+ AddCircle (1 : ℝ), ∀ k : K, χ k.1 = ψ k := by
  classical
  -- Strong induction on the index `Nat.card (G ⧸ K)`.
  suffices h : ∀ idx : ℕ, ∀ (K : AddSubgroup G) [Finite (G ⧸ K)],
      Nat.card (G ⧸ K) = idx → ∀ ψ : K →+ AddCircle (1 : ℝ),
      ∃ χ : G →+ AddCircle (1 : ℝ), ∀ k : K, χ k.1 = ψ k by
    exact h (Nat.card (G ⧸ K)) K rfl ψ
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro K _ hidx ψ
    by_cases htop : K = ⊤
    · refine ⟨{
        toFun := fun g => ψ ⟨g, htop.symm ▸ trivial⟩
        map_zero' := by change ψ 0 = 0; exact map_zero ψ
        map_add' := fun a b => by
          change ψ (⟨a, htop.symm ▸ trivial⟩ + ⟨b, htop.symm ▸ trivial⟩) = _
          exact map_add ψ _ _
      }, fun k => rfl⟩
    · have hex : ∃ x : G, x ∉ K := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr (fun x _ => hall x))
      obtain ⟨x, hxK⟩ := hex
      have htor : ∃ n : ℕ, 0 < n ∧ n • x ∈ K := by
        let q : G ⧸ K := QuotientAddGroup.mk x
        have hpos : 0 < addOrderOf q := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q)
        refine ⟨addOrderOf q, hpos, ?_⟩
        have hq0 : addOrderOf q • q = 0 := addOrderOf_nsmul_eq_zero q
        change (QuotientAddGroup.mk (addOrderOf q • x) : G ⧸ K) = 0 at hq0
        exact quotientAddGroup_mk_eq_zero.mp hq0
      obtain ⟨ψ₁, hψ₁⟩ := extend_char_one_step K ψ x htor
      let K₁ : AddSubgroup G := K ⊔ AddSubgroup.zmultiples x
      have hK_le : K ≤ K₁ := le_sup_left
      let qmap : G ⧸ K →+ G ⧸ K₁ := QuotientAddGroup.map K K₁ (AddMonoidHom.id G) hK_le
      have hsurj : Function.Surjective qmap := by
        intro z
        induction z using QuotientAddGroup.induction_on with
        | H g => exact ⟨QuotientAddGroup.mk g, rfl⟩
      have : Finite (G ⧸ K₁) := Finite.of_surjective qmap hsurj
      let : Fintype (G ⧸ K) := Fintype.ofFinite _
      let : Fintype (G ⧸ K₁) := Fintype.ofFinite _
      have hlt : Nat.card (G ⧸ K₁) < idx := by
        rw [← hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hnotinj : ¬ Function.Injective qmap := by
          intro hinj
          have heq : qmap (QuotientAddGroup.mk x) = qmap 0 := by
            change (QuotientAddGroup.mk x : G ⧸ K₁) = 0
            exact quotientAddGroup_mk_eq_zero.mpr
              (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x))
          have hx0 : (QuotientAddGroup.mk x : G ⧸ K) = 0 := hinj heq
          exact hxK (quotientAddGroup_mk_eq_zero.mp hx0)
        have hle : Fintype.card (G ⧸ K₁) ≤ Fintype.card (G ⧸ K) :=
          Fintype.card_le_of_surjective qmap hsurj
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact hlt'
        · exfalso
          exact hnotinj ((Fintype.bijective_iff_surjective_and_card qmap).mpr ⟨hsurj, heq'.symm⟩).1
      obtain ⟨χ, hχ⟩ := ih (Nat.card (G ⧸ K₁)) hlt K₁ rfl ψ₁
      refine ⟨χ, fun k => ?_⟩
      calc χ k.1 = ψ₁ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩ := hχ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩
        _ = ψ k := hψ₁ k

/-! ### 4. Lemma 2.1: Periodic `D`-avoiding sets from finite-order characters -/

/-- Canonical embedding `ZMod Q →+ AddCircle (1 : ℝ)` sending `r ↦ r.val / Q mod 1`. -/
noncomputable def zmodToAddCircle (Q : ℕ) [NeZero Q] : ZMod Q →+ AddCircle (1 : ℝ) where
  toFun r := (((r.val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' a b := by
    have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
    change ((((a + b).val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((a.val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ)) +
      (((b.val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ))
    rw [← QuotientAddGroup.mk_add]
    rw [QuotientAddGroup.eq]
    rw [AddSubgroup.mem_zmultiples_iff]
    rw [ZMod.val_add]
    refine ⟨((a.val + b.val) / Q : ℕ), ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_natCast]
    have hdiv : ((a.val + b.val) % Q : ℕ) + Q * ((a.val + b.val) / Q) = a.val + b.val := by
      have := Nat.mod_add_div (a.val + b.val) Q
      linarith
    have hdivR : (((a.val + b.val) % Q : ℕ) : ℝ) + (Q : ℝ) * (((a.val + b.val) / Q : ℕ) : ℝ) =
        (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hdiv
    field_simp [hQ]
    linarith

lemma circDistT_zmodToAddCircle {Q : ℕ} [NeZero Q] (r : ZMod Q) :
    circDistT (zmodToAddCircle Q r) =
      ((min r.val (Q - r.val) : ℕ) : ℝ) / (Q : ℝ) := by
  change circDist ((r.val : ℝ) / (Q : ℝ)) = _
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hlt : r.val < Q := r.val_lt
  have h0 : 0 ≤ (r.val : ℝ) / (Q : ℝ) := by positivity
  have h1 : (r.val : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQpos).mpr (by exact_mod_cast hlt)
  apply le_antisymm
  · rcases le_total r.val (Q - r.val) with hle | hle
    · rw [min_eq_left hle]
      calc circDist ((r.val : ℝ) / (Q : ℝ))
          ≤ |(r.val : ℝ) / (Q : ℝ) - ((0 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 0
        _ = (r.val : ℝ) / (Q : ℝ) := by simp only [Int.cast_zero, sub_zero, abs_of_nonneg h0]
    · rw [min_eq_right hle]
      calc circDist ((r.val : ℝ) / (Q : ℝ))
          ≤ |(r.val : ℝ) / (Q : ℝ) - ((1 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 1
        _ = 1 - (r.val : ℝ) / (Q : ℝ) := by
          push_cast; rw [abs_of_nonpos (by linarith)]; ring
        _ = ((Q - r.val : ℕ) : ℝ) / (Q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
          field_simp [hQpos.ne']
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq ((r.val : ℝ) / (Q : ℝ))
    rw [hn]
    rcases le_or_gt n 0 with hle | hgt
    · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      have hmin : ((min r.val (Q - r.val) : ℕ) : ℝ) ≤ (r.val : ℝ) := by
        exact_mod_cast min_le_left r.val (Q - r.val)
      calc ((min r.val (Q - r.val) : ℕ) : ℝ) / (Q : ℝ)
          ≤ (r.val : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right hmin hQpos.le
        _ ≤ (r.val : ℝ) / (Q : ℝ) - (n : ℝ) := by linarith
    · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]
      have hmin : ((min r.val (Q - r.val) : ℕ) : ℝ) ≤ ((Q - r.val : ℕ) : ℝ) := by
        exact_mod_cast min_le_right r.val (Q - r.val)
      have hsub : ((Q - r.val : ℕ) : ℝ) / (Q : ℝ) = 1 - (r.val : ℝ) / (Q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]
        field_simp [hQpos.ne']
      calc ((min r.val (Q - r.val) : ℕ) : ℝ) / (Q : ℝ)
          ≤ ((Q - r.val : ℕ) : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right hmin hQpos.le
        _ = 1 - (r.val : ℝ) / (Q : ℝ) := hsub
        _ ≤ -((r.val : ℝ) / (Q : ℝ) - (n : ℝ)) := by linarith

/-- Level-set avoiding construction from a homomorphism `φ : Γ →+ ZMod Q` (Lemma 2.1). -/
lemma levelSet_avoids {Γ : Type*} [AddCommGroup Γ] {Q : ℕ} [NeZero Q]
    (D : Finset Γ) (φ : Γ →+ ZMod Q) (K : ℕ)
    (hK : ∀ g ∈ D, (K : ℝ) / (Q : ℝ) ≤ circDistT (zmodToAddCircle Q (φ g))) :
    Avoids D { x : Γ | (φ x).val < K } := by
  intro a ha b hb hdiff
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have hdist := hK (a - b) hdiff
  rw [circDistT_zmodToAddCircle, map_sub] at hdist
  have hmin : K ≤ min (φ a - φ b).val (Q - (φ a - φ b).val) := by
    have hmul : (K : ℝ) ≤ ((min (φ a - φ b).val (Q - (φ a - φ b).val) : ℕ) : ℝ) := by
      exact (div_le_div_iff_of_pos_right hQpos).mp hdist
    exact_mod_cast hmul
  have hle1 : K ≤ (φ a - φ b).val := le_trans hmin (min_le_left _ _)
  have hle2 : K ≤ Q - (φ a - φ b).val := le_trans hmin (min_le_right _ _)
  have haK : (φ a).val < K := ha
  have hbK : (φ b).val < K := hb
  have haQ : (φ a).val < Q := (φ a).val_lt
  have hbQ : (φ b).val < Q := (φ b).val_lt
  rcases le_or_gt (φ b).val (φ a).val with hba | hab
  · have hval : (φ a - φ b).val = (φ a).val - (φ b).val := by
      rw [ZMod.val_sub hba]
    omega
  · have hval : (φ a - φ b).val = Q + (φ a).val - (φ b).val := by
      have h1 : (φ a - φ b) + φ b = φ a := sub_add_cancel _ _
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_add] at h2
      have hlt : (φ a - φ b).val < Q := (φ a - φ b).val_lt
      have hge : Q ≤ (φ a - φ b).val + (φ b).val := by
        by_contra hlt'
        push Not at hlt'
        rw [Nat.mod_eq_of_lt hlt'] at h2
        omega
      have hmod : ((φ a - φ b).val + (φ b).val) % Q = (φ a - φ b).val + (φ b).val - Q := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    omega

/-- Along any Følner sequence, every fiber of a surjective `φ : Γ →+ ZMod Q` has density `1/Q`,
    so `{x | (φ x).val < K}` (`K ≤ Q`) has exact asymptotic density `K / Q`. -/
lemma levelSet_density_tendsto {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {Q : ℕ} [NeZero Q] (φ : Γ →+ ZMod Q) (hsurj : Function.Surjective φ)
    (K : ℕ) (hKQ : K ≤ Q) {F : ℕ → Finset Γ} (hF : IsFolner F) :
    Tendsto
      (fun N => (((F N).filter (fun x => (φ x).val < K)).card : ℝ) / ((F N).card : ℝ))
      atTop (nhds ((K : ℝ) / (Q : ℝ))) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  -- Compare every fiber `φ x = r` to the `0`-fiber via a shift `g_r` with `φ g_r = r`.
  have hfiber_diff : ∀ r : ZMod Q, Tendsto
      (fun N => ((((F N).filter (fun x => φ x = r)).card : ℝ) -
                 (((F N).filter (fun x => φ x = 0)).card : ℝ)) / ((F N).card : ℝ))
      atTop (nhds 0) := by
    intro r
    obtain ⟨g, hg⟩ := hsurj r
    have hbd : ∀ N,
        |((((F N).filter (fun x => φ x = r)).card : ℝ) -
          (((F N).filter (fun x => φ x = 0)).card : ℝ)) / ((F N).card : ℝ)| ≤
        (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) / ((F N).card : ℝ) +
        (((F N).filter (fun x => x + (-g) ∉ F N)).card : ℝ) / ((F N).card : ℝ) := by
      intro N
      have hcardN : (0 : ℝ) < ((F N).card : ℝ) := by exact_mod_cast hF.1 N
      rw [abs_div, abs_of_pos hcardN, ← add_div]
      apply div_le_div_of_nonneg_right _ hcardN.le
      rw [abs_le]
      constructor
      · -- `card(fiber 0) - card(fiber r) ≤ card(F N \ (F N - g))`
        have hsub : ((F N).filter (fun x => φ x = 0)).card ≤
            ((F N).filter (fun x => φ x = r)).card +
            ((F N).filter (fun x => x + g ∉ F N)).card := by
          let S0 := (F N).filter (fun x => φ x = 0)
          let S0in := S0.filter (fun x => x + g ∈ F N)
          let S0out := S0.filter (fun x => x + g ∉ F N)
          have hpart : S0.card = S0in.card + S0out.card :=
            (Finset.card_filter_add_card_filter_not (s := S0) (p := fun x => x + g ∈ F N)).symm
          have hin : S0in.card ≤ ((F N).filter (fun x => φ x = r)).card := by
            have hinj : Set.InjOn (fun x => x + g) (S0in : Set Γ) := fun a _ b _ hab =>
              add_right_cancel hab
            rw [← Finset.card_image_of_injOn hinj]
            apply Finset.card_le_card
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            simp only [S0in, S0, Finset.mem_filter] at hx ⊢
            exact ⟨hx.2, by rw [map_add, hx.1.2, zero_add, hg]⟩
          have hout : S0out.card ≤ ((F N).filter (fun x => x + g ∉ F N)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [S0out, S0, Finset.mem_filter] at hx ⊢
            exact ⟨hx.1.1, hx.2⟩
          change S0.card ≤ _
          omega
        have hsubR : (((F N).filter (fun x => φ x = 0)).card : ℝ) ≤
            (((F N).filter (fun x => φ x = r)).card : ℝ) +
            (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) := by exact_mod_cast hsub
        have hnn : (0 : ℝ) ≤ (((F N).filter (fun x => x + (-g) ∉ F N)).card : ℝ) := by positivity
        linarith
      · -- `card(fiber r) - card(fiber 0) ≤ card(F N \ (F N + g))`
        have hsub : ((F N).filter (fun x => φ x = r)).card ≤
            ((F N).filter (fun x => φ x = 0)).card +
            ((F N).filter (fun x => x + (-g) ∉ F N)).card := by
          let Sr := (F N).filter (fun x => φ x = r)
          let Srin := Sr.filter (fun x => x + (-g) ∈ F N)
          let Srout := Sr.filter (fun x => x + (-g) ∉ F N)
          have hpart : Sr.card = Srin.card + Srout.card :=
            (Finset.card_filter_add_card_filter_not (s := Sr) (p := fun x => x + (-g) ∈ F N)).symm
          have hin : Srin.card ≤ ((F N).filter (fun x => φ x = 0)).card := by
            have hinj : Set.InjOn (fun x => x + (-g)) (Srin : Set Γ) := fun a _ b _ hab =>
              add_right_cancel hab
            rw [← Finset.card_image_of_injOn hinj]
            apply Finset.card_le_card
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            simp only [Srin, Sr, Finset.mem_filter] at hx ⊢
            exact ⟨hx.2, by rw [map_add, map_neg, hx.1.2, hg, add_neg_cancel]⟩
          have hout : Srout.card ≤ ((F N).filter (fun x => x + (-g) ∉ F N)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Srout, Sr, Finset.mem_filter] at hx ⊢
            exact ⟨hx.1.1, hx.2⟩
          change Sr.card ≤ _
          omega
        have hsubR : (((F N).filter (fun x => φ x = r)).card : ℝ) ≤
            (((F N).filter (fun x => φ x = 0)).card : ℝ) +
            (((F N).filter (fun x => x + (-g) ∉ F N)).card : ℝ) := by exact_mod_cast hsub
        have hnn : (0 : ℝ) ≤ (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) := by positivity
        linarith
    have hsum_zero : Tendsto
        (fun N => (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) / ((F N).card : ℝ) +
                  (((F N).filter (fun x => x + (-g) ∉ F N)).card : ℝ) / ((F N).card : ℝ))
        atTop (nhds 0) := by
      simpa using (hF.2 g).add (hF.2 (-g))
    exact squeeze_zero_norm hbd hsum_zero
  -- Summing fiber cardinalities over `r : ZMod Q` gives `|F N|`.
  have hsum_fibers : ∀ N, ∑ r : ZMod Q, (((F N).filter (fun x => φ x = r)).card : ℝ) = ((F N).card : ℝ) := by
    intro N
    have hnat : ∑ r : ZMod Q, ((F N).filter (fun x => φ x = r)).card = (F N).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
    exact_mod_cast hnat
  -- Hence the `0`-fiber density tends to `1 / Q`.
  have hzero_fiber : Tendsto
      (fun N => (((F N).filter (fun x => φ x = 0)).card : ℝ) / ((F N).card : ℝ))
      atTop (nhds (1 / (Q : ℝ))) := by
    have hsum_tend : Tendsto
        (fun N => ∑ r : ZMod Q,
          ((((F N).filter (fun x => φ x = r)).card : ℝ) -
           (((F N).filter (fun x => φ x = 0)).card : ℝ)) / ((F N).card : ℝ))
        atTop (nhds 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (ZMod Q)) (fun r _ => hfiber_diff r)
    have hident : ∀ N,
        ∑ r : ZMod Q,
          ((((F N).filter (fun x => φ x = r)).card : ℝ) -
           (((F N).filter (fun x => φ x = 0)).card : ℝ)) / ((F N).card : ℝ) =
        1 - (Q : ℝ) * ((((F N).filter (fun x => φ x = 0)).card : ℝ) / ((F N).card : ℝ)) := by
      intro N
      have hcardN : ((F N).card : ℝ) ≠ 0 := by exact_mod_cast (hF.1 N).ne'
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum_fibers N, Finset.sum_const,
        Finset.card_univ, ZMod.card Q, nsmul_eq_mul, sub_div, div_self hcardN, mul_div_assoc]
    simp_rw [hident] at hsum_tend
    have h2 : Tendsto
        (fun N => (1 - (1 - (Q : ℝ) * ((((F N).filter (fun x => φ x = 0)).card : ℝ) / ((F N).card : ℝ)))) / (Q : ℝ))
        atTop (nhds ((1 - 0) / (Q : ℝ))) :=
      (tendsto_const_nhds.sub hsum_tend).div_const (Q : ℝ)
    convert h2 using 1
    · ext N; field_simp [hQpos.ne']; ring
    · congr 1; ring
  -- Hence each fiber `r` has density `1 / Q`.
  have hfiber : ∀ r : ZMod Q, Tendsto
      (fun N => (((F N).filter (fun x => φ x = r)).card : ℝ) / ((F N).card : ℝ))
      atTop (nhds (1 / (Q : ℝ))) := by
    intro r
    have hadd := (hfiber_diff r).add hzero_fiber
    convert hadd using 1
    · ext N; ring
    · congr 1; ring
  -- Sum over the `K` residues `{r : ZMod Q | r.val < K}`.
  let S : Finset (ZMod Q) := Finset.univ.filter (fun r : ZMod Q => r.val < K)
  have hScard : S.card = K := by
    have hinj : Set.InjOn (fun k : Fin K => (k.1 : ZMod Q)) ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := by
      intro a _ b _ hab
      ext
      dsimp only at hab
      have ha : (a.1 : ZMod Q).val = a.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2 hKQ)
      have hb : (b.1 : ZMod Q).val = b.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le b.2 hKQ)
      have hval := congr_arg ZMod.val hab
      omega
    have hSeq : S = Finset.univ.image (fun k : Fin K => (k.1 : ZMod Q)) := by
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        exact ⟨⟨r.val, hr⟩, ZMod.natCast_zmod_val r⟩
      · rintro ⟨k, rfl⟩
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le k.2 hKQ)]
        exact k.2
    rw [hSeq, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  have hpart : ∀ N,
      (((F N).filter (fun x => (φ x).val < K)).card : ℝ) / ((F N).card : ℝ) =
      ∑ r ∈ S, (((F N).filter (fun x => φ x = r)).card : ℝ) / ((F N).card : ℝ) := by
    intro N
    rw [← Finset.sum_div]
    congr 1
    have hnat : ((F N).filter (fun x => (φ x).val < K)).card =
        ∑ r ∈ S, ((F N).filter (fun x => φ x = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp [S, and_comm]
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
    exact_mod_cast hnat
  simp_rw [hpart]
  have hsum := tendsto_finsetSum S (fun r _ => hfiber r)
  convert hsum using 1
  rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_one_div]

/-! ### 5. Proposition 4: Sharpness at `rank(Λ) = 3` (`ℤ/8ℤ`, `D = {1, 3, 4}`) -/

def D_ZMod8 : Finset (ZMod 8) := {1, 3, 4}

/-- Every `{1, 3, 4}`-avoiding subset of `ZMod 8` has size at most `2` (two `K_4` cliques). -/
lemma sharpness_ZMod8_card_le (A : Finset (ZMod 8)) (hA : AvoidsFin D_ZMod8 A) :
    A.card ≤ 2 := by
  let C₀ : Finset (ZMod 8) := {0, 1, 4, 5}
  let C₁ : Finset (ZMod 8) := {2, 3, 6, 7}
  have hclique : ∀ C : Finset (ZMod 8),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x - y ∈ D_ZMod8 ∨ y - x ∈ D_ZMod8) →
      (A ∩ C).card ≤ 1 := by
    intro C hC
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at hx hy
    rcases hC x hx.2 y hy.2 hne with h | h
    · exact hA x hx.1 y hy.1 h
    · exact hA y hy.1 x hx.1 h
  have hC₀ : (A ∩ C₀).card ≤ 1 := hclique C₀ (by decide)
  have hC₁ : (A ∩ C₁).card ≤ 1 := hclique C₁ (by decide)
  have hunion : A = (A ∩ C₀) ∪ (A ∩ C₁) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hcov_all : ∀ z : ZMod 8, z ∈ C₀ ∨ z ∈ C₁ := by decide
      have hcov : x ∈ C₀ ∨ x ∈ C₁ := hcov_all x
      rcases hcov with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  calc A.card = ((A ∩ C₀) ∪ (A ∩ C₁)).card := by rw [← hunion]
    _ ≤ (A ∩ C₀).card + (A ∩ C₁).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add hC₀ hC₁
    _ = 2 := by norm_num

/-- `A = {0, 2}` is `{1, 3, 4}`-avoiding in `ZMod 8` of size `2`. -/
lemma sharpness_ZMod8_witness :
    ∃ A : Finset (ZMod 8), AvoidsFin D_ZMod8 A ∧ A.card = 2 := by
  refine ⟨{0, 2}, ?_, by decide⟩
  intro a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Exact value `κ_{ℤ/8ℤ}({1, 3, 4}) = 1/8`. -/
lemma sharpness_ZMod8_kappa : kappa D_ZMod8 = 1 / 8 := by
  apply le_antisymm
  · apply kappa_le
    intro χ
    -- `8 • χ 1 = 0` in `AddCircle (1 : ℝ)`, so `χ 1 = c / 8 mod 1` for some `c ∈ Fin 8`.
    have h8 : (8 : ℕ) • χ 1 = 0 := by
      rw [← map_nsmul]
      have : (8 : ℕ) • (1 : ZMod 8) = 0 := by decide
      rw [this, map_zero]
    induction h1 : χ 1 using QuotientAddGroup.induction_on with
    | H x =>
      have h8x : ((8 * x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have : (8 : ℕ) • (x : AddCircle (1 : ℝ)) = ((8 * x : ℝ) : AddCircle (1 : ℝ)) := by
          change (((8 : ℕ) • x : ℝ) : AddCircle (1 : ℝ)) = _
          rw [nsmul_eq_mul]; norm_num
        rw [← this, ← h1, h8]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (quotientAddGroup_mk_eq_zero.mp h8x)
      have hxk : 8 * x = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
      have hx : x = (k : ℝ) / 8 := by linarith
      have hchi : ∀ m : ℕ, χ (m : ZMod 8) = (((m * k : ℤ) / 8 : ℝ) : AddCircle (1 : ℝ)) := by
        intro m
        have hm : (m : ZMod 8) = m • (1 : ZMod 8) := by simp
        rw [hm, map_nsmul, h1]
        change (((m : ℕ) • x : ℝ) : AddCircle (1 : ℝ)) = _
        rw [nsmul_eq_mul, hx]
        congr 1; push_cast; ring
      -- Split on `k % 8`.
      let r : ℤ := k % 8
      have hr_mod : ∀ m : ℕ, circDistT (χ (m : ZMod 8)) = circDist (((m : ℤ) * r : ℤ) / 8 : ℝ) := by
        intro m
        rw [hchi m, circDistT_coe]
        apply circDist_eq_of_sub_int (n := (m : ℤ) * (k / 8))
        have hdiv : 8 * (k / 8) + r = k := Int.mul_ediv_add_emod k 8
        have hdivR : (8 : ℝ) * ((k / 8 : ℤ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
        push_cast
        field_simp
        nlinarith
      have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
      have hr8 : r < 8 := Int.emod_lt_of_pos k (by norm_num)
      have hmem1 : (1 : ZMod 8) ∈ D_ZMod8 := by decide
      have hmem3 : (3 : ZMod 8) ∈ D_ZMod8 := by decide
      have hmem4 : (4 : ZMod 8) ∈ D_ZMod8 := by decide
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr
      · -- r = 0: χ(4) = 0
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (4 : ZMod 8)) := charMinDist_le hmem4
          _ = circDist (((4 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 4
          _ ≤ |(((4 : ℤ) * r : ℤ) / 8 : ℝ) - ((0 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 0
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 1: χ(1) = 1/8
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (1 : ZMod 8)) := charMinDist_le hmem1
          _ = circDist (((1 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 1
          _ ≤ |(((1 : ℤ) * r : ℤ) / 8 : ℝ) - ((0 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 0
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 2: χ(4) = 8/8 = 1
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (4 : ZMod 8)) := charMinDist_le hmem4
          _ = circDist (((4 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 4
          _ ≤ |(((4 : ℤ) * r : ℤ) / 8 : ℝ) - ((1 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 1
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 3: χ(3) = 9/8 -> 1/8
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (3 : ZMod 8)) := charMinDist_le hmem3
          _ = circDist (((3 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 3
          _ ≤ |(((3 : ℤ) * r : ℤ) / 8 : ℝ) - ((1 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 1
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 4: χ(4) = 16/8 = 2
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (4 : ZMod 8)) := charMinDist_le hmem4
          _ = circDist (((4 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 4
          _ ≤ |(((4 : ℤ) * r : ℤ) / 8 : ℝ) - ((2 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 2
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 5: χ(3) = 15/8 -> 1/8
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (3 : ZMod 8)) := charMinDist_le hmem3
          _ = circDist (((3 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 3
          _ ≤ |(((3 : ℤ) * r : ℤ) / 8 : ℝ) - ((2 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 2
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 6: χ(4) = 24/8 = 3
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (4 : ZMod 8)) := charMinDist_le hmem4
          _ = circDist (((4 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 4
          _ ≤ |(((4 : ℤ) * r : ℤ) / 8 : ℝ) - ((3 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 3
          _ ≤ 1 / 8 := by rw [hr]; norm_num
      · -- r = 7: χ(1) = 7/8 -> 1/8
        calc charMinDist D_ZMod8 χ ≤ circDistT (χ (1 : ZMod 8)) := charMinDist_le hmem1
          _ = circDist (((1 : ℤ) * r : ℤ) / 8 : ℝ) := hr_mod 1
          _ ≤ |(((1 : ℤ) * r : ℤ) / 8 : ℝ) - ((1 : ℤ) : ℝ)| := circDist_le_abs_sub_int _ 1
          _ ≤ 1 / 8 := by rw [hr]; norm_num
  · -- Lower bound: `zmodToAddCircle 8` gives `1/8, 3/8, 4/8`.
    refine le_trans ?_ (charMinDist_le_kappa D_ZMod8 (zmodToAddCircle 8))
    apply le_charMinDist (by decide : D_ZMod8.Nonempty)
    intro g hg
    rw [circDistT_zmodToAddCircle]
    simp only [D_ZMod8, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have : (1 : ZMod 8).val = 1 := rfl
      rw [this]; norm_num
    · have : (3 : ZMod 8).val = 3 := rfl
      rw [this]; norm_num
    · have : (4 : ZMod 8).val = 4 := rfl
      rw [this]; norm_num

/-- **Proposition 4 (Sharpness at `rank(Λ) = 3`):**
    On `ZMod 8` with `D = {1, 3, 4}`, the maximum avoiding-set density is `2/8 = 1/4`,
    strictly larger than `κ(D) = 1/8`. -/
theorem sharpness_ZMod8 :
    (∃ A : Finset (ZMod 8), AvoidsFin D_ZMod8 A ∧ (A.card : ℝ) / 8 = 1 / 4) ∧
    (∀ A : Finset (ZMod 8), AvoidsFin D_ZMod8 A → (A.card : ℝ) / 8 ≤ 1 / 4) ∧
    kappa D_ZMod8 = 1 / 8 ∧
    kappa D_ZMod8 < 1 / 4 := by
  refine ⟨?_, ?_, sharpness_ZMod8_kappa, ?_⟩
  · obtain ⟨A, hA, hcard⟩ := sharpness_ZMod8_witness
    exact ⟨A, hA, by rw [hcard]; norm_num⟩
  · intro A hA
    have hle : (A.card : ℝ) ≤ 2 := by exact_mod_cast sharpness_ZMod8_card_le A hA
    linarith
  · rw [sharpness_ZMod8_kappa]; norm_num

end CompactAbelianHaralambis
