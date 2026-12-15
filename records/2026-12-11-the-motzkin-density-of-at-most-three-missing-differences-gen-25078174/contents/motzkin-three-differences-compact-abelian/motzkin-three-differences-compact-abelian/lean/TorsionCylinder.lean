import Basic
import BalancedSigns
import GridPotential
import TorsionSteppedTorus

open scoped BigOperators

namespace CompactAbelianHaralambis

/-!
### Subcases 3b (`d₀, d₁ > 0, d₂ = 0`) and 3c (`d₀ = 1, d₁ = d₂ = 0`) on `ℤ × H`

- Subcase 3b uses the finite stepped cylinder-torus complex on `[0, d₀ + d₁) × H`, Lemma 4.1,
  the explicit 1D stepped line `q(k) = (k - ⌊k d₀ / L⌋, -⌊k d₀ / L⌋)`, Lemma 4.2 (`gridPotential`,
  requiring no extension), `lagrange_split_fin3`, `char_from_theta_fin3`, and two bijection sums.
- Subcase 3c reduces slice-by-slice to Proposition 3 (`finite_two_generator_le_kappa`) and
  extends an optimal `H`-character to `ℤ × H` via `t = 1/2 - ψ(r₀)`.
-/

section Cylinder3b

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def cylTriple (d₀ d₁ : ℕ) (r₀ r₁ r₂ : H) : Finset (ℤ × H) :=
  {((d₀ : ℤ), r₀), ((d₁ : ℤ), r₁), (0, r₂)}

/-- Step 1 (Finite balanced signs on the stepped cylinder-torus `[0, d₀ + d₁) × H`). -/
private lemma cyl_finite_signs
    (d₀ d₁ : ℕ) (_hd₀ : 0 < d₀) (_hd₁ : 0 < d₁) (r₀ r₁ r₂ : H)
    (A : Finset (ℤ × H)) (hA : AvoidsFin (cylTriple d₀ d₁ r₀ r₁ r₂) A) :
    let L : ℕ := d₀ + d₁
    let ind : ℤ × H → ℤ := fun p => if p ∈ A then 1 else 0
    ∃ f₀ f₁ f₂ : ℕ → H → ℤ,
      (∀ t < d₁, ∀ y : H, |f₀ t y| = 1 - ind ((t : ℤ), y) - ind ((t : ℤ) + (d₀ : ℤ), y + r₀)) ∧
      (∀ t < d₀, ∀ y : H, |f₁ t y| = 1 - ind ((t : ℤ), y) - ind ((t : ℤ) + (d₁ : ℤ), y + r₁)) ∧
      (∀ t < L, ∀ y : H, |f₂ t y| = 1 - ind ((t : ℤ), y) - ind ((t : ℤ), y + r₂)) ∧
      (∀ t < d₁, ∀ y : H, f₀ t y + f₂ (t + d₀) (y + r₀) = f₂ t y + f₀ t (y + r₂)) ∧
      (∀ t < d₀, ∀ y : H, f₂ t y + f₁ t (y + r₂) = f₁ t y + f₂ (t + d₁) (y + r₁)) := by
  classical
  intro L ind
  let dCap : Fin 3 → ℕ
    | 0 => d₁
    | 1 => d₀
    | 2 => L
  let E_cyl : Finset (Fin 3 × ℕ × H) :=
    (Finset.univ : Finset (Fin 3)).biUnion (fun i =>
      (Finset.range (dCap i)).biUnion (fun t =>
        (Finset.univ : Finset H).image (fun y => (i, t, y))))
  have hmem_E : ∀ e : Fin 3 × ℕ × H, e ∈ E_cyl ↔ e.2.1 < dCap e.1 := by
    intro ⟨i, t, y⟩
    simp only [E_cyl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨i', t', ht', y', rfl, rfl, rfl⟩; exact ht'
    · intro ht; exact ⟨i, t, ht, y, rfl, rfl, rfl⟩
  let u : Fin 3 × ℕ × H → Fin 2 × ℕ × H := fun ⟨i, t, y⟩ =>
    match i with
    | 0 => (0, t, y)
    | 1 => (1, t, y - r₂)
    | 2 => if t < d₀ then (1, t, y) else (0, t - d₀, y - r₀)
  let v : Fin 3 × ℕ × H → Fin 2 × ℕ × H := fun ⟨i, t, y⟩ =>
    match i with
    | 0 => (0, t, y - r₂)
    | 1 => (1, t, y)
    | 2 => if t < d₁ then (0, t, y) else (1, t - d₁, y - r₁)
  let isDef : Fin 3 × ℕ × H → Prop := fun ⟨i, t, y⟩ =>
    match i with
    | 0 => ((t : ℤ), y) ∉ A ∧ ((t : ℤ) + (d₀ : ℤ), y + r₀) ∉ A
    | 1 => ((t : ℤ), y) ∉ A ∧ ((t : ℤ) + (d₁ : ℤ), y + r₁) ∉ A
    | 2 => ((t : ℤ), y) ∉ A ∧ ((t : ℤ), y + r₂) ∉ A
  let S : Finset (Fin 3 × ℕ × H) := E_cyl.filter isDef
  have hdef₀ : ∀ t < d₁, ∀ y : H,
      (if ((0 : Fin 3), t, y) ∈ S then (1 : ℤ) else 0) =
      1 - ind ((t : ℤ), y) - ind ((t : ℤ) + (d₀ : ℤ), y + r₀) := by
    intro t ht y
    have hnot : ¬ (((t : ℤ), y) ∈ A ∧ ((t : ℤ) + (d₀ : ℤ), y + r₀) ∈ A) := by
      rintro ⟨h1, h2⟩
      apply hA _ h2 _ h1
      have : ((t : ℤ) + (d₀ : ℤ), y + r₀) - ((t : ℤ), y) = ((d₀ : ℤ), r₀) := by ext <;> simp
      rw [this]; simp [cylTriple]
    have hE : ((0 : Fin 3), t, y) ∈ E_cyl := (hmem_E _).mpr ht
    simp only [S, Finset.mem_filter, hE, true_and, isDef, ind]
    by_cases h1 : ((t : ℤ), y) ∈ A <;> by_cases h2 : ((t : ℤ) + (d₀ : ℤ), y + r₀) ∈ A <;> simp_all
  have hdef₁ : ∀ t < d₀, ∀ y : H,
      (if ((1 : Fin 3), t, y) ∈ S then (1 : ℤ) else 0) =
      1 - ind ((t : ℤ), y) - ind ((t : ℤ) + (d₁ : ℤ), y + r₁) := by
    intro t ht y
    have hnot : ¬ (((t : ℤ), y) ∈ A ∧ ((t : ℤ) + (d₁ : ℤ), y + r₁) ∈ A) := by
      rintro ⟨h1, h2⟩
      apply hA _ h2 _ h1
      have : ((t : ℤ) + (d₁ : ℤ), y + r₁) - ((t : ℤ), y) = ((d₁ : ℤ), r₁) := by ext <;> simp
      rw [this]; simp [cylTriple]
    have hE : ((1 : Fin 3), t, y) ∈ E_cyl := (hmem_E _).mpr ht
    simp only [S, Finset.mem_filter, hE, true_and, isDef, ind]
    by_cases h1 : ((t : ℤ), y) ∈ A <;> by_cases h2 : ((t : ℤ) + (d₁ : ℤ), y + r₁) ∈ A <;> simp_all
  have hdef₂ : ∀ t < L, ∀ y : H,
      (if ((2 : Fin 3), t, y) ∈ S then (1 : ℤ) else 0) =
      1 - ind ((t : ℤ), y) - ind ((t : ℤ), y + r₂) := by
    intro t ht y
    have hnot : ¬ (((t : ℤ), y) ∈ A ∧ ((t : ℤ), y + r₂) ∈ A) := by
      rintro ⟨h1, h2⟩
      apply hA _ h2 _ h1
      have : ((t : ℤ), y + r₂) - ((t : ℤ), y) = (0, r₂) := by ext <;> simp
      rw [this]; simp [cylTriple]
    have hE : ((2 : Fin 3), t, y) ∈ E_cyl := (hmem_E _).mpr ht
    simp only [S, Finset.mem_filter, hE, true_and, isDef, ind]
    by_cases h1 : ((t : ℤ), y) ∈ A <;> by_cases h2 : ((t : ℤ), y + r₂) ∈ A <;> simp_all
  have hu₀ : ∀ (t : ℕ) (y : H), E_cyl.filter (fun e => u e = ((0 : Fin 2), t, y)) =
      if t < d₁ then {((0 : Fin 3), t, y), ((2 : Fin 3), t + d₀, y + r₀)} else ∅ := by
    intro t y
    by_cases ht : t < d₁
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [u, dCap]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
      · dsimp only [u, dCap]; simp
      · dsimp only [u, dCap, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [u, dCap] at hs ⊢; intro h; simp only [Prod.mk.injEq] at h; omega
      · dsimp only [u]; intro h; simp at h
      · dsimp only [u, dCap, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hv₀ : ∀ (t : ℕ) (y : H), E_cyl.filter (fun e => v e = ((0 : Fin 2), t, y)) =
      if t < d₁ then {((0 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} else ∅ := by
    intro t y
    by_cases ht : t < d₁
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [v, dCap]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, sub_eq_iff_eq_add.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨by omega, h1, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [v]; simp
      · dsimp only [v, dCap, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [v, dCap] at hs ⊢; intro h; simp only [Prod.mk.injEq] at h; omega
      · dsimp only [v]; intro h; simp at h
      · dsimp only [v, dCap, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hu₁ : ∀ (t : ℕ) (y : H), E_cyl.filter (fun e => u e = ((1 : Fin 2), t, y)) =
      if t < d₀ then {((1 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} else ∅ := by
    intro t y
    by_cases ht : t < d₀
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [u]; simp
      · dsimp only [u, dCap]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, sub_eq_iff_eq_add.mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨by omega, h1, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [u, dCap, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [u]; intro h; simp at h
      · dsimp only [u, dCap] at hs ⊢; intro h; simp only [Prod.mk.injEq] at h; omega
      · dsimp only [u, dCap, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hv₁ : ∀ (t : ℕ) (y : H), E_cyl.filter (fun e => v e = ((1 : Fin 2), t, y)) =
      if t < d₀ then {((1 : Fin 3), t, y), ((2 : Fin 3), t + d₁, y + r₁)} else ∅ := by
    intro t y
    by_cases ht : t < d₀
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [v]; simp
      · dsimp only [v, dCap]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
      · dsimp only [v, dCap, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
    · simp only [ht, ↓reduceIte]
      ext ⟨i, s, z⟩
      simp only [Finset.mem_filter, hmem_E, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp only [v]; intro h; simp at h
      · dsimp only [v, dCap] at hs ⊢; intro h; simp only [Prod.mk.injEq] at h; omega
      · dsimp only [v, dCap, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hne02 : ∀ (s₁ s₂ : ℕ) (z₁ z₂ : H), ((0 : Fin 3), s₁, z₁) ≠ ((2 : Fin 3), s₂, z₂) :=
    fun _ _ _ _ h => absurd (congr_arg Prod.fst h) (by decide : (0 : Fin 3) ≠ 2)
  have hne12 : ∀ (s₁ s₂ : ℕ) (z₁ z₂ : H), ((1 : Fin 3), s₁, z₁) ≠ ((2 : Fin 3), s₂, z₂) :=
    fun _ _ _ _ h => absurd (congr_arg Prod.fst h) (by decide : (1 : Fin 3) ≠ 2)
  have heven : ∀ x : Fin 2 × ℕ × H,
      Even ((S.filter (fun e => u e = x)).card + (S.filter (fun e => v e = x)).card) := by
    rintro ⟨c, t, y⟩
    have hSu : S.filter (fun e => u e = (c, t, y)) =
        (E_cyl.filter (fun e => u e = (c, t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    have hSv : S.filter (fun e => v e = (c, t, y)) =
        (E_cyl.filter (fun e => v e = (c, t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    rw [hSu, hSv]
    rcases fin2_cases c with rfl | rfl
    · rw [hu₀ t y, hv₀ t y]
      by_cases ht : t < d₁
      · simp only [ht, ↓reduceIte]
        have hcu : (({((0 : Fin 3), t, y), ((2 : Fin 3), t + d₀, y + r₀)} : Finset _).filter (· ∈ S)).card =
            (if ((0 : Fin 3), t, y) ∈ S then 1 else 0) + (if ((2 : Fin 3), t + d₀, y + r₀) ∈ S then 1 else 0) := by
          rw [Finset.card_filter, Finset.sum_pair (hne02 _ _ _ _)]
        have hcv : (({((0 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card =
            (if ((0 : Fin 3), t, y + r₂) ∈ S then 1 else 0) + (if ((2 : Fin 3), t, y) ∈ S then 1 else 0) := by
          rw [Finset.card_filter, Finset.sum_pair (hne02 _ _ _ _)]
        have hcuZ : ((({((0 : Fin 3), t, y), ((2 : Fin 3), t + d₀, y + r₀)} : Finset _).filter (· ∈ S)).card : ℤ) =
            (if ((0 : Fin 3), t, y) ∈ S then (1 : ℤ) else 0) + (if ((2 : Fin 3), t + d₀, y + r₀) ∈ S then 1 else 0) := by
          rw [hcu]; push_cast; split_ifs <;> simp
        have hcvZ : ((({((0 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card : ℤ) =
            (if ((0 : Fin 3), t, y + r₂) ∈ S then (1 : ℤ) else 0) + (if ((2 : Fin 3), t, y) ∈ S then 1 else 0) := by
          rw [hcv]; push_cast; split_ifs <;> simp
        have htot : ((({((0 : Fin 3), t, y), ((2 : Fin 3), t + d₀, y + r₀)} : Finset _).filter (· ∈ S)).card +
                     (({((0 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card : ℤ) =
            4 - 2 * (ind ((t : ℤ), y) + ind ((t : ℤ) + (d₀ : ℤ), y + r₀) +
                     ind ((t : ℤ), y + r₂) + ind ((t : ℤ) + (d₀ : ℤ), y + r₀ + r₂)) := by
          rw [hcuZ, hcvZ, hdef₀ t ht y, hdef₂ (t + d₀) (by omega) (y + r₀),
              hdef₀ t ht (y + r₂), hdef₂ t (by omega) y]
          have h1 : (((t + d₀ : ℕ) : ℤ), y + r₀) = ((t : ℤ) + (d₀ : ℤ), y + r₀) := by push_cast; rfl
          have h2 : (((t + d₀ : ℕ) : ℤ), y + r₀ + r₂) = ((t : ℤ) + (d₀ : ℤ), y + r₀ + r₂) := by push_cast; rfl
          have h3 : ((t : ℤ) + (d₀ : ℤ), y + r₂ + r₀) = ((t : ℤ) + (d₀ : ℤ), y + r₀ + r₂) := by
            ext; · rfl
            · exact add_right_comm y r₂ r₀
          rw [h1, h2, h3]; ring
        have hevZ : Even (((({((0 : Fin 3), t, y), ((2 : Fin 3), t + d₀, y + r₀)} : Finset _).filter (· ∈ S)).card +
                           (({((0 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card : ℕ) : ℤ) := by
          refine ⟨2 - (ind ((t : ℤ), y) + ind ((t : ℤ) + (d₀ : ℤ), y + r₀) +
                       ind ((t : ℤ), y + r₂) + ind ((t : ℤ) + (d₀ : ℤ), y + r₀ + r₂)), ?_⟩
          push_cast; omega
        obtain ⟨k, hk⟩ := hevZ
        exact ⟨k.toNat, by omega⟩
      · simp [ht]
    · rw [hu₁ t y, hv₁ t y]
      by_cases ht : t < d₀
      · simp only [ht, ↓reduceIte]
        have hcu : (({((1 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card =
            (if ((1 : Fin 3), t, y + r₂) ∈ S then 1 else 0) + (if ((2 : Fin 3), t, y) ∈ S then 1 else 0) := by
          rw [Finset.card_filter, Finset.sum_pair (hne12 _ _ _ _)]
        have hcv : (({((1 : Fin 3), t, y), ((2 : Fin 3), t + d₁, y + r₁)} : Finset _).filter (· ∈ S)).card =
            (if ((1 : Fin 3), t, y) ∈ S then 1 else 0) + (if ((2 : Fin 3), t + d₁, y + r₁) ∈ S then 1 else 0) := by
          rw [Finset.card_filter, Finset.sum_pair (hne12 _ _ _ _)]
        have hcuZ : ((({((1 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card : ℤ) =
            (if ((1 : Fin 3), t, y + r₂) ∈ S then (1 : ℤ) else 0) + (if ((2 : Fin 3), t, y) ∈ S then 1 else 0) := by
          rw [hcu]; push_cast; split_ifs <;> simp
        have hcvZ : ((({((1 : Fin 3), t, y), ((2 : Fin 3), t + d₁, y + r₁)} : Finset _).filter (· ∈ S)).card : ℤ) =
            (if ((1 : Fin 3), t, y) ∈ S then (1 : ℤ) else 0) + (if ((2 : Fin 3), t + d₁, y + r₁) ∈ S then 1 else 0) := by
          rw [hcv]; push_cast; split_ifs <;> simp
        have htot : ((({((1 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card +
                     (({((1 : Fin 3), t, y), ((2 : Fin 3), t + d₁, y + r₁)} : Finset _).filter (· ∈ S)).card : ℤ) =
            4 - 2 * (ind ((t : ℤ), y) + ind ((t : ℤ) + (d₁ : ℤ), y + r₁) +
                     ind ((t : ℤ), y + r₂) + ind ((t : ℤ) + (d₁ : ℤ), y + r₁ + r₂)) := by
          rw [hcuZ, hcvZ, hdef₁ t ht (y + r₂), hdef₂ t (by omega) y,
              hdef₁ t ht y, hdef₂ (t + d₁) (by omega) (y + r₁)]
          have h1 : (((t + d₁ : ℕ) : ℤ), y + r₁) = ((t : ℤ) + (d₁ : ℤ), y + r₁) := by push_cast; rfl
          have h2 : (((t + d₁ : ℕ) : ℤ), y + r₁ + r₂) = ((t : ℤ) + (d₁ : ℤ), y + r₁ + r₂) := by push_cast; rfl
          have h3 : ((t : ℤ) + (d₁ : ℤ), y + r₂ + r₁) = ((t : ℤ) + (d₁ : ℤ), y + r₁ + r₂) := by
            ext; · rfl
            · exact add_right_comm y r₂ r₁
          rw [h1, h2, h3]; ring
        have hevZ : Even (((({((1 : Fin 3), t, y + r₂), ((2 : Fin 3), t, y)} : Finset _).filter (· ∈ S)).card +
                           (({((1 : Fin 3), t, y), ((2 : Fin 3), t + d₁, y + r₁)} : Finset _).filter (· ∈ S)).card : ℕ) : ℤ) := by
          refine ⟨2 - (ind ((t : ℤ), y) + ind ((t : ℤ) + (d₁ : ℤ), y + r₁) +
                       ind ((t : ℤ), y + r₂) + ind ((t : ℤ) + (d₁ : ℤ), y + r₁ + r₂)), ?_⟩
          push_cast; omega
        obtain ⟨k, hk⟩ := hevZ
        exact ⟨k.toNat, by omega⟩
      · simp [ht]
  obtain ⟨σ, hσpm, hσbal⟩ := exists_balanced_signs_finset u v S heven
  let f₀ : ℕ → H → ℤ := fun t y => if ((0 : Fin 3), t, y) ∈ S then σ ((0 : Fin 3), t, y) else 0
  let f₁ : ℕ → H → ℤ := fun t y => if ((1 : Fin 3), t, y) ∈ S then σ ((1 : Fin 3), t, y) else 0
  let f₂ : ℕ → H → ℤ := fun t y => if ((2 : Fin 3), t, y) ∈ S then σ ((2 : Fin 3), t, y) else 0
  refine ⟨f₀, f₁, f₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht y
    rw [← hdef₀ t ht y]; dsimp only [f₀]
    by_cases h : ((0 : Fin 3), t, y) ∈ S
    · simp only [h, ↓reduceIte]; rcases hσpm _ h with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [h]
  · intro t ht y
    rw [← hdef₁ t ht y]; dsimp only [f₁]
    by_cases h : ((1 : Fin 3), t, y) ∈ S
    · simp only [h, ↓reduceIte]; rcases hσpm _ h with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [h]
  · intro t ht y
    rw [← hdef₂ t ht y]; dsimp only [f₂]
    by_cases h : ((2 : Fin 3), t, y) ∈ S
    · simp only [h, ↓reduceIte]; rcases hσpm _ h with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [h]
  · intro t ht y
    have hbal := hσbal ((0 : Fin 2), t, y)
    have hSu : S.filter (fun e => u e = ((0 : Fin 2), t, y)) =
        (E_cyl.filter (fun e => u e = ((0 : Fin 2), t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    have hSv : S.filter (fun e => v e = ((0 : Fin 2), t, y)) =
        (E_cyl.filter (fun e => v e = ((0 : Fin 2), t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    rw [hSu, hSv, hu₀ t y, hv₀ t y] at hbal
    simp only [ht, ↓reduceIte, Finset.sum_filter] at hbal
    rw [Finset.sum_pair (hne02 _ _ _ _), Finset.sum_pair (hne02 _ _ _ _)] at hbal
    change (f₀ t y + f₂ (t + d₀) (y + r₀)) - (f₀ t (y + r₂) + f₂ t y) = 0 at hbal
    omega
  · intro t ht y
    have hbal := hσbal ((1 : Fin 2), t, y)
    have hSu : S.filter (fun e => u e = ((1 : Fin 2), t, y)) =
        (E_cyl.filter (fun e => u e = ((1 : Fin 2), t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    have hSv : S.filter (fun e => v e = ((1 : Fin 2), t, y)) =
        (E_cyl.filter (fun e => v e = ((1 : Fin 2), t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    rw [hSu, hSv, hu₁ t y, hv₁ t y] at hbal
    simp only [ht, ↓reduceIte, Finset.sum_filter] at hbal
    rw [Finset.sum_pair (hne12 _ _ _ _), Finset.sum_pair (hne12 _ _ _ _)] at hbal
    change (f₁ t (y + r₂) + f₂ t y) - (f₁ t y + f₂ (t + d₁) (y + r₁)) = 0 at hbal
    omega

/-- Explicit 1D stepped line helpers for Subcase 3b. -/
private def cylQ1 (d₀ d₁ : ℕ) (k : ℤ) : ℤ := -((k * (d₀ : ℤ)) / ((d₀ + d₁ : ℕ) : ℤ))
private def cylQ0 (d₀ d₁ : ℕ) (k : ℤ) : ℤ := k + cylQ1 d₀ d₁ k
private def cylT (d₀ d₁ : ℕ) (k : ℤ) : ℕ := ((k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ)).toNat

private lemma cylT_lt (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (k : ℤ) : cylT d₀ d₁ k < d₀ + d₁ := by
  have hL : (0 : ℤ) < ((d₀ + d₁ : ℕ) : ℤ) := by omega
  have hnn : 0 ≤ (k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ) := Int.emod_nonneg _ hL.ne'
  have hlt : (k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ) < ((d₀ + d₁ : ℕ) : ℤ) := Int.emod_lt_of_pos _ hL
  dsimp only [cylT]; omega

private lemma cylT_eq (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (k : ℤ) :
    (cylT d₀ d₁ k : ℤ) = cylQ0 d₀ d₁ k * (d₀ : ℤ) + cylQ1 d₀ d₁ k * (d₁ : ℤ) := by
  have hL : (0 : ℤ) < ((d₀ + d₁ : ℕ) : ℤ) := by omega
  have hnn : 0 ≤ (k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ) := Int.emod_nonneg _ hL.ne'
  have hdiv : ((d₀ + d₁ : ℕ) : ℤ) * ((k * (d₀ : ℤ)) / ((d₀ + d₁ : ℕ) : ℤ)) +
      (k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ) = k * (d₀ : ℤ) := Int.mul_ediv_add_emod _ _
  have hcast : ((cylT d₀ d₁ k : ℕ) : ℤ) = (k * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hnn
  rw [hcast]; dsimp only [cylQ0, cylQ1]
  push_cast at hdiv ⊢; linarith

private lemma cylQ_succ (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (k : ℤ) :
    if cylT d₀ d₁ k < d₁ then
      cylQ0 d₀ d₁ (k + 1) = cylQ0 d₀ d₁ k + 1 ∧
      cylQ1 d₀ d₁ (k + 1) = cylQ1 d₀ d₁ k ∧
      cylT d₀ d₁ (k + 1) = cylT d₀ d₁ k + d₀
    else
      cylQ0 d₀ d₁ (k + 1) = cylQ0 d₀ d₁ k ∧
      cylQ1 d₀ d₁ (k + 1) = cylQ1 d₀ d₁ k - 1 ∧
      cylT d₀ d₁ (k + 1) = cylT d₀ d₁ k - d₁ := by
  set L : ℕ := d₀ + d₁
  set q := (k * (d₀ : ℤ)) / (L : ℤ)
  set r := (k * (d₀ : ℤ)) % (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hdiv : (L : ℤ) * q + r = k * (d₀ : ℤ) := Int.mul_ediv_add_emod _ _
  have htr : (cylT d₀ d₁ k : ℤ) = r := Int.toNat_of_nonneg hr0
  split_ifs with hlt
  · have hnext : (k + 1) * (d₀ : ℤ) = (L : ℤ) * q + (r + (d₀ : ℤ)) := by linarith
    have hr1_lo : 0 ≤ r + (d₀ : ℤ) := by omega
    have hr1_hi : r + (d₀ : ℤ) < (L : ℤ) := by dsimp [L]; omega
    have hdiv1 : ((k + 1) * (d₀ : ℤ)) / (L : ℤ) = q := by
      rw [hnext, mul_comm (L : ℤ) q, Int.mul_add_ediv_right _ _ (by omega),
          Int.ediv_eq_zero_of_lt hr1_lo hr1_hi, add_zero]
    have hmod1 : ((k + 1) * (d₀ : ℤ)) % (L : ℤ) = r + (d₀ : ℤ) := by
      rw [hnext, mul_comm (L : ℤ) q, Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt hr1_lo hr1_hi]
    refine ⟨by dsimp only [cylQ0, cylQ1]; dsimp only [L] at hdiv1; rw [hdiv1]; ring,
            by dsimp only [cylQ1]; dsimp only [L] at hdiv1; rw [hdiv1], ?_⟩
    change (((k + 1) * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ)).toNat = cylT d₀ d₁ k + d₀
    dsimp only [L] at hmod1; rw [hmod1]; omega
  · have hnext : (k + 1) * (d₀ : ℤ) = (L : ℤ) * (q + 1) + (r - (d₁ : ℤ)) := by
      dsimp [L] at hdiv ⊢; linarith
    have hr1_lo : 0 ≤ r - (d₁ : ℤ) := by omega
    have hr1_hi : r - (d₁ : ℤ) < (L : ℤ) := by dsimp [L]; omega
    have hdiv1 : ((k + 1) * (d₀ : ℤ)) / (L : ℤ) = q + 1 := by
      rw [hnext, mul_comm (L : ℤ) (q + 1), Int.mul_add_ediv_right _ _ (by omega),
          Int.ediv_eq_zero_of_lt hr1_lo hr1_hi, add_zero]
    have hmod1 : ((k + 1) * (d₀ : ℤ)) % (L : ℤ) = r - (d₁ : ℤ) := by
      rw [hnext, mul_comm (L : ℤ) (q + 1), Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt hr1_lo hr1_hi]
    refine ⟨by dsimp only [cylQ0, cylQ1]; dsimp only [L] at hdiv1; rw [hdiv1]; ring,
            by dsimp only [cylQ1]; dsimp only [L] at hdiv1; rw [hdiv1]; ring, ?_⟩
    change (((k + 1) * (d₀ : ℤ)) % ((d₀ + d₁ : ℕ) : ℤ)).toNat = cylT d₀ d₁ k - d₁
    dsimp only [L] at hmod1; rw [hmod1]; omega

private lemma cylQ_shift (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (k c : ℤ) :
    cylQ0 d₀ d₁ (k + c * ((d₀ + d₁ : ℕ) : ℤ)) = cylQ0 d₀ d₁ k + c * (d₁ : ℤ) ∧
    cylQ1 d₀ d₁ (k + c * ((d₀ + d₁ : ℕ) : ℤ)) = cylQ1 d₀ d₁ k - c * (d₀ : ℤ) ∧
    cylT d₀ d₁ (k + c * ((d₀ + d₁ : ℕ) : ℤ)) = cylT d₀ d₁ k := by
  set L : ℕ := d₀ + d₁
  have heq : (k + c * (L : ℤ)) * (d₀ : ℤ) = (c * (d₀ : ℤ)) * (L : ℤ) + k * (d₀ : ℤ) := by ring
  have hdiv : ((k + c * (L : ℤ)) * (d₀ : ℤ)) / (L : ℤ) = c * (d₀ : ℤ) + (k * (d₀ : ℤ)) / (L : ℤ) := by
    rw [heq, Int.mul_add_ediv_right _ _ (by omega)]
  have hmod : ((k + c * (L : ℤ)) * (d₀ : ℤ)) % (L : ℤ) = (k * (d₀ : ℤ)) % (L : ℤ) := by
    rw [heq, Int.mul_add_emod_self_right]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [cylQ0, cylQ1]; rw [hdiv]; dsimp only [L]; push_cast; ring
  · dsimp only [cylQ1]; rw [hdiv]; ring
  · dsimp only [cylT]; rw [hmod]

/-- Step 2 (Cylinder-torus potential + Lagrange splitting + two cycle bounds for Subcase 3b). -/
private lemma cyl3b_cocycle_bounds
    (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (r₀ r₁ r₂ : H)
    (π : (Fin 3 → ℤ) →+ ℤ × H)
    (hπ : ∀ x, π x = (x 0 * (d₀ : ℤ) + x 1 * (d₁ : ℤ), x 0 • r₀ + x 1 • r₁ + x 2 • r₂))
    (hsurj : Function.Surjective π)
    (A : Finset (ℤ × H)) (hA : AvoidsFin (cylTriple d₀ d₁ r₀ r₁ r₂) A)
    (hA_sub : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < ((d₀ + d₁ : ℕ) : ℤ)) :
    let L : ℕ := d₀ + d₁
    let m : ℕ := Fintype.card H
    ∃ (α w : Fin 3 → ℝ) (β : (Fin 3 → ℤ) → ℤ),
      (∀ i, w i = 1 + 2 * α i) ∧
      (∀ v : Fin 3 → ℤ, π v = 0 →
        (v 0 : ℝ) * α 0 + (v 1 : ℝ) * α 1 + (v 2 : ℝ) * α 2 = (β v : ℝ)) ∧
      |(d₁ : ℝ) * w 0 - (d₀ : ℝ) * w 1| ≤ (L : ℝ) - 2 * ((A.card : ℝ) / (m : ℝ)) ∧
      |w 2| ≤ 1 - 2 * ((A.card : ℝ) / ((m * L : ℕ) : ℝ)) := by
  classical
  intro L m
  set ind : ℤ × H → ℤ := fun p => if p ∈ A then 1 else 0
  have hL_pos : 0 < L := by omega
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  obtain ⟨f₀, f₁, f₂, habs₀, habs₁, habs₂, hsq₀, hsq₁⟩ :=
    cyl_finite_signs d₀ d₁ hd₀ hd₁ r₀ r₁ r₂ A hA
  let yStep : ℤ → ℤ → H := fun k z => cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + z • r₂
  let g₀ : ℤ → ℤ → ℤ := fun k z =>
    if cylT d₀ d₁ k < d₁ then f₀ (cylT d₀ d₁ k) (yStep k z)
    else -f₁ (cylT d₀ d₁ k - d₁) (yStep k z - r₁)
  let g₁ : ℤ → ℤ → ℤ := fun k z => f₂ (cylT d₀ d₁ k) (yStep k z)
  have hg_sq : ∀ k z : ℤ, g₀ k z + g₁ (k + 1) z = g₁ k z + g₀ k (z + 1) := by
    intro k z
    have hyz : yStep k (z + 1) = yStep k z + r₂ := by
      change cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + (z + 1) • r₂ =
        cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + z • r₂ + r₂
      rw [add_zsmul, one_zsmul]; abel
    have hstep := cylQ_succ d₀ d₁ hd₀ hd₁ k
    dsimp only [g₀, g₁]
    by_cases hlt : cylT d₀ d₁ k < d₁
    · simp only [hlt, ↓reduceIte] at hstep ⊢
      rcases hstep with ⟨h0, h1, ht1⟩
      have hy1 : yStep (k + 1) z = yStep k z + r₀ := by
        change cylQ0 d₀ d₁ (k + 1) • r₀ + cylQ1 d₀ d₁ (k + 1) • r₁ + z • r₂ = _
        rw [h0, h1, add_zsmul, one_zsmul]; dsimp only [yStep]; abel
      rw [ht1, hy1, hyz]; exact hsq₀ (cylT d₀ d₁ k) hlt (yStep k z)
    · simp only [hlt, ↓reduceIte] at hstep ⊢
      rcases hstep with ⟨h0, h1, ht1⟩
      have hy1 : yStep (k + 1) z = yStep k z - r₁ := by
        change cylQ0 d₀ d₁ (k + 1) • r₀ + cylQ1 d₀ d₁ (k + 1) • r₁ + z • r₂ = _
        rw [h0, h1, sub_zsmul, one_zsmul]; dsimp only [yStep]; abel
      have ht_lt : cylT d₀ d₁ k - d₁ < d₀ := by have := cylT_lt d₀ d₁ hd₀ k; omega
      have hsq := hsq₁ (cylT d₀ d₁ k - d₁) ht_lt (yStep k z - r₁)
      rw [show cylT d₀ d₁ k - d₁ + d₁ = cylT d₀ d₁ k by omega,
          show yStep k z - r₁ + r₁ = yStep k z from sub_add_cancel _ _,
          show yStep k z - r₁ + r₂ = yStep k z + r₂ - r₁ by abel] at hsq
      rw [ht1, hy1, hyz]; omega
  let Φ : ℤ → ℤ → ℤ := gridPotential g₀ g₁
  obtain ⟨u, hu⟩ := hsurj (1, 0)
  have hu' := hπ u; rw [hu] at hu'
  have hu1 : u 0 * (d₀ : ℤ) + u 1 * (d₁ : ℤ) = 1 := (congr_arg Prod.fst hu').symm
  let cOf : (Fin 3 → ℤ) → ℤ := fun v => u 1 * v 0 - u 0 * v 1
  have hcOf_eq : ∀ v : Fin 3 → ℤ, (π v).1 = 0 →
      v 0 = cOf v * (d₁ : ℤ) ∧ v 1 = -(cOf v * (d₀ : ℤ)) := by
    intro v hv1
    have hv1' : v 0 * (d₀ : ℤ) + v 1 * (d₁ : ℤ) = 0 := (congr_arg Prod.fst (hπ v)).symm.trans hv1
    constructor
    · dsimp only [cOf]; linear_combination -v 0 * hu1 + u 0 * hv1'
    · dsimp only [cOf]; linear_combination -v 1 * hu1 + u 1 * hv1'
  have hΦ_trans : ∀ v : Fin 3 → ℤ, π v = 0 → ∀ k z : ℤ,
      Φ (k + cOf v * (L : ℤ)) (z + v 2) - Φ k z = Φ (cOf v * (L : ℤ)) (v 2) := by
    intro v hv k z
    have hv' := hπ v; rw [hv] at hv'
    have hv1 : (π v).1 = 0 := congr_arg Prod.fst hv
    have hv2 : v 0 • r₀ + v 1 • r₁ + v 2 • r₂ = 0 := (congr_arg Prod.snd hv').symm
    obtain ⟨hv0_eq, hv1_eq⟩ := hcOf_eq v hv1
    have hy_per : ∀ k' z' : ℤ, yStep (k' + cOf v * (L : ℤ)) (z' + v 2) = yStep k' z' := by
      intro k' z'
      obtain ⟨h0, h1, _⟩ := cylQ_shift d₀ d₁ hd₀ k' (cOf v)
      change cylQ0 d₀ d₁ (k' + cOf v * (L : ℤ)) • r₀ +
             cylQ1 d₀ d₁ (k' + cOf v * (L : ℤ)) • r₁ + (z' + v 2) • r₂ =
             cylQ0 d₀ d₁ k' • r₀ + cylQ1 d₀ d₁ k' • r₁ + z' • r₂
      rw [h0, h1, add_zsmul, sub_zsmul, add_zsmul, ← hv0_eq]
      have hneg : -(cOf v * (d₀ : ℤ)) • r₁ = v 1 • r₁ := by rw [hv1_eq]
      have hsub1 : cylQ1 d₀ d₁ k' • r₁ + -((cOf v * (d₀ : ℤ)) • r₁) =
          cylQ1 d₀ d₁ k' • r₁ + v 1 • r₁ := by rw [← neg_zsmul, hneg]
      rw [hsub1]
      calc (cylQ0 d₀ d₁ k' • r₀ + v 0 • r₀) + (cylQ1 d₀ d₁ k' • r₁ + v 1 • r₁) + (z' • r₂ + v 2 • r₂)
          = (cylQ0 d₀ d₁ k' • r₀ + cylQ1 d₀ d₁ k' • r₁ + z' • r₂) + (v 0 • r₀ + v 1 • r₁ + v 2 • r₂) := by abel
        _ = cylQ0 d₀ d₁ k' • r₀ + cylQ1 d₀ d₁ k' • r₁ + z' • r₂ := by rw [hv2, add_zero]
    apply gridPotential_translate_of_periodic g₀ g₁ hg_sq (cOf v * (L : ℤ)) (v 2)
    · intro k' z'; dsimp only [g₀]; rw [(cylQ_shift d₀ d₁ hd₀ k' (cOf v)).2.2, hy_per k' z']
    · intro k' z'; dsimp only [g₁]; rw [(cylQ_shift d₀ d₁ hd₀ k' (cOf v)).2.2, hy_per k' z']
  let Hhom : (Fin 3 → ℤ) → ℤ := fun v => Φ (cOf v * (L : ℤ)) (v 2)
  have hH_add : ∀ v w : Fin 3 → ℤ, π v = 0 → π w = 0 → Hhom (v + w) = Hhom v + Hhom w := by
    intro v w _ hw
    have hc : cOf (v + w) * (L : ℤ) = cOf v * (L : ℤ) + cOf w * (L : ℤ) := by
      dsimp only [cOf]; simp only [Pi.add_apply]; ring
    have htr := hΦ_trans w hw (cOf v * (L : ℤ)) (v 2)
    dsimp only [Hhom]; rw [hc]; simp only [Pi.add_apply]; omega
  have hH_zsmul : ∀ (n : ℤ) (v : Fin 3 → ℤ), π v = 0 → Hhom (n • v) = n * Hhom v := by
    intro n v hv
    have hH0 : Hhom 0 = 0 := by simp [Hhom, cOf, Φ]
    have hneg : ∀ w : Fin 3 → ℤ, π w = 0 → Hhom (-w) = -Hhom w := by
      intro w hw
      have h0 := hH_add (-w) w (by rw [map_neg, hw, neg_zero]) hw
      rw [neg_add_cancel, hH0] at h0; omega
    induction n using Int.induction_on with
    | zero => simp [hH0]
    | succ k ih =>
      have hk : π ((k : ℤ) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      rw [add_zsmul, one_zsmul, hH_add _ _ hk hv, ih]; ring
    | pred k ih =>
      have hk : π ((-(k : ℤ)) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      have hmv : π (-v) = 0 := by rw [map_neg, hv, neg_zero]
      have h1 : (-(k : ℤ) - 1) • v = (-(k : ℤ)) • v + (-v) := by rw [sub_zsmul, one_zsmul]
      rw [h1, hH_add _ _ hk hmv, ih, hneg v hv]; ring
  have hH_par : ∀ v : Fin 3 → ℤ, π v = 0 → Hhom v % 2 = (v 0 + v 1 + v 2) % 2 := by
    intro v hv
    have hp₀ : ∀ k z : ℤ, g₀ k z % 2 = (1 + ind ((cylT d₀ d₁ k : ℤ), yStep k z) +
        ind ((cylT d₀ d₁ (k + 1) : ℤ), yStep (k + 1) z)) % 2 := by
      intro k z
      have hstep := cylQ_succ d₀ d₁ hd₀ hd₁ k
      dsimp only [g₀]
      by_cases hlt : cylT d₀ d₁ k < d₁
      · simp only [hlt, ↓reduceIte] at hstep ⊢
        rcases hstep with ⟨h0, h1, ht1⟩
        have hy1 : yStep (k + 1) z = yStep k z + r₀ := by
          change cylQ0 d₀ d₁ (k + 1) • r₀ + cylQ1 d₀ d₁ (k + 1) • r₁ + z • r₂ = _
          rw [h0, h1, add_zsmul, one_zsmul]; dsimp only [yStep]; abel
        have hab := habs₀ (cylT d₀ d₁ k) hlt (yStep k z)
        have hpa : f₀ (cylT d₀ d₁ k) (yStep k z) % 2 = |f₀ (cylT d₀ d₁ k) (yStep k z)| % 2 := by
          rcases le_or_gt 0 (f₀ (cylT d₀ d₁ k) (yStep k z)) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h]; omega
        rw [hpa, hab, ht1, hy1]; dsimp only [ind]; push_cast; omega
      · simp only [hlt, ↓reduceIte] at hstep ⊢
        rcases hstep with ⟨h0, h1, ht1⟩
        have hy1 : yStep (k + 1) z = yStep k z - r₁ := by
          change cylQ0 d₀ d₁ (k + 1) • r₀ + cylQ1 d₀ d₁ (k + 1) • r₁ + z • r₂ = _
          rw [h0, h1, sub_zsmul, one_zsmul]; dsimp only [yStep]; abel
        have ht_lt : cylT d₀ d₁ k - d₁ < d₀ := by have := cylT_lt d₀ d₁ hd₀ k; omega
        have hab := habs₁ (cylT d₀ d₁ k - d₁) ht_lt (yStep k z - r₁)
        have hpa : (-f₁ (cylT d₀ d₁ k - d₁) (yStep k z - r₁)) % 2 = |f₁ (cylT d₀ d₁ k - d₁) (yStep k z - r₁)| % 2 := by
          rcases le_or_gt 0 (f₁ (cylT d₀ d₁ k - d₁) (yStep k z - r₁)) with h | h
          · rw [abs_of_nonneg h]; omega
          · rw [abs_of_neg h]
        have hcast : (((cylT d₀ d₁ k - d₁ : ℕ) : ℤ) + (d₁ : ℤ), yStep k z - r₁ + r₁) =
            ((cylT d₀ d₁ k : ℤ), yStep k z) := by
          ext; · rw [Nat.cast_sub (by omega)]; ring
          · exact sub_add_cancel _ _
        rw [hpa, hab, hcast, ht1, hy1]; dsimp only [ind]; omega
    have hp₁ : ∀ k z : ℤ, g₁ k z % 2 = (1 + ind ((cylT d₀ d₁ k : ℤ), yStep k z) +
        ind ((cylT d₀ d₁ k : ℤ), yStep k (z + 1))) % 2 := by
      intro k z
      have hyz : yStep k (z + 1) = yStep k z + r₂ := by
        change cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + (z + 1) • r₂ = _
        rw [add_zsmul, one_zsmul]; dsimp only [yStep]; abel
      have hab := habs₂ (cylT d₀ d₁ k) (cylT_lt d₀ d₁ hd₀ k) (yStep k z)
      have hpa : f₂ (cylT d₀ d₁ k) (yStep k z) % 2 = |f₂ (cylT d₀ d₁ k) (yStep k z)| % 2 := by
        rcases le_or_gt 0 (f₂ (cylT d₀ d₁ k) (yStep k z)) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h]; omega
      dsimp only [g₁]; rw [hpa, hab, hyz]; dsimp only [ind]; omega
    have hpar := gridPotential_parity g₀ g₁ (fun k z => ind ((cylT d₀ d₁ k : ℤ), yStep k z)) hp₀ hp₁
      (cOf v * (L : ℤ)) (v 2)
    obtain ⟨hv0_eq, hv1_eq⟩ := hcOf_eq v (congr_arg Prod.fst hv)
    have hv2 : v 0 • r₀ + v 1 • r₁ + v 2 • r₂ = 0 := (congr_arg Prod.snd (hπ v)).symm.trans (congr_arg Prod.snd hv)
    have ht_per : cylT d₀ d₁ (cOf v * (L : ℤ)) = cylT d₀ d₁ 0 := by
      have hsh := (cylQ_shift d₀ d₁ hd₀ 0 (cOf v)).2.2
      rw [zero_add] at hsh; exact hsh
    have hy_per : yStep (cOf v * (L : ℤ)) (v 2) = yStep 0 0 := by
      obtain ⟨h0, h1, _⟩ := cylQ_shift d₀ d₁ hd₀ 0 (cOf v)
      simp only [zero_add] at h0 h1
      change cylQ0 d₀ d₁ (cOf v * (L : ℤ)) • r₀ + cylQ1 d₀ d₁ (cOf v * (L : ℤ)) • r₁ + v 2 • r₂ =
        cylQ0 d₀ d₁ 0 • r₀ + cylQ1 d₀ d₁ 0 • r₁ + (0 : ℤ) • r₂
      rw [h0, h1, show cylQ0 d₀ d₁ 0 = 0 by simp [cylQ0, cylQ1],
          show cylQ1 d₀ d₁ 0 = 0 by simp [cylQ1]]
      simp only [zero_add, zero_sub, zero_zsmul, add_zero]
      rw [← hv0_eq, ← hv1_eq]
      exact hv2
    rw [ht_per, hy_per] at hpar
    have hsum_par : (cOf v * (L : ℤ) + v 2) % 2 = (v 0 + v 1 + v 2) % 2 := by
      rw [hv0_eq, hv1_eq]
      have hLcast : cOf v * (L : ℤ) = cOf v * (d₀ : ℤ) + cOf v * (d₁ : ℤ) := by
        dsimp [L]; ring
      rw [hLcast]; omega
    change gridPotential g₀ g₁ (cOf v * (L : ℤ)) (v 2) % 2 = _
    omega
  obtain ⟨α, w, β, hw_def, hlag_eq⟩ := lagrange_split_fin3 π u hu Hhom hH_add hH_zsmul hH_par
  refine ⟨α, w, β, hw_def, fun v hv => (hlag_eq v hv).1, ?_, ?_⟩
  -- Section `secCyl : Dom → ℤ × ℤ` and two bijection sums.
  all_goals
    let sec : ℤ × H → (Fin 3 → ℤ) := Function.surjInv hsurj
    have hsec : ∀ p : ℤ × H, π (sec p) = p := fun p => Function.surjInv_eq hsurj p
    let Dom := Fin L × H
    let liftDom : Dom → ℤ × H := fun ⟨t, y⟩ => ((t.1 : ℤ), y)
    let secCyl : Dom → ℤ × ℤ := fun ⟨t, y⟩ =>
      let x := sec ((t.1 : ℤ), y)
      let k₀ : ℤ := (t.1 : ℤ) * (u 0 - u 1)
      let c : ℤ := u 1 * (x 0 - cylQ0 d₀ d₁ k₀) - u 0 * (x 1 - cylQ1 d₀ d₁ k₀)
      (k₀ + c * (L : ℤ), x 2)
    have hsecCyl_q : ∀ p : Dom,
        cylQ0 d₀ d₁ (secCyl p).1 = sec (liftDom p) 0 ∧
        cylQ1 d₀ d₁ (secCyl p).1 = sec (liftDom p) 1 ∧
        cylT d₀ d₁ (secCyl p).1 = p.1.1 ∧
        yStep (secCyl p).1 (secCyl p).2 = p.2 := by
      rintro ⟨⟨t, ht⟩, y⟩
      set x := sec ((t : ℤ), y)
      set k₀ : ℤ := (t : ℤ) * (u 0 - u 1)
      set c : ℤ := u 1 * (x 0 - cylQ0 d₀ d₁ k₀) - u 0 * (x 1 - cylQ1 d₀ d₁ k₀)
      have hx' := (hπ x).symm.trans (hsec ((t : ℤ), y))
      have hx1 : x 0 * (d₀ : ℤ) + x 1 * (d₁ : ℤ) = (t : ℤ) := congr_arg Prod.fst hx'
      have hx2 : x 0 • r₀ + x 1 • r₁ + x 2 • r₂ = y := congr_arg Prod.snd hx'
      have hk₀_mod : (k₀ * (d₀ : ℤ)) % (L : ℤ) = (t : ℤ) := by
        have heq : k₀ * (d₀ : ℤ) = (-(t : ℤ) * u 1) * (L : ℤ) + (t : ℤ) := by
          dsimp [k₀, L]; linear_combination (t : ℤ) * hu1
        rw [heq, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have htk₀ : (cylT d₀ d₁ k₀ : ℤ) = (t : ℤ) := by
        dsimp only [cylT]; rw [hk₀_mod]; exact Int.toNat_of_nonneg (by omega)
      have hq_diff : (x 0 - cylQ0 d₀ d₁ k₀) * (d₀ : ℤ) + (x 1 - cylQ1 d₀ d₁ k₀) * (d₁ : ℤ) = 0 := by
        have hqt := cylT_eq d₀ d₁ hd₀ k₀; linarith
      obtain ⟨hsh0, hsh1, hsh_t⟩ := cylQ_shift d₀ d₁ hd₀ k₀ c
      have hq0_eq : cylQ0 d₀ d₁ (k₀ + c * (L : ℤ)) = x 0 := by
        rw [hsh0]; dsimp only [c]; linear_combination (x 0 - cylQ0 d₀ d₁ k₀) * hu1 - u 0 * hq_diff
      have hq1_eq : cylQ1 d₀ d₁ (k₀ + c * (L : ℤ)) = x 1 := by
        rw [hsh1]; dsimp only [c]; linear_combination (x 1 - cylQ1 d₀ d₁ k₀) * hu1 - u 1 * hq_diff
      refine ⟨hq0_eq, hq1_eq, ?_, ?_⟩
      · change cylT d₀ d₁ (k₀ + c * (L : ℤ)) = t; rw [hsh_t]; omega
      · change cylQ0 d₀ d₁ (k₀ + c * (L : ℤ)) • r₀ + cylQ1 d₀ d₁ (k₀ + c * (L : ℤ)) • r₁ + x 2 • r₂ = y
        rw [hq0_eq, hq1_eq, hx2]
    have hΦ_diff_dom : ∀ (p : Dom) (k z : ℤ),
        cylT d₀ d₁ k = p.1.1 → yStep k z = p.2 →
        let v : Fin 3 → ℤ := fun i =>
          match i with
          | 0 => cylQ0 d₀ d₁ k - cylQ0 d₀ d₁ (secCyl p).1
          | 1 => cylQ1 d₀ d₁ k - cylQ1 d₀ d₁ (secCyl p).1
          | 2 => z - (secCyl p).2
        π v = 0 ∧ Φ k z - Φ (secCyl p).1 (secCyl p).2 = Hhom v := by
      intro p k z htk hyk v
      obtain ⟨_, _, ht0, hy0⟩ := hsecCyl_q p
      have hv1 : (π v).1 = 0 := by
        rw [hπ]; change (cylQ0 d₀ d₁ k - cylQ0 d₀ d₁ (secCyl p).1) * (d₀ : ℤ) +
          (cylQ1 d₀ d₁ k - cylQ1 d₀ d₁ (secCyl p).1) * (d₁ : ℤ) = 0
        have h1 := cylT_eq d₀ d₁ hd₀ k; have h2 := cylT_eq d₀ d₁ hd₀ (secCyl p).1
        rw [htk] at h1; rw [ht0] at h2; linarith
      have hv2 : (π v).2 = 0 := by
        rw [hπ]
        change (cylQ0 d₀ d₁ k - cylQ0 d₀ d₁ (secCyl p).1) • r₀ +
          (cylQ1 d₀ d₁ k - cylQ1 d₀ d₁ (secCyl p).1) • r₁ + (z - (secCyl p).2) • r₂ = 0
        simp only [sub_zsmul, ← sub_eq_add_neg]
        calc (cylQ0 d₀ d₁ k • r₀ - cylQ0 d₀ d₁ (secCyl p).1 • r₀) +
             (cylQ1 d₀ d₁ k • r₁ - cylQ1 d₀ d₁ (secCyl p).1 • r₁) +
             (z • r₂ - (secCyl p).2 • r₂)
            = (cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + z • r₂) -
              (cylQ0 d₀ d₁ (secCyl p).1 • r₀ + cylQ1 d₀ d₁ (secCyl p).1 • r₁ + (secCyl p).2 • r₂) := by abel
          _ = p.2 - p.2 := by rw [show cylQ0 d₀ d₁ k • r₀ + cylQ1 d₀ d₁ k • r₁ + z • r₂ = p.2 from hyk,
                                  show cylQ0 d₀ d₁ (secCyl p).1 • r₀ + cylQ1 d₀ d₁ (secCyl p).1 • r₁ + (secCyl p).2 • r₂ = p.2 from hy0]
          _ = 0 := sub_self _
      have hv_ker : π v = 0 := Prod.ext hv1 hv2
      obtain ⟨hv0_c, hv1_c⟩ := hcOf_eq v hv1
      have hk_eq : k - (secCyl p).1 = cOf v * (L : ℤ) := by
        have hq_sub0 : cylQ0 d₀ d₁ k - cylQ0 d₀ d₁ (secCyl p).1 =
            k - (secCyl p).1 + (cylQ1 d₀ d₁ k - cylQ1 d₀ d₁ (secCyl p).1) := by dsimp [cylQ0]; ring
        dsimp only [v] at hv0_c hv1_c; dsimp only [L]; push_cast; linarith
      refine ⟨hv_ker, ?_⟩
      have htr := hΦ_trans v hv_ker (secCyl p).1 (secCyl p).2
      rw [show (secCyl p).1 + cOf v * (L : ℤ) = k by linarith,
          show (secCyl p).2 + v 2 = z by dsimp [v]; ring] at htr
      exact htr
    have hsum_Hhom : ∀ (T : Finset Dom) (v : Dom → (Fin 3 → ℤ)),
        (∀ q ∈ T, π (v q) = 0) → ∑ q ∈ T, Hhom (v q) = Hhom (∑ q ∈ T, v q) := by
      intro T v hv
      induction T using Finset.induction_on with
      | empty => simp [Hhom, cOf, Φ]
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih (fun q hq => hv q (Finset.mem_insert_of_mem hq))]
        have hkerT : π (∑ q ∈ T, v q) = 0 := by
          rw [map_sum]; exact Finset.sum_eq_zero (fun q hq => hv q (Finset.mem_insert_of_mem hq))
        exact (hH_add _ _ (hv a (Finset.mem_insert_self a T)) hkerT).symm
    have hsum_ind_dom : ∑ q : Dom, ind (liftDom q) = (A.card : ℤ) := by
      have hcard : (Finset.univ.filter (fun q : Dom => liftDom q ∈ A)).card = A.card := by
        apply Finset.card_bij (fun q _ => liftDom q)
        · intro q hq; exact (Finset.mem_filter.mp hq).2
        · rintro ⟨⟨t₁, _⟩, y₁⟩ _ ⟨⟨t₂, _⟩, y₂⟩ _ heq
          simp only [liftDom, Prod.mk.injEq] at heq; ext; · exact_mod_cast heq.1
          · exact heq.2
        · rintro ⟨t, y⟩ hp
          have hlo := (hA_sub (t, y) hp).1; have hhi := (hA_sub (t, y) hp).2
          refine ⟨(⟨t.toNat, by omega⟩, y), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftDom, Int.toNat_of_nonneg hlo]; exact hp
          · simp only [liftDom, Int.toNat_of_nonneg hlo]
      have hb : ∑ q : Dom, ind (liftDom q) = ((Finset.univ.filter (fun q : Dom => liftDom q ∈ A)).card : ℤ) := by
        simp [ind]
      rw [hb, hcard]
  · -- Goal 1: Bijection `T01` gives `|d₁ w₀ - d₀ w₁| ≤ L - 2 |A| / m`.
    let T01_fun : Dom → Dom := fun ⟨t, y⟩ =>
      if h : t.1 < d₁ then (⟨t.1 + d₀, by omega⟩, y + r₀)
      else (⟨t.1 - d₁, by omega⟩, y - r₁)
    let T01_inv : Dom → Dom := fun ⟨t, y⟩ =>
      if h : t.1 < d₀ then (⟨t.1 + d₁, by omega⟩, y + r₁)
      else (⟨t.1 - d₀, by omega⟩, y - r₀)
    have hT01_l : Function.LeftInverse T01_inv T01_fun := by
      rintro ⟨⟨t, ht⟩, y⟩; dsimp only [T01_fun, T01_inv]
      by_cases h : t < d₁
      · simp only [h, ↓reduceDIte, show ¬ (t + d₀ < d₀) by omega]; ext <;> simp
      · simp only [h, ↓reduceDIte, show t - d₁ < d₀ by omega]; ext
        · dsimp only; omega
        · simp
    have hT01_r : Function.RightInverse T01_inv T01_fun := by
      rintro ⟨⟨t, ht⟩, y⟩; dsimp only [T01_fun, T01_inv]
      by_cases h : t < d₀
      · simp only [h, ↓reduceDIte, show ¬ (t + d₁ < d₁) by omega]; ext <;> simp
      · simp only [h, ↓reduceDIte, show t - d₀ < d₁ by omega]; ext
        · dsimp only; omega
        · simp
    let T01 : Dom ≃ Dom := ⟨T01_fun, T01_inv, hT01_l, hT01_r⟩
    let v01 : Dom → (Fin 3 → ℤ) := fun q => fun i =>
      match i with
      | 0 => cylQ0 d₀ d₁ ((secCyl q).1 + 1) - cylQ0 d₀ d₁ (secCyl (T01 q)).1
      | 1 => cylQ1 d₀ d₁ ((secCyl q).1 + 1) - cylQ1 d₀ d₁ (secCyl (T01 q)).1
      | 2 => (secCyl q).2 - (secCyl (T01 q)).2
    have hstep01 : ∀ q : Dom, π (v01 q) = 0 ∧
        g₀ (secCyl q).1 (secCyl q).2 =
          (Φ (secCyl (T01 q)).1 (secCyl (T01 q)).2 - Φ (secCyl q).1 (secCyl q).2) + Hhom (v01 q) := by
      rintro ⟨⟨t, ht⟩, y⟩
      obtain ⟨_, _, htq, hyq⟩ := hsecCyl_q (⟨t, ht⟩, y)
      have hsucc := cylQ_succ d₀ d₁ hd₀ hd₁ (secCyl (⟨t, ht⟩, y)).1
      rw [htq] at hsucc
      have ht_next : cylT d₀ d₁ ((secCyl (⟨t, ht⟩, y)).1 + 1) = (T01 (⟨t, ht⟩, y)).1.1 := by
        by_cases hlt : t < d₁
        · have hT : T01 (⟨t, ht⟩, y) = (⟨t + d₀, by omega⟩, y + r₀) := by
            change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
          rw [hT]; simp only [hlt, ↓reduceIte] at hsucc; exact hsucc.2.2
        · have hT : T01 (⟨t, ht⟩, y) = (⟨t - d₁, by omega⟩, y - r₁) := by
            change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
          rw [hT]; simp only [hlt, ↓reduceIte] at hsucc; exact hsucc.2.2
      have hy_next : yStep ((secCyl (⟨t, ht⟩, y)).1 + 1) (secCyl (⟨t, ht⟩, y)).2 = (T01 (⟨t, ht⟩, y)).2 := by
        by_cases hlt : t < d₁
        · have hT : T01 (⟨t, ht⟩, y) = (⟨t + d₀, by omega⟩, y + r₀) := by
            change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
          rw [hT]; simp only [hlt, ↓reduceIte] at hsucc
          change cylQ0 d₀ d₁ ((secCyl (⟨t, ht⟩, y)).1 + 1) • r₀ +
                 cylQ1 d₀ d₁ ((secCyl (⟨t, ht⟩, y)).1 + 1) • r₁ + (secCyl (⟨t, ht⟩, y)).2 • r₂ = y + r₀
          rw [hsucc.1, hsucc.2.1, add_zsmul, one_zsmul]
          calc (cylQ0 d₀ d₁ (secCyl (⟨t, ht⟩, y)).1 • r₀ + r₀) +
               cylQ1 d₀ d₁ (secCyl (⟨t, ht⟩, y)).1 • r₁ + (secCyl (⟨t, ht⟩, y)).2 • r₂
              = yStep (secCyl (⟨t, ht⟩, y)).1 (secCyl (⟨t, ht⟩, y)).2 + r₀ := by dsimp [yStep]; abel
            _ = y + r₀ := by rw [hyq]
        · have hT : T01 (⟨t, ht⟩, y) = (⟨t - d₁, by omega⟩, y - r₁) := by
            change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
          rw [hT]; simp only [hlt, ↓reduceIte] at hsucc
          change cylQ0 d₀ d₁ ((secCyl (⟨t, ht⟩, y)).1 + 1) • r₀ +
                 cylQ1 d₀ d₁ ((secCyl (⟨t, ht⟩, y)).1 + 1) • r₁ + (secCyl (⟨t, ht⟩, y)).2 • r₂ = y - r₁
          rw [hsucc.1, hsucc.2.1, sub_zsmul, one_zsmul, ← sub_eq_add_neg]
          calc cylQ0 d₀ d₁ (secCyl (⟨t, ht⟩, y)).1 • r₀ +
               (cylQ1 d₀ d₁ (secCyl (⟨t, ht⟩, y)).1 • r₁ - r₁) + (secCyl (⟨t, ht⟩, y)).2 • r₂
              = yStep (secCyl (⟨t, ht⟩, y)).1 (secCyl (⟨t, ht⟩, y)).2 - r₁ := by dsimp [yStep]; abel
            _ = y - r₁ := by rw [hyq]
      obtain ⟨hvker, hΦdiff⟩ := hΦ_diff_dom (T01 (⟨t, ht⟩, y)) ((secCyl (⟨t, ht⟩, y)).1 + 1)
        (secCyl (⟨t, ht⟩, y)).2 ht_next hy_next
      have hgstep := gridPotential_step_x g₀ g₁ hg_sq (secCyl (⟨t, ht⟩, y)).1 (secCyl (⟨t, ht⟩, y)).2
      refine ⟨hvker, ?_⟩; dsimp only [Φ] at hΦdiff ⊢; linarith
    have hsum_v01 : ∑ q : Dom, v01 q =
        (m * d₁ : ℤ) • Pi.single (0 : Fin 3) (1 : ℤ) - (m * d₀ : ℤ) • Pi.single (1 : Fin 3) (1 : ℤ) := by
      have hq0_cancel : ∑ q : Dom, (cylQ0 d₀ d₁ (secCyl q).1 - cylQ0 d₀ d₁ (secCyl (T01 q)).1) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp T01 (fun q => cylQ0 d₀ d₁ (secCyl q).1), sub_self]
      have hq1_cancel : ∑ q : Dom, (cylQ1 d₀ d₁ (secCyl q).1 - cylQ1 d₀ d₁ (secCyl (T01 q)).1) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp T01 (fun q => cylQ1 d₀ d₁ (secCyl q).1), sub_self]
      have hz_cancel : ∑ q : Dom, ((secCyl q).2 - (secCyl (T01 q)).2) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp T01 (fun q => (secCyl q).2), sub_self]
      have hstep_q0 : ∀ q : Dom, cylQ0 d₀ d₁ ((secCyl q).1 + 1) - cylQ0 d₀ d₁ (secCyl q).1 =
          if q.1.1 < d₁ then 1 else 0 := by
        intro q; have h := cylQ_succ d₀ d₁ hd₀ hd₁ (secCyl q).1; rw [(hsecCyl_q q).2.2.1] at h
        split_ifs at h ⊢ <;> omega
      have hstep_q1 : ∀ q : Dom, cylQ1 d₀ d₁ ((secCyl q).1 + 1) - cylQ1 d₀ d₁ (secCyl q).1 =
          if q.1.1 < d₁ then 0 else -1 := by
        intro q; have h := cylQ_succ d₀ d₁ hd₀ hd₁ (secCyl q).1; rw [(hsecCyl_q q).2.2.1] at h
        split_ifs at h ⊢ <;> omega
      have hc1 : (Finset.univ.filter (fun t : Fin L => t.1 < d₁)).card = d₁ := by
        have hinj : Set.InjOn (fun k : Fin d₁ => (⟨k.1, by omega⟩ : Fin L))
            ((Finset.univ : Finset (Fin d₁)) : Set (Fin d₁)) := by
          intro a _ b _ h; dsimp only at h; exact Fin.ext (congr_arg (fun z : Fin L => z.1) h)
        have heq : Finset.univ.filter (fun t : Fin L => t.1 < d₁) =
            Finset.univ.image (fun k : Fin d₁ => (⟨k.1, by omega⟩ : Fin L)) := by
          ext ⟨t, ht⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨t, h⟩, rfl⟩, fun ⟨k, hk⟩ => by
            have := congr_arg (fun z : Fin L => z.1) hk; dsimp only at this; rw [← this]; exact k.2⟩
        rw [heq, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
      have hc2 : (Finset.univ.filter (fun t : Fin L => ¬ t.1 < d₁)).card = d₀ := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
          (p := fun t => t.1 < d₁)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at htot; omega
      ext i; rcases fin3_cases i with rfl | rfl | rfl
      · rw [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            smul_zero, sub_zero, zsmul_eq_mul, mul_one]
        have hrew : ∑ q : Dom, v01 q 0 =
            (∑ q : Dom, (cylQ0 d₀ d₁ ((secCyl q).1 + 1) - cylQ0 d₀ d₁ (secCyl q).1)) +
            (∑ q : Dom, (cylQ0 d₀ d₁ (secCyl q).1 - cylQ0 d₀ d₁ (secCyl (T01 q)).1)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _; dsimp only [v01]; ring
        rw [hrew, hq0_cancel, add_zero]
        simp_rw [hstep_q0]
        calc ∑ q : Dom, (if (q.1 : ℕ) < d₁ then (1 : ℤ) else 0)
            = ∑ t : Fin L, ∑ _y : H, (if (t : ℕ) < d₁ then (1 : ℤ) else 0) := Fintype.sum_prod_type _
          _ = ∑ t : Fin L, (m : ℤ) * (if (t : ℕ) < d₁ then (1 : ℤ) else 0) := by
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (m : ℤ) * ∑ t : Fin L, (if (t : ℕ) < d₁ then (1 : ℤ) else 0) := (Finset.mul_sum _ _ _).symm
          _ = (m : ℤ) * (d₁ : ℤ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc1, nsmul_eq_mul, mul_one]
      · rw [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            smul_zero, zero_sub, zsmul_eq_mul, mul_one]
        have hrew : ∑ q : Dom, v01 q 1 =
            (∑ q : Dom, (cylQ1 d₀ d₁ ((secCyl q).1 + 1) - cylQ1 d₀ d₁ (secCyl q).1)) +
            (∑ q : Dom, (cylQ1 d₀ d₁ (secCyl q).1 - cylQ1 d₀ d₁ (secCyl (T01 q)).1)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _; dsimp only [v01]; ring
        rw [hrew, hq1_cancel, add_zero]
        simp_rw [hstep_q1]
        calc ∑ q : Dom, (if (q.1 : ℕ) < d₁ then (0 : ℤ) else -1)
            = ∑ t : Fin L, ∑ _y : H, (if (t : ℕ) < d₁ then (0 : ℤ) else -1) := Fintype.sum_prod_type _
          _ = ∑ t : Fin L, (m : ℤ) * (if (t : ℕ) < d₁ then (0 : ℤ) else -1) := by
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (m : ℤ) * ∑ t : Fin L, (if (t : ℕ) < d₁ then (0 : ℤ) else -1) := (Finset.mul_sum _ _ _).symm
          _ = -((m : ℤ) * (d₀ : ℤ)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hc2, nsmul_eq_mul]; ring
      · simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), smul_zero, sub_self]
        exact hz_cancel
    have hsum_g0 : ∑ q : Dom, g₀ (secCyl q).1 (secCyl q).2 =
        Hhom ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1) := by
      have hcancel : ∑ q : Dom, (Φ (secCyl (T01 q)).1 (secCyl (T01 q)).2 - Φ (secCyl q).1 (secCyl q).2) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp T01 (fun q => Φ (secCyl q).1 (secCyl q).2), sub_self]
      have hsh := hsum_Hhom Finset.univ v01 (fun q _ => (hstep01 q).1)
      calc ∑ q : Dom, g₀ (secCyl q).1 (secCyl q).2
          = ∑ q : Dom, ((Φ (secCyl (T01 q)).1 (secCyl (T01 q)).2 - Φ (secCyl q).1 (secCyl q).2) + Hhom (v01 q)) :=
            Finset.sum_congr rfl (fun q _ => (hstep01 q).2)
        _ = (∑ q : Dom, (Φ (secCyl (T01 q)).1 (secCyl (T01 q)).2 - Φ (secCyl q).1 (secCyl q).2)) +
            ∑ q : Dom, Hhom (v01 q) := Finset.sum_add_distrib
        _ = 0 + Hhom (∑ q : Dom, v01 q) := by rw [hcancel, hsh]
        _ = Hhom ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1) := by rw [zero_add, hsum_v01]
    have hker_v01 : π ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1) = 0 := by
      rw [← hsum_v01, map_sum]; exact Finset.sum_eq_zero (fun q _ => (hstep01 q).1)
    have hH_val : (Hhom ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1) : ℝ) =
        (m : ℝ) * ((d₁ : ℝ) * w 0 - (d₀ : ℝ) * w 1) := by
      rw [(hlag_eq _ hker_v01).2]; simp; ring
    have hg0_abs : ∀ q : Dom, |g₀ (secCyl q).1 (secCyl q).2| = 1 - ind (liftDom q) - ind (liftDom (T01 q)) := by
      rintro ⟨⟨t, ht⟩, y⟩
      obtain ⟨_, _, htq, hyq⟩ := hsecCyl_q (⟨t, ht⟩, y)
      dsimp only [g₀, liftDom]; rw [htq, hyq]
      by_cases hlt : t < d₁
      · have hT : T01 (⟨t, ht⟩, y) = (⟨t + d₀, by omega⟩, y + r₀) := by
          change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
        simp only [hlt, ↓reduceIte, hT]
        have h := habs₀ t hlt y
        have hc : (((t + d₀ : ℕ) : ℤ), y + r₀) = ((t : ℤ) + (d₀ : ℤ), y + r₀) := by push_cast; rfl
        rw [hc]; exact h
      · have hT : T01 (⟨t, ht⟩, y) = (⟨t - d₁, by omega⟩, y - r₁) := by
          change T01_fun (⟨t, ht⟩, y) = _; simp [T01_fun, hlt]
        simp only [hlt, ↓reduceIte, hT, abs_neg]
        have h := habs₁ (t - d₁) (by omega) (y - r₁)
        have hc1 : (((t - d₁ : ℕ) : ℤ) + (d₁ : ℤ), y - r₁ + r₁) = ((t : ℤ), y) := by
          ext; · rw [Nat.cast_sub (by omega)]; ring
          · exact sub_add_cancel _ _
        rw [h, hc1]; dsimp only [ind]; ring
    have hsum_abs : ∑ q : Dom, |g₀ (secCyl q).1 (secCyl q).2| = (m * L : ℤ) - 2 * (A.card : ℤ) := by
      simp_rw [hg0_abs, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp T01 (fun q => ind (liftDom q)), hsum_ind_dom,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hbdZ : |Hhom ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1)| ≤
        (m * L : ℤ) - 2 * (A.card : ℤ) := by
      rw [← hsum_g0, ← hsum_abs]; exact Finset.abs_sum_le_sum_abs _ _
    have hbdR : |(m : ℝ) * ((d₁ : ℝ) * w 0 - (d₀ : ℝ) * w 1)| ≤ (m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ) := by
      rw [← hH_val]
      have h1 : (|Hhom ((m * d₁ : ℤ) • Pi.single 0 1 - (m * d₀ : ℤ) • Pi.single 1 1)| : ℝ) ≤
          ((m * L : ℤ) - 2 * (A.card : ℤ) : ℤ) := by exact_mod_cast hbdZ
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    rw [abs_mul, abs_of_pos hmR] at hbdR
    have hmul : |(d₁ : ℝ) * w 0 - (d₀ : ℝ) * w 1| * (m : ℝ) ≤ (m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hmR).mpr hmul
    have hrhs : ((m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ)) / (m : ℝ) = (L : ℝ) - 2 * ((A.card : ℝ) / (m : ℝ)) := by
      field_simp [hmR.ne']
    rw [hrhs] at hdiv; exact hdiv
  · -- Goal 2: Bijection `T2` gives `|w₂| ≤ 1 - 2 |A| / (m * L)`.
    let T2 : Dom ≃ Dom := Equiv.prodCongr (Equiv.refl (Fin L)) (Equiv.addRight r₂)
    let v2 : Dom → (Fin 3 → ℤ) := fun q => fun i =>
      match i with
      | 0 => cylQ0 d₀ d₁ (secCyl q).1 - cylQ0 d₀ d₁ (secCyl (T2 q)).1
      | 1 => cylQ1 d₀ d₁ (secCyl q).1 - cylQ1 d₀ d₁ (secCyl (T2 q)).1
      | 2 => ((secCyl q).2 + 1) - (secCyl (T2 q)).2
    have hstep2 : ∀ q : Dom, π (v2 q) = 0 ∧
        g₁ (secCyl q).1 (secCyl q).2 =
          (Φ (secCyl (T2 q)).1 (secCyl (T2 q)).2 - Φ (secCyl q).1 (secCyl q).2) + Hhom (v2 q) := by
      intro q
      obtain ⟨_, _, htq, hyq⟩ := hsecCyl_q q
      have ht_next : cylT d₀ d₁ (secCyl q).1 = (T2 q).1.1 := htq
      have hy_next : yStep (secCyl q).1 ((secCyl q).2 + 1) = (T2 q).2 := by
        change cylQ0 d₀ d₁ (secCyl q).1 • r₀ + cylQ1 d₀ d₁ (secCyl q).1 • r₁ + ((secCyl q).2 + 1) • r₂ = q.2 + r₂
        rw [add_zsmul, one_zsmul]
        calc cylQ0 d₀ d₁ (secCyl q).1 • r₀ + cylQ1 d₀ d₁ (secCyl q).1 • r₁ + ((secCyl q).2 • r₂ + r₂)
            = yStep (secCyl q).1 (secCyl q).2 + r₂ := by dsimp [yStep]; abel
          _ = q.2 + r₂ := by rw [hyq]
      obtain ⟨hvker, hΦdiff⟩ := hΦ_diff_dom (T2 q) (secCyl q).1 ((secCyl q).2 + 1) ht_next hy_next
      have hgstep := gridPotential_step_y g₀ g₁ (secCyl q).1 (secCyl q).2
      refine ⟨hvker, ?_⟩; dsimp only [Φ] at hΦdiff ⊢; linarith
    have hsum_v2 : ∑ q : Dom, v2 q = (m * L : ℤ) • Pi.single (2 : Fin 3) (1 : ℤ) := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), smul_zero]
        dsimp only [v2]; rw [Finset.sum_sub_distrib, Equiv.sum_comp T2 (fun q => cylQ0 d₀ d₁ (secCyl q).1), sub_self]
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), smul_zero]
        dsimp only [v2]; rw [Finset.sum_sub_distrib, Equiv.sum_comp T2 (fun q => cylQ1 d₀ d₁ (secCyl q).1), sub_self]
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one]
        dsimp only [v2]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp T2 (fun q => (secCyl q).2),
            Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
    have hsum_g1 : ∑ q : Dom, g₁ (secCyl q).1 (secCyl q).2 = Hhom ((m * L : ℤ) • Pi.single 2 1) := by
      have hcancel : ∑ q : Dom, (Φ (secCyl (T2 q)).1 (secCyl (T2 q)).2 - Φ (secCyl q).1 (secCyl q).2) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp T2 (fun q => Φ (secCyl q).1 (secCyl q).2), sub_self]
      have hsh := hsum_Hhom Finset.univ v2 (fun q _ => (hstep2 q).1)
      calc ∑ q : Dom, g₁ (secCyl q).1 (secCyl q).2
          = ∑ q : Dom, ((Φ (secCyl (T2 q)).1 (secCyl (T2 q)).2 - Φ (secCyl q).1 (secCyl q).2) + Hhom (v2 q)) :=
            Finset.sum_congr rfl (fun q _ => (hstep2 q).2)
        _ = (∑ q : Dom, (Φ (secCyl (T2 q)).1 (secCyl (T2 q)).2 - Φ (secCyl q).1 (secCyl q).2)) +
            ∑ q : Dom, Hhom (v2 q) := Finset.sum_add_distrib
        _ = 0 + Hhom (∑ q : Dom, v2 q) := by rw [hcancel, hsh]
        _ = Hhom ((m * L : ℤ) • Pi.single 2 1) := by rw [zero_add, hsum_v2]
    have hker_v2 : π ((m * L : ℤ) • Pi.single 2 1) = 0 := by
      rw [← hsum_v2, map_sum]; exact Finset.sum_eq_zero (fun q _ => (hstep2 q).1)
    have hH_val : (Hhom ((m * L : ℤ) • Pi.single 2 1) : ℝ) = (m : ℝ) * (L : ℝ) * w 2 := by
      rw [(hlag_eq _ hker_v2).2]; simp
    have hg1_abs : ∀ q : Dom, |g₁ (secCyl q).1 (secCyl q).2| = 1 - ind (liftDom q) - ind (liftDom (T2 q)) := by
      rintro ⟨⟨t, ht⟩, y⟩; obtain ⟨_, _, htq, hyq⟩ := hsecCyl_q (⟨t, ht⟩, y)
      dsimp only [g₁, liftDom, T2]; rw [htq, hyq]; exact habs₂ t ht y
    have hsum_abs : ∑ q : Dom, |g₁ (secCyl q).1 (secCyl q).2| = (m * L : ℤ) - 2 * (A.card : ℤ) := by
      simp_rw [hg1_abs, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp T2 (fun q => ind (liftDom q)), hsum_ind_dom,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hbdZ : |Hhom ((m * L : ℤ) • Pi.single 2 1)| ≤ (m * L : ℤ) - 2 * (A.card : ℤ) := by
      rw [← hsum_g1, ← hsum_abs]; exact Finset.abs_sum_le_sum_abs _ _
    have hbdR : |(m : ℝ) * (L : ℝ) * w 2| ≤ (m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ) := by
      rw [← hH_val]
      have h1 : (|Hhom ((m * L : ℤ) • Pi.single 2 1)| : ℝ) ≤ ((m * L : ℤ) - 2 * (A.card : ℤ) : ℤ) := by
        exact_mod_cast hbdZ
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    have hmLR : (0 : ℝ) < (m : ℝ) * (L : ℝ) := mul_pos hmR hLR
    rw [abs_mul, abs_of_pos hmLR] at hbdR
    have hmul : |w 2| * ((m : ℝ) * (L : ℝ)) ≤ (m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hmLR).mpr hmul
    have hrhs : ((m : ℝ) * (L : ℝ) - 2 * (A.card : ℝ)) / ((m : ℝ) * (L : ℝ)) =
        1 - 2 * ((A.card : ℝ) / ((m * L : ℕ) : ℝ)) := by
      push_cast; field_simp [hmR.ne', hLR.ne']
    rw [hrhs] at hdiv; exact hdiv

/-- Local block inequality for Subcase 3b (`d₀, d₁ > 0, d₂ = 0`):
    every `D`-avoiding `A ⊆ [0, d₀ + d₁) × H` has density `|A| / (m * (d₀ + d₁)) ≤ κ(D)`. -/
theorem cyl3b_local_bound
    (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (r₀ r₁ r₂ : H)
    (hsurj : Function.Surjective
      (fun x : Fin 3 → ℤ =>
        (x 0 * (d₀ : ℤ) + x 1 * (d₁ : ℤ),
         x 0 • r₀ + x 1 • r₁ + x 2 • r₂)))
    (A : Finset (ℤ × H)) (hA : AvoidsFin (cylTriple d₀ d₁ r₀ r₁ r₂) A)
    (hA_sub : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < ((d₀ + d₁ : ℕ) : ℤ)) :
    (A.card : ℝ) / ((Fintype.card H * (d₀ + d₁) : ℕ) : ℝ) ≤
      kappa (cylTriple d₀ d₁ r₀ r₁ r₂) := by
  set L : ℕ := d₀ + d₁
  set m : ℕ := Fintype.card H
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.add_pos_left hd₀ d₁
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  let π : (Fin 3 → ℤ) →+ ℤ × H := {
    toFun := fun x => (x 0 * (d₀ : ℤ) + x 1 * (d₁ : ℤ), x 0 • r₀ + x 1 • r₁ + x 2 • r₂)
    map_zero' := by simp
    map_add' := fun x y => by
      ext
      · simp only [Pi.add_apply, Prod.fst_add]; ring
      · simp only [Pi.add_apply, Prod.snd_add, add_zsmul]; abel
  }
  obtain ⟨α, w, β, hw_def, hα_int, hbd_01, hbd_2⟩ :=
    cyl3b_cocycle_bounds d₀ d₁ hd₀ hd₁ r₀ r₁ r₂ π (fun _ => rfl) hsurj A hA hA_sub
  set δ : ℝ := (A.card : ℝ) / ((m * L : ℕ) : ℝ)
  set E : ℝ := 1 - 2 * δ
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hE_01 : |(d₁ : ℝ) * w 0 - (d₀ : ℝ) * w 1| ≤ ((d₀ : ℝ) + (d₁ : ℝ)) * E := by
    have hLcast : (L : ℝ) = (d₀ : ℝ) + (d₁ : ℝ) := by dsimp [L]; push_cast; rfl
    have hmul : (L : ℝ) - 2 * ((A.card : ℝ) / (m : ℝ)) = ((d₀ : ℝ) + (d₁ : ℝ)) * E := by
      dsimp only [E, δ]; rw [← hLcast]; push_cast; field_simp [hmR.ne', hLR.ne']
    linarith
  have hd₀R : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀
  have hd₁R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  let x : ℝ := max ((w 0 - E) / (d₀ : ℝ)) ((w 1 - E) / (d₁ : ℝ))
  have hEnn : 0 ≤ E := le_trans (abs_nonneg (w 2)) hbd_2
  have hx_0 : |x * (d₀ : ℝ) - w 0| ≤ E := by
    have hge : (w 0 - E) / (d₀ : ℝ) ≤ x := le_max_left _ _
    have hle : x ≤ (w 0 + E) / (d₀ : ℝ) := by
      apply max_le
      · apply div_le_div_of_nonneg_right (by linarith) hd₀R.le
      · rw [div_le_div_iff₀ hd₁R hd₀R]; have := (abs_le.mp hE_01).1; linarith
    have h1 := (div_le_iff₀ hd₀R).mp hge; have h2 := (le_div_iff₀ hd₀R).mp hle
    rw [abs_le]; constructor <;> linarith
  have hx_1 : |x * (d₁ : ℝ) - w 1| ≤ E := by
    have hge : (w 1 - E) / (d₁ : ℝ) ≤ x := le_max_right _ _
    have hle : x ≤ (w 1 + E) / (d₁ : ℝ) := by
      apply max_le
      · rw [div_le_div_iff₀ hd₀R hd₁R]; have := (abs_le.mp hE_01).2; linarith
      · apply div_le_div_of_nonneg_right (by linarith) hd₁R.le
    have h1 := (div_le_iff₀ hd₁R).mp hge; have h2 := (le_div_iff₀ hd₁R).mp hle
    rw [abs_le]; constructor <;> linarith
  let θ : Fin 3 → ℝ
    | 0 => (x / 2) * (d₀ : ℝ) - α 0
    | 1 => (x / 2) * (d₁ : ℝ) - α 1
    | 2 => -α 2
  have hθ_ker : ∀ v : Fin 3 → ℤ, π v = 0 →
      (v 0 : ℝ) * θ 0 + (v 1 : ℝ) * θ 1 + (v 2 : ℝ) * θ 2 = -(β v : ℝ) := by
    intro v hv
    have hv1 : (v 0 : ℝ) * (d₀ : ℝ) + (v 1 : ℝ) * (d₁ : ℝ) = 0 := by
      have : (π v).1 = 0 := congr_arg Prod.fst hv
      exact_mod_cast this
    have hα := hα_int v hv
    dsimp only [θ]; linear_combination (x / 2) * hv1 - hα
  obtain ⟨χ, hχ⟩ := char_from_theta_fin3 π hsurj θ β hθ_ker
  refine le_trans ?_ (charMinDist_le_kappa (cylTriple d₀ d₁ r₀ r₁ r₂) χ)
  apply le_charMinDist (by simp [cylTriple] : (cylTriple d₀ d₁ r₀ r₁ r₂).Nonempty)
  intro g hg
  simp only [cylTriple, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · have hπ0 : π (Pi.single 0 1) = ((d₀ : ℤ), r₀) := by simp [π]
    rw [← hπ0, hχ 0, circDistT_coe]
    apply circDist_ge_of_abs_sub_half_le hδ_nonneg
    have : θ 0 - 1 / 2 = (x * (d₀ : ℝ) - w 0) / 2 := by rw [hw_def 0]; dsimp only [θ]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [E] at hx_0; linarith
  · have hπ1 : π (Pi.single 1 1) = ((d₁ : ℤ), r₁) := by simp [π]
    rw [← hπ1, hχ 1, circDistT_coe]
    apply circDist_ge_of_abs_sub_half_le hδ_nonneg
    have : θ 1 - 1 / 2 = (x * (d₁ : ℝ) - w 1) / 2 := by rw [hw_def 1]; dsimp only [θ]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [E] at hx_1; linarith
  · have hπ2 : π (Pi.single 2 1) = (0, r₂) := by simp [π]
    rw [← hπ2, hχ 2, circDistT_coe]
    apply circDist_ge_of_abs_sub_half_le hδ_nonneg
    have : θ 2 - 1 / 2 = -w 2 / 2 := by rw [hw_def 2]; dsimp only [θ]; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [E, δ] at hbd_2 ⊢; linarith

/-- Global window bound for Subcase 3b by 1D tiling with period `L = d₀ + d₁`. -/
theorem cyl3b_window_bound
    (d₀ d₁ : ℕ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (r₀ r₁ r₂ : H)
    (hsurj : Function.Surjective
      (fun x : Fin 3 → ℤ =>
        (x 0 * (d₀ : ℤ) + x 1 * (d₁ : ℤ),
         x 0 • r₀ + x 1 • r₁ + x 2 • r₂)))
    (A : Set (ℤ × H)) [DecidablePred (· ∈ A)] (hA : Avoids (cylTriple d₀ d₁ r₀ r₁ r₂) A) :
    ∀ (N : ℕ) (a : ℤ),
      let box : Finset (ℤ × H) := (Finset.Ico a (a + (N : ℤ))) ×ˢ Finset.univ
      ((box.filter (· ∈ A)).card : ℝ) ≤
        kappa (cylTriple d₀ d₁ r₀ r₁ r₂) * (Fintype.card H : ℝ) * (N : ℝ) +
        (Fintype.card H : ℝ) * ((d₀ + d₁ : ℕ) : ℝ) := by
  classical
  set L : ℕ := d₀ + d₁
  set m : ℕ := Fintype.card H
  have hL_pos : 0 < L := by omega
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a box
    by_cases hNL : N < L
    · have hcard_le : (box.filter (· ∈ A)).card ≤ N * m := by
        calc (box.filter (· ∈ A)).card ≤ box.card := Finset.card_filter_le _ _
          _ = (Finset.Ico a (a + (N : ℤ))).card * (Finset.univ : Finset H).card := Finset.card_product _ _
          _ = N * m := by
            rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, Finset.card_univ]
      have hcard_R : ((box.filter (· ∈ A)).card : ℝ) ≤ (N : ℝ) * (m : ℝ) := by exact_mod_cast hcard_le
      have hNlt : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hNL
      have hkn : 0 ≤ kappa (cylTriple d₀ d₁ r₀ r₁ r₂) * (m : ℝ) * (N : ℝ) := by
        have := kappa_nonneg (cylTriple d₀ d₁ r₀ r₁ r₂); positivity
      nlinarith
    · push Not at hNL
      let box1 : Finset (ℤ × H) := (Finset.Ico a (a + (L : ℤ))) ×ˢ Finset.univ
      let box2 : Finset (ℤ × H) := (Finset.Ico (a + (L : ℤ)) (a + (L : ℤ) + ((N - L : ℕ) : ℤ))) ×ˢ Finset.univ
      let AL : Finset (ℤ × H) := ((Finset.Ico (0 : ℤ) (L : ℤ)) ×ˢ Finset.univ).filter (fun p => (p.1 + a, p.2) ∈ A)
      have hAL_av : AvoidsFin (cylTriple d₀ d₁ r₀ r₁ r₂) AL := by
        intro p hp q hq hdiff
        have hpA : (p.1 + a, p.2) ∈ A := (Finset.mem_filter.mp hp).2
        have hqA : (q.1 + a, q.2) ∈ A := (Finset.mem_filter.mp hq).2
        have hsub : (p.1 + a, p.2) - (q.1 + a, q.2) = p - q := by ext <;> simp
        exact hA _ hpA _ hqA (hsub.symm ▸ hdiff)
      have hAL_sub : ∀ p ∈ AL, 0 ≤ p.1 ∧ p.1 < (L : ℤ) := fun p hp =>
        Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hloc := cyl3b_local_bound d₀ d₁ hd₀ hd₁ r₀ r₁ r₂ hsurj AL hAL_av hAL_sub
      have hden : (0 : ℝ) < ((m * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos Fintype.card_pos hL_pos
      have hAL_bd : (AL.card : ℝ) ≤ kappa (cylTriple d₀ d₁ r₀ r₁ r₂) * (m : ℝ) * (L : ℝ) := by
        have h := (div_le_iff₀ hden).mp hloc
        rw [Nat.cast_mul] at h; linarith
      have hbox1_eq : (box1.filter (· ∈ A)).card = AL.card := by
        apply Finset.card_bij (fun p _ => (p.1 - a, p.2))
        · rintro ⟨t, y⟩ hp
          simp only [box1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at hp
          simp only [AL, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true, sub_add_cancel]
          exact ⟨⟨by omega, by omega⟩, hp.2⟩
        · rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq; ext; · omega
          · exact heq.2
        · rintro ⟨t, y⟩ hp
          simp only [AL, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at hp
          refine ⟨(t + a, y), ?_, by ext <;> simp⟩
          simp only [box1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true]
          exact ⟨⟨by omega, by omega⟩, hp.2⟩
      have hbox_split : box.filter (· ∈ A) = box1.filter (· ∈ A) ∪ box2.filter (· ∈ A) := by
        ext ⟨t, y⟩
        simp only [box, box1, box2, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
          Finset.mem_Ico, Finset.mem_univ, and_true]
        have hNL' : a + (L : ℤ) + ((N - L : ℕ) : ℤ) = a + (N : ℤ) := by rw [Nat.cast_sub hNL]; ring
        rw [hNL']
        constructor
        · rintro ⟨⟨h1, h2⟩, hA'⟩
          by_cases htL : t < a + (L : ℤ)
          · exact Or.inl ⟨⟨h1, htL⟩, hA'⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hA'⟩
        · rintro (⟨⟨h1, h2⟩, hA'⟩ | ⟨⟨h1, h2⟩, hA'⟩)
          · exact ⟨⟨h1, by omega⟩, hA'⟩
          · exact ⟨⟨by omega, h2⟩, hA'⟩
      have hdisj : Disjoint (box1.filter (· ∈ A)) (box2.filter (· ∈ A)) := by
        rw [Finset.disjoint_left]
        rintro ⟨t, y⟩ h1 h2
        have h1' := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
        have h2' := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).1
        omega
      have hih := ih (N - L) (by omega) (a + (L : ℤ))
      have hcard_union : ((box.filter (· ∈ A)).card : ℝ) =
          ((box1.filter (· ∈ A)).card : ℝ) + ((box2.filter (· ∈ A)).card : ℝ) := by
        rw [hbox_split, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
      rw [hcard_union, hbox1_eq]
      have hNLR : ((N - L : ℕ) : ℝ) = (N : ℝ) - (L : ℝ) := Nat.cast_sub hNL
      dsimp only at hih
      rw [hNLR] at hih
      linarith

end Cylinder3b

section Subcase3c

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- **Subcase 3c (`d₀ = 1, d₁ = d₂ = 0`):**
    For any finite abelian `H`, `r₀ : H`, and `r₁, r₂ ∈ H \ {0}`, every
    `{(1, r₀), (0, r₁), (0, r₂)}`-avoiding set `A : Set (ℤ × H)` satisfies, on every window
    `[a, a + N) × H`, `|A ∩ ([a, a + N) × H)| ≤ κ(D) * |H| * N`. -/
theorem subcase3c_window_bound
    (r₀ r₁ r₂ : H) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (A : Set (ℤ × H)) [DecidablePred (· ∈ A)]
    (hA : Avoids ({((1 : ℤ), r₀), (0, r₁), (0, r₂)} : Finset (ℤ × H)) A) :
    ∀ (N : ℕ) (a : ℤ),
      let D : Finset (ℤ × H) := {((1 : ℤ), r₀), (0, r₁), (0, r₂)}
      let box : Finset (ℤ × H) := (Finset.Ico a (a + (N : ℤ))) ×ˢ Finset.univ
      ((box.filter (· ∈ A)).card : ℝ) ≤
        kappa D * (Fintype.card H : ℝ) * (N : ℝ) := by
  classical
  intro N a D box
  have hkappa_le : kappa ({r₁, r₂} : Finset H) ≤ kappa D := by
    obtain ⟨ψ, hψ⟩ := finite_kappa_attained ({r₁, r₂} : Finset H)
    let t : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - ψ r₀
    let χ : ℤ × H →+ AddCircle (1 : ℝ) := {
      toFun := fun p => p.1 • t + ψ p.2
      map_zero' := by simp
      map_add' := fun p q => by simp [add_zsmul]; abel
    }
    have hχ_ge : charMinDist ({r₁, r₂} : Finset H) ψ ≤ charMinDist D χ := by
      apply le_charMinDist (by simp [D] : D.Nonempty)
      intro g hg
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · have hval : χ (1, r₀) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by simp [χ, t]
        rw [hval, circDistT_coe, circDist_half]
        exact charMinDist_le_half _ _
      · have hval : χ (0, r₁) = ψ r₁ := by simp [χ]
        rw [hval]; exact charMinDist_le (by simp)
      · have hval : χ (0, r₂) = ψ r₂ := by simp [χ]
        rw [hval]; exact charMinDist_le (by simp)
    rw [← hψ]
    exact le_trans hχ_ge (charMinDist_le_kappa D χ)
  have hslice : ∀ n : ℤ,
      ((Finset.univ.filter (fun y : H => (n, y) ∈ A)).card : ℝ) ≤
        kappa ({r₁, r₂} : Finset H) * (Fintype.card H : ℝ) := by
    intro n
    let An : Finset H := Finset.univ.filter (fun y : H => (n, y) ∈ A)
    have hAn_av : AvoidsFin ({r₁, r₂} : Finset H) An := by
      intro x hx y hy hdiff
      have hxA : (n, x) ∈ A := (Finset.mem_filter.mp hx).2
      have hyA : (n, y) ∈ A := (Finset.mem_filter.mp hy).2
      apply hA (n, x) hxA (n, y) hyA
      have hsub : (n, x) - (n, y) = (0, x - y) := by ext <;> simp
      rw [hsub]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
      rcases hdiff with h1 | h2
      · rw [h1]; simp
      · rw [h2]; simp
    have hle := finite_two_generator_le_kappa r₁ r₂ hr₁ hr₂ An hAn_av
    have hmpos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
    exact (div_le_iff₀ hmpos).mp hle
  have hsum_card : ((box.filter (· ∈ A)).card : ℝ) =
      ∑ n ∈ Finset.Ico a (a + (N : ℤ)), ((Finset.univ.filter (fun y : H => (n, y) ∈ A)).card : ℝ) := by
    have hnat : (box.filter (· ∈ A)).card =
        ∑ n ∈ Finset.Ico a (a + (N : ℤ)), (Finset.univ.filter (fun y : H => (n, y) ∈ A)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro n _; rw [Finset.card_filter]
    exact_mod_cast hnat
  rw [hsum_card]
  have hm_nn : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
  calc ∑ n ∈ Finset.Ico a (a + (N : ℤ)), ((Finset.univ.filter (fun y : H => (n, y) ∈ A)).card : ℝ)
      ≤ ∑ _n ∈ Finset.Ico a (a + (N : ℤ)), kappa ({r₁, r₂} : Finset H) * (Fintype.card H : ℝ) :=
        Finset.sum_le_sum (fun n _ => hslice n)
    _ = ((Finset.Ico a (a + (N : ℤ))).card : ℝ) * (kappa ({r₁, r₂} : Finset H) * (Fintype.card H : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) * (kappa ({r₁, r₂} : Finset H) * (Fintype.card H : ℝ)) := by
        rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    _ ≤ (N : ℝ) * (kappa D * (Fintype.card H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkappa_le hm_nn) (by positivity)
    _ = kappa D * (Fintype.card H : ℝ) * (N : ℝ) := by ring

end Subcase3c

end CompactAbelianHaralambis
