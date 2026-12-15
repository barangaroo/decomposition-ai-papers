import Basic
import BalancedSigns
import GridPotential

open scoped BigOperators

namespace CompactAbelianHaralambis

/-!
### Shared helpers for Rank-2 `ℤ × H` cocycles (`Fin 3 → ℤ` Lagrange splitting & character descent)
and Subcase 3a (`d₀, d₁, d₂ > 0`, surjective `⟨D⟩ = ℤ × H`).
-/

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- **Lagrange dual-lattice splitting on `ℤ³ →+ ℤ × H`:**
    Given any `Hhom : ker π →+ ℤ` with parity `Hhom v ≡ v₀ + v₁ + v₂ (mod 2)` and a section element
    `u` with `π u = (1, 0)`, constructs `α, w : Fin 3 → ℝ` (`w i = 1 + 2 * α i`) and `β : ℤ³ → ℤ`
    such that `v · α = β v` and `Hhom v = v · w` for all `v ∈ ker π`. -/
lemma lagrange_split_fin3 {H : Type*} [AddCommGroup H] [Fintype H]
    (π : (Fin 3 → ℤ) →+ ℤ × H)
    (u : Fin 3 → ℤ) (hu : π u = (1, 0))
    (Hhom : (Fin 3 → ℤ) → ℤ)
    (hH_add : ∀ v w : Fin 3 → ℤ, π v = 0 → π w = 0 → Hhom (v + w) = Hhom v + Hhom w)
    (hH_zsmul : ∀ (n : ℤ) (v : Fin 3 → ℤ), π v = 0 → Hhom (n • v) = n * Hhom v)
    (hH_par : ∀ v : Fin 3 → ℤ, π v = 0 → Hhom v % 2 = (v 0 + v 1 + v 2) % 2) :
    ∃ (α w : Fin 3 → ℝ) (β : (Fin 3 → ℤ) → ℤ),
      (∀ i, w i = 1 + 2 * α i) ∧
      (∀ v : Fin 3 → ℤ, π v = 0 →
        (v 0 : ℝ) * α 0 + (v 1 : ℝ) * α 1 + (v 2 : ℝ) * α 2 = (β v : ℝ) ∧
        (Hhom v : ℝ) = (v 0 : ℝ) * w 0 + (v 1 : ℝ) * w 1 + (v 2 : ℝ) * w 2) := by
  let m : ℕ := Fintype.card H
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  have hu1 : (π u).1 = 1 := congr_arg Prod.fst hu
  have hu2 : (π u).2 = 0 := congr_arg Prod.snd hu
  let β : (Fin 3 → ℤ) → ℤ := fun v => (Hhom v - (v 0 + v 1 + v 2)) / 2
  have h2β : ∀ v : Fin 3 → ℤ, π v = 0 → 2 * β v = Hhom v - (v 0 + v 1 + v 2) := by
    intro v hv; have := hH_par v hv; dsimp only [β]; omega
  let lag : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun x => (m : ℤ) • (x - (π x).1 • u)
  have hlag_ker : ∀ x : Fin 3 → ℤ, π (lag x) = 0 := by
    intro x; dsimp only [lag]
    rw [map_zsmul, map_sub, map_zsmul]
    ext
    · simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_zero, smul_eq_mul, hu1, mul_one, sub_self, mul_zero]
    · simp only [Prod.smul_snd, Prod.snd_sub, Prod.snd_zero, hu2, smul_zero, sub_zero,
        natCast_zsmul]
      dsimp only [m]
      exact card_nsmul_eq_zero (x := (π x).2)
  have hlag_add : ∀ x y : Fin 3 → ℤ, lag (x + y) = lag x + lag y := by
    intro x y; dsimp only [lag]; rw [map_add, Prod.fst_add, add_zsmul]; module
  have hlag_zsmul : ∀ (c : ℤ) (x : Fin 3 → ℤ), lag (c • x) = c • lag x := by
    intro c x; dsimp only [lag]; rw [map_zsmul, Prod.smul_fst, smul_eq_mul]; module
  let α : Fin 3 → ℝ := fun i => (β (lag (Pi.single i 1)) : ℝ) / (m : ℝ)
  let w : Fin 3 → ℝ := fun i => 1 + 2 * α i
  refine ⟨α, w, β, fun _ => rfl, ?_⟩
  intro v hv
  have hv1 : (π v).1 = 0 := congr_arg Prod.fst hv
  have hlag_v : lag v = (m : ℤ) • v := by dsimp only [lag]; rw [hv1, zero_zsmul, sub_zero]
  have hv_decomp : v = v 0 • (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
      v 1 • (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
      v 2 • (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) := by
    ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp
  have hlag_decomp : (m : ℤ) • v =
      v 0 • lag (Pi.single 0 1) + v 1 • lag (Pi.single 1 1) + v 2 • lag (Pi.single 2 1) := by
    calc (m : ℤ) • v = lag v := hlag_v.symm
      _ = lag (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1) := by rw [← hv_decomp]
      _ = v 0 • lag (Pi.single 0 1) + v 1 • lag (Pi.single 1 1) + v 2 • lag (Pi.single 2 1) := by
          rw [hlag_add, hlag_add, hlag_zsmul, hlag_zsmul, hlag_zsmul]
  have hk0 := hlag_ker (Pi.single 0 1)
  have hk1 := hlag_ker (Pi.single 1 1)
  have hk2 := hlag_ker (Pi.single 2 1)
  have hk01 : π (v 0 • lag (Pi.single 0 1) + v 1 • lag (Pi.single 1 1)) = 0 := by
    rw [map_add, map_zsmul π (v 0), map_zsmul π (v 1), hk0, hk1, smul_zero, smul_zero, add_zero]
  have hH_eq : (m : ℤ) * Hhom v =
      v 0 * Hhom (lag (Pi.single 0 1)) + v 1 * Hhom (lag (Pi.single 1 1)) +
      v 2 * Hhom (lag (Pi.single 2 1)) := by
    rw [← hH_zsmul (m : ℤ) v hv, hlag_decomp,
        hH_add _ _ hk01 (by rw [map_zsmul π (v 2), hk2, smul_zero]),
        hH_add _ _ (by rw [map_zsmul π (v 0), hk0, smul_zero]) (by rw [map_zsmul π (v 1), hk1, smul_zero]),
        hH_zsmul _ _ hk0, hH_zsmul _ _ hk1, hH_zsmul _ _ hk2]
  have hcoord_eq : (m : ℤ) * (v 0 + v 1 + v 2) =
      v 0 * ((lag (Pi.single 0 1)) 0 + (lag (Pi.single 0 1)) 1 + (lag (Pi.single 0 1)) 2) +
      v 1 * ((lag (Pi.single 1 1)) 0 + (lag (Pi.single 1 1)) 1 + (lag (Pi.single 1 1)) 2) +
      v 2 * ((lag (Pi.single 2 1)) 0 + (lag (Pi.single 2 1)) 1 + (lag (Pi.single 2 1)) 2) := by
    have c0 := congr_fun hlag_decomp 0
    have c1 := congr_fun hlag_decomp 1
    have c2 := congr_fun hlag_decomp 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at c0 c1 c2
    linarith
  have h2v := h2β v hv
  have h20 := h2β _ hk0
  have h21 := h2β _ hk1
  have h22 := h2β _ hk2
  have hβ_eq : (m : ℤ) * β v =
      v 0 * β (lag (Pi.single 0 1)) + v 1 * β (lag (Pi.single 1 1)) + v 2 * β (lag (Pi.single 2 1)) := by
    have : 2 * ((m : ℤ) * β v) =
        2 * (v 0 * β (lag (Pi.single 0 1)) + v 1 * β (lag (Pi.single 1 1)) + v 2 * β (lag (Pi.single 2 1))) := by
      linear_combination (m : ℤ) * h2v - v 0 * h20 - v 1 * h21 - v 2 * h22 + hH_eq - hcoord_eq
    omega
  have hβ_eqR : (m : ℝ) * (β v : ℝ) =
      (v 0 : ℝ) * (β (lag (Pi.single 0 1)) : ℝ) +
      (v 1 : ℝ) * (β (lag (Pi.single 1 1)) : ℝ) +
      (v 2 : ℝ) * (β (lag (Pi.single 2 1)) : ℝ) := by exact_mod_cast hβ_eq
  have hα_res : (v 0 : ℝ) * α 0 + (v 1 : ℝ) * α 1 + (v 2 : ℝ) * α 2 = (β v : ℝ) := by
    dsimp only [α]; field_simp [hm_posR.ne']; linarith
  refine ⟨hα_res, ?_⟩
  have h2vR : (2 : ℝ) * (β v : ℝ) = (Hhom v : ℝ) - ((v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ)) := by
    exact_mod_cast h2v
  dsimp only [w]; linarith

/-- **Character descent from `Λ^⊥` along a surjective `π : (Fin 3 → ℤ) →+ ℤ × H`.** -/
lemma char_from_theta_fin3 {H : Type*} [AddCommGroup H]
    (π : (Fin 3 → ℤ) →+ ℤ × H) (hsurj : Function.Surjective π)
    (θ : Fin 3 → ℝ) (β : (Fin 3 → ℤ) → ℤ)
    (hθ_ker : ∀ v : Fin 3 → ℤ, π v = 0 →
      (v 0 : ℝ) * θ 0 + (v 1 : ℝ) * θ 1 + (v 2 : ℝ) * θ 2 = -(β v : ℝ)) :
    ∃ χ : ℤ × H →+ AddCircle (1 : ℝ),
      ∀ i : Fin 3, χ (π (Pi.single i 1)) = (θ i : AddCircle (1 : ℝ)) := by
  let sec : ℤ × H → (Fin 3 → ℤ) := Function.surjInv hsurj
  have hsec : ∀ p : ℤ × H, π (sec p) = p := fun p => Function.surjInv_eq hsurj p
  have hχ_wd : ∀ p q : Fin 3 → ℤ, π p = π q →
      ((((p 0 : ℝ) * θ 0 + (p 1 : ℝ) * θ 1 + (p 2 : ℝ) * θ 2 : ℝ) : AddCircle (1 : ℝ)) =
       (((q 0 : ℝ) * θ 0 + (q 1 : ℝ) * θ 1 + (q 2 : ℝ) * θ 2 : ℝ) : AddCircle (1 : ℝ))) := by
    intro p q hpq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    have hker : π (q - p) = 0 := by rw [map_sub, hpq, sub_self]
    refine ⟨-β (q - p), ?_⟩
    have h := hθ_ker (q - p) hker
    simp only [Pi.sub_apply, Int.cast_sub] at h
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith
  let χ : ℤ × H →+ AddCircle (1 : ℝ) := {
    toFun := fun p =>
      ((((sec p 0 : ℝ) * θ 0 + (sec p 1 : ℝ) * θ 1 + (sec p 2 : ℝ) * θ 2 : ℝ) : AddCircle (1 : ℝ)))
    map_zero' := by
      have := hχ_wd (sec 0) 0 (by rw [hsec 0, map_zero])
      simpa using this
    map_add' := fun a b => by
      have := hχ_wd (sec (a + b)) (sec a + sec b) (by rw [hsec, map_add, hsec, hsec])
      rw [this]
      change (((((sec a 0 + sec b 0 : ℤ) : ℝ) * θ 0 + ((sec a 1 + sec b 1 : ℤ) : ℝ) * θ 1 +
                ((sec a 2 + sec b 2 : ℤ) : ℝ) * θ 2 : ℝ)) : AddCircle (1 : ℝ)) = _
      rw [← QuotientAddGroup.mk_add]
      congr 1; push_cast; ring
  }
  refine ⟨χ, fun i => ?_⟩
  have h := hχ_wd (sec (π (Pi.single i 1))) (Pi.single i 1) (hsec _)
  change (((((sec (π (Pi.single i 1)) 0 : ℝ) * θ 0 + (sec (π (Pi.single i 1)) 1 : ℝ) * θ 1 +
             (sec (π (Pi.single i 1)) 2 : ℝ) * θ 2 : ℝ)) : AddCircle (1 : ℝ))) = _
  rw [h]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

section SteppedTorus

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

private def cyclicPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (2, 0)
  | 2 => (0, 1)

def fin3Triple (d : Fin 3 → ℕ) (r : Fin 3 → H) : Finset (ℤ × H) :=
  {((d 0 : ℤ), r 0), ((d 1 : ℤ), r 1), ((d 2 : ℤ), r 2)}

omit [AddCommGroup H] [Fintype H] in
lemma mem_fin3Triple (d : Fin 3 → ℕ) (r : Fin 3 → H) (i : Fin 3) :
    ((d i : ℤ), r i) ∈ fin3Triple d r := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3Triple]

/-- Step 1.1: Finite balanced signs on the `[0, L) × H` stepped-torus complex. -/
private lemma steppedTorus_finite_signs
    (d : Fin 3 → ℕ) (_hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (A : Finset (ℤ × H)) (hA : AvoidsFin (fin3Triple d r) A) :
    let L : ℕ := d 0 + d 1 + d 2
    let ind : ℤ × H → ℤ := fun p => if p ∈ A then 1 else 0
    ∃ f : Fin 3 → ℤ → H → ℤ,
      (∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t < ((L - d i : ℕ) : ℤ) →
        |f i t y| = 1 - ind (t, y) - ind (t + (d i : ℤ), y + r i)) ∧
      (∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
        t + (d i : ℤ) + (d j : ℤ) < (L : ℤ) →
        f i t y + f j (t + (d i : ℤ)) (y + r i) =
        f j t y + f i (t + (d j : ℤ)) (y + r j)) := by
  classical
  intro L ind
  let E_fin : Finset (Fin 3 × ℕ × H) :=
    (Finset.univ : Finset (Fin 3)).biUnion (fun i =>
      (Finset.range (L - d i)).biUnion (fun t =>
        (Finset.univ : Finset H).image (fun y => (i, t, y))))
  have hmem_Efin : ∀ e : Fin 3 × ℕ × H, e ∈ E_fin ↔ e.2.1 < L - d e.1 := by
    intro ⟨i, t, y⟩
    simp only [E_fin, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨i', t', ht', y', rfl, rfl, rfl⟩; exact ht'
    · intro ht; exact ⟨i, t, ht, y, rfl, rfl, rfl⟩
  let u : Fin 3 × ℕ × H → Fin 3 × ℕ × H := fun ⟨i, t, y⟩ =>
    let j := (cyclicPair i).1
    let k := (cyclicPair i).2
    if t < d k then (k, t, y) else (j, t - d k, y - r k)
  let v : Fin 3 × ℕ × H → Fin 3 × ℕ × H := fun ⟨i, t, y⟩ =>
    let j := (cyclicPair i).1
    let k := (cyclicPair i).2
    if t < d j then (j, t, y) else (k, t - d j, y - r j)
  let isDef : Fin 3 × ℕ × H → Prop := fun ⟨i, t, y⟩ =>
    ((t : ℤ), y) ∉ A ∧ ((t : ℤ) + (d i : ℤ), y + r i) ∉ A
  let S : Finset (Fin 3 × ℕ × H) := E_fin.filter isDef
  have hdef_ind : ∀ (i : Fin 3) (t : ℕ) (y : H), t < L - d i →
      (if (i, t, y) ∈ S then (1 : ℤ) else 0) =
      1 - ind ((t : ℤ), y) - ind ((t : ℤ) + (d i : ℤ), y + r i) := by
    intro i t y ht
    have hnotboth : ¬ (((t : ℤ), y) ∈ A ∧ ((t : ℤ) + (d i : ℤ), y + r i) ∈ A) := by
      rintro ⟨h1, h2⟩
      apply hA ((t : ℤ) + (d i : ℤ), y + r i) h2 ((t : ℤ), y) h1
      have hsub : ((t : ℤ) + (d i : ℤ), y + r i) - ((t : ℤ), y) = ((d i : ℤ), r i) := by
        ext <;> simp
      rw [hsub]; exact mem_fin3Triple d r i
    have hE : (i, t, y) ∈ E_fin := (hmem_Efin _).mpr ht
    simp only [S, Finset.mem_filter, hE, true_and, isDef, ind]
    by_cases h1 : ((t : ℤ), y) ∈ A <;> by_cases h2 : ((t : ℤ) + (d i : ℤ), y + r i) ∈ A <;> simp_all
  -- Exact incidence sets for every face `(k, t, y)`.
  have hu_face : ∀ (k : Fin 3) (t : ℕ) (y : H),
      E_fin.filter (fun e => u e = (k, t, y)) =
      if t < d k then
        let i := (cyclicPair k).1
        let j := (cyclicPair k).2
        {(i, t, y), (j, t + d i, y + r i)}
      else ∅ := by
    intro k t y
    by_cases htk : t < d k
    · simp only [htk, ↓reduceIte]
      ext ⟨a, s, z⟩
      simp only [Finset.mem_filter, hmem_Efin, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl
      · dsimp only [u, cyclicPair]; split_ifs <;> simp
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [u, cyclicPair]; split_ifs <;> simp
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
      · dsimp only [u, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [u, cyclicPair]; split_ifs <;> simp
    · simp only [htk, ↓reduceIte]
      ext ⟨a, s, z⟩
      simp only [Finset.mem_filter, hmem_Efin, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl
      all_goals
        dsimp only [u, cyclicPair, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hv_face : ∀ (k : Fin 3) (t : ℕ) (y : H),
      E_fin.filter (fun e => v e = (k, t, y)) =
      if t < d k then
        let i := (cyclicPair k).1
        let j := (cyclicPair k).2
        {(i, t + d j, y + r j), (j, t, y)}
      else ∅ := by
    intro k t y
    by_cases htk : t < d k
    · simp only [htk, ↓reduceIte]
      ext ⟨a, s, z⟩
      simp only [Finset.mem_filter, hmem_Efin, Finset.mem_insert, Finset.mem_singleton]
      rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl
      · dsimp only [v, cyclicPair]; split_ifs <;> simp
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
      · dsimp only [v, cyclicPair]; split_ifs <;> simp
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, or_false, true_and, not_and]
          intro h1 _; omega
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, or_false]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, sub_eq_iff_eq_add.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by omega, by omega, sub_eq_iff_eq_add.mpr h2⟩⟩
      · dsimp only [v, cyclicPair, L]
        split_ifs with hlt
        · simp only [Prod.mk.injEq, true_and, Fin.reduceEq, false_and, false_or]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩
        · simp only [Prod.mk.injEq, Fin.reduceEq, false_and, and_false, false_iff, false_or, true_and, not_and]
          intro h1 _; omega
      · dsimp only [v, cyclicPair]; split_ifs <;> simp
    · simp only [htk, ↓reduceIte]
      ext ⟨a, s, z⟩
      simp only [Finset.mem_filter, hmem_Efin, Finset.notMem_empty, iff_false, not_and]
      intro hs
      rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl
      all_goals
        dsimp only [v, cyclicPair, L] at hs ⊢
        split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hpair_ne : ∀ (k : Fin 3) (s₁ s₂ : ℕ) (z₁ z₂ : H),
      ((cyclicPair k).1, s₁, z₁) ≠ ((cyclicPair k).2, s₂, z₂) := by
    intro k s₁ s₂ z₁ z₂ h
    have h1 := congr_arg Prod.fst h
    rcases fin3_cases k with rfl | rfl | rfl <;> simp [cyclicPair] at h1
  have heven : ∀ x : Fin 3 × ℕ × H,
      Even ((S.filter (fun e => u e = x)).card + (S.filter (fun e => v e = x)).card) := by
    rintro ⟨k, t, y⟩
    have hSu : S.filter (fun e => u e = (k, t, y)) =
        (E_fin.filter (fun e => u e = (k, t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    have hSv : S.filter (fun e => v e = (k, t, y)) =
        (E_fin.filter (fun e => v e = (k, t, y))).filter (· ∈ S) := by
      ext e; simp only [S, Finset.mem_filter]; tauto
    rw [hSu, hSv, hu_face k t y, hv_face k t y]
    by_cases htk : t < d k
    · simp only [htk, ↓reduceIte]
      set i := (cyclicPair k).1
      set j := (cyclicPair k).2
      have hL_eq : L = d i + d j + d k := by
        rcases fin3_cases k with rfl | rfl | rfl <;> dsimp [i, j, cyclicPair, L] <;> omega
      have hcu : (({(i, t, y), (j, t + d i, y + r i)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card =
          (if (i, t, y) ∈ S then 1 else 0) + (if (j, t + d i, y + r i) ∈ S then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_pair (hpair_ne k _ _ _ _)]
      have hcv : (({(i, t + d j, y + r j), (j, t, y)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card =
          (if (i, t + d j, y + r j) ∈ S then 1 else 0) + (if (j, t, y) ∈ S then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_pair (hpair_ne k _ _ _ _)]
      have hcuZ : ((({(i, t, y), (j, t + d i, y + r i)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card : ℤ) =
          (if (i, t, y) ∈ S then (1 : ℤ) else 0) + (if (j, t + d i, y + r i) ∈ S then 1 else 0) := by
        rw [hcu]; push_cast; split_ifs <;> simp
      have hcvZ : ((({(i, t + d j, y + r j), (j, t, y)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card : ℤ) =
          (if (i, t + d j, y + r j) ∈ S then (1 : ℤ) else 0) + (if (j, t, y) ∈ S then 1 else 0) := by
        rw [hcv]; push_cast; split_ifs <;> simp
      have hi1 : t < L - d i := by omega
      have hj1 : t + d i < L - d j := by omega
      have hi2 : t + d j < L - d i := by omega
      have hj2 : t < L - d j := by omega
      have htotZ : ((({(i, t, y), (j, t + d i, y + r i)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card +
                    (({(i, t + d j, y + r j), (j, t, y)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card : ℤ) =
          4 - 2 * (ind ((t : ℤ), y) + ind ((t : ℤ) + (d i : ℤ), y + r i) +
                   ind ((t : ℤ) + (d j : ℤ), y + r j) +
                   ind ((t : ℤ) + (d i : ℤ) + (d j : ℤ), y + r i + r j)) := by
        rw [hcuZ, hcvZ, hdef_ind i t y hi1, hdef_ind j (t + d i) (y + r i) hj1,
            hdef_ind i (t + d j) (y + r j) hi2, hdef_ind j t y hj2]
        have h1 : (((t + d i : ℕ) : ℤ) + (d j : ℤ), y + r i + r j) =
            ((t : ℤ) + (d i : ℤ) + (d j : ℤ), y + r i + r j) := by push_cast; rfl
        have h2 : (((t + d j : ℕ) : ℤ) + (d i : ℤ), y + r j + r i) =
            ((t : ℤ) + (d i : ℤ) + (d j : ℤ), y + r i + r j) := by
          ext; · push_cast; ring
          · exact add_right_comm y (r j) (r i)
        have h3 : (((t + d i : ℕ) : ℤ), y + r i) = ((t : ℤ) + (d i : ℤ), y + r i) := by
          push_cast; rfl
        have h4 : (((t + d j : ℕ) : ℤ), y + r j) = ((t : ℤ) + (d j : ℤ), y + r j) := by
          push_cast; rfl
        rw [h1, h2, h3, h4]; ring
      have hevZ : Even ((((({(i, t, y), (j, t + d i, y + r i)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card +
                         (({(i, t + d j, y + r j), (j, t, y)} : Finset (Fin 3 × ℕ × H)).filter (· ∈ S)).card : ℕ)) : ℤ) := by
        refine ⟨2 - (ind ((t : ℤ), y) + ind ((t : ℤ) + (d i : ℤ), y + r i) +
                     ind ((t : ℤ) + (d j : ℤ), y + r j) +
                     ind ((t : ℤ) + (d i : ℤ) + (d j : ℤ), y + r i + r j)), ?_⟩
        push_cast; omega
      obtain ⟨c, hc⟩ := hevZ
      exact ⟨c.toNat, by omega⟩
    · simp [htk]
  obtain ⟨σ, hσpm, hσbal⟩ := exists_balanced_signs_finset u v S heven
  let f : Fin 3 → ℤ → H → ℤ := fun i t y =>
    if 0 ≤ t then
      if (i, t.toNat, y) ∈ S then σ (i, t.toNat, y) else 0
    else 0
  refine ⟨f, ?_, ?_⟩
  · intro i t y ht0 htL
    have ht_nat : t.toNat < L - d i := by omega
    have hcast : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
    have hdef := hdef_ind i t.toNat y ht_nat
    rw [hcast] at hdef
    rw [← hdef]
    simp only [f, ht0, ↓reduceIte]
    by_cases hmem : (i, t.toNat, y) ∈ S
    · simp only [hmem, ↓reduceIte]
      rcases hσpm _ hmem with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [hmem]
  · intro i j t y hij ht0 hbound
    have hface_eq : ∀ (k : Fin 3),
        let a := (cyclicPair k).1
        let b := (cyclicPair k).2
        t.toNat < d k →
        f a t y + f b (t + (d a : ℤ)) (y + r a) =
        f b t y + f a (t + (d b : ℤ)) (y + r b) := by
      intro k a b htk
      have hbal := hσbal (k, t.toNat, y)
      have hSu : S.filter (fun e => u e = (k, t.toNat, y)) =
          (E_fin.filter (fun e => u e = (k, t.toNat, y))).filter (· ∈ S) := by
        ext e; simp only [S, Finset.mem_filter]; tauto
      have hSv : S.filter (fun e => v e = (k, t.toNat, y)) =
          (E_fin.filter (fun e => v e = (k, t.toNat, y))).filter (· ∈ S) := by
        ext e; simp only [S, Finset.mem_filter]; tauto
      rw [hSu, hSv, hu_face k t.toNat y, hv_face k t.toNat y] at hbal
      simp only [htk, ↓reduceIte, Finset.sum_filter] at hbal
      rw [Finset.sum_pair (hpair_ne k _ _ _ _), Finset.sum_pair (hpair_ne k _ _ _ _)] at hbal
      have hta : 0 ≤ t + (d a : ℤ) := by omega
      have htb : 0 ≤ t + (d b : ℤ) := by omega
      have hta_nat : (t + (d a : ℤ)).toNat = t.toNat + d a := by omega
      have htb_nat : (t + (d b : ℤ)).toNat = t.toNat + d b := by omega
      dsimp only [f]
      simp only [ht0, hta, htb, ↓reduceIte, hta_nat, htb_nat]
      dsimp only [a, b] at hbal ⊢
      omega
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hface_eq 2 (by dsimp [L] at hbound; omega)
    · have h := hface_eq 1 (by dsimp [L] at hbound; omega); dsimp [cyclicPair] at h; omega
    · have h := hface_eq 2 (by dsimp [L] at hbound; omega); dsimp [cyclicPair] at h; omega
    · exact absurd rfl hij
    · exact hface_eq 0 (by dsimp [L] at hbound; omega)
    · exact hface_eq 1 (by dsimp [L] at hbound; omega)
    · have h := hface_eq 0 (by dsimp [L] at hbound; omega); dsimp [cyclicPair] at h; omega
    · exact absurd rfl hij

omit [Fintype H] [DecidableEq H] in
/-- Step 1.2a: Pure algebraic upward extension from `[0, L) × H` to `t ≥ 0`. -/
private lemma steppedTorus_extend_up
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (ind : ℤ × H → ℤ)
    (f₀ : Fin 3 → ℤ → H → ℤ)
    (hpar₀ : ∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < (d 0 + d 1 + d 2 : ℤ) →
      f₀ i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2)
    (hsq₀ : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
      t + (d i : ℤ) + (d j : ℤ) < (d 0 + d 1 + d 2 : ℤ) →
      f₀ i t y + f₀ j (t + (d i : ℤ)) (y + r i) =
      f₀ j t y + f₀ i (t + (d j : ℤ)) (y + r j)) :
    ∃ f : Fin 3 → ℤ → H → ℤ,
      (∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < (d 0 + d 1 + d 2 : ℤ) →
        f i t y = f₀ i t y) ∧
      (∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t →
        f i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2) ∧
      (∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
        f i t y + f j (t + (d i : ℤ)) (y + r i) =
        f j t y + f i (t + (d j : ℤ)) (y + r j)) := by
  let L : ℤ := (d 0 + d 1 + d 2 : ℤ)
  let step : ℕ → (Fin 3 → ℤ → H → ℤ) → (Fin 3 → ℤ → H → ℤ) := fun k prev i t y =>
    let T : ℤ := L + (k : ℤ)
    if t + (d i : ℤ) = T then
      let ytop := y + r i
      let u0 := 1 + ind (T - (d 0 : ℤ), ytop - r 0) + ind (T, ytop)
      if i = 0 then u0
      else if i = 1 then
        u0 + prev 1 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1)
           - prev 0 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1)
      else
        u0 + prev 2 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2)
           - prev 0 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2)
    else prev i t y
  let F : ℕ → Fin 3 → ℤ → H → ℤ := fun k => Nat.rec f₀ step k
  have hF_succ : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H), F (k + 1) i t y = step k (F k) i t y :=
    fun _ _ _ _ => rfl
  have hF_stable : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H),
      t + (d i : ℤ) < L + (k : ℤ) → F (k + 1) i t y = F k i t y := by
    intro k i t y hlt; rw [hF_succ]; simp only [step, ne_of_lt hlt, ↓reduceIte]
  have hF_mono : ∀ (k₁ k₂ : ℕ) (i : Fin 3) (t : ℤ) (y : H),
      k₁ ≤ k₂ → t + (d i : ℤ) < L + (k₁ : ℤ) → F k₂ i t y = F k₁ i t y := by
    intro k₁ k₂ i t y hle hlt
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      have hm' : k₁ ≤ m := hm
      rw [hF_stable m i t y (by omega), ih]
  have hInv : ∀ k : ℕ,
      (∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < L + (k : ℤ) →
        F k i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2) ∧
      (∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
        t + (d i : ℤ) + (d j : ℤ) < L + (k : ℤ) →
        F k i t y + F k j (t + (d i : ℤ)) (y + r i) =
        F k j t y + F k i (t + (d j : ℤ)) (y + r j)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i t y ht0 hlt => hpar₀ i t y ht0 (by simpa [L] using hlt),
              fun i j t y hij ht0 hlt => hsq₀ i j t y hij ht0 (by simpa [L] using hlt)⟩
    | succ k ih =>
      rcases ih with ⟨ih_par, ih_sq⟩
      set T : ℤ := L + (k : ℤ)
      have hd0 : (0 : ℤ) < (d 0 : ℤ) := by exact_mod_cast hd 0
      have hd1 : (0 : ℤ) < (d 1 : ℤ) := by exact_mod_cast hd 1
      have hd2 : (0 : ℤ) < (d 2 : ℤ) := by exact_mod_cast hd 2
      have htop0 : ∀ ytop : H,
          F (k + 1) 0 (T - (d 0 : ℤ)) (ytop - r 0) =
            1 + ind (T - (d 0 : ℤ), ytop - r 0) + ind (T, ytop) := by
        intro ytop; rw [hF_succ]; simp only [step, T, sub_add_cancel, ↓reduceIte]
      have htop1 : ∀ ytop : H,
          F (k + 1) 1 (T - (d 1 : ℤ)) (ytop - r 1) =
            F (k + 1) 0 (T - (d 0 : ℤ)) (ytop - r 0) +
            F k 1 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1) -
            F k 0 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1) := by
        intro ytop; rw [htop0 ytop, hF_succ]
        simp only [step, T, sub_add_cancel, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have htop2 : ∀ ytop : H,
          F (k + 1) 2 (T - (d 2 : ℤ)) (ytop - r 2) =
            F (k + 1) 0 (T - (d 0 : ℤ)) (ytop - r 0) +
            F k 2 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2) -
            F k 0 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2) := by
        intro ytop; rw [htop0 ytop, hF_succ]
        simp only [step, T, sub_add_cancel, Fin.reduceEq, ↓reduceIte]
      have hsq_next : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
          t + (d i : ℤ) + (d j : ℤ) < L + ((k + 1 : ℕ) : ℤ) →
          F (k + 1) i t y + F (k + 1) j (t + (d i : ℤ)) (y + r i) =
          F (k + 1) j t y + F (k + 1) i (t + (d j : ℤ)) (y + r j) := by
        intro i j t y hij ht0 hlt
        have hdi : (0 : ℤ) < (d i : ℤ) := by exact_mod_cast hd i
        have hdj : (0 : ℤ) < (d j : ℤ) := by exact_mod_cast hd j
        by_cases hstrict : t + (d i : ℤ) + (d j : ℤ) < T
        · rw [hF_stable k i t y (by omega),
              hF_stable k j (t + (d i : ℤ)) (y + r i) (by omega),
              hF_stable k j t y (by omega),
              hF_stable k i (t + (d j : ℤ)) (y + r j) (by omega)]
          exact ih_sq i j t y hij ht0 hstrict
        · have heqT : t + (d i : ℤ) + (d j : ℤ) = T := by push_cast at hlt; omega
          set ytop : H := y + r i + r j
          rw [hF_stable k i t y (by omega), hF_stable k j t y (by omega)]
          have hti : t + (d i : ℤ) = T - (d j : ℤ) := by omega
          have htj : t + (d j : ℤ) = T - (d i : ℤ) := by omega
          have hyi : y + r i = ytop - r j := by simp [ytop]
          have hyj : y + r j = ytop - r i := by dsimp [ytop]; abel
          rw [hti, htj, hyi, hyj]
          have hyt : y = ytop - r i - r j := by dsimp [ytop]; abel
          have hts : t = T - (d i : ℤ) - (d j : ℤ) := by omega
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          · exact absurd rfl hij
          · rw [htop1 ytop, hts, hyt]; ring
          · rw [htop2 ytop, hts, hyt]; ring
          · rw [htop1 ytop, show t = T - (d 0 : ℤ) - (d 1 : ℤ) by omega,
                show y = ytop - r 0 - r 1 by dsimp [ytop]; abel]; ring
          · exact absurd rfl hij
          · rw [htop1 ytop, htop2 ytop]
            set t₀ : ℤ := T - L
            set y₀ : H := ytop - r 0 - r 1 - r 2
            have ht₀0 : 0 ≤ t₀ := by dsimp [t₀, T]; omega
            have hcube01 := ih_sq 0 1 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            have hcube02 := ih_sq 0 2 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            have hcube12 := ih_sq 1 2 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            rw [show t₀ + (d 0 : ℤ) = t by dsimp [t₀, L]; omega,
                show t₀ + (d 1 : ℤ) = T - (d 0 : ℤ) - (d 2 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 0 = y by dsimp [y₀, ytop]; abel,
                show y₀ + r 1 = ytop - r 0 - r 2 by dsimp [y₀]; abel] at hcube01
            rw [show t₀ + (d 0 : ℤ) = t by dsimp [t₀, L]; omega,
                show t₀ + (d 2 : ℤ) = T - (d 0 : ℤ) - (d 1 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 0 = y by dsimp [y₀, ytop]; abel,
                show y₀ + r 2 = ytop - r 0 - r 1 by dsimp [y₀]; abel] at hcube02
            rw [show t₀ + (d 1 : ℤ) = T - (d 0 : ℤ) - (d 2 : ℤ) by dsimp [t₀, L]; omega,
                show t₀ + (d 2 : ℤ) = T - (d 0 : ℤ) - (d 1 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 1 = ytop - r 0 - r 2 by dsimp [y₀]; abel,
                show y₀ + r 2 = ytop - r 0 - r 1 by dsimp [y₀]; abel] at hcube12
            linarith
          · rw [htop2 ytop, show t = T - (d 0 : ℤ) - (d 2 : ℤ) by omega,
                show y = ytop - r 0 - r 2 by dsimp [ytop]; abel]; ring
          · rw [htop1 ytop, htop2 ytop]
            set t₀ : ℤ := T - L
            set y₀ : H := ytop - r 0 - r 1 - r 2
            have ht₀0 : 0 ≤ t₀ := by dsimp [t₀, T]; omega
            have hcube01 := ih_sq 0 1 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            have hcube02 := ih_sq 0 2 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            have hcube12 := ih_sq 1 2 t₀ y₀ (by decide) ht₀0 (by dsimp [t₀, T, L]; omega)
            rw [show t₀ + (d 0 : ℤ) = t by dsimp [t₀, L]; omega,
                show t₀ + (d 1 : ℤ) = T - (d 0 : ℤ) - (d 2 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 0 = y by dsimp [y₀, ytop]; abel,
                show y₀ + r 1 = ytop - r 0 - r 2 by dsimp [y₀]; abel] at hcube01
            rw [show t₀ + (d 0 : ℤ) = t by dsimp [t₀, L]; omega,
                show t₀ + (d 2 : ℤ) = T - (d 0 : ℤ) - (d 1 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 0 = y by dsimp [y₀, ytop]; abel,
                show y₀ + r 2 = ytop - r 0 - r 1 by dsimp [y₀]; abel] at hcube02
            rw [show t₀ + (d 1 : ℤ) = T - (d 0 : ℤ) - (d 2 : ℤ) by dsimp [t₀, L]; omega,
                show t₀ + (d 2 : ℤ) = T - (d 0 : ℤ) - (d 1 : ℤ) by dsimp [t₀, L]; omega,
                show y₀ + r 1 = ytop - r 0 - r 2 by dsimp [y₀]; abel,
                show y₀ + r 2 = ytop - r 0 - r 1 by dsimp [y₀]; abel] at hcube12
            linarith
          · exact absurd rfl hij
      refine ⟨?_, hsq_next⟩
      intro i t y ht0 hlt
      by_cases hstrict : t + (d i : ℤ) < T
      · rw [hF_stable k i t y hstrict]; exact ih_par i t y ht0 hstrict
      · have heqT : t + (d i : ℤ) = T := by push_cast at hlt; omega
        set ytop : H := y + r i
        have ht_eq : t = T - (d i : ℤ) := by omega
        have hy_eq : y = ytop - r i := by simp [ytop]
        rw [ht_eq, hy_eq, sub_add_cancel]
        rcases fin3_cases i with rfl | rfl | rfl
        · rw [htop0 ytop]
        · rw [htop1 ytop, htop0 ytop]
          have hp0 := ih_par 0 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1) (by dsimp [T, L]; omega) (by omega)
          have hp1 := ih_par 1 (T - (d 0 : ℤ) - (d 1 : ℤ)) (ytop - r 0 - r 1) (by dsimp [T, L]; omega) (by omega)
          rw [show T - (d 0 : ℤ) - (d 1 : ℤ) + (d 0 : ℤ) = T - (d 1 : ℤ) by ring,
              show ytop - r 0 - r 1 + r 0 = ytop - r 1 by abel] at hp0
          rw [show T - (d 0 : ℤ) - (d 1 : ℤ) + (d 1 : ℤ) = T - (d 0 : ℤ) by ring,
              show ytop - r 0 - r 1 + r 1 = ytop - r 0 by abel] at hp1
          omega
        · rw [htop2 ytop, htop0 ytop]
          have hp0 := ih_par 0 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2) (by dsimp [T, L]; omega) (by omega)
          have hp2 := ih_par 2 (T - (d 0 : ℤ) - (d 2 : ℤ)) (ytop - r 0 - r 2) (by dsimp [T, L]; omega) (by omega)
          rw [show T - (d 0 : ℤ) - (d 2 : ℤ) + (d 0 : ℤ) = T - (d 2 : ℤ) by ring,
              show ytop - r 0 - r 2 + r 0 = ytop - r 2 by abel] at hp0
          rw [show T - (d 0 : ℤ) - (d 2 : ℤ) + (d 2 : ℤ) = T - (d 0 : ℤ) by ring,
              show ytop - r 0 - r 2 + r 2 = ytop - r 0 by abel] at hp2
          omega
  let f : Fin 3 → ℤ → H → ℤ := fun i t y => F (t + (d i : ℤ) - L + 1).toNat i t y
  have hf_eq : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H), t + (d i : ℤ) < L + (k : ℤ) → f i t y = F k i t y := by
    intro k i t y hlt; dsimp only [f]
    exact (hF_mono (t + (d i : ℤ) - L + 1).toNat k i t y (by omega) (by omega)).symm
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i t y _ hlt; exact hf_eq 0 i t y (by simpa [L] using hlt)
  · intro i t y ht0
    let k := (t + (d i : ℤ) - L + 1).toNat
    have hlt : t + (d i : ℤ) < L + (k : ℤ) := by omega
    rw [hf_eq k i t y hlt]; exact (hInv k).1 i t y ht0 hlt
  · intro i j t y hij ht0
    let k := (t + (d i : ℤ) + (d j : ℤ) - L + 1).toNat
    have hlt : t + (d i : ℤ) + (d j : ℤ) < L + (k : ℤ) := by omega
    have hdi : (0 : ℤ) < (d i : ℤ) := by exact_mod_cast hd i
    have hdj : (0 : ℤ) < (d j : ℤ) := by exact_mod_cast hd j
    rw [hf_eq k i t y (by omega), hf_eq k j (t + (d i : ℤ)) (y + r i) (by omega),
        hf_eq k j t y (by omega), hf_eq k i (t + (d j : ℤ)) (y + r j) (by omega)]
    exact (hInv k).2 i j t y hij ht0 hlt

omit [Fintype H] [DecidableEq H] in
/-- Step 1.2b: Pure algebraic downward extension from `t ≥ 0` to all `t : ℤ`. -/
private lemma steppedTorus_extend_down
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (ind : ℤ × H → ℤ)
    (f₀ : Fin 3 → ℤ → H → ℤ)
    (hpar₀ : ∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t →
      f₀ i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2)
    (hsq₀ : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → 0 ≤ t →
      f₀ i t y + f₀ j (t + (d i : ℤ)) (y + r i) =
      f₀ j t y + f₀ i (t + (d j : ℤ)) (y + r j)) :
    ∃ f : Fin 3 → ℤ → H → ℤ,
      (∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → f i t y = f₀ i t y) ∧
      (∀ (i : Fin 3) (t : ℤ) (y : H),
        f i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2) ∧
      (∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j →
        f i t y + f j (t + (d i : ℤ)) (y + r i) =
        f j t y + f i (t + (d j : ℤ)) (y + r j)) := by
  let step : ℕ → (Fin 3 → ℤ → H → ℤ) → (Fin 3 → ℤ → H → ℤ) := fun k prev i t y =>
    let T : ℤ := -((k + 1 : ℕ) : ℤ)
    if t = T then
      let v0 := 1 + ind (T, y) + ind (T + (d 0 : ℤ), y + r 0)
      if i = 0 then v0
      else if i = 1 then
        v0 + prev 1 (T + (d 0 : ℤ)) (y + r 0) - prev 0 (T + (d 1 : ℤ)) (y + r 1)
      else
        v0 + prev 2 (T + (d 0 : ℤ)) (y + r 0) - prev 0 (T + (d 2 : ℤ)) (y + r 2)
    else prev i t y
  let F : ℕ → Fin 3 → ℤ → H → ℤ := fun k => Nat.rec f₀ step k
  have hF_succ : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H), F (k + 1) i t y = step k (F k) i t y :=
    fun _ _ _ _ => rfl
  have hF_stable : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H), -(k : ℤ) ≤ t → F (k + 1) i t y = F k i t y := by
    intro k i t y hge; rw [hF_succ]
    have hne : t ≠ -((k + 1 : ℕ) : ℤ) := by omega
    simp only [step, hne, ↓reduceIte]
  have hF_mono : ∀ (k₁ k₂ : ℕ) (i : Fin 3) (t : ℤ) (y : H), k₁ ≤ k₂ → -(k₁ : ℤ) ≤ t → F k₂ i t y = F k₁ i t y := by
    intro k₁ k₂ i t y hle hge
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      have hm' : k₁ ≤ m := hm
      rw [hF_stable m i t y (by omega), ih]
  have hInv : ∀ k : ℕ,
      (∀ (i : Fin 3) (t : ℤ) (y : H), -(k : ℤ) ≤ t →
        F k i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2) ∧
      (∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → -(k : ℤ) ≤ t →
        F k i t y + F k j (t + (d i : ℤ)) (y + r i) =
        F k j t y + F k i (t + (d j : ℤ)) (y + r j)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i t y ht => hpar₀ i t y (by simpa using ht),
              fun i j t y hij ht => hsq₀ i j t y hij (by simpa using ht)⟩
    | succ k ih =>
      rcases ih with ⟨ih_par, ih_sq⟩
      set T : ℤ := -((k + 1 : ℕ) : ℤ)
      have hd0 : (0 : ℤ) < (d 0 : ℤ) := by exact_mod_cast hd 0
      have hd1 : (0 : ℤ) < (d 1 : ℤ) := by exact_mod_cast hd 1
      have hd2 : (0 : ℤ) < (d 2 : ℤ) := by exact_mod_cast hd 2
      have hbot0 : ∀ y : H, F (k + 1) 0 T y = 1 + ind (T, y) + ind (T + (d 0 : ℤ), y + r 0) := by
        intro y; rw [hF_succ]; simp only [step, T, ↓reduceIte]
      have hbot1 : ∀ y : H, F (k + 1) 1 T y =
          F (k + 1) 0 T y + F k 1 (T + (d 0 : ℤ)) (y + r 0) - F k 0 (T + (d 1 : ℤ)) (y + r 1) := by
        intro y; rw [hbot0 y, hF_succ]
        simp only [step, T, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have hbot2 : ∀ y : H, F (k + 1) 2 T y =
          F (k + 1) 0 T y + F k 2 (T + (d 0 : ℤ)) (y + r 0) - F k 0 (T + (d 2 : ℤ)) (y + r 2) := by
        intro y; rw [hbot0 y, hF_succ]
        simp only [step, T, Fin.reduceEq, ↓reduceIte]
      have hsq_next : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j → -((k + 1 : ℕ) : ℤ) ≤ t →
          F (k + 1) i t y + F (k + 1) j (t + (d i : ℤ)) (y + r i) =
          F (k + 1) j t y + F (k + 1) i (t + (d j : ℤ)) (y + r j) := by
        intro i j t y hij hge
        by_cases hstrict : -(k : ℤ) ≤ t
        · rw [hF_stable k i t y hstrict,
              hF_stable k j (t + (d i : ℤ)) (y + r i) (by omega),
              hF_stable k j t y hstrict,
              hF_stable k i (t + (d j : ℤ)) (y + r j) (by omega)]
          exact ih_sq i j t y hij hstrict
        · have htT : t = T := by omega
          subst htT
          rw [hF_stable k j (T + (d i : ℤ)) (y + r i) (by have := hd i; omega),
              hF_stable k i (T + (d j : ℤ)) (y + r j) (by have := hd j; omega)]
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          · exact absurd rfl hij
          · rw [hbot1 y]; ring
          · rw [hbot2 y]; ring
          · rw [hbot1 y]; ring
          · exact absurd rfl hij
          · rw [hbot1 y, hbot2 y]
            have h01 := ih_sq 0 1 (T + (d 2 : ℤ)) (y + r 2) (by decide) (by omega)
            have h02 := ih_sq 0 2 (T + (d 1 : ℤ)) (y + r 1) (by decide) (by omega)
            have h12 := ih_sq 1 2 (T + (d 0 : ℤ)) (y + r 0) (by decide) (by omega)
            rw [show T + (d 2 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 2 : ℤ) by ring,
                show T + (d 2 : ℤ) + (d 1 : ℤ) = T + (d 1 : ℤ) + (d 2 : ℤ) by ring,
                show y + r 2 + r 0 = y + r 0 + r 2 by abel,
                show y + r 2 + r 1 = y + r 1 + r 2 by abel] at h01
            rw [show T + (d 1 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 1 : ℤ) by ring,
                show y + r 1 + r 0 = y + r 0 + r 1 by abel] at h02
            linarith
          · rw [hbot2 y]; ring
          · rw [hbot1 y, hbot2 y]
            have h01 := ih_sq 0 1 (T + (d 2 : ℤ)) (y + r 2) (by decide) (by omega)
            have h02 := ih_sq 0 2 (T + (d 1 : ℤ)) (y + r 1) (by decide) (by omega)
            have h12 := ih_sq 1 2 (T + (d 0 : ℤ)) (y + r 0) (by decide) (by omega)
            rw [show T + (d 2 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 2 : ℤ) by ring,
                show T + (d 2 : ℤ) + (d 1 : ℤ) = T + (d 1 : ℤ) + (d 2 : ℤ) by ring,
                show y + r 2 + r 0 = y + r 0 + r 2 by abel,
                show y + r 2 + r 1 = y + r 1 + r 2 by abel] at h01
            rw [show T + (d 1 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 1 : ℤ) by ring,
                show y + r 1 + r 0 = y + r 0 + r 1 by abel] at h02
            linarith
          · exact absurd rfl hij
      refine ⟨?_, hsq_next⟩
      intro i t y hge
      by_cases hstrict : -(k : ℤ) ≤ t
      · rw [hF_stable k i t y hstrict]; exact ih_par i t y hstrict
      · have htT : t = T := by omega
        subst htT
        rcases fin3_cases i with rfl | rfl | rfl
        · rw [hbot0 y]
        · rw [hbot1 y, hbot0 y]
          have hp1 := ih_par 1 (T + (d 0 : ℤ)) (y + r 0) (by omega)
          have hp0 := ih_par 0 (T + (d 1 : ℤ)) (y + r 1) (by omega)
          rw [show T + (d 1 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 1 : ℤ) by ring,
              show y + r 1 + r 0 = y + r 0 + r 1 by abel] at hp0
          omega
        · rw [hbot2 y, hbot0 y]
          have hp2 := ih_par 2 (T + (d 0 : ℤ)) (y + r 0) (by omega)
          have hp0 := ih_par 0 (T + (d 2 : ℤ)) (y + r 2) (by omega)
          rw [show T + (d 2 : ℤ) + (d 0 : ℤ) = T + (d 0 : ℤ) + (d 2 : ℤ) by ring,
              show y + r 2 + r 0 = y + r 0 + r 2 by abel] at hp0
          omega
  let f : Fin 3 → ℤ → H → ℤ := fun i t y => F (-t).toNat i t y
  have hf_eq : ∀ (k : ℕ) (i : Fin 3) (t : ℤ) (y : H), -(k : ℤ) ≤ t → f i t y = F k i t y := by
    intro k i t y hge; dsimp only [f]
    exact (hF_mono (-t).toNat k i t y (by omega) (by omega)).symm
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i t y ht; exact hf_eq 0 i t y (by omega)
  · intro i t y
    let k := (-t).toNat
    have hge : -(k : ℤ) ≤ t := by omega
    rw [hf_eq k i t y hge]; exact (hInv k).1 i t y hge
  · intro i j t y hij
    let k := (-t).toNat
    have hge : -(k : ℤ) ≤ t := by omega
    have hdi : (0 : ℤ) < (d i : ℤ) := by exact_mod_cast hd i
    have hdj : (0 : ℤ) < (d j : ℤ) := by exact_mod_cast hd j
    rw [hf_eq k i t y hge, hf_eq k j (t + (d i : ℤ)) (y + r i) (by omega),
        hf_eq k j t y hge, hf_eq k i (t + (d j : ℤ)) (y + r j) (by omega)]
    exact (hInv k).2 i j t y hij hge

/-- Step 1.3: 3D coordinate-axis potential `Φ : (Fin 3 → ℤ) → ℤ`. -/
private def potential3D (d : Fin 3 → ℕ) (r : Fin 3 → H) (f : Fin 3 → ℤ → H → ℤ)
    (x : Fin 3 → ℤ) : ℤ :=
  intSum (fun s => f 0 (s * (d 0 : ℤ)) (s • r 0)) (x 0) +
  intSum (fun s => f 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1)) (x 1) +
  intSum (fun s => f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                       (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2)

omit [Fintype H] [DecidableEq H] in
private lemma potential3D_zero (d : Fin 3 → ℕ) (r : Fin 3 → H) (f : Fin 3 → ℤ → H → ℤ) :
    potential3D d r f 0 = 0 := by
  simp [potential3D]

omit [Fintype H] [DecidableEq H] in
private lemma potential3D_step (d : Fin 3 → ℕ) (r : Fin 3 → H) (f : Fin 3 → ℤ → H → ℤ)
    (hsq : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j →
      f i t y + f j (t + (d i : ℤ)) (y + r i) =
      f j t y + f i (t + (d j : ℤ)) (y + r j))
    (x : Fin 3 → ℤ) (i : Fin 3) :
    potential3D d r f (x + Pi.single i 1) - potential3D d r f x =
      f i (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ))
          (x 0 • r 0 + x 1 • r 1 + x 2 • r 2) := by
  rcases fin3_cases i with rfl | rfl | rfl
  · have hx0 : (x + (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 0 = x 0 + 1 := by simp
    have hx1 : (x + (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 1 = x 1 := by simp
    have hx2 : (x + (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 2 = x 2 := by simp
    unfold potential3D
    rw [hx0, hx1, hx2, intSum_add_one]
    have hdiff1 :
        intSum (fun s => f 1 ((x 0 + 1) * (d 0 : ℤ) + s * (d 1 : ℤ)) ((x 0 + 1) • r 0 + s • r 1)) (x 1) -
        intSum (fun s => f 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1)) (x 1) =
        f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ)) (x 0 • r 0 + x 1 • r 1) -
        f 0 (x 0 * (d 0 : ℤ)) (x 0 • r 0) := by
      rw [← intSum_sub]
      have hcongr : intSum (fun s =>
          f 1 ((x 0 + 1) * (d 0 : ℤ) + s * (d 1 : ℤ)) ((x 0 + 1) • r 0 + s • r 1) -
          f 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1)) (x 1) =
        intSum (fun s =>
          f 0 (x 0 * (d 0 : ℤ) + (s + 1) * (d 1 : ℤ)) (x 0 • r 0 + (s + 1) • r 1) -
          f 0 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1)) (x 1) := by
        apply intSum_congr; intro s
        have h := hsq 0 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1) (by decide)
        rw [show x 0 * (d 0 : ℤ) + s * (d 1 : ℤ) + (d 0 : ℤ) = (x 0 + 1) * (d 0 : ℤ) + s * (d 1 : ℤ) by ring,
            show x 0 * (d 0 : ℤ) + s * (d 1 : ℤ) + (d 1 : ℤ) = x 0 * (d 0 : ℤ) + (s + 1) * (d 1 : ℤ) by ring,
            show x 0 • r 0 + s • r 1 + r 0 = (x 0 + 1) • r 0 + s • r 1 by rw [add_zsmul, one_zsmul]; abel,
            show x 0 • r 0 + s • r 1 + r 1 = x 0 • r 0 + (s + 1) • r 1 by rw [add_zsmul, one_zsmul]; abel] at h
        omega
      rw [hcongr, intSum_telescope (fun s => f 0 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1))]
      simp
    have hdiff2 :
        intSum (fun s => f 2 ((x 0 + 1) * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                             ((x 0 + 1) • r 0 + x 1 • r 1 + s • r 2)) (x 2) -
        intSum (fun s => f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                             (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) =
        f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + x 2 • r 2) -
        f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ)) (x 0 • r 0 + x 1 • r 1) := by
      rw [← intSum_sub]
      have hcongr : intSum (fun s =>
          f 2 ((x 0 + 1) * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ)) ((x 0 + 1) • r 0 + x 1 • r 1 + s • r 2) -
          f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) =
        intSum (fun s =>
          f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + (s + 1) * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + (s + 1) • r 2) -
          f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) := by
        apply intSum_congr; intro s
        have h := hsq 0 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                          (x 0 • r 0 + x 1 • r 1 + s • r 2) (by decide)
        rw [show x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) + (d 0 : ℤ) =
              (x 0 + 1) * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) by ring,
            show x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) + (d 2 : ℤ) =
              x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + (s + 1) * (d 2 : ℤ) by ring,
            show x 0 • r 0 + x 1 • r 1 + s • r 2 + r 0 = (x 0 + 1) • r 0 + x 1 • r 1 + s • r 2 by
              rw [add_zsmul, one_zsmul]; abel,
            show x 0 • r 0 + x 1 • r 1 + s • r 2 + r 2 = x 0 • r 0 + x 1 • r 1 + (s + 1) • r 2 by
              rw [add_zsmul, one_zsmul]; abel] at h
        omega
      rw [hcongr, intSum_telescope (fun s => f 0 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                                                 (x 0 • r 0 + x 1 • r 1 + s • r 2))]
      simp
    linarith
  · have hx0 : (x + (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 0 = x 0 := by simp
    have hx1 : (x + (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 1 = x 1 + 1 := by simp
    have hx2 : (x + (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 2 = x 2 := by simp
    unfold potential3D
    rw [hx0, hx1, hx2, intSum_add_one]
    have hdiff2 :
        intSum (fun s => f 2 (x 0 * (d 0 : ℤ) + (x 1 + 1) * (d 1 : ℤ) + s * (d 2 : ℤ))
                             (x 0 • r 0 + (x 1 + 1) • r 1 + s • r 2)) (x 2) -
        intSum (fun s => f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                             (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) =
        f 1 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + x 2 • r 2) -
        f 1 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ)) (x 0 • r 0 + x 1 • r 1) := by
      rw [← intSum_sub]
      have hcongr : intSum (fun s =>
          f 2 (x 0 * (d 0 : ℤ) + (x 1 + 1) * (d 1 : ℤ) + s * (d 2 : ℤ)) (x 0 • r 0 + (x 1 + 1) • r 1 + s • r 2) -
          f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) =
        intSum (fun s =>
          f 1 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + (s + 1) * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + (s + 1) • r 2) -
          f 1 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ)) (x 0 • r 0 + x 1 • r 1 + s • r 2)) (x 2) := by
        apply intSum_congr; intro s
        have h := hsq 1 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                          (x 0 • r 0 + x 1 • r 1 + s • r 2) (by decide)
        rw [show x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) + (d 1 : ℤ) =
              x 0 * (d 0 : ℤ) + (x 1 + 1) * (d 1 : ℤ) + s * (d 2 : ℤ) by ring,
            show x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) + (d 2 : ℤ) =
              x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + (s + 1) * (d 2 : ℤ) by ring,
            show x 0 • r 0 + x 1 • r 1 + s • r 2 + r 1 = x 0 • r 0 + (x 1 + 1) • r 1 + s • r 2 by
              rw [add_zsmul, one_zsmul]; abel,
            show x 0 • r 0 + x 1 • r 1 + s • r 2 + r 2 = x 0 • r 0 + x 1 • r 1 + (s + 1) • r 2 by
              rw [add_zsmul, one_zsmul]; abel] at h
        omega
      rw [hcongr, intSum_telescope (fun s => f 1 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                                                 (x 0 • r 0 + x 1 • r 1 + s • r 2))]
      simp
    linarith
  · have hx0 : (x + (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 0 = x 0 := by simp
    have hx1 : (x + (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 1 = x 1 := by simp
    have hx2 : (x + (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) 2 = x 2 + 1 := by simp
    unfold potential3D
    rw [hx0, hx1, hx2, intSum_add_one]
    ring

omit [Fintype H] [DecidableEq H] in
private lemma potential3D_translate (d : Fin 3 → ℕ) (r : Fin 3 → H) (f : Fin 3 → ℤ → H → ℤ)
    (hsq : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j →
      f i t y + f j (t + (d i : ℤ)) (y + r i) =
      f j t y + f i (t + (d j : ℤ)) (y + r j))
    (v : Fin 3 → ℤ)
    (hv_h : v 0 * (d 0 : ℤ) + v 1 * (d 1 : ℤ) + v 2 * (d 2 : ℤ) = 0)
    (hv_r : v 0 • r 0 + v 1 • r 1 + v 2 • r 2 = 0)
    (x : Fin 3 → ℤ) :
    potential3D d r f (x + v) - potential3D d r f x = potential3D d r f v := by
  have hinv_step : ∀ (p : Fin 3 → ℤ) (i : Fin 3),
      potential3D d r f (p + Pi.single i 1 + v) - potential3D d r f (p + Pi.single i 1) =
      potential3D d r f (p + v) - potential3D d r f p := by
    intro p i
    have h1 := potential3D_step d r f hsq (p + v) i
    have h2 := potential3D_step d r f hsq p i
    rw [show p + v + Pi.single i (1 : ℤ) = p + Pi.single i 1 + v by abel] at h1
    have ht : (p + v) 0 * (d 0 : ℤ) + (p + v) 1 * (d 1 : ℤ) + (p + v) 2 * (d 2 : ℤ) =
        p 0 * (d 0 : ℤ) + p 1 * (d 1 : ℤ) + p 2 * (d 2 : ℤ) := by
      simp only [Pi.add_apply]; linarith
    have hy : (p + v) 0 • r 0 + (p + v) 1 • r 1 + (p + v) 2 • r 2 =
        p 0 • r 0 + p 1 • r 1 + p 2 • r 2 := by
      simp only [Pi.add_apply, add_zsmul]
      calc (p 0 • r 0 + v 0 • r 0) + (p 1 • r 1 + v 1 • r 1) + (p 2 • r 2 + v 2 • r 2)
          = (p 0 • r 0 + p 1 • r 1 + p 2 • r 2) + (v 0 • r 0 + v 1 • r 1 + v 2 • r 2) := by abel
        _ = p 0 • r 0 + p 1 • r 1 + p 2 • r 2 := by rw [hv_r, add_zero]
    rw [ht, hy] at h1
    linarith
  have hinv_axis : ∀ (p : Fin 3 → ℤ) (i : Fin 3) (c : ℤ),
      potential3D d r f (p + Pi.single i c + v) - potential3D d r f (p + Pi.single i c) =
      potential3D d r f (p + v) - potential3D d r f p := by
    intro p i c
    induction c using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : p + Pi.single i ((k : ℤ) + 1) = (p + Pi.single i (k : ℤ)) + Pi.single i 1 := by
        ext j; simp [Pi.single_apply]; split_ifs <;> ring
      rw [h1, hinv_step, ih]
    | pred k ih =>
      have h1 : p + Pi.single i (-(k : ℤ)) = (p + Pi.single i (-(k : ℤ) - 1)) + Pi.single i 1 := by
        ext j; simp [Pi.single_apply]; split_ifs <;> ring
      have h2 := hinv_step (p + Pi.single i (-(k : ℤ) - 1)) i
      rw [← h1] at h2; linarith
  have hx_eq : x = (0 : Fin 3 → ℤ) + Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) := by
    ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp
  rw [hx_eq, hinv_axis, hinv_axis, hinv_axis]
  simp [potential3D_zero]

omit [Fintype H] [DecidableEq H] in
private lemma potential3D_parity (d : Fin 3 → ℕ) (r : Fin 3 → H) (f : Fin 3 → ℤ → H → ℤ)
    (ind : ℤ × H → ℤ)
    (hpar : ∀ (i : Fin 3) (t : ℤ) (y : H),
      f i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2)
    (x : Fin 3 → ℤ) :
    potential3D d r f x % 2 =
      (x 0 + x 1 + x 2 + ind (0, 0) +
       ind (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ),
            x 0 • r 0 + x 1 • r 1 + x 2 • r 2)) % 2 := by
  unfold potential3D
  have h0 := intSum_parity
    (fun s => f 0 (s * (d 0 : ℤ)) (s • r 0))
    (fun s => ind (s * (d 0 : ℤ), s • r 0))
    (fun s => by
      have := hpar 0 (s * (d 0 : ℤ)) (s • r 0)
      rw [show s * (d 0 : ℤ) + (d 0 : ℤ) = (s + 1) * (d 0 : ℤ) by ring,
          show s • r 0 + r 0 = (s + 1) • r 0 by rw [add_zsmul, one_zsmul]] at this
      exact this) (x 0)
  have h1 := intSum_parity
    (fun s => f 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1))
    (fun s => ind (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ), x 0 • r 0 + s • r 1))
    (fun s => by
      have := hpar 1 (x 0 * (d 0 : ℤ) + s * (d 1 : ℤ)) (x 0 • r 0 + s • r 1)
      rw [show x 0 * (d 0 : ℤ) + s * (d 1 : ℤ) + (d 1 : ℤ) = x 0 * (d 0 : ℤ) + (s + 1) * (d 1 : ℤ) by ring,
          show x 0 • r 0 + s • r 1 + r 1 = x 0 • r 0 + (s + 1) • r 1 by rw [add_zsmul, one_zsmul]; abel] at this
      exact this) (x 1)
  have h2 := intSum_parity
    (fun s => f 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                  (x 0 • r 0 + x 1 • r 1 + s • r 2))
    (fun s => ind (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ),
                   x 0 • r 0 + x 1 • r 1 + s • r 2))
    (fun s => by
      have := hpar 2 (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ))
                     (x 0 • r 0 + x 1 • r 1 + s • r 2)
      rw [show x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + s * (d 2 : ℤ) + (d 2 : ℤ) =
            x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + (s + 1) * (d 2 : ℤ) by ring,
          show x 0 • r 0 + x 1 • r 1 + s • r 2 + r 2 =
            x 0 • r 0 + x 1 • r 1 + (s + 1) • r 2 by rw [add_zsmul, one_zsmul]; abel] at this
      exact this) (x 2)
  simp only [zero_mul, zero_zsmul, add_zero] at h0 h1 h2
  omega

/-- Step 1.4: Pair-cycle bijection-sum bound for a single pair `i ≠ j` in Subcase 3a. -/
private lemma steppedTorus_pair_bound
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (π : (Fin 3 → ℤ) →+ ℤ × H)
    (hπ : ∀ x, π x = (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ),
                      x 0 • r 0 + x 1 • r 1 + x 2 • r 2))
    (hsurj : Function.Surjective π)
    (A : Finset (ℤ × H))
    (hA_sub : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < ((d 0 + d 1 + d 2 : ℕ) : ℤ))
    (f : Fin 3 → ℤ → H → ℤ)
    (hf_abs : ∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < ((d 0 + d 1 + d 2 : ℕ) : ℤ) →
      |f i t y| = 1 - (if (t, y) ∈ A then (1 : ℤ) else 0) -
                      (if (t + (d i : ℤ), y + r i) ∈ A then (1 : ℤ) else 0))
    (hf_sq : ∀ (i j : Fin 3) (t : ℤ) (y : H), i ≠ j →
      f i t y + f j (t + (d i : ℤ)) (y + r i) =
      f j t y + f i (t + (d j : ℤ)) (y + r j))
    (w : Fin 3 → ℝ)
    (hw_eq : ∀ v : Fin 3 → ℤ, π v = 0 →
      (potential3D d r f v : ℝ) = (v 0 : ℝ) * w 0 + (v 1 : ℝ) * w 1 + (v 2 : ℝ) * w 2)
    (i j : Fin 3) (hij : i ≠ j) :
    let m : ℕ := Fintype.card H
    let Pij : ℕ := (A.filter (fun p => p.1 < ((d i + d j : ℕ) : ℤ))).card
    |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤
      ((d i + d j : ℕ) : ℝ) - 2 * ((Pij : ℝ) / (m : ℝ)) := by
  classical
  intro m Pij
  set L : ℕ := d 0 + d 1 + d 2
  set ind : ℤ × H → ℤ := fun p => if p ∈ A then 1 else 0
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  let Φ : (Fin 3 → ℤ) → ℤ := potential3D d r f
  have hΦ_trans : ∀ v : Fin 3 → ℤ, π v = 0 → ∀ x : Fin 3 → ℤ, Φ (x + v) - Φ x = Φ v := by
    intro v hv x
    have hv' := hπ v; rw [hv] at hv'
    exact potential3D_translate d r f hf_sq v (congr_arg Prod.fst hv').symm (congr_arg Prod.snd hv').symm x
  have hΦ_add : ∀ v w' : Fin 3 → ℤ, π v = 0 → π w' = 0 → Φ (v + w') = Φ v + Φ w' := by
    intro v w' _ hw'; have := hΦ_trans w' hw' v; omega
  have hπ_single : ∀ k : Fin 3, π (Pi.single k (1 : ℤ)) = ((d k : ℤ), r k) := by
    intro k; rw [hπ]; rcases fin3_cases k with rfl | rfl | rfl <;> simp
  let sec : ℤ × H → (Fin 3 → ℤ) := Function.surjInv hsurj
  have hsec : ∀ p : ℤ × H, π (sec p) = p := fun p => Function.surjInv_eq hsurj p
  let Dom := Fin (d i + d j) × H
  have hsum_hom : ∀ (T : Finset Dom) (v : Dom → (Fin 3 → ℤ)),
      (∀ q ∈ T, π (v q) = 0) → ∑ q ∈ T, Φ (v q) = Φ (∑ q ∈ T, v q) := by
    intro T v hv
    induction T using Finset.induction_on with
    | empty => simp [Φ, potential3D_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih (fun q hq => hv q (Finset.mem_insert_of_mem hq))]
      have hkerT : π (∑ q ∈ T, v q) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero (fun q hq => hv q (Finset.mem_insert_of_mem hq))
      exact (hΦ_add _ _ (hv a (Finset.mem_insert_self a T)) hkerT).symm
  let T_fun : Dom → Dom := fun ⟨t, y⟩ =>
    if h : t.1 < d j then (⟨t.1 + d i, by omega⟩, y + r i)
    else (⟨t.1 - d j, by omega⟩, y - r j)
  let T_inv : Dom → Dom := fun ⟨t, y⟩ =>
    if h : t.1 < d i then (⟨t.1 + d j, by omega⟩, y + r j)
    else (⟨t.1 - d i, by omega⟩, y - r i)
  have hT_left : Function.LeftInverse T_inv T_fun := by
    rintro ⟨⟨t, ht⟩, y⟩; dsimp only [T_fun, T_inv]
    by_cases h : t < d j
    · simp only [h, ↓reduceDIte, show ¬ (t + d i < d i) by omega]; ext <;> simp
    · simp only [h, ↓reduceDIte, show t - d j < d i by omega]; ext
      · dsimp only; omega
      · simp
  have hT_right : Function.RightInverse T_inv T_fun := by
    rintro ⟨⟨t, ht⟩, y⟩; dsimp only [T_fun, T_inv]
    by_cases h : t < d i
    · simp only [h, ↓reduceDIte, show ¬ (t + d j < d j) by omega]; ext <;> simp
    · simp only [h, ↓reduceDIte, show t - d i < d j by omega]; ext
      · dsimp only; omega
      · simp
  let T_eq : Dom ≃ Dom := ⟨T_fun, T_inv, hT_left, hT_right⟩
  let liftDom : Dom → ℤ × H := fun ⟨t, y⟩ => ((t.1 : ℤ), y)
  let stepE : Dom → (Fin 3 → ℤ) := fun ⟨t, _⟩ =>
    if t.1 < d j then Pi.single i (1 : ℤ) else -(Pi.single j (1 : ℤ))
  let edgeVal : Dom → ℤ := fun ⟨t, y⟩ =>
    if t.1 < d j then f i (t.1 : ℤ) y
    else -f j ((t.1 : ℤ) - (d j : ℤ)) (y - r j)
  have hedge_step : ∀ q : Dom, edgeVal q = Φ (sec (liftDom q) + stepE q) - Φ (sec (liftDom q)) := by
    rintro ⟨⟨t, ht⟩, y⟩; dsimp only [edgeVal, stepE, liftDom]
    by_cases h : t < d j
    · simp only [h, ↓reduceIte]
      have hs := potential3D_step d r f hf_sq (sec ((t : ℤ), y)) i
      have hp : (sec ((t : ℤ), y) 0 * (d 0 : ℤ) + sec ((t : ℤ), y) 1 * (d 1 : ℤ) + sec ((t : ℤ), y) 2 * (d 2 : ℤ),
                 sec ((t : ℤ), y) 0 • r 0 + sec ((t : ℤ), y) 1 • r 1 + sec ((t : ℤ), y) 2 • r 2) = ((t : ℤ), y) :=
        (hπ _).symm.trans (hsec _)
      have hp1 : sec ((t : ℤ), y) 0 * (d 0 : ℤ) + sec ((t : ℤ), y) 1 * (d 1 : ℤ) + sec ((t : ℤ), y) 2 * (d 2 : ℤ) = (t : ℤ) :=
        congr_arg Prod.fst hp
      have hp2 : sec ((t : ℤ), y) 0 • r 0 + sec ((t : ℤ), y) 1 • r 1 + sec ((t : ℤ), y) 2 • r 2 = y :=
        congr_arg Prod.snd hp
      rw [hp1, hp2] at hs
      exact hs.symm
    · simp only [h, ↓reduceIte]
      let xj : Fin 3 → ℤ := sec ((t : ℤ), y) - Pi.single j (1 : ℤ)
      have hs := potential3D_step d r f hf_sq xj j
      have hcancel : xj + Pi.single j (1 : ℤ) = sec ((t : ℤ), y) := sub_add_cancel _ _
      have hpi : π xj = ((t : ℤ) - (d j : ℤ), y - r j) := by
        dsimp only [xj]; rw [map_sub, hsec, hπ_single j]; rfl
      have hp : (xj 0 * (d 0 : ℤ) + xj 1 * (d 1 : ℤ) + xj 2 * (d 2 : ℤ),
                 xj 0 • r 0 + xj 1 • r 1 + xj 2 • r 2) = ((t : ℤ) - (d j : ℤ), y - r j) :=
        (hπ xj).symm.trans hpi
      have hp1 : xj 0 * (d 0 : ℤ) + xj 1 * (d 1 : ℤ) + xj 2 * (d 2 : ℤ) = (t : ℤ) - (d j : ℤ) :=
        congr_arg Prod.fst hp
      have hp2 : xj 0 • r 0 + xj 1 • r 1 + xj 2 • r 2 = y - r j :=
        congr_arg Prod.snd hp
      rw [hcancel, hp1, hp2] at hs
      rw [show sec ((t : ℤ), y) + -(Pi.single j (1 : ℤ)) = xj from (sub_eq_add_neg _ _).symm]
      change -f j ((t : ℤ) - (d j : ℤ)) (y - r j) = Φ xj - Φ (sec ((t : ℤ), y))
      dsimp only [Φ] at hs ⊢; omega
  let vDom : Dom → (Fin 3 → ℤ) := fun q => sec (liftDom q) + stepE q - sec (liftDom (T_eq q))
  have hvDom_ker : ∀ q : Dom, π (vDom q) = 0 := by
    rintro ⟨⟨t, ht⟩, y⟩
    dsimp only [vDom, liftDom, stepE]
    rw [map_sub, map_add, hsec, hsec]
    by_cases h : t < d j
    · have hTeq : T_eq (⟨t, ht⟩, y) = (⟨t + d i, by omega⟩, y + r i) := by
        change T_fun (⟨t, ht⟩, y) = _; simp [T_fun, h]
      simp only [h, ↓reduceIte, hTeq, hπ_single i]
      ext
      · change (t : ℤ) + (d i : ℤ) - ((t + d i : ℕ) : ℤ) = 0; push_cast; ring
      · change y + r i - (y + r i) = 0; abel
    · have hTeq : T_eq (⟨t, ht⟩, y) = (⟨t - d j, by omega⟩, y - r j) := by
        change T_fun (⟨t, ht⟩, y) = _; simp [T_fun, h]
      simp only [h, ↓reduceIte, hTeq, map_neg, hπ_single j]
      ext
      · change (t : ℤ) + -(d j : ℤ) - ((t - d j : ℕ) : ℤ) = 0
        rw [Nat.cast_sub (by omega)]; ring
      · change y + -r j - (y - r j) = 0; abel
  let v_pair : Fin 3 → ℤ := (m * d j : ℤ) • Pi.single i (1 : ℤ) - (m * d i : ℤ) • Pi.single j (1 : ℤ)
  have hsum_v : ∑ q : Dom, vDom q = v_pair := by
    have hsec_cancel : ∑ q : Dom, (sec (liftDom q) - sec (liftDom (T_eq q))) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp T_eq (fun q => sec (liftDom q)), sub_self]
    have hv_rew : ∑ q : Dom, vDom q =
        (∑ q : Dom, (sec (liftDom q) - sec (liftDom (T_eq q)))) + ∑ q : Dom, stepE q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _; dsimp only [vDom]; abel
    rw [hv_rew, hsec_cancel, zero_add, Fintype.sum_prod_type]
    have hconst : ∀ t : Fin (d i + d j), ∑ _y : H, stepE (t, _y) = (m : ℤ) • stepE (t, 0) := fun t => by
      simp [stepE, m]
    simp_rw [hconst, ← Finset.smul_sum]
    have hc1 : (Finset.univ.filter (fun t : Fin (d i + d j) => t.1 < d j)).card = d j := by
      have hinj : Set.InjOn (fun k : Fin (d j) => (⟨k.1, by omega⟩ : Fin (d i + d j)))
          ((Finset.univ : Finset (Fin (d j))) : Set (Fin (d j))) := by
        intro a _ b _ hab; dsimp only at hab
        exact Fin.ext (congr_arg (fun z : Fin (d i + d j) => z.1) hab)
      have heq : Finset.univ.filter (fun t : Fin (d i + d j) => t.1 < d j) =
          Finset.univ.image (fun k : Fin (d j) => (⟨k.1, by omega⟩ : Fin (d i + d j))) := by
        ext ⟨t, ht⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨t, h⟩, rfl⟩, fun ⟨k, hk⟩ => by
          have := congr_arg Fin.val hk; dsimp only at this; rw [← this]; exact k.2⟩
      rw [heq, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.filter (fun t : Fin (d i + d j) => ¬ t.1 < d j)).card = d i := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d i + d j))))
        (p := fun t => t.1 < d j)
      rw [hc1, Finset.card_univ, Fintype.card_fin] at htot; omega
    have hsplit : ∑ t : Fin (d i + d j), stepE (t, 0) =
        (d j : ℤ) • Pi.single i (1 : ℤ) - (d i : ℤ) • Pi.single j (1 : ℤ) := by
      dsimp only [stepE]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc1, hc2]
      ext l; simp [sub_eq_add_neg]
    rw [hsplit, smul_sub, smul_smul, smul_smul]
  have hsum_edge : ∑ q : Dom, edgeVal q = Φ v_pair := by
    have hdecomp : ∀ q : Dom, edgeVal q =
        (Φ (sec (liftDom (T_eq q))) - Φ (sec (liftDom q))) + Φ (vDom q) := by
      intro q; rw [hedge_step q]
      have htr := hΦ_trans (vDom q) (hvDom_ker q) (sec (liftDom (T_eq q)))
      rw [show sec (liftDom (T_eq q)) + vDom q = sec (liftDom q) + stepE q by dsimp [vDom]; abel] at htr
      omega
    have hcancel : ∑ q : Dom, (Φ (sec (liftDom (T_eq q))) - Φ (sec (liftDom q))) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp T_eq (fun q => Φ (sec (liftDom q))), sub_self]
    have hsh := hsum_hom Finset.univ vDom (fun q _ => hvDom_ker q)
    calc ∑ q : Dom, edgeVal q
        = ∑ q : Dom, ((Φ (sec (liftDom (T_eq q))) - Φ (sec (liftDom q))) + Φ (vDom q)) :=
          Finset.sum_congr rfl (fun q _ => hdecomp q)
      _ = (∑ q : Dom, (Φ (sec (liftDom (T_eq q))) - Φ (sec (liftDom q)))) + ∑ q : Dom, Φ (vDom q) :=
          Finset.sum_add_distrib
      _ = 0 + Φ (∑ q : Dom, vDom q) := by rw [hcancel, hsh]
      _ = Φ v_pair := by rw [zero_add, hsum_v]
  have hv_pair_ker : π v_pair = 0 := by
    rw [← hsum_v, map_sum]; exact Finset.sum_eq_zero (fun q _ => hvDom_ker q)
  have hΦ_pair_val : (Φ v_pair : ℝ) = (m : ℝ) * ((d j : ℝ) * w i - (d i : ℝ) * w j) := by
    rw [hw_eq v_pair hv_pair_ker]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · simp [v_pair]; ring
    · simp [v_pair]; ring
    · simp [v_pair]; ring
    · exact absurd rfl hij
    · simp [v_pair]; ring
    · simp [v_pair]; ring
    · simp [v_pair]; ring
    · exact absurd rfl hij
  have hedge_abs : ∀ q : Dom, |edgeVal q| = 1 - ind (liftDom q) - ind (liftDom (T_eq q)) := by
    rintro ⟨⟨t, ht⟩, y⟩
    have hL_ge : d i + d j < L := by
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        dsimp [L] <;> omega
    dsimp only [edgeVal, liftDom]
    by_cases h : t < d j
    · have hTeq : T_eq (⟨t, ht⟩, y) = (⟨t + d i, by omega⟩, y + r i) := by
        change T_fun (⟨t, ht⟩, y) = _; simp [T_fun, h]
      simp only [h, ↓reduceIte, hTeq]
      have hab := hf_abs i (t : ℤ) y (by omega) (by omega)
      have hc : (((t + d i : ℕ) : ℤ), y + r i) = ((t : ℤ) + (d i : ℤ), y + r i) := by push_cast; rfl
      rw [hc]; exact hab
    · have hTeq : T_eq (⟨t, ht⟩, y) = (⟨t - d j, by omega⟩, y - r j) := by
        change T_fun (⟨t, ht⟩, y) = _; simp [T_fun, h]
      simp only [h, ↓reduceIte, hTeq, abs_neg]
      have hab := hf_abs j ((t : ℤ) - (d j : ℤ)) (y - r j) (by omega) (by omega)
      have hc1 : ((t - d j : ℕ) : ℤ) = (t : ℤ) - (d j : ℤ) := Nat.cast_sub (by omega)
      have hc2 : (t : ℤ) - (d j : ℤ) + (d j : ℤ) = (t : ℤ) := by ring
      have hy2 : y - r j + r j = y := sub_add_cancel y (r j)
      change |f j ((t : ℤ) - (d j : ℤ)) (y - r j)| =
        1 - ind ((t : ℤ), y) - ind (((t - d j : ℕ) : ℤ), y - r j)
      rw [hc1, hab, hc2, hy2]; dsimp only [ind]; ring
  have hsum_ind_dom : ∑ q : Dom, ind (liftDom q) = (Pij : ℤ) := by
    have hcard_eq : (Finset.univ.filter (fun q : Dom => liftDom q ∈ A)).card = Pij := by
      apply Finset.card_bij (fun q _ => liftDom q)
      · rintro ⟨⟨t, ht⟩, y⟩ hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, by
          change (t : ℤ) < ((d i + d j : ℕ) : ℤ); exact_mod_cast ht⟩
      · rintro ⟨⟨t₁, _⟩, y₁⟩ _ ⟨⟨t₂, _⟩, y₂⟩ _ heq
        simp only [liftDom, Prod.mk.injEq] at heq
        ext; · exact_mod_cast heq.1
        · exact heq.2
      · rintro ⟨t, y⟩ hp
        have hpA := (Finset.mem_filter.mp hp).1
        have ht0 := (hA_sub (t, y) hpA).1
        have htlt := (Finset.mem_filter.mp hp).2
        refine ⟨(⟨t.toNat, by omega⟩, y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftDom, Int.toNat_of_nonneg ht0]
          exact hpA
        · simp only [liftDom, Int.toNat_of_nonneg ht0]
    have hsum_b : ∑ q : Dom, ind (liftDom q) = ((Finset.univ.filter (fun q : Dom => liftDom q ∈ A)).card : ℤ) := by
      simp [ind]
    rw [hsum_b, hcard_eq]
  have hsum_abs : ∑ q : Dom, |edgeVal q| = (m * (d i + d j) : ℤ) - 2 * (Pij : ℤ) := by
    simp_rw [hedge_abs, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp T_eq (fun q => ind (liftDom q)), hsum_ind_dom,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hbdZ : |Φ v_pair| ≤ (m * (d i + d j) : ℤ) - 2 * (Pij : ℤ) := by
    rw [← hsum_edge, ← hsum_abs]; exact Finset.abs_sum_le_sum_abs _ _
  have hbdR : |(m : ℝ) * ((d j : ℝ) * w i - (d i : ℝ) * w j)| ≤
      (m : ℝ) * ((d i + d j : ℕ) : ℝ) - 2 * (Pij : ℝ) := by
    rw [← hΦ_pair_val]
    have h1 : (|Φ v_pair| : ℝ) ≤ (((m * (d i + d j) : ℕ) : ℤ) - 2 * (Pij : ℤ) : ℤ) := by
      exact_mod_cast hbdZ
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul] using h1
  rw [abs_mul, abs_of_pos hm_posR] at hbdR
  have hmul : |(d j : ℝ) * w i - (d i : ℝ) * w j| * (m : ℝ) ≤
      (m : ℝ) * ((d i + d j : ℕ) : ℝ) - 2 * (Pij : ℝ) := by linarith
  have hdiv := (le_div_iff₀ hm_posR).mpr hmul
  have hrhs : ((m : ℝ) * ((d i + d j : ℕ) : ℝ) - 2 * (Pij : ℝ)) / (m : ℝ) =
      ((d i + d j : ℕ) : ℝ) - 2 * ((Pij : ℝ) / (m : ℝ)) := by field_simp [hm_posR.ne']
  rw [hrhs] at hdiv; exact hdiv

/-- Step 1.5 (Local inequality for Subcase 3a):
    For any `D`-avoiding `A ⊆ [0, L) × H`, `min_{i < j} P_{ij} / (m * (d i + d j)) ≤ κ(D)`. -/
theorem steppedTorus_local_bound
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (hsurj : Function.Surjective
      (fun x : Fin 3 → ℤ =>
        (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ),
         x 0 • r 0 + x 1 • r 1 + x 2 • r 2)))
    (A : Finset (ℤ × H)) (hA : AvoidsFin (fin3Triple d r) A)
    (hA_sub : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < ((d 0 + d 1 + d 2 : ℕ) : ℤ)) :
    let m : ℕ := Fintype.card H
    let P : Fin 3 → Fin 3 → ℕ := fun i j =>
      (A.filter (fun p => p.1 < ((d i + d j : ℕ) : ℤ))).card
    min ((P 0 1 : ℝ) / ((m * (d 0 + d 1) : ℕ) : ℝ))
      (min ((P 0 2 : ℝ) / ((m * (d 0 + d 2) : ℕ) : ℝ))
           ((P 1 2 : ℝ) / ((m * (d 1 + d 2) : ℕ) : ℝ))) ≤
      kappa (fin3Triple d r) := by
  classical
  intro m P
  set L : ℕ := d 0 + d 1 + d 2
  set ind : ℤ × H → ℤ := fun p => if p ∈ A then 1 else 0
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  -- Step 1: finite signs + upward & downward algebraic extension.
  obtain ⟨f_fin, hfin_abs, hfin_sq⟩ := steppedTorus_finite_signs d hd r A hA
  have hfin_par : ∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < (d 0 + d 1 + d 2 : ℤ) →
      f_fin i t y % 2 = (1 + ind (t, y) + ind (t + (d i : ℤ), y + r i)) % 2 := by
    intro i t y ht0 hlt
    have hle : d i ≤ L := by rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [L] <;> omega
    have hab := hfin_abs i t y ht0 (by rw [Nat.cast_sub hle]; dsimp [L]; omega)
    have hpar_abs : f_fin i t y % 2 = |f_fin i t y| % 2 := by
      rcases le_or_gt 0 (f_fin i t y) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; omega
    rw [hpar_abs, hab]; dsimp only [ind]; omega
  obtain ⟨f_up, hup_eq, hup_par, hup_sq⟩ :=
    steppedTorus_extend_up d hd r ind f_fin hfin_par (fun i j t y hij ht0 hlt =>
      hfin_sq i j t y hij ht0 (by dsimp [L]; omega))
  obtain ⟨f, hf_eq, hf_par, hf_sq⟩ :=
    steppedTorus_extend_down d hd r ind f_up hup_par hup_sq
  have hf_abs : ∀ (i : Fin 3) (t : ℤ) (y : H), 0 ≤ t → t + (d i : ℤ) < (L : ℤ) →
      |f i t y| = 1 - ind (t, y) - ind (t + (d i : ℤ), y + r i) := by
    intro i t y ht0 hlt
    have hle : d i ≤ L := by rcases fin3_cases i with rfl | rfl | rfl <;> dsimp [L] <;> omega
    rw [hf_eq i t y ht0, hup_eq i t y ht0 (by dsimp [L] at hlt; omega)]
    exact hfin_abs i t y ht0 (by rw [Nat.cast_sub hle]; omega)
  -- Step 2: `π`, `Φ`, and Lagrange splitting via `lagrange_split_fin3`.
  let π : (Fin 3 → ℤ) →+ ℤ × H := {
    toFun := fun x =>
      (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ),
       x 0 • r 0 + x 1 • r 1 + x 2 • r 2)
    map_zero' := by simp
    map_add' := fun x y => by
      ext
      · simp only [Pi.add_apply, Prod.fst_add]; ring
      · simp only [Pi.add_apply, Prod.snd_add, add_zsmul]; abel
  }
  let Φ : (Fin 3 → ℤ) → ℤ := potential3D d r f
  have hΦ_trans : ∀ v : Fin 3 → ℤ, π v = 0 → ∀ x : Fin 3 → ℤ, Φ (x + v) - Φ x = Φ v := fun v hv x =>
    potential3D_translate d r f hf_sq v (congr_arg Prod.fst hv) (congr_arg Prod.snd hv) x
  have hΦ_add : ∀ v w' : Fin 3 → ℤ, π v = 0 → π w' = 0 → Φ (v + w') = Φ v + Φ w' := by
    intro v w' _ hw'; have := hΦ_trans w' hw' v; omega
  have hΦ_zsmul : ∀ (n : ℤ) (v : Fin 3 → ℤ), π v = 0 → Φ (n • v) = n * Φ v := by
    intro n v hv
    have hneg : ∀ w' : Fin 3 → ℤ, π w' = 0 → Φ (-w') = -Φ w' := by
      intro w' hw'
      have h0 := hΦ_add (-w') w' (by rw [map_neg, hw', neg_zero]) hw'
      rw [neg_add_cancel, show Φ 0 = 0 from potential3D_zero d r f] at h0; omega
    induction n using Int.induction_on with
    | zero => simp [Φ, potential3D_zero]
    | succ k ih =>
      have hk : π ((k : ℤ) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      rw [add_zsmul, one_zsmul, hΦ_add _ _ hk hv, ih]; ring
    | pred k ih =>
      have hk : π ((-(k : ℤ)) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      have hmv : π (-v) = 0 := by rw [map_neg, hv, neg_zero]
      have h1 : (-(k : ℤ) - 1) • v = (-(k : ℤ)) • v + (-v) := by rw [sub_zsmul, one_zsmul]
      rw [h1, hΦ_add _ _ hk hmv, ih, hneg v hv]; ring
  have hΦ_par : ∀ v : Fin 3 → ℤ, π v = 0 → Φ v % 2 = (v 0 + v 1 + v 2) % 2 := by
    intro v hv
    have h := potential3D_parity d r f ind hf_par v
    change Φ v % 2 = (v 0 + v 1 + v 2 + ind (0, 0) + ind ((π v).1, (π v).2)) % 2 at h
    rw [congr_arg Prod.fst hv, congr_arg Prod.snd hv] at h
    simp only [Prod.fst_zero, Prod.snd_zero] at h
    omega
  obtain ⟨u, hu⟩ := hsurj (1, 0)
  obtain ⟨α, w, β, hw_def, hlag_eq⟩ := lagrange_split_fin3 π u hu Φ hΦ_add hΦ_zsmul hΦ_par
  -- Step 3: Three pair bounds + 1D Helly -> character `χ`.
  have hpair_bound : ∀ (i j : Fin 3), i ≠ j →
      |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤ ((d i + d j : ℕ) : ℝ) - 2 * ((P i j : ℝ) / (m : ℝ)) :=
    fun i j hij => steppedTorus_pair_bound d hd r π (fun _ => rfl) hsurj A hA_sub f hf_abs hf_sq w
      (fun v hv => (hlag_eq v hv).2) i j hij
  set δ : ℝ :=
    min ((P 0 1 : ℝ) / ((m * (d 0 + d 1) : ℕ) : ℝ))
      (min ((P 0 2 : ℝ) / ((m * (d 0 + d 2) : ℕ) : ℝ))
           ((P 1 2 : ℝ) / ((m * (d 1 + d 2) : ℕ) : ℝ)))
  set E : ℝ := 1 - 2 * δ
  have hδ_nonneg : 0 ≤ δ := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hpair_E : ∀ (i j : Fin 3), |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤ ((d i : ℝ) + (d j : ℝ)) * E := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hP01_le : (P 0 1 : ℝ) / ((m * (d 0 + d 1) : ℕ) : ℝ) ≤ 1 / 2 := by
        have h0 := hpair_bound 0 1 (by decide)
        have hnn : 0 ≤ |(d 1 : ℝ) * w 0 - (d 0 : ℝ) * w 1| := abs_nonneg _
        have hpos : (0 : ℝ) < ((d 0 + d 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left (hd 0) (d 1)
        have hmul : (P 0 1 : ℝ) / ((m * (d 0 + d 1) : ℕ) : ℝ) =
            ((P 0 1 : ℝ) / (m : ℝ)) / ((d 0 + d 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm_posR.ne', hpos.ne']
        rw [hmul, div_le_iff₀ hpos]; linarith
      have hEnn : 0 ≤ E := by
        have hδle : δ ≤ 1 / 2 := le_trans (min_le_left _ _) hP01_le
        dsimp only [E]; linarith
      simp only [sub_self, abs_zero]; positivity
    · have hbd := hpair_bound i j hij
      have hP_symm : ∀ a b : Fin 3, P a b = P b a := fun a b => by
        dsimp only [P]; congr 1; ext p; simp [add_comm]
      have hP_ge : δ ≤ (P i j : ℝ) / ((m * (d i + d j) : ℕ) : ℝ) := by
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [hP_symm 1 0, add_comm (d 1) (d 0)]; exact min_le_left _ _
        · exact absurd rfl hij
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
        · rw [hP_symm 2 0, add_comm (d 2) (d 0)]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [hP_symm 2 1, add_comm (d 2) (d 1)]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        · exact absurd rfl hij
      have hpos : (0 : ℝ) < ((d i + d j : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left (hd i) (d j)
      have hmul : (P i j : ℝ) / ((m * (d i + d j) : ℕ) : ℝ) =
          ((P i j : ℝ) / (m : ℝ)) / ((d i + d j : ℕ) : ℝ) := by
        push_cast; field_simp [hm_posR.ne', hpos.ne']
      rw [hmul, le_div_iff₀ hpos] at hP_ge
      have hcast : ((d i + d j : ℕ) : ℝ) = (d i : ℝ) + (d j : ℝ) := by push_cast; rfl
      rw [hcast] at hbd hP_ge; dsimp only [E]; linarith
  let x : ℝ := max ((w 0 - E) / (d 0 : ℝ)) (max ((w 1 - E) / (d 1 : ℝ)) ((w 2 - E) / (d 2 : ℝ)))
  have hx_ge : ∀ i : Fin 3, (w i - E) / (d i : ℝ) ≤ x := by
    intro i; rcases fin3_cases i with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hx_le : ∀ j : Fin 3, x ≤ (w j + E) / (d j : ℝ) := by
    intro j
    have hpair_int : ∀ i : Fin 3, (w i - E) / (d i : ℝ) ≤ (w j + E) / (d j : ℝ) := by
      intro i
      have hdi : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hd i
      have hdj : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast hd j
      rw [div_le_div_iff₀ hdi hdj]
      have h := (abs_le.mp (hpair_E i j)).2
      linarith
    exact max_le (hpair_int 0) (max_le (hpair_int 1) (hpair_int 2))
  have hx_bound : ∀ i : Fin 3, |x * (d i : ℝ) - w i| ≤ E := by
    intro i
    have hdi : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hd i
    have h1 := (div_le_iff₀ hdi).mp (hx_ge i)
    have h2 := (le_div_iff₀ hdi).mp (hx_le i)
    rw [abs_le]; constructor <;> linarith
  let θ : Fin 3 → ℝ := fun i => (x / 2) * (d i : ℝ) - α i
  have hθ_ker : ∀ v : Fin 3 → ℤ, π v = 0 →
      (v 0 : ℝ) * θ 0 + (v 1 : ℝ) * θ 1 + (v 2 : ℝ) * θ 2 = -(β v : ℝ) := by
    intro v hv
    have hv1 : (v 0 : ℝ) * (d 0 : ℝ) + (v 1 : ℝ) * (d 1 : ℝ) + (v 2 : ℝ) * (d 2 : ℝ) = 0 := by
      have : (π v).1 = 0 := congr_arg Prod.fst hv
      exact_mod_cast this
    have hα := (hlag_eq v hv).1
    dsimp only [θ]; linear_combination (x / 2) * hv1 - hα
  obtain ⟨χ, hχ⟩ := char_from_theta_fin3 π hsurj θ β hθ_ker
  refine le_trans ?_ (charMinDist_le_kappa (fin3Triple d r) χ)
  apply le_charMinDist (by simp [fin3Triple] : (fin3Triple d r).Nonempty)
  intro g hg
  have hgi : ∃ i : Fin 3, g = ((d i : ℤ), r i) := by
    simp only [fin3Triple, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i, rfl⟩ := hgi
  have hπi : π (Pi.single i (1 : ℤ)) = ((d i : ℤ), r i) := by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [π]
  rw [← hπi, hχ i, circDistT_coe]
  apply circDist_ge_of_abs_sub_half_le hδ_nonneg
  have heq : θ i - 1 / 2 = (x * (d i : ℝ) - w i) / 2 := by
    rw [hw_def i]; dsimp only [θ]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbi := hx_bound i; dsimp only [E] at hbi; linarith

/-- Step 2 (Greedy 1D block tiling for Subcase 3a):
    Every `D`-avoiding set `A : Set (ℤ × H)` satisfies, on every window `[a, a + N) × H`,
    `|A ∩ ([a, a + N) × H)| ≤ κ(D) * |H| * N + |H| * (d₀ + d₁ + d₂)`. -/
theorem steppedTorus_window_bound
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (r : Fin 3 → H)
    (hsurj : Function.Surjective
      (fun x : Fin 3 → ℤ =>
        (x 0 * (d 0 : ℤ) + x 1 * (d 1 : ℤ) + x 2 * (d 2 : ℤ),
         x 0 • r 0 + x 1 • r 1 + x 2 • r 2)))
    (A : Set (ℤ × H)) [DecidablePred (· ∈ A)] (hA : Avoids (fin3Triple d r) A) :
    ∀ (N : ℕ) (a : ℤ),
      let box : Finset (ℤ × H) := (Finset.Ico a (a + (N : ℤ))) ×ˢ Finset.univ
      ((box.filter (· ∈ A)).card : ℝ) ≤
        kappa (fin3Triple d r) * (Fintype.card H : ℝ) * (N : ℝ) +
        (Fintype.card H : ℝ) * ((d 0 + d 1 + d 2 : ℕ) : ℝ) := by
  classical
  set L : ℕ := d 0 + d 1 + d 2
  set m : ℕ := Fintype.card H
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
      have hkn : 0 ≤ kappa (fin3Triple d r) * (m : ℝ) * (N : ℝ) := by
        have := kappa_nonneg (fin3Triple d r); positivity
      nlinarith
    · push Not at hNL
      let boxL : Finset (ℤ × H) := (Finset.Ico (0 : ℤ) (L : ℤ)) ×ˢ Finset.univ
      let AL : Finset (ℤ × H) := boxL.filter (fun p => (p.1 + a, p.2) ∈ A)
      have hAL_av : AvoidsFin (fin3Triple d r) AL := by
        intro p hp q hq hdiff
        have hpA : (p.1 + a, p.2) ∈ A := (Finset.mem_filter.mp hp).2
        have hqA : (q.1 + a, q.2) ∈ A := (Finset.mem_filter.mp hq).2
        have hsub : (p.1 + a, p.2) - (q.1 + a, q.2) = p - q := by ext <;> simp
        exact hA _ hpA _ hqA (hsub.symm ▸ hdiff)
      have hAL_sub : ∀ p ∈ AL, 0 ≤ p.1 ∧ p.1 < (L : ℤ) := fun p hp =>
        Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hloc := steppedTorus_local_bound d hd r hsurj AL hAL_av hAL_sub
      have hex_step : ∃ stepLen : ℕ, 0 < stepLen ∧ stepLen < L ∧
          ((AL.filter (fun p => p.1 < (stepLen : ℤ))).card : ℝ) ≤
            kappa (fin3Triple d r) * (m : ℝ) * (stepLen : ℝ) := by
        have hcase : ∀ (i j : Fin 3), i ≠ j →
            (((AL.filter (fun p => p.1 < ((d i + d j : ℕ) : ℤ))).card : ℝ) / ((m * (d i + d j) : ℕ) : ℝ) ≤
              kappa (fin3Triple d r)) →
            ∃ stepLen : ℕ, 0 < stepLen ∧ stepLen < L ∧
              ((AL.filter (fun p => p.1 < (stepLen : ℤ))).card : ℝ) ≤
                kappa (fin3Triple d r) * (m : ℝ) * (stepLen : ℝ) := by
          intro i j hij hle
          have hpos : 0 < d i + d j := Nat.add_pos_left (hd i) (d j)
          have hltL : d i + d j < L := by
            have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
            rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
              dsimp [L] <;> omega
          have hden : (0 : ℝ) < ((m * (d i + d j) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos Fintype.card_pos hpos
          have hmul := (div_le_iff₀ hden).mp hle
          rw [Nat.cast_mul] at hmul
          refine ⟨d i + d j, hpos, hltL, ?_⟩
          linarith
        rcases min_le_iff.mp hloc with h01 | hrest
        · exact hcase 0 1 (by decide) h01
        · rcases min_le_iff.mp hrest with h02 | h12
          · exact hcase 0 2 (by decide) h02
          · exact hcase 1 2 (by decide) h12
      obtain ⟨s, hs_pos, hs_ltL, hs_bd⟩ := hex_step
      have hs_leN : s ≤ N := le_trans (le_of_lt hs_ltL) hNL
      let box1 : Finset (ℤ × H) := (Finset.Ico a (a + (s : ℤ))) ×ˢ Finset.univ
      let box2 : Finset (ℤ × H) := (Finset.Ico (a + (s : ℤ)) (a + (s : ℤ) + ((N - s : ℕ) : ℤ))) ×ˢ Finset.univ
      have hbox_split : box.filter (· ∈ A) = box1.filter (· ∈ A) ∪ box2.filter (· ∈ A) := by
        ext ⟨t, y⟩
        simp only [box, box1, box2, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
          Finset.mem_Ico, Finset.mem_univ, and_true]
        have hNs : a + (s : ℤ) + ((N - s : ℕ) : ℤ) = a + (N : ℤ) := by rw [Nat.cast_sub hs_leN]; ring
        rw [hNs]
        constructor
        · rintro ⟨⟨h1, h2⟩, hA'⟩
          by_cases hts : t < a + (s : ℤ)
          · exact Or.inl ⟨⟨h1, hts⟩, hA'⟩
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
      have hbox1_eq : (box1.filter (· ∈ A)).card = (AL.filter (fun p => p.1 < (s : ℤ))).card := by
        apply Finset.card_bij (fun p _ => (p.1 - a, p.2))
        · rintro ⟨t, y⟩ hp
          simp only [box1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_univ, and_true] at hp
          simp only [AL, boxL, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_univ, and_true, sub_add_cancel]
          exact ⟨⟨⟨by omega, by omega⟩, hp.2⟩, by omega⟩
        · rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq; ext; · omega
          · exact heq.2
        · rintro ⟨t, y⟩ hp
          simp only [AL, boxL, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_univ, and_true] at hp
          refine ⟨(t + a, y), ?_, by ext <;> simp⟩
          simp only [box1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_univ, and_true]
          exact ⟨⟨by omega, by omega⟩, hp.1.2⟩
      have hih := ih (N - s) (by omega) (a + (s : ℤ))
      have hcard_union : ((box.filter (· ∈ A)).card : ℝ) =
          ((box1.filter (· ∈ A)).card : ℝ) + ((box2.filter (· ∈ A)).card : ℝ) := by
        rw [hbox_split, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
      rw [hcard_union, hbox1_eq]
      have hNsR : ((N - s : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) := Nat.cast_sub hs_leN
      dsimp only at hih
      rw [hNsR] at hih
      linarith

end SteppedTorus

end CompactAbelianHaralambis
