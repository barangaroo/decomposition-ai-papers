import Solution

open Set MeasureTheory ConstantWidth4D

/-!
# Exact Kernel-Type-Matching Proofs for `ConstantWidth4dX4Challenge.lean`

Every theorem below has the exact same type expression (up to kernel definitional equality)
as the corresponding declaration in `ConstantWidth4dX4Challenge.lean`, proved strictly from
standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `axiom`, or
`native_decide`.
-/

theorem constant_width_4d_lower_bound_xray
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_interior : (interior W).Nonempty)
    (d : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    ¬ (∀ x ∈ frontier W, ∃ i : Fin 3, ∃ t : ℝ, x + t • d i ∈ interior W) :=
  lower_bound_xray ⟨hW_compact, hW_convex, hW_interior⟩ d

theorem constant_width_4d_stage1_geometry
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = 2) :
    (interior W).Nonempty ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ 2) ∧
    (∀ x ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 4),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      x - (2 : ℝ) • u ∈ frontier W ∧
      ∀ z ∈ W, inner ℝ (-u) z ≤ inner ℝ (-u) (x - (2 : ℝ) • u)) ∧
    (∀ x ∈ frontier W, ∀ x' ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 4),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x') → x = x') ∧
    (∀ x ∈ frontier W, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 4),
      ‖u₁‖ = 1 → (∀ z ∈ W, inner ℝ u₁ z ≤ inner ℝ u₁ x) →
      ‖u₂‖ = 1 → (∀ z ∈ W, inner ℝ u₂ z ≤ inner ℝ u₂ x) →
      (1 / 2 : ℝ) ≤ inner ℝ u₁ u₂) := by
  have hW : IsConstantWidth4 W 2 := ⟨by norm_num, hW_compact, hW_convex, hW_nonempty, hW_cw⟩
  refine ⟨constantWidth_interior_nonempty hW,
    fun x hx y hy ↦ cw2_diam_le_two hW hx hy,
    fun x hx u hu1 humax ↦ ?_,
    fun x hx x' hx' u hu1 h1 h2 ↦ cw2_normal_unique hW hx hx' ⟨hu1, h1⟩ ⟨hu1, h2⟩,
    fun x hx u₁ u₂ hu₁ h1 hu₂ h2 ↦ cw2_normal_cone_diam hW hx ⟨hu₁, h1⟩ ⟨hu₂, h2⟩⟩
  have h := cw2_opposite_mem hW hx ⟨hu1, humax⟩
  exact ⟨h.1, h.2.2⟩

theorem constant_width_4d_so4_haar_exists_unique :
    ∃! (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 4) ℝ) (borel _)),
      @Measure.IsMulLeftInvariant _ (borel _) _ μ ∧
      @IsProbabilityMeasure _ (borel _) μ :=
  so4_haar_exists_unique

theorem constant_width_4d_zero_volume_trace_bound
    (n c : EuclideanSpace ℝ (Fin 4))
    (hn : ‖n‖ = 1) (hc : ‖c‖ = 1) (hnc : inner ℝ n c = 0)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (C : Set (EuclideanSpace ℝ (Fin 4)))
    (hC_sub : C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hC_plane : ∀ u ∈ C, inner ℝ n u = 0)
    (hC_cap : ∀ u ∈ C, Real.sqrt (1 - s) ≤ inner ℝ c u)
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hfail : ∀ j : Fin 4, ∃ u ∈ C,
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0) :
    (1 / 3 : ℝ) ≤ s :=
  zero_volume_trace_bound n c hn hc hnc s hs0 hs1 C hC_sub hC_plane hC_cap Q hfail

theorem constant_width_4d_jung_spectral_theorem
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (t : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (w : Fin 4 → ℝ)
    (ht_norm : ∀ i, ‖t i‖ = 1)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 4, w i = 1)
    (h_bary : ∑ i : Fin 4, w i • t i = 0)
    (h_sep : ∀ i j : Fin 4, i ≠ j → 0 < w i → 0 < w j → -(1 / (2 * s) - 1) ≤ inner ℝ (t i) (t j)) :
    (∀ i : Fin 4, w i ≤ 1 - 2 * s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4),
      ∑ i : Fin 4, w i * (inner ℝ (t i) x) ^ 2 ≤ (1 / (2 * s) - 1) * ‖x‖ ^ 2) ∧
    (∃ i j : Fin 4, i ≠ j ∧ 0 < w i ∧ 0 < w j ∧ inner ℝ (t i) (t j) ≤ -1 / 3) ∧
    ((∀ i : Fin 4, 0 < w i) → ‖∑ i : Fin 4, t i‖ ≤ (3 - 8 * s) / (1 - 2 * s)) :=
  jung_spectral_theorem s hs0 hs1 t w ht_norm hw_nn hw_sum h_bary h_sep

theorem constant_width_4d_small_cap_kill
    (c : EuclideanSpace ℝ (Fin 4)) (hc : ‖c‖ = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1 / 4)
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ j : Fin 4, ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u →
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u ≠ 0 :=
  small_cap_kill c hc s hs0 hs1 Q

theorem constant_width_4d_conic_slab_kill
    (c n : EuclideanSpace ℝ (Fin 4)) (hc : ‖c‖ = 1) (hn : ‖n‖ = 1) (hcn : inner ℝ c n = 0)
    (s h : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s < 1 / 3)
    (hh0 : 0 ≤ h) (hh1 : h < (1 - 3 * s) / (2 * (1 - s)))
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ j : Fin 4, ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u →
      |inner ℝ n u| ≤ h * inner ℝ c u →
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u ≠ 0 :=
  conic_slab_kill c n hc hn hcn s h hs0 hs1 hh0 hh1 Q

theorem constant_width_4d_two_contact_predicate
    (c t₁ t₂ q u : EuclideanSpace ℝ (Fin 4))
    (hc : ‖c‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hct₁ : inner ℝ c t₁ = 0) (hct₂ : inner ℝ c t₂ = 0)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s τ lam : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hτ : inner ℝ t₁ t₂ = τ) (hτ_lo : 1 - 1 / (2 * s) ≤ τ) (hτ_hi : τ ≤ -1 / 3)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv₁ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₁) u)
    (huv₂ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₂) u) :
    let α := inner ℝ q c
    let c_lt := 2 * lam * (1 - lam) * (1 - τ)
    let g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
    g_comb ≤ (Real.sqrt (3 / 4 - s * c_lt) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * c_lt) →
      g_comb ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s))) :=
  two_contact_predicate c t₁ t₂ q u hc ht₁ ht₂ hct₁ hct₂ hq hu hqu s τ lam hs0 hs1
    hτ hτ_lo hτ_hi hlam0 hlam1 hα huc huv₁ huv₂

theorem constant_width_4d_contact_predicate_general
    (c w q u : EuclideanSpace ℝ (Fin 4))
    (hc : ‖c‖ = 1) (hcw : inner ℝ c w = 0) (cw : ℝ) (hw_sq : ‖w‖ ^ 2 = 1 - cw)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • w) u) :
    let α := inner ℝ q c
    let g := inner ℝ q w
    g ≤ (Real.sqrt (3 / 4 - s * cw) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * cw) →
      g ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s))) :=
  two_contact_predicate_vec c w q u hc hcw cw hw_sq hq hu hqu s hs0 hs1 hα huc huv

theorem constant_width_4d_contact_convex_combination
    (c u : EuclideanSpace ℝ (Fin 4)) (t : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (lam : Fin 4 → ℝ) (s : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (huv : ∀ i, (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t i) u) :
    (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • ∑ i, lam i • t i) u :=
  contact_conv_huv c u t lam s hlam hsum huv

theorem constant_width_4d_flyspeck_main
    (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 4) ℝ) (borel _))
    (hμ_inv : @Measure.IsMulLeftInvariant _ (borel _) _ μ)
    (hμ_prob : @IsProbabilityMeasure _ (borel _) μ)
    (hPosVol : ∀ C : Set (EuclideanSpace ℝ (Fin 4)),
      C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      IsCompact C → C.Nonempty →
      (∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
        ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) →
      0 < (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
            (Subtype.val ⁻¹' C) →
      2 * Real.pi ^ 2 * (@Measure.real _ (borel _) μ
        {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
          ∀ j : Fin 4, ∃ u ∈ C,
            inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
              (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0}) <
      2 * (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
            (Subtype.val ⁻¹' C))
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (d : ℝ) (hd : 0 < d)
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = d)
    (hZeroVol : μ {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      ∃ x ∈ frontier W,
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
          (Subtype.val ⁻¹' {u : EuclideanSpace ℝ (Fin 4) |
            ‖u‖ = 1 ∧ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x}) = 0 ∧
        ∀ j : Fin 4, ∃ u : EuclideanSpace ℝ (Fin 4),
          ‖u‖ = 1 ∧ (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) ∧
          inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
            (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0} = 0) :
    0 < μ {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      ∀ x ∈ frontier W, ∃ j : Fin 4,
        (∃ t : ℝ, x + t • ((EuclideanSpace.equiv (Fin 4) ℝ).symm
          (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) ∈ interior W)} ∧
    (∃ dir4 : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ j, dir4 j ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ j : Fin 4, ∃ t : ℝ, x + t • dir4 j ∈ interior W) ∧
    (∀ dir3 : Fin 3 → EuclideanSpace ℝ (Fin 4),
      ¬ (∀ x ∈ frontier W, ∃ i : Fin 3, ∃ t : ℝ, x + t • dir3 i ∈ interior W)) ∧
    (∃ dir8 : Fin 8 → EuclideanSpace ℝ (Fin 4), (∀ i, dir8 i ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ i : Fin 8, ∃ t : ℝ, 0 < t ∧ x + t • dir8 i ∈ interior W) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → EuclideanSpace ℝ (Fin 4),
      W ⊆ ⋃ i : Fin 8, (fun x ↦ r • x + v i) '' W) := by
  have hZeroVol' : μ {Q : SO4 |
      ∃ x ∈ frontier W,
        sigma3.real (Subtype.val ⁻¹' normalCone W x) = 0 ∧
        Q ∈ crossFailEvent (normalCone W x)} = 0 := by
    convert hZeroVol using 2
    ext Q
    simp only [mem_ofPred_eq, crossFailEvent, normalCone, actSO4, basis4, and_assoc]
  exact flyspeck_main μ hμ_inv hμ_prob hPosVol W d hd hW_compact hW_convex hW_nonempty hW_cw hZeroVol'
