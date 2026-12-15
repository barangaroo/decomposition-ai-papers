import Solution

open Set MeasureTheory ConstantWidth5D

/-!
# Exact Kernel-Type-Matching Proofs for `ConstantWidth5dX12Challenge.lean`

Every theorem below has the exact same type expression (up to kernel definitional equality)
as the corresponding declaration in `ConstantWidth5dX12Challenge.lean`, proved strictly from
standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `axiom`, or
`native_decide`.
-/

theorem constant_width_5d_lower_bound_xray
    (W : Set (EuclideanSpace ℝ (Fin 5)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_interior : (interior W).Nonempty)
    (d : Fin 4 → EuclideanSpace ℝ (Fin 5)) :
    ¬ (∀ x ∈ frontier W, ∃ i : Fin 4, ∃ t : ℝ, x + t • d i ∈ interior W) :=
  lower_bound_xray ⟨hW_compact, hW_convex, hW_interior⟩ d

theorem constant_width_5d_stage1_geometry
    (W : Set (EuclideanSpace ℝ (Fin 5)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 5), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = 2) :
    (interior W).Nonempty ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ 2) ∧
    (∀ x ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 5),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      x - (2 : ℝ) • u ∈ frontier W ∧
      ∀ z ∈ W, inner ℝ (-u) z ≤ inner ℝ (-u) (x - (2 : ℝ) • u)) ∧
    (∀ x ∈ frontier W, ∀ x' ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 5),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x') → x = x') ∧
    (∀ x ∈ frontier W, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 5),
      ‖u₁‖ = 1 → (∀ z ∈ W, inner ℝ u₁ z ≤ inner ℝ u₁ x) →
      ‖u₂‖ = 1 → (∀ z ∈ W, inner ℝ u₂ z ≤ inner ℝ u₂ x) →
      (1 / 2 : ℝ) ≤ inner ℝ u₁ u₂) := by
  have hW : IsConstantWidth5 W 2 := ⟨by norm_num, hW_compact, hW_convex, hW_nonempty, hW_cw⟩
  refine ⟨constantWidth_interior_nonempty hW,
    fun x hx y hy ↦ cw2_diam_le_two hW hx hy,
    fun x hx u hu1 humax ↦ ?_,
    fun x hx x' hx' u hu1 h1 h2 ↦ cw2_normal_unique hW hx hx' ⟨hu1, h1⟩ ⟨hu1, h2⟩,
    fun x hx u₁ u₂ hu₁ h1 hu₂ h2 ↦ cw2_normal_cone_diam hW hx ⟨hu₁, h1⟩ ⟨hu₂, h2⟩⟩
  have h := cw2_opposite_mem hW hx ⟨hu1, humax⟩
  exact ⟨h.1, h.2.2⟩

theorem constant_width_5d_so5_haar_exists_unique :
    ∃! (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 5) ℝ) (borel _)),
      @Measure.IsMulLeftInvariant _ (borel _) _ μ ∧
      @IsProbabilityMeasure _ (borel _) μ :=
  so5_haar_exists_unique

theorem small_cap_kill_general_d
    {d : ℕ} (c q : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ = 1) (hq : ‖q‖ = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hgt : Real.sqrt s < |inner ℝ q c|) :
    ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u → inner ℝ q u ≠ 0 :=
  small_cap_kill_general_d_proof c q hc hq s hs0 hs1 hgt

theorem spherical_jung_hyperplane_bound_all_d
    {d : ℕ} (hd : 2 ≤ d)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (hC_sub : C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (hC_plane : ∀ u ∈ C, inner ℝ n u = 0)
    (hC_diam : ∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      ‖c‖ = 1 ∧ inner ℝ n c = 0 ∧
      ∀ u ∈ C, Real.sqrt (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ≤ inner ℝ c u :=
  spherical_jung_hyperplane_bound_all_d_proof hd n hn C hC_sub hC_comp hC_ne hC_plane hC_diam

theorem jung_spectral_theorem_all_d
    {d : ℕ} (hd : 2 ≤ d)
    (s : ℝ) (hs0 : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) < s)
    (hs1 : s ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)))
    (t : Fin d → EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℝ)
    (ht_norm : ∀ i, ‖t i‖ = 1)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin d, w i = 1)
    (h_bary : ∑ i : Fin d, w i • t i = 0)
    (h_sep : ∀ i j : Fin d, i ≠ j → 0 < w i → 0 < w j →
      -(1 / (2 * s) - 1) ≤ inner ℝ (t i) (t j)) :
    (∀ i : Fin d, w i ≤ 1 - 2 * s) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, w i * (inner ℝ (t i) x) ^ 2 ≤ (1 / (2 * s) - 1) * ‖x‖ ^ 2) ∧
    (∀ i : Fin d, 0 < w i) ∧
    (∏ i : Fin d, w i ≤ (1 / (d : ℝ)) ^ d) :=
  jung_spectral_theorem_all_d_proof hd s hs0 hs1 t w ht_norm hw_nn hw_sum h_bary h_sep

theorem eigenvalue_product_lower_bound_all_d
    {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin k → ℝ) (α : ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_le : ∀ i, lam i ≤ α)
    (hlam_sum : ∑ i : Fin k, lam i = 1)
    (hα_lt : ((k : ℝ) - 1) * α < 1) :
    α ^ (k - 1) * (1 - ((k : ℝ) - 1) * α) ≤ ∏ i : Fin k, lam i :=
  eigenvalue_product_lower_bound_all_d_proof hk lam α hlam_nn hlam_le hlam_sum hα_lt

theorem block_covariance_det_identity_all_d
    (k : ℕ)
    (T : Matrix (Fin k) (Fin (k + 1)) ℝ)
    (w : Fin (k + 1) → ℝ)
    (hw_sum : ∑ j : Fin (k + 1), w j = 1)
    (h_bary : ∀ r : Fin k, ∑ j : Fin (k + 1), w j * T r j = 0) :
    (T * Matrix.diagonal w * T.transpose).det =
      (∏ j : Fin (k + 1), w j) *
        (Matrix.of (fun (i : Fin (k + 1)) (j : Fin (k + 1)) ↦
          Fin.cases (1 : ℝ) (fun r ↦ T r j) i)).det ^ 2 :=
  block_covariance_det_identity_all_d_proof k T w hw_sum h_bary

theorem two_V_CB_5_mono
    (s₁ s₂ : ℝ) (hs₁ : (3 / 8 : ℝ) ≤ s₁) (h12 : s₁ ≤ s₂) (hs₂ : s₂ ≤ 2 / 5) :
    (25 * Real.sqrt 5 / (128 * Real.pi ^ 2)) *
        Real.sqrt ((1 - s₁) * (1 - 2 * s₁) ^ 3 * (8 * s₁ - 3)) ≤
    (25 * Real.sqrt 5 / (128 * Real.pi ^ 2)) *
        Real.sqrt ((1 - s₂) * (1 - 2 * s₂) ^ 3 * (8 * s₂ - 3)) :=
  two_V_CB_5_mono_proof s₁ s₂ hs₁ h12 hs₂

theorem constant_width_5d_x12_main
    (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 5) ℝ) (borel _))
    (hμ_inv : @Measure.IsMulLeftInvariant _ (borel _) _ μ)
    (hμ_prob : @IsProbabilityMeasure _ (borel _) μ)
    (L : Fin 12 → EuclideanSpace ℝ (Fin 5))
    (hL_norm : ∀ j : Fin 12, ‖L j‖ = 1)
    (hCov : ∃ s₀ : ℝ, (3 / 8 : ℝ) < s₀ ∧ ∀ u : EuclideanSpace ℝ (Fin 5), ‖u‖ = 1 →
      ∃ j : Fin 12, Real.sqrt s₀ ≤ |inner ℝ u (L j)|)
    (hPosVol : ∀ C : Set (EuclideanSpace ℝ (Fin 5)),
      C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
      IsCompact C → C.Nonempty →
      (∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
        ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) →
      0 < (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real
            (Subtype.val ⁻¹' C) →
      (8 * Real.pi ^ 2 / 3) * (@Measure.real _ (borel _) μ
        {Q : Matrix.specialOrthogonalGroup (Fin 5) ℝ |
          ∀ j : Fin 12, ∃ u ∈ C,
            inner ℝ ((EuclideanSpace.equiv (Fin 5) ℝ).symm
              (Q.1.mulVec (EuclideanSpace.equiv (Fin 5) ℝ (L j)))) u = 0}) <
      2 * (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real
            (Subtype.val ⁻¹' C))
    (W : Set (EuclideanSpace ℝ (Fin 5)))
    (d : ℝ) (hd : 0 < d)
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 5), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = d) :
    (∀ x ∈ frontier W,
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real
        (Subtype.val ⁻¹' {u : EuclideanSpace ℝ (Fin 5) |
          ‖u‖ = 1 ∧ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x}) = 0 →
      ∀ Q : Matrix.specialOrthogonalGroup (Fin 5) ℝ, ∃ j : Fin 12,
        ∀ u : EuclideanSpace ℝ (Fin 5), ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
          inner ℝ ((EuclideanSpace.equiv (Fin 5) ℝ).symm
            (Q.1.mulVec (EuclideanSpace.equiv (Fin 5) ℝ (L j)))) u ≠ 0) ∧
    0 < μ {Q : Matrix.specialOrthogonalGroup (Fin 5) ℝ |
      ∀ x ∈ frontier W, ∃ j : Fin 12,
        ∃ t : ℝ, x + t • ((EuclideanSpace.equiv (Fin 5) ℝ).symm
          (Q.1.mulVec (EuclideanSpace.equiv (Fin 5) ℝ (L j)))) ∈ interior W} ∧
    (∃ dir12 : Fin 12 → EuclideanSpace ℝ (Fin 5), (∀ j, dir12 j ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ j : Fin 12, ∃ t : ℝ, x + t • dir12 j ∈ interior W) ∧
    (∀ dir4 : Fin 4 → EuclideanSpace ℝ (Fin 5),
      ¬ (∀ x ∈ frontier W, ∃ i : Fin 4, ∃ t : ℝ, x + t • dir4 i ∈ interior W)) ∧
    (∃ dir24 : Fin 24 → EuclideanSpace ℝ (Fin 5), (∀ i, dir24 i ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ i : Fin 24, ∃ t : ℝ, 0 < t ∧ x + t • dir24 i ∈ interior W) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 24 → EuclideanSpace ℝ (Fin 5),
      W ⊆ ⋃ i : Fin 24, (fun x ↦ r • x + v i) '' W) := by
  have h := constant_width_5d_x12_main_proof μ hμ_inv hμ_prob L hL_norm hCov hPosVol W d hd
    hW_compact hW_convex hW_nonempty hW_cw
  refine ⟨fun x hx hzero Q ↦ ?_, h.2⟩
  obtain ⟨j, hj⟩ := h.1 x hx hzero Q
  exact ⟨j, fun u hu1 humax ↦ hj u ⟨hu1, humax⟩⟩
