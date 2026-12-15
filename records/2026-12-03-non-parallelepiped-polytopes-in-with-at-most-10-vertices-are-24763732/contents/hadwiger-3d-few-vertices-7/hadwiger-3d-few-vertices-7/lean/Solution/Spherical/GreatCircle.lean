import Solution.Spherical.Applications

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Chosen orthonormal pair `(e1, e2)` in `Perp w.1` for each `w : S2`. -/
private def chosenPerpPair (w : S2) : Perp w.1 × Perp w.1 :=
  let h := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma chosenPerpPair_spec (w : S2) :
    IsOrthonormalPair (chosenPerpPair w).1 (chosenPerpPair w).2 :=
  Classical.choose_spec
    (Classical.choose_spec (exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)))

/-- Great-circle average `M_f(w) = (1 / 2π) ∫_0^{2π} f(cos α e₁ + sin α e₂) dα` (Lemma 6.3). -/
def greatCircleAvg (f : S2 → ℝ) (w : S2) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 (chosenPerpPair_spec w) α)

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ α₀ : ℝ, Real.cos α₀ = a ∧ Real.sin α₀ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos]
    have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hb]
  · push Not at hb
    refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]

/-- Expansion of any vector in `Perp w.1` in an orthonormal pair `(e1, e2)`. -/
private lemma perp_eq_inner_smul_add {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) (v : Perp w.1) :
    v = inner ℝ e1 v • e1 + inner ℝ e2 v • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0
    have hnorm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
        Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have horth : Orthonormal ℝ ![e1, e2] := by
    rcases h with ⟨h1, h2, h12⟩
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using h1
      · simpa using h2
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w.1) :=
    (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
      (by simp [hdim])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
  have hb0 : b 0 = e1 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = e2 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hsum := b.sum_repr' v
  rw [Fin.sum_univ_two, hb0, hb1] at hsum
  exact hsum.symm

/-- Two orthonormal pairs in `Perp w.1` yield the same `2π`-integral of `f ∘ uVec`. -/
private lemma integral_uVecS2_eq_of_orthonormalPair (f : S2 → ℝ) {w : S2}
    {e1 e2 e1' e2' : Perp w.1} (h : IsOrthonormalPair e1 e2) (h' : IsOrthonormalPair e1' e2') :
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h' α) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  let a : ℝ := inner ℝ e1 e1'
  let b : ℝ := inner ℝ e2 e1'
  let c : ℝ := inner ℝ e1 e2'
  let d : ℝ := inner ℝ e2 e2'
  have he1' : e1' = a • e1 + b • e2 := perp_eq_inner_smul_add h e1'
  have he2' : e2' = c • e1 + d • e2 := perp_eq_inner_smul_add h e2'
  rcases h with ⟨h1, h2, h12⟩
  rcases h' with ⟨h1', h2', h12'⟩
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
  have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : inner ℝ e1' e1' = 1 := by rw [real_inner_self_eq_norm_sq, h1', one_pow]
    conv_lhs at hnorm => rw [he1']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have hnorm : inner ℝ e2' e2' = 1 := by rw [real_inner_self_eq_norm_sq, h2', one_pow]
    conv_lhs at hnorm => rw [he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have habcd : a * c + b * d = 0 := by
    have h0 : inner ℝ e1' e2' = 0 := h12'
    conv_lhs at h0 => rw [he1', he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at h0
    linarith
  obtain ⟨α₀, hcos0, hsin0⟩ := exists_cos_sin_of_sq_add_sq_eq_one hab
  have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
    have hid : (a * d - b * c) ^ 2 =
        (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
    rw [hid, hab, hcd, habcd]
    ring
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    have : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with hpos | hneg
    · left; linarith
    · right; linarith
  let g : ℝ → ℝ := fun α => f (uVecS2 ⟨h1, h2, h12⟩ α)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro α
    dsimp [g]
    congr 1
    apply Subtype.ext
    simp [uVecS2, uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rcases hdet with hdet1 | hdetm1
  · have hsum : (c + b) ^ 2 + (d - a) ^ 2 = 0 := by
      have hid : (c + b) ^ 2 + (d - a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) - 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdet1]
      ring
    have hcb : c = -b := by
      have h0 : (c + b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d - a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = a := by
      have h0 : (d - a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c + b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α + α₀) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α + α₀) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0,
        Real.cos_add, Real.sin_add]
      module
    rw [hfun, intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm] using hg_per.intervalIntegral_add_eq α₀ 0
  · have hsum : (c - b) ^ 2 + (d + a) ^ 2 = 0 := by
      have hid : (c - b) ^ 2 + (d + a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) + 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdetm1]
      ring
    have hcb : c = b := by
      have h0 : (c - b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d + a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = -a := by
      have h0 : (d + a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c - b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α₀ - α) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α₀ - α) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0,
        Real.cos_sub, Real.sin_sub]
      module
    rw [hfun, intervalIntegral.integral_comp_sub_left]
    have hshift : α₀ - 2 * Real.pi + 2 * Real.pi = α₀ := by ring
    simpa [hshift, zero_add] using hg_per.intervalIntegral_add_eq (α₀ - 2 * Real.pi) 0

/-- `greatCircleAvg f w` is independent of the choice of orthonormal pair `(e1, e2)` in `Perp w.1`. -/
theorem greatCircleAvg_eq_of_orthonormalPair (f : S2 → ℝ) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) :
    greatCircleAvg f w =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  unfold greatCircleAvg
  congr 1
  exact integral_uVecS2_eq_of_orthonormalPair f h (chosenPerpPair_spec w)

/-- Equatorial band approximation `M_{f, ε}(w) = ε⁻¹ ∫_{S²} f(u) 1_{|⟨w, u⟩| ≤ ε} dσ̃(u)`. -/
private def bandAvg (f : S2 → ℝ) (ε : ℝ) (w : S2) : ℝ :=
  ε⁻¹ * ∫ u : S2,
    Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u ∂σSphere

private lemma bandAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (bandAvg f ε) ∧
      ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let S : Set (S2 × S2) := {p | |inner ℝ p.1.1 p.2.1| ≤ ε}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : S2 × S2 => |inner ℝ p.1.1 p.2.1|) :=
      continuous_abs.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))
    exact isClosed_le hcont continuous_const |>.measurableSet
  let F : S2 × S2 → ℝ := S.indicator (fun p => f p.2)
  have hF_meas : Measurable F :=
    (hf.measurable.comp measurable_snd).indicator hS_meas
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF_bound : ∀ p : S2 × S2, ‖F p‖ ≤ max C 0 := by
    intro p
    by_cases hp : p ∈ S
    · simp only [F, Set.indicator_of_mem hp]
      exact (hC p.2 (Set.mem_univ _)).trans (le_max_left _ _)
    · simp only [F, Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right _ _
  have hF_int : Integrable F (σSphere.prod σSphere) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall hF_bound)
  have hF_eq : ∀ w u : S2,
      F (w, u) = Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u := by
    intro w u
    by_cases h : |inner ℝ w.1 u.1| ≤ ε
    · simp [F, S, h]
    · simp [F, S, h]
  have hmeas : Measurable (bandAvg f ε) := by
    have h1 : StronglyMeasurable (fun w : S2 => ∫ u : S2, F (w, u) ∂σSphere) :=
      hF_meas.stronglyMeasurable.integral_prod_right'
    have h2 : bandAvg f ε = fun w : S2 => ε⁻¹ * ∫ u : S2, F (w, u) ∂σSphere := by
      ext w
      simp [bandAvg, hF_eq]
    rw [h2]
    exact measurable_const.mul h1.measurable
  have hint : ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
    have h1 : ∫ w : S2, bandAvg f ε w ∂σSphere =
        ε⁻¹ * ∫ w : S2, ∫ u : S2, F (w, u) ∂σSphere ∂σSphere := by
      simp_rw [bandAvg, ← hF_eq]
      rw [integral_const_mul]
    rw [h1, integral_integral_swap (f := fun w u => F (w, u)) hF_int]
    have hinner : ∀ u : S2, ∫ w : S2, F (w, u) ∂σSphere = ε * f u := by
      intro u
      let B : Set S2 := {w : S2 | |inner ℝ u.1 w.1| ≤ ε}
      have hB_meas : MeasurableSet B :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hfun : (fun w : S2 => F (w, u)) = B.indicator (fun _ => f u) := by
        ext w
        have hcomm : inner ℝ w.1 u.1 = inner ℝ u.1 w.1 := real_inner_comm _ _
        by_cases h : |inner ℝ u.1 w.1| ≤ ε
        · simp [F, S, B, hcomm, h]
        · simp [F, S, B, hcomm, h]
      rw [hfun, integral_indicator_const _ hB_meas, smul_eq_mul]
      rw [Measure.real, σSphere_band_eq (mem_sphere_zero_iff_norm.mp u.2) hε0.le hε1,
        ENNReal.toReal_ofReal hε0.le]
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
  exact ⟨hmeas, hint⟩

private lemma bandAvg_bound {f : S2 → ℝ} {C : ℝ}
    (hC : ∀ u : S2, ‖f u‖ ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : S2) :
    ‖bandAvg f ε w‖ ≤ C := by
  unfold bandAvg
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0)]
  let B : Set S2 := {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
      continuous_const |>.measurableSet
  have hle : ‖∫ u : S2, B.indicator f u ∂σSphere‖ ≤ ε * C := by
    calc ‖∫ u : S2, B.indicator f u ∂σSphere‖
        ≤ ∫ u : S2, ‖B.indicator f u‖ ∂σSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ u : S2, B.indicator (fun _ => C) u ∂σSphere := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
            (Filter.Eventually.of_forall (fun u => ?_))
          · exact (integrable_const C).indicator hB_meas
          · by_cases hu : u ∈ B
            · simp only [Set.indicator_of_mem hu]
              exact hC u
            · simp [Set.indicator_of_notMem hu]
      _ = ε * C := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, Measure.real,
            σSphere_band_eq (mem_sphere_zero_iff_norm.mp w.2) hε0.le hε1,
            ENNReal.toReal_ofReal hε0.le]
  calc ε⁻¹ * ‖∫ u : S2, B.indicator f u ∂σSphere‖
      ≤ ε⁻¹ * (ε * C) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε0.le)
    _ = C := by field_simp [hε0.ne']

/-- Helper: `∫ ψ in 0..π, (if |cos ψ| ≤ ε then 1 else 0) * sin ψ = 2 * ε`. -/
private lemma integral_band_sin {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ ψ in (0 : ℝ)..Real.pi,
      (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ = 2 * ε := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  let S : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ {ψ | |Real.cos ψ| ≤ ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter
      (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
  have hind :
      ∫ ψ in Set.Ioo (0 : ℝ) Real.pi,
        (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ =
      ∫ ψ in S, Real.sin ψ := by
    rw [← integral_indicator hS_meas, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases h1 : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases h2 : |Real.cos ψ| ≤ ε
      · simp [S, h1, h2]
      · simp [S, h1, h2]
    · simp [S, h1]
  rw [hind]
  have hset : (S : Set ℝ) =ᵐ[volume] Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆ S := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, Set.mem_ofPred_eq.mpr (abs_le.mpr ⟨?_, ?_⟩)⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : S ⊆ Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      have habs := abs_le.mp (Set.mem_ofPred_eq.mp hψ.2)
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume] (S : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (S : Set ℝ) ≤ᵐ[volume] (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    exact (hae2a.trans Ioo_ae_eq_Icc.symm.le).antisymm hae1
  rw [Measure.restrict_congr_set hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha_le, integral_sin,
    Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  ring

/-- Helper: action of `linearIsometryEquivOfPerpPair` on `sphericalPt ψ ϕ`. -/
private lemma linearIsometryEquivOfPerpPair_sphericalPt {w : R3} (hw : ‖w‖ = 1)
    {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (ψ ϕ : ℝ) :
    linearIsometryEquivOfPerpPair hw h (sphericalPt ψ ϕ) =
      Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w := by
  have hdecomp : sphericalPt ψ ϕ =
      (Real.sin ψ * Real.cos ϕ) • stdBasisVec 0 +
      (Real.sin ψ * Real.sin ϕ) • stdBasisVec 1 +
      Real.cos ψ • stdBasisVec 2 := by
    ext i
    fin_cases i <;> simp [sphericalPt, stdBasisVec]
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
    linearIsometryEquivOfPerpPair_e0, linearIsometryEquivOfPerpPair_e1,
    linearIsometryEquivOfPerpPair_e2]
  simp only [uVec, Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]

/-- Uniform convergence of `bandAvg f ε w` to `greatCircleAvg f w` as `ε → 0⁺`. -/
private lemma bandAvg_dist_le {f : S2 → ℝ} (hf : Continuous f)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hunif : ∀ x y : S2, dist x y < δ → |f x - f y| ≤ η)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεd : 2 * ε < δ) (w : S2) :
    |bandAvg f ε w - greatCircleAvg f w| ≤ η := by
  let e1 := (chosenPerpPair w).1
  let e2 := (chosenPerpPair w).2
  have hp : IsOrthonormalPair e1 e2 := chosenPerpPair_spec w
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  let Q := linearIsometryEquivOfPerpPair hw hp
  -- Express `bandAvg f ε w` in spherical coordinates rotated by `Q`
  have hband_sph :
      bandAvg f ε w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0) * Real.sin ψ := by
    unfold bandAvg
    rw [← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u =>
      Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hB_meas : MeasurableSet {u : S2 | |inner ℝ w.1 u.1| ≤ ε} :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hmeas : Measurable g :=
        (hf.measurable.indicator hB_meas).comp (continuous_sphereMap Q).measurable
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
      · simp only [Set.indicator_of_mem hu]
        exact (hC _ (Set.mem_univ _)).trans (le_max_left _ _)
      · simp only [Set.indicator_of_notMem hu, abs_zero]
        exact le_max_right C 0
    change ε⁻¹ * ∫ u : S2, g u ∂σSphere = _
    rw [integral_σSphere_eq_spherical hg_int, ← mul_assoc]
    congr 1
    · field_simp [hε0.ne', Real.pi_pos.ne']
    · refine intervalIntegral.integral_congr (fun ϕ _ => ?_)
      refine intervalIntegral.integral_congr (fun ψ _ => ?_)
      dsimp [g]
      have hinner : inner ℝ w.1 (Q (sphericalPt ψ ϕ)) = Real.cos ψ := by
        rw [← linearIsometryEquivOfPerpPair_e2 hw hp, Q.inner_map_map, inner_stdBasisVec]
        exact sphericalPt_two ψ ϕ
      by_cases h : |Real.cos ψ| ≤ ε
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_mem hmem, h]
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∉ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_notMem hmem, h]
  -- Express `greatCircleAvg f w` in the same double integral form
  have hgc_sph :
      greatCircleAvg f w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ := by
    unfold greatCircleAvg
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi,
          (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ =
        (2 * ε) * f (uVecS2 hp ϕ) := by
      intro ϕ
      have heq :
          (fun ψ : ℝ => (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ) =
          fun ψ : ℝ => f (uVecS2 hp ϕ) * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ
        split_ifs <;> ring
      rw [heq, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [hε0.ne', Real.pi_pos.ne']
    norm_num
  rw [hband_sph, hgc_sph, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * ε))]
  -- Bound the difference of double integrals
  let A_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0) * Real.sin ψ
  let B_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ
  have hIntA_ψ : ∀ ϕ : ℝ, IntervalIntegrable (A_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (A_fn ϕ) := by
      have h1 : Measurable (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) := by
        have heq : (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) =
            (f ∘ sphereMap Q ∘ (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2)) ∘
              (fun ψ : ℝ => (ψ, ϕ)) := rfl
        rw [heq]
        exact ((hf.comp ((continuous_sphereMap Q).comp continuous_sphericalPtS2)).measurable).comp
          (measurable_id.prodMk measurable_const)
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (h1.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [A_fn]
    rw [abs_mul]
    have hsin1 : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
    split_ifs
    · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
          ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
            hsin1 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    · simp
  have hIntB_ψ : ∀ ϕ : ℝ, IntervalIntegrable (B_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (B_fn ϕ) := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (measurable_const.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable |f (uVecS2 hp ϕ)|
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [B_fn]
    rw [abs_mul]
    split_ifs
    · calc |f (uVecS2 hp ϕ)| * |Real.sin ψ| ≤ |f (uVecS2 hp ϕ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (abs_nonneg _)
        _ = |f (uVecS2 hp ϕ)| := mul_one _
    · simp
  -- Integrability in ϕ
  have hIntA_ϕ : IntervalIntegrable (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) := by
      have heq : (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) =
          (f ∘ sphereMap Q) ∘ sphMap := rfl
      rw [heq]
      exact (hf.comp (continuous_sphereMap Q)).comp continuous_sphMap
    have hS : MeasurableSet {p : ℝ × ℝ | |Real.cos p.2| ≤ ε} :=
      (isClosed_le (continuous_abs.comp (Real.continuous_cos.comp continuous_snd))
        continuous_const).measurableSet
    have hmeas : Measurable (fun p : ℝ × ℝ => A_fn p.1 p.2) :=
      (hcont.measurable.piecewise hS measurable_const).mul
        (Real.continuous_sin.comp continuous_snd).measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hmeas_ϕ : Measurable (fun ϕ : ℝ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas_ϕ.aestronglyMeasurable (Real.pi * max C 0)
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    rw [Real.norm_eq_abs]
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.pi_pos.le (f := A_fn ϕ)
    refine hle.trans ?_
    have hbound : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, |A_fn ϕ ψ| ≤ max C 0 := by
      intro ψ _
      dsimp [A_fn]
      rw [abs_mul]
      split_ifs
      · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
            ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
              (Real.abs_sin_le_one ψ) (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      · simp
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ|
        ≤ ∫ _ in (0 : ℝ)..Real.pi, max C 0 :=
          intervalIntegral.integral_mono_on Real.pi_pos.le (hIntA_ψ ϕ).abs
            intervalIntegrable_const hbound
      _ = Real.pi * max C 0 := by simp [smul_eq_mul]
  have hIntB_ϕ : IntervalIntegrable (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have heq : (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) =
        fun ϕ => (2 * ε) * f (uVecS2 hp ϕ) := by
      ext ϕ
      have h1 : B_fn ϕ = fun ψ => f (uVecS2 hp ϕ) * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ; dsimp [B_fn]; split_ifs <;> ring
      rw [h1, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]; ring
    rw [heq]
    have hcont_u : Continuous (fun ϕ : ℝ => uVecS2 hp ϕ) := by
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun ϕ : ℝ => Real.cos ϕ • (e1 : R3) + Real.sin ϕ • (e2 : R3))
      exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact (continuous_const.mul (hf.comp hcont_u)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hIntA_ϕ hIntB_ϕ]
  -- Pointwise bound on the inner integral difference for each ϕ
  have hinner_diff : ∀ ϕ : ℝ,
      |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)| ≤
        (2 * ε) * η := by
    intro ϕ
    rw [← intervalIntegral.integral_sub (hIntA_ψ ϕ) (hIntB_ψ ϕ)]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hpt : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi,
        |A_fn ϕ ψ - B_fn ϕ ψ| ≤
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
      intro ψ hψ
      have hsin0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2
      dsimp [A_fn, B_fn]
      by_cases hcos : |Real.cos ψ| ≤ ε
      · simp only [if_pos hcos, one_mul, ← sub_mul, abs_mul, abs_of_nonneg hsin0]
        -- Distance bound: `dist (Q (sphericalPt ψ ϕ)) (uVec e1 e2 ϕ) < δ`
        have hdist : dist (sphereMap Q (sphericalPtS2 ψ ϕ)) (uVecS2 hp ϕ) < δ := by
          change ‖Q (sphericalPt ψ ϕ) - (uVec e1 e2 ϕ : R3)‖ < δ
          rw [linearIsometryEquivOfPerpPair_sphericalPt hw hp ψ ϕ]
          have hsub :
              Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 - (uVec e1 e2 ϕ : R3) =
                (Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 := by
            rw [sub_smul, one_smul]; abel
          rw [hsub]
          have horth : inner ℝ ((Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3)) (Real.cos ψ • w.1) = 0 := by
            rw [inner_smul_left, inner_smul_right]
            have hmem : (uVec e1 e2 ϕ : R3) ∈ Perp w.1 := (uVec e1 e2 ϕ).2
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
            simp [hmem]
          have hsq :
              ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ ^ 2 ≤ 2 * ε ^ 2 := by
            rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              norm_uVec hp ϕ, hw, mul_one, mul_one, sq_abs, sq_abs]
            have hsc : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
            have hsin1 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
            have hcos_sq : Real.cos ψ ^ 2 ≤ ε ^ 2 := by
              rw [← sq_abs (Real.cos ψ)]
              exact sq_le_sq' (by linarith [abs_nonneg (Real.cos ψ)]) hcos
            nlinarith
          have hnonneg : 0 ≤ ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ :=
            norm_nonneg _
          nlinarith
        have hdiff : |f (sphereMap Q (sphericalPtS2 ψ ϕ)) - f (uVecS2 hp ϕ)| ≤ η :=
          hunif _ _ hdist
        exact mul_le_mul_of_nonneg_right hdiff hsin0
      · simp [hcos]
    have hIntRHS : IntervalIntegrable
        (fun ψ => η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ))
        volume 0 Real.pi := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      have hmeas : Measurable (fun ψ : ℝ =>
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ)) :=
        measurable_const.mul ((measurable_const.piecewise hS measurable_const).mul
          Real.continuous_sin.measurable)
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable η
        (Filter.Eventually.of_forall (fun ψ => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη, abs_mul]
      split_ifs
      · simp only [abs_one, one_mul]
        calc η * |Real.sin ψ| ≤ η * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) hη
          _ = η := mul_one _
      · simp [hη]
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ - B_fn ϕ ψ|
        ≤ ∫ ψ in (0 : ℝ)..Real.pi,
            η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) :=
          intervalIntegral.integral_mono_on Real.pi_pos.le ((hIntA_ψ ϕ).sub (hIntB_ψ ϕ)).abs
            hIntRHS hpt
      _ = η * (2 * ε) := by
          rw [intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      _ = (2 * ε) * η := mul_comm _ _
  have houter :
      |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))| ≤
        (2 * Real.pi) * ((2 * ε) * η) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    calc ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)|
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * ε) * η :=
          intervalIntegral.integral_mono_on (by positivity) (hIntA_ϕ.sub hIntB_ϕ).abs
            intervalIntegrable_const (fun ϕ _ => hinner_diff ϕ)
      _ = (2 * Real.pi) * ((2 * ε) * η) := by simp [smul_eq_mul]; ring
  calc (1 / (4 * Real.pi * ε)) *
        |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))|
      ≤ (1 / (4 * Real.pi * ε)) * ((2 * Real.pi) * ((2 * ε) * η)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = η := by field_simp [hε0.ne', Real.pi_pos.ne']; ring

/-- Lemma 6.3: For continuous `f : S2 → ℝ`, `greatCircleAvg f` is measurable, integrable, and
satisfies `∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere`. -/
theorem greatCircleAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) ∧
      Integrable (greatCircleAvg f) σSphere ∧
      ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    convert h.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext n
    dsimp [ε]
    push_cast
    ring
  have hmeas_n : ∀ n, Measurable (bandAvg f (ε n)) := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).1
  have hint_n : ∀ n, ∫ w : S2, bandAvg f (ε n) w ∂σSphere = ∫ u : S2, f u ∂σSphere := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).2
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have htendsto : ∀ w : S2,
      Filter.Tendsto (fun n => bandAvg f (ε n) w) Filter.atTop (𝓝 (greatCircleAvg f w)) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (η / 2) (half_pos hη)
    have hev : ∀ᶠ n in Filter.atTop, ε n < δ / 2 :=
      hε_tendsto.eventually (Iio_mem_nhds (half_pos hδ))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle := bandAvg_dist_le hf (half_pos hη).le hδ
      (fun x y hxy => (hδ_unif hxy).le) (hε_pos n) (hε_le n) (by linarith [hN n hn]) w
    linarith
  have hmeas : Measurable (greatCircleAvg f) :=
    measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr htendsto)
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max C0 0
  have hC_bound : ∀ u : S2, ‖f u‖ ≤ C := fun u => (hC0 u (Set.mem_univ _)).trans (le_max_left _ _)
  have hbound_n : ∀ n, ∀ᵐ w ∂σSphere, ‖bandAvg f (ε n) w‖ ≤ C := fun n =>
    Filter.Eventually.of_forall (fun w => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w)
  have hbound_lim : ∀ w : S2, ‖greatCircleAvg f w‖ ≤ C := fun w =>
    le_of_tendsto (htendsto w).norm
      (Filter.Eventually.of_forall (fun n => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w))
  have hint_gc : Integrable (greatCircleAvg f) σSphere :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hbound_lim)
  have hlim_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ w : S2, greatCircleAvg f w ∂σSphere)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hmeas_n n).aestronglyMeasurable) (integrable_const C) hbound_n
      (Filter.Eventually.of_forall htendsto)
  have hconst_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ u : S2, f u ∂σSphere)) := by
    simp_rw [hint_n]
    exact tendsto_const_nhds
  exact ⟨hmeas, hint_gc, tendsto_nhds_unique hlim_int hconst_int⟩

theorem greatCircleAvg_measurable {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) :=
  (greatCircleAvg_measurable_and_integral hf).1

theorem greatCircleAvg_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable (greatCircleAvg f) σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.1

theorem greatCircleAvg_integral {f : S2 → ℝ} (hf : Continuous f) :
    ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.2

end

end Hadwiger3D
