import Solution.Spherical.Coords

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Helper: `σSphere` measure of a zonal set `{u : S2 | u.1 2 ∈ I}` equals
`(1 / 2) * ∫⁻ ψ in (0, π) ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ)`. -/
lemma σSphere_zonal_eq {I : Set ℝ} (hI : MeasurableSet I) :
    σSphere {u : S2 | u.1 2 ∈ I} =
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
  let A : Set S2 := {u : S2 | u.1 2 ∈ I}
  have hA : MeasurableSet A :=
    hI.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val).measurable
  rw [← lintegral_indicator_one hA]
  change ∫⁻ u : S2, A.indicator (fun _ => (1 : ℝ≥0∞)) u ∂σSphere = _
  rw [lintegral_σSphere_eq_spherical (measurable_const.indicator hA)]
  have hinner : ∀ ϕ : ℝ,
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi,
        A.indicator (fun _ => (1 : ℝ≥0∞)) (sphericalPtS2 ψ ϕ) * ENNReal.ofReal (Real.sin ψ) =
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
    intro ϕ
    rw [← lintegral_indicator (measurableSet_Ioo.inter (Real.continuous_cos.measurable hI))]
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases hψ : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases hcos : Real.cos ψ ∈ I
      · have hmem : sphericalPtS2 ψ ϕ ∈ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
      · have hmem : sphericalPtS2 ψ ϕ ∉ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
    · simp [hψ]
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
    mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc]
  congr 1
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [← ENNReal.ofReal_inv_of_pos h4pi, ← ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

/-- Helper: `∫⁻ ψ in Ioo a b, ENNReal.ofReal (Real.sin ψ) = ENNReal.ofReal (Real.cos a - Real.cos b)`
for `0 ≤ a ≤ b ≤ π`. -/
lemma lintegral_sin_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫⁻ ψ in Set.Ioo a b, ENNReal.ofReal (Real.sin ψ) =
      ENNReal.ofReal (Real.cos a - Real.cos b) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal (Real.continuous_sin.intervalIntegrable a b).1]
  · rw [← intervalIntegral.integral_of_le hab, integral_sin]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (le_trans ha hψ.1.le) (le_trans hψ.2 hb)

/-- Equation (2.2): Spherical cap measure on `S²`.
For `u₀ : S2` and `0 ≤ δ ≤ 2`, `σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4)`. -/
theorem σSphere_cap_eq (u₀ : S2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4) := by
  have hu₀ : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hu₀
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | dist u.1 u₀.1 ≤ δ} =
        {u : S2 | u.1 2 ∈ Set.Ici (1 - δ ^ 2 / 2)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe, Set.mem_Ici]
    have hdist : dist (Q u.1) u₀.1 = ‖u.1 - stdBasisVec 2‖ := by
      rw [← hQ, dist_eq_norm, ← map_sub, Q.norm_map]
    rw [hdist]
    have hnorm_u : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖u.1 - stdBasisVec 2‖ ^ 2 = 2 - 2 * u.1 2 := by
      rw [norm_sub_sq_real, hnorm_u, norm_stdBasisVec, inner_stdBasisVec_right]
      ring
    constructor
    · intro hle
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u.1 - stdBasisVec 2)]) hle
      linarith
    · intro hge
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 := by linarith
      nlinarith [norm_nonneg (u.1 - stdBasisVec 2)]
  rw [hpre, σSphere_zonal_eq measurableSet_Ici]
  set c : ℝ := 1 - δ ^ 2 / 2
  have hc1 : -1 ≤ c := by dsimp [c]; nlinarith
  have hc2 : c ≤ 1 := by dsimp [c]; nlinarith
  set a : ℝ := Real.arccos c
  have ha0 : 0 ≤ a := Real.arccos_nonneg c
  have hapi : a ≤ Real.pi := Real.arccos_le_pi c
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) a := by
    have hsub1 : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c := by
      intro ψ hψ
      refine ⟨⟨hψ.1, lt_of_lt_of_le hψ.2 hapi⟩, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ici, ← Real.cos_arccos hc1 hc2]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hψ.1.le, (lt_of_lt_of_le hψ.2 hapi).le⟩
        ⟨ha0, hapi⟩ hψ.2.le
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c ⊆ Set.Ioc (0 : ℝ) a := by
      intro ψ hψ
      refine ⟨hψ.1.1, ?_⟩
      have hcos : Real.cos a ≤ Real.cos ψ := by
        rw [Real.cos_arccos hc1 hc2]
        exact hψ.2
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨ha0, hapi⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
      linarith
    have hae1 : (Set.Ioo (0 : ℝ) a : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) ≤ᵐ[volume]
        (Set.Ioc (0 : ℝ) a : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have hae2 : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) a : Set ℝ) :=
      hae2a.trans Ioo_ae_eq_Ioc.symm.le
    exact hae2.antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo le_rfl ha0 hapi]
  rw [Real.cos_zero, Real.cos_arccos hc1 hc2]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  dsimp [c]
  ring

/-- Equatorial band measure on `S²`: for unit `v` and `0 ≤ ε ≤ 1`,
`σSphere {u : S2 | |inner ℝ v u.1| ≤ ε} = ENNReal.ofReal ε`. -/
theorem σSphere_band_eq {v : R3} (hv : ‖v‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    σSphere {u : S2 | |inner ℝ v u.1| ≤ ε} = ENNReal.ofReal ε := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | |inner ℝ v u.1| ≤ ε} =
        {u : S2 | u.1 2 ∈ Set.Icc (-ε) ε} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe, Set.mem_Icc]
    have hinner : inner ℝ v (Q u.1) = u.1 2 := by
      rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
    rw [hinner, abs_le]
  rw [hpre, σSphere_zonal_eq measurableSet_Icc]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) =ᵐ[volume]
        Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆
        Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, ?_, ?_⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε ⊆
        Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) ≤ᵐ[volume]
        (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have hae2 : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo a (Real.pi - a) : Set ℝ) :=
      hae2a.trans Ioo_ae_eq_Icc.symm.le
    exact hae2.antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo ha0 ha_le hpi_sub_le]
  rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Mean absolute inner product on `S²`: for unit `v`, `∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2`. -/
theorem integral_abs_inner_σSphere {v : R3} (hv : ‖v‖ = 1) :
    ∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2 := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← integral_comp_sphereMap Q]
  have hsimp : (fun u : S2 => |inner ℝ v (sphereMap Q u).1|) = fun u : S2 => |u.1 2| := by
    ext u
    simp only [sphereMap_coe]
    rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
  rw [hsimp]
  have hcont : Continuous (fun u : S2 => |u.1 2|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  rw [integral_σSphere_eq_spherical_of_continuous hcont]
  have hinner : ∫ ψ in (0 : ℝ)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 := by
    have hcont_int : Continuous (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ) :=
      (continuous_abs.comp Real.continuous_cos).mul Real.continuous_sin
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (Real.pi / 2))
      (hcont_int.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h1 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => Real.cos ψ * Real.sin ψ) (Set.uIcc 0 (Real.pi / 2)) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hψ
        dsimp only
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2)
            (Real.cos ψ * Real.sin ψ) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (-(1 / 2 : ℝ))
        have hf : (fun t : ℝ => -(1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : -(1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            Real.cos ψ * Real.sin ψ := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_zero]
    have h2 : ∫ ψ in (Real.pi / 2)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => -(Real.cos ψ * Real.sin ψ)) (Set.uIcc (Real.pi / 2) Real.pi) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hψ
        have hcos_le : Real.cos ψ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - ψ)
            ⟨by linarith [Real.pi_pos, hψ.2], by linarith [Real.pi_pos, hψ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
        dsimp only
        rw [abs_of_nonpos hcos_le]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (Real.pi / 2) Real.pi,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2)
            (-(Real.cos ψ * Real.sin ψ)) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (1 / 2 : ℝ)
        have hf : (fun t : ℝ => (1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : (1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            -(Real.cos ψ * Real.sin ψ) := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).neg.intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_pi]
    linarith
  simp only [sphericalPtS2_coe, sphericalPt_two, hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

end

end Hadwiger3D
