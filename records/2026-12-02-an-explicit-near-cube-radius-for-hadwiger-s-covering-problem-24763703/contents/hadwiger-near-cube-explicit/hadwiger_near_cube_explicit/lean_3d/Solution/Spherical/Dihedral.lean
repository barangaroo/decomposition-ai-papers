import Solution.Spherical.Coords

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Helper: given unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`, construct an orthonormal triple
`(f₁, f₂, f₃)` with `f₁ = n₁`, `n₂ = cos θ f₁ + sin θ f₂`, where `θ = arccos ⟨n₁, n₂⟩ ∈ (0, π)`. -/
private lemma dihedral_orthonormal_frame {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    let θ := Real.arccos (inner ℝ n₁ n₂)
    0 < θ ∧ θ < Real.pi ∧
      ∃ Q : R3 ≃ₗᵢ[ℝ] R3,
        Q (stdBasisVec 0) = n₁ ∧
        Q (Real.cos θ • stdBasisVec 0 + Real.sin θ • stdBasisVec 1) = n₂ ∧
        ∀ d : R3, inner ℝ n₁ d = 0 → inner ℝ n₂ d = 0 →
          d = inner ℝ (Q (stdBasisVec 2)) d • Q (stdBasisVec 2) := by
  have hlt1 : inner ℝ n₁ n₂ < 1 := by
    have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < ‖n₁ - n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
    rw [norm_sub_sq_real, hn₁, hn₂] at hpos
    linarith
  have hgt_m1 : -1 < inner ℝ n₁ n₂ := by
    have hadd_ne : n₁ + n₂ ≠ 0 := by
      intro h
      exact hneg (eq_neg_of_add_eq_zero_left h)
    have hpos : 0 < ‖n₁ + n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadd_ne)
    rw [norm_add_sq_real, hn₁, hn₂] at hpos
    linarith
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hlt1
  have hθpi : θ < Real.pi :=
    lt_of_le_of_ne (Real.arccos_le_pi _) (mt Real.arccos_eq_pi.mp (not_le.mpr hgt_m1))
  have hcosθ : Real.cos θ = inner ℝ n₁ n₂ := Real.cos_arccos hgt_m1.le hlt1.le
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let f₁ : R3 := n₁
  let f₂ : R3 := (Real.sin θ)⁻¹ • (n₂ - Real.cos θ • n₁)
  have hf₁ : ‖f₁‖ = 1 := hn₁
  have hf₁₂ : inner ℝ f₁ f₂ = 0 := by
    dsimp [f₁, f₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁,
      one_pow, mul_one, hcosθ]
    ring
  have hf₂ : ‖f₂‖ = 1 := by
    dsimp [f₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsinθ_pos)]
    have hsq : ‖n₂ - Real.cos θ • n₁‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one, sq_abs,
        inner_smul_right, real_inner_comm n₁ n₂, ← hcosθ]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hnorm : ‖n₂ - Real.cos θ • n₁‖ = Real.sin θ := by
      nlinarith [norm_nonneg (n₂ - Real.cos θ • n₁), hsinθ_pos]
    rw [hnorm, inv_mul_cancel₀ hsinθ_pos.ne']
  -- Pick a unit vector `f₃` orthogonal to both `f₁` and `f₂`
  let S : Submodule ℝ R3 := Submodule.span ℝ (Set.range ![f₁, f₂])
  have hdim_S : Module.finrank ℝ S ≤ 2 := by
    calc Module.finrank ℝ S
        ≤ Fintype.card (Fin 2) := finrank_span_le_card (Set.range ![f₁, f₂]) |>.trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
      _ = 2 := by simp
  have hdim_orth : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : Sᗮ)
  have hv_ne' : (v : R3) ≠ 0 := by
    intro h0
    exact hv_ne (Subtype.ext h0)
  let f₃ : R3 := ‖(v : R3)‖⁻¹ • (v : R3)
  have hf₃ : ‖f₃‖ = 1 := by
    dsimp [f₃]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne')),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne')]
  have hf₁₃ : inner ℝ f₁ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₁ (v : R3) = 0 := by
      have hf₁_mem : f₁ ∈ S := Submodule.subset_span ⟨0, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₁_mem v.2
    rw [hv_orth, mul_zero]
  have hf₂₃ : inner ℝ f₂ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₂ (v : R3) = 0 := by
      have hf₂_mem : f₂ ∈ S := Submodule.subset_span ⟨1, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₂_mem v.2
    rw [hv_orth, mul_zero]
  have horth : Orthonormal ℝ ![f₁, f₂, f₃] := by
    have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
    have hf₃₁ : inner ℝ f₃ f₁ = 0 := by rw [real_inner_comm, hf₁₃]
    have hf₃₂ : inner ℝ f₃ f₂ = 0 := by rw [real_inner_comm, hf₂₃]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using hf₁
      · simpa using hf₂
      · simpa using hf₃
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let Q : R3 ≃ₗᵢ[ℝ] R3 := linearIsometryEquivOfOrthonormal horth
  have hQ0 : Q (stdBasisVec 0) = f₁ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 0
  have hQ1 : Q (stdBasisVec 1) = f₂ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 1
  have hQ2 : Q (stdBasisVec 2) = f₃ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 2
  refine ⟨hθ0, hθpi, Q, hQ0, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hQ0, hQ1]
    dsimp [f₁, f₂]
    rw [smul_smul, mul_inv_cancel₀ hsinθ_pos.ne', one_smul]
    abel
  · intro d hd₁ hd₂
    have hdf₁ : inner ℝ f₁ d = 0 := hd₁
    have hdf₂ : inner ℝ f₂ d = 0 := by
      dsimp [f₂]
      rw [inner_smul_left, inner_sub_left, inner_smul_left, hd₁, hd₂]
      simp
    -- Expand `d` in the orthonormal basis `![f₁, f₂, f₃]`
    let b : OrthonormalBasis (Fin 3) ℝ R3 :=
      (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
        (by simp)).toOrthonormalBasis
        (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
    have hb0 : b 0 = f₁ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = f₂ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb2 : b 2 = f₃ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hsum := b.sum_repr' d
    rw [Fin.sum_univ_three, hb0, hb1, hb2, hdf₁, hdf₂, zero_smul, zero_smul,
      zero_add, zero_add, ← hQ2] at hsum
    exact hsum.symm

/-- Helper: azimuthal wedge integral `∫ ϕ in 0..2π, 1_{cos ϕ cos(ϕ - θ) < 0} = 2 θ` for `θ ∈ (0, π)`. -/
private lemma integral_wedge_phi {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) = 2 * θ := by
  let g : ℝ → ℝ := fun ϕ => if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0
  have hg_meas : Measurable g := by
    have hS : MeasurableSet {ϕ : ℝ | Real.cos ϕ * Real.cos (ϕ - θ) < 0} :=
      (isOpen_lt (Real.continuous_cos.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
        continuous_const).measurableSet
    exact measurable_const.piecewise hS measurable_const
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    dsimp [g]
    split_ifs <;> norm_num
  have hg_pi : Function.Periodic g Real.pi := by
    intro ϕ
    dsimp [g]
    have h1 : Real.cos (ϕ + Real.pi) = -Real.cos ϕ := Real.cos_add_pi ϕ
    have h2 : Real.cos (ϕ + Real.pi - θ) = -Real.cos (ϕ - θ) := by
      have : ϕ + Real.pi - θ = (ϕ - θ) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    rw [h1, h2, neg_mul_neg]
  change ∫ ϕ in (0 : ℝ)..(2 * Real.pi), g ϕ = 2 * θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 Real.pi)
    (hg_int Real.pi (2 * Real.pi))]
  have hsecond : ∫ ϕ in Real.pi..(2 * Real.pi), g ϕ = ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ := by
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h2pi, zero_add] using hg_pi.intervalIntegral_add_eq Real.pi 0
  have hshift : ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ =
      ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ := by
    have hhalf : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    simpa [hhalf, zero_add] using hg_pi.intervalIntegral_add_eq 0 (-Real.pi / 2)
  rw [hsecond, hshift]
  have hmain : ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ = θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo]
    have hcongr :
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g ϕ =
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2)).indicator (fun _ => (1 : ℝ)) ϕ := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ hϕ => ?_)
      have hcos_pos : 0 < Real.cos ϕ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1], hϕ.2⟩
      have hiff : Real.cos ϕ * Real.cos (ϕ - θ) < 0 ↔ ϕ < θ - Real.pi / 2 := by
        rw [mul_neg_iff]
        constructor
        · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
          · by_contra hge
            push Not at hge
            have hnn : 0 ≤ Real.cos (ϕ - θ) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hϕ.2, hθ0]⟩
            linarith
          · linarith
        · intro hlt
          left
          refine ⟨hcos_pos, ?_⟩
          have hpos : 0 < Real.cos ((ϕ - θ) + Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1, hθpi], by linarith⟩
          rw [Real.cos_add_pi] at hpos
          linarith
      by_cases hlt : ϕ < θ - Real.pi / 2
      · have h1 : Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff.mpr hlt
        have h2 : ϕ ∈ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := ⟨hϕ.1, hlt⟩
        simp [g, h1, h2]
      · have h1 : ¬ (Real.cos ϕ * Real.cos (ϕ - θ) < 0) := mt hiff.mp hlt
        have h2 : ϕ ∉ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := fun hm => hlt hm.2
        simp [g, h1, h2]
    rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter :
        Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2) =
          Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by linarith))
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

/-- Lemma 6.4(iii), part 1: Dihedral-angle spherical wedge measure.
For unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`,
`σSphere {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} = ENNReal.ofReal (Real.arccos (inner ℝ n₁ n₂) / Real.pi)`. -/
theorem σSphere_dihedral_wedge {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    σSphere {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} =
      ENNReal.ofReal (Real.arccos (inner ℝ n₁ n₂) / Real.pi) := by
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, _⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let W : Set S2 := {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0}
  have hW_meas : MeasurableSet W := by
    have hcont : Continuous (fun w : S2 => inner ℝ n₁ w.1 * inner ℝ n₂ w.1) :=
      (continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)
    exact (isOpen_lt hcont continuous_const).measurableSet
  have htoReal : (σSphere W).toReal = θ / Real.pi := by
    have h1 : (σSphere W).toReal = ∫ w : S2, W.indicator (fun _ => (1 : ℝ)) w ∂σSphere := by
      rw [integral_indicator_const _ hW_meas, smul_eq_mul, mul_one, Measure.real]
    rw [h1, ← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u => W.indicator (fun _ => (1 : ℝ)) (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hmeas : Measurable g :=
        (measurable_const.indicator hW_meas).comp (continuous_sphereMap Q).measurable
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ W
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    change ∫ u : S2, g u ∂σSphere = θ / Real.pi
    rw [integral_σSphere_eq_spherical hg_int]
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
        (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * 2 := by
      intro ϕ
      have hcongr :
          ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
          ∫ ψ in (0 : ℝ)..Real.pi,
            (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * Real.sin ψ := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
        have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
          rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
        have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
          rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
            conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
            sphericalPt_zero, sphericalPt_one, Real.cos_sub]
          ring
        have hprod :
            inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
              Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
          rw [hn1_in, hn2_in]; ring
        have hiff :
            sphereMap Q (sphericalPtS2 ψ ϕ) ∈ W ↔ Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
          simp only [W, Set.mem_ofPred_eq, sphereMap_coe, sphericalPtS2_coe, hprod]
          exact mul_neg_iff.trans (by
            have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact h
              · linarith
            · intro h
              exact Or.inl ⟨hsq_pos, h⟩)
        dsimp [g]
        by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
        · simp [Set.indicator_of_mem (hiff.mpr hc), hc]
        · simp [Set.indicator_of_notMem (mt hiff.mp hc), hc]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top σSphere W), htoReal]

private lemma integrable_proj_norm_dihedral_wedge (n₁ n₂ d : R3) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    Integrable
      (fun u : S2 =>
        if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
          ‖piW (sphereMap Q u).1 d‖
        else 0) σSphere := by
  have hnorm_piW_eq : ∀ w : S2, ‖piW w.1 d‖ = Real.sqrt (‖d‖ ^ 2 - (inner ℝ w.1 d) ^ 2) := by
    intro w
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcont_norm : Continuous (fun w : S2 => ‖piW w.1 d‖) := by
    simp_rw [hnorm_piW_eq]
    exact Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2))
  have hW_meas : MeasurableSet {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} :=
    (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  have hmeas : Measurable (fun u : S2 => F (sphereMap Q u)) :=
    (hcont_norm.measurable.piecewise hW_meas measurable_const).comp
      (continuous_sphereMap Q).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖d‖
    (Filter.Eventually.of_forall (fun u => ?_))
  change ‖if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
      ‖piW (sphereMap Q u).1 d‖ else 0‖ ≤ ‖d‖
  by_cases hlt : inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0
  · rw [if_pos hlt, Real.norm_of_nonneg (norm_nonneg _)]
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp (sphereMap Q u).2) d
    nlinarith [norm_nonneg (piW (sphereMap Q u).1 d), norm_nonneg d,
      sq_nonneg (inner ℝ (sphereMap Q u).1 d)]
  · rw [if_neg hlt, norm_zero]
    exact norm_nonneg d

/-- Lemma 6.4(iii), part 2: Dihedral-angle projected norm integral.
For unit vectors `n₁, n₂` with `n₁ ≠ ±n₂`, and `d` orthogonal to both `n₁` and `n₂`,
`∫ w : S2, (if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0) ∂σSphere = (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂)`. -/
theorem integral_proj_norm_dihedral_wedge {n₁ n₂ d : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) (hd₁ : inner ℝ n₁ d = 0) (hd₂ : inner ℝ n₂ d = 0) :
    ∫ w : S2,
      (if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0) ∂σSphere =
      (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂) := by
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, hd_span⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let f₃ : R3 := Q (stdBasisVec 2)
  have hf₃_norm : ‖f₃‖ = 1 := by simp [f₃, norm_stdBasisVec]
  have hd_eq : d = inner ℝ f₃ d • f₃ := hd_span d hd₁ hd₂
  have hd_norm : ‖d‖ = |inner ℝ f₃ d| := by
    conv_lhs => rw [hd_eq]
    rw [norm_smul, Real.norm_eq_abs, hf₃_norm, mul_one]
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  change ∫ w : S2, F w ∂σSphere = (1 / 4) * ‖d‖ * θ
  rw [← integral_comp_sphereMap Q]
  have hF_int : Integrable (fun u : S2 => F (sphereMap Q u)) σSphere :=
    integrable_proj_norm_dihedral_wedge n₁ n₂ d Q
  rw [integral_σSphere_eq_spherical hF_int]
  have hinner : ∀ ϕ : ℝ,
      ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * (‖d‖ * (Real.pi / 2)) := by
    intro ϕ
    have hcongr :
        ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
        ∫ ψ in (0 : ℝ)..Real.pi,
          ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
      have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
      have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
        rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
      have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
        rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
          sphericalPt_zero, sphericalPt_one, Real.cos_sub]
        ring
      have hprod :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
            Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
        rw [hn1_in, hn2_in]; ring
      have hiff :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) < 0 ↔
            Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
        rw [hprod, mul_neg_iff]
        have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · linarith
        · intro h
          exact Or.inl ⟨hsq_pos, h⟩
      have hpiW_norm : ‖piW (Q (sphericalPt ψ ϕ)) d‖ = ‖d‖ * Real.sin ψ := by
        have hQnorm : ‖Q (sphericalPt ψ ϕ)‖ = 1 := by
          rw [Q.norm_map, norm_sphericalPt]
        have hsq := norm_piW_sq hQnorm d
        have hin : inner ℝ (Q (sphericalPt ψ ϕ)) d = inner ℝ f₃ d * Real.cos ψ := by
          conv_lhs => rw [hd_eq]
          rw [inner_smul_right]
          have h1 : inner ℝ (Q (sphericalPt ψ ϕ)) f₃ = Real.cos ψ := by
            dsimp [f₃]
            rw [Q.inner_map_map, inner_stdBasisVec_right, sphericalPt_two]
          rw [h1]
        rw [hin, hd_norm, sq_abs] at hsq
        have hsq2 : ‖piW (Q (sphericalPt ψ ϕ)) d‖ ^ 2 = (‖d‖ * Real.sin ψ) ^ 2 := by
          rw [hd_norm, mul_pow, sq_abs]
          nlinarith [Real.sin_sq_add_cos_sq ψ]
        have hnn1 : 0 ≤ ‖piW (Q (sphericalPt ψ ϕ)) d‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖d‖ * Real.sin ψ := mul_nonneg (norm_nonneg _) hsin_pos.le
        nlinarith
      change (if inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
          inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 then
          ‖piW (sphereMap Q (sphericalPtS2 ψ ϕ)).1 d‖ else 0) * Real.sin ψ =
        ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2
      have hiff' :
          inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
            inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 ↔
          Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff
      by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
      · rw [if_pos (hiff'.mpr hc), if_pos hc]
        change ‖piW (Q (sphericalPt ψ ϕ)) d‖ * Real.sin ψ = _
        rw [hpiW_norm]
        ring
      · rw [if_neg (mt hiff'.mp hc), if_neg hc]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

end

end Hadwiger3D
