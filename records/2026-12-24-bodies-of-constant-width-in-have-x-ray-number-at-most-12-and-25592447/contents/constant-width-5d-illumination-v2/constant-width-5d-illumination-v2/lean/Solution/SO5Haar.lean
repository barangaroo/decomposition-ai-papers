import Solution.Stage1
import Solution.GeneralD
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Set Metric Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace ConstantWidth5D

noncomputable section

/-! ### 1. Spherical 4-Volume `σ₄` on `S⁴` (`σ₄(S⁴) = 8π² / 3`) -/

/-- The unit 4-sphere `S⁴ ⊂ ℝ⁵`. -/
abbrev S4 := Metric.sphere (0 : E5) 1

/-- Standard spherical surface measure `σ₄` on `S⁴` (`σ₄(S⁴) = 8π² / 3`). -/
abbrev sigma4 : Measure S4 := (volume : Measure E5).toSphere

/-- Exact volume of the unit 5-ball in `ℝ⁵`: `vol(B⁵(0, 1)) = 8π² / 15`. -/
lemma volume_unit_ball_5 :
    (volume : Measure E5) (ball (0 : E5) 1) = ENNReal.ofReal (8 * Real.pi ^ 2 / 15) := by
  rw [EuclideanSpace.volume_ball]
  have hdim : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  rw [hdim]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  congr 1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hgam : Real.Gamma ((5 : ℝ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((5 : ℝ) / 2 + 1) = (5 / 2 : ℝ) * Real.Gamma (5 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h3 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have heq5 : (5 : ℝ) / 2 = 3 / 2 + 1 := by norm_num
    have heq3 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h1, heq5, h2, heq3, h3, Real.Gamma_one_half_eq]
    ring
  have hpow : Real.sqrt Real.pi ^ 5 = Real.pi ^ 2 * Real.sqrt Real.pi := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
    calc Real.sqrt Real.pi ^ 5 = (Real.sqrt Real.pi ^ 2) ^ 2 * Real.sqrt Real.pi := by ring
      _ = Real.pi ^ 2 * Real.sqrt Real.pi := by rw [hsq]
  rw [hgam, hpow]
  field_simp [hsqrt_pos.ne']

/-- Exact total surface volume of `S⁴`: `σ₄(S⁴) = 8π² / 3`. -/
lemma sigma4_univ : sigma4 univ = ENNReal.ofReal (8 * Real.pi ^ 2 / 3) := by
  rw [Measure.toSphere_apply_univ]
  have hdim : Module.finrank ℝ E5 = 5 := finrank_euclideanSpace_fin
  rw [hdim, volume_unit_ball_5, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma sigma4_real_univ : sigma4.real univ = 8 * Real.pi ^ 2 / 3 := by
  rw [Measure.real, sigma4_univ, ENNReal.toReal_ofReal (by positivity)]

lemma measurableSet_cone_of_measurableSet {s : Set S4} (hs : MeasurableSet s) :
    MeasurableSet (Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' s)) := by
  have hset : Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' s) =
      ((Subtype.val : {x : E5 // x ≠ 0} → E5) ∘ (homeomorphUnitSphereProd E5).symm) ''
        (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩) := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_prod, mem_Iio]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hus, rfl⟩, rfl⟩
      exact ⟨(u, ⟨r, hr0⟩), ⟨hus, hr1⟩, rfl⟩
    · rintro ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hus, hr1⟩, rfl⟩
      exact ⟨r, ⟨hr0, hr1⟩, u.1, ⟨u, hus, rfl⟩, rfl⟩
  rw [hset]
  have hemb : MeasurableEmbedding
      ((Subtype.val : {x : E5 // x ≠ 0} → E5) ∘ (homeomorphUnitSphereProd E5).symm) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
      (Homeomorph.measurableEmbedding _)
  exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Iio)

/-- Linear isometries of `ℝ⁵` preserve spherical 4-volume `σ₄`. -/
lemma measurePreserving_sigma4_isometry (T : E5 ≃ₗᵢ[ℝ] E5) :
    MeasurePreserving (fun u : S4 ↦ (⟨T u.1, by
      rw [Metric.mem_sphere, dist_zero_right, T.norm_map]
      have := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at this⟩ : S4))
      sigma4 sigma4 := by
  let f : S4 → S4 := fun u ↦ ⟨T u.1, by
    rw [Metric.mem_sphere, dist_zero_right, T.norm_map]
    have := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at this⟩
  have hf_meas : Measurable f :=
    (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.toSphere_apply' _ (hf_meas hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' (f ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' s)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hus, rfl⟩, rfl⟩
      exact ⟨r, hr, T u.1, ⟨f u, hus, rfl⟩, by rw [map_smul]⟩
    · rintro ⟨r, hr, _, ⟨u, hus, rfl⟩, hxy⟩
      have hu' : T.symm u.1 ∈ S4 := by
        rw [Metric.mem_sphere, dist_zero_right, T.symm.norm_map]
        have := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at this
      refine ⟨r, hr, T.symm u.1, ⟨⟨T.symm u.1, hu'⟩, ?_, rfl⟩, ?_⟩
      · show f ⟨T.symm u.1, hu'⟩ ∈ s
        have heq : f ⟨T.symm u.1, hu'⟩ = u := by ext; simp [f]
        rwa [heq]
      · apply T.injective
        rw [map_smul, T.apply_symm_apply, hxy]
  rw [hpre]
  exact T.measurePreserving.measure_preimage (measurableSet_cone_of_measurableSet hs).nullMeasurableSet

/-- Antipodal map on `S⁴`. -/
def negS4 (u : S4) : S4 :=
  ⟨-u.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg]
    exact (Metric.mem_sphere.mp u.2) ▸ (dist_zero_right u.1).symm⟩

/-- Every singleton `{u} ⊂ S⁴` has `σ₄`-measure `0`. -/
lemma sigma4_singleton_zero (u : S4) : sigma4 ({u} : Set S4) = 0 := by
  have hmeas : MeasurableSet ({u} : Set S4) := measurableSet_singleton u
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' ({u} : Set S4)) ⊆
      (Submodule.span ℝ ({u.1} : Set E5) : Set E5) := by
    rintro _ ⟨r, _, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hv; subst hv
    exact Submodule.smul_mem _ r (Submodule.subset_span (mem_singleton v.1))
  have hne_top : Submodule.span ℝ ({u.1} : Set E5) ≠ ⊤ := by
    intro htop
    have hu_ne : u.1 ≠ 0 := by
      intro h0
      have h1 : ‖u.1‖ = 1 := by
        have := Metric.mem_sphere.mp u.2; rwa [dist_zero_right] at this
      rw [h0, norm_zero] at h1; norm_num at h1
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({u.1} : Set E5)) = 1 :=
      finrank_span_singleton hu_ne
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({u.1} : Set E5)) = 5 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top), mul_zero]

/-- Radial cone `Icc 0 1 • C` is convex for any spherically convex `C ⊂ S⁴` with `⟨u, v⟩ > 0`. -/
lemma radialCone_convex {C : Set E5}
    (hC_sub : C ⊆ Metric.sphere (0 : E5) 1)
    (hC_sconv : ∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C)
    (hC_pos : ∀ u ∈ C, ∀ v ∈ C, 0 < inner ℝ u v) :
    Convex ℝ (Icc (0 : ℝ) 1 • C) := by
  rintro _ ⟨r₁, ⟨hr₁0, hr₁1⟩, u₁, hu₁, rfl⟩ _ ⟨r₂, ⟨hr₂0, hr₂1⟩, u₂, hu₂, rfl⟩ a b ha hb hab
  have hu₁_n : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hu₁
  have hu₂_n : ‖u₂‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hu₂
  set c₁ := a * r₁
  set c₂ := b * r₂
  have hc₁ : 0 ≤ c₁ := mul_nonneg ha hr₁0
  have hc₂ : 0 ≤ c₂ := mul_nonneg hb hr₂0
  have hcomb : a • (r₁ • u₁) + b • (r₂ • u₂) = c₁ • u₁ + c₂ • u₂ := by
    rw [smul_smul, smul_smul]
  rw [hcomb]
  rcases eq_or_lt_of_le hc₁ with hc₁0 | hc₁p
  · rcases eq_or_lt_of_le hc₂ with hc₂0 | hc₂p
    · rw [← hc₁0, ← hc₂0, zero_smul, zero_smul, add_zero]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, u₁, hu₁, zero_smul ℝ u₁⟩
    · rw [← hc₁0, zero_smul, zero_add]
      exact ⟨c₂, ⟨hc₂, by nlinarith⟩, u₂, hu₂, rfl⟩
  · rcases eq_or_lt_of_le hc₂ with hc₂0 | hc₂p
    · rw [← hc₂0, zero_smul, add_zero]
      exact ⟨c₁, ⟨hc₁, by nlinarith⟩, u₁, hu₁, rfl⟩
    · have hnorm_pos : 0 < ‖c₁ • u₁ + c₂ • u₂‖ := by
        have hsq : 0 < ‖c₁ • u₁ + c₂ • u₂‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hc₁p, abs_of_pos hc₂p, hu₁_n, hu₂_n, real_inner_smul_left,
            real_inner_smul_right]
          have := hC_pos u₁ hu₁ u₂ hu₂
          nlinarith [mul_pos hc₁p hc₂p]
        nlinarith [norm_nonneg (c₁ • u₁ + c₂ • u₂)]
      have hnorm_le : ‖c₁ • u₁ + c₂ • u₂‖ ≤ 1 := by
        calc ‖c₁ • u₁ + c₂ • u₂‖ ≤ ‖c₁ • u₁‖ + ‖c₂ • u₂‖ := norm_add_le _ _
          _ = c₁ + c₂ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hc₁p, abs_of_pos hc₂p, hu₁_n, hu₂_n, mul_one, mul_one]
          _ ≤ 1 := by nlinarith
      refine ⟨‖c₁ • u₁ + c₂ • u₂‖, ⟨hnorm_pos.le, hnorm_le⟩,
        ‖c₁ • u₁ + c₂ • u₂‖⁻¹ • (c₁ • u₁ + c₂ • u₂), hC_sconv u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁p hc₂p, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]

/-- **Cone Convexity Theorem in `ℝ⁵`**:
For every compact spherically convex `C ⊂ S⁴` with `∀ u v ∈ C, 0 < ⟨u, v⟩`,
`σ₄(C \ interior_{S⁴} C) = 0`. -/
theorem sconv_measure_interior_eq {C : Set E5}
    (hC_sub : C ⊆ Metric.sphere (0 : E5) 1)
    (hC_comp : IsCompact C)
    (hC_sconv : ∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C)
    (hC_pos : ∀ u ∈ C, ∀ v ∈ C, 0 < inner ℝ u v) :
    sigma4 (Subtype.val ⁻¹' C : Set S4) = sigma4 (interior (Subtype.val ⁻¹' C : Set S4)) := by
  let S : Set S4 := Subtype.val ⁻¹' C
  have hS_closed : IsClosed S := hC_comp.isClosed.preimage continuous_subtype_val
  have hdiff_meas : MeasurableSet (S \ interior S) :=
    hS_closed.measurableSet.diff isOpen_interior.measurableSet
  let K : Set E5 := Icc (0 : ℝ) 1 • C
  have hK_conv : Convex ℝ K := radialCone_convex hC_sub hC_sconv hC_pos
  have hsub_fr : Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' (S \ interior S)) ⊆ frontier K := by
    rintro _ ⟨r, ⟨hr0, hr1⟩, _, ⟨u, ⟨huS, hu_nint⟩, rfl⟩, rfl⟩
    refine ⟨subset_closure ⟨r, ⟨hr0.le, hr1.le⟩, u.1, huS, rfl⟩, fun hru_int ↦ hu_nint ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hru_int)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε / r, div_pos hε hr0, fun v hv ↦ ?_⟩
    have hrv : r • v.1 ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      have hdist : ‖v.1 - u.1‖ < ε / r := by simpa [Subtype.dist_eq, dist_eq_norm] using hv
      exact (lt_div_iff₀' hr0).mp hdist
    obtain ⟨r', ⟨hr'0, _⟩, w, hwC, hr'w⟩ := hrv
    have hv1 : ‖v.1‖ = 1 := by have := Metric.mem_sphere.mp v.2; rwa [dist_zero_right] at this
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub hwC
    have hr_eq : r' = r := by
      have h1 := congrArg (fun z : E5 ↦ ‖z‖) hr'w
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr'0,
        abs_of_pos hr0, hw1, hv1, mul_one, mul_one] at h1
      exact h1
    subst hr_eq
    have hvw : v.1 = w := smul_right_injective E5 hr0.ne' hr'w.symm
    change v.1 ∈ C
    rwa [hvw]
  have hfr0 : (volume : Measure E5) (frontier K) = 0 := hK_conv.addHaar_frontier volume
  have hdiff0 : sigma4 (S \ interior S) = 0 := by
    rw [Measure.toSphere_apply' _ hdiff_meas, measure_mono_null hsub_fr hfr0, mul_zero]
  change sigma4 S = sigma4 (interior S)
  have hunion : S = interior S ∪ (S \ interior S) := (Set.union_sdiff_cancel interior_subset).symm
  conv_lhs => rw [hunion]
  rw [measure_union disjoint_sdiff_self_right hdiff_meas, hdiff0, add_zero]

/-- **Zero-Volume Normal Cone Hyperplane Containment**:
Every nonempty compact spherically convex `C ⊂ S⁴` with `⟨u, v⟩ > 0` and `σ₄(C) = 0`
lies in a hyperplane `n^⊥` (`‖n‖ = 1`). -/
lemma zero_volume_lies_in_hyperplane {C : Set E5}
    (hC_sub : C ⊆ Metric.sphere (0 : E5) 1)
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (hC_sconv : ∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C)
    (hC_pos : ∀ u ∈ C, ∀ v ∈ C, 0 < inner ℝ u v)
    (hC_zero : sigma4.real (Subtype.val ⁻¹' C : Set S4) = 0) :
    ∃ n : E5, ‖n‖ = 1 ∧ ∀ u ∈ C, inner ℝ n u = 0 := by
  let Ssub : Submodule ℝ E5 := Submodule.span ℝ C
  have hS_ne : Ssub ≠ ⊤ := by
    intro htop
    let K : Set E5 := Icc (0 : ℝ) 1 • C
    have hK_conv : Convex ℝ K := radialCone_convex hC_sub hC_sconv hC_pos
    obtain ⟨u₀, hu₀⟩ := hC_ne
    have h0K : (0 : E5) ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, u₀, hu₀, zero_smul ℝ u₀⟩
    have hCK : C ⊆ K := fun u hu ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, u, hu, one_smul ℝ u⟩
    have haff : affineSpan ℝ K = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hyS : y ∈ Ssub := htop ▸ Submodule.mem_top
      have hdir : Ssub ≤ (affineSpan ℝ K).direction := by
        rw [direction_affineSpan, Submodule.span_le]
        intro u hu
        have : u = u - (0 : E5) := (sub_zero u).symm
        rw [this]
        exact vsub_mem_vectorSpan ℝ (hCK hu) h0K
      have hy_dir : y ∈ (affineSpan ℝ K).direction := hdir hyS
      simpa using AffineSubspace.vadd_mem_of_mem_direction hy_dir (subset_affineSpan ℝ K h0K)
    have hint_ne : (interior K).Nonempty :=
      hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr haff
    obtain ⟨p, hp⟩ := hint_ne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hvol_pos : (0 : ℝ≥0∞) < (volume : Measure E5) K :=
      lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε)) (measure_mono hball)
    -- Meanwhile `K ⊆ {0} ∪ Metric.sphere 0 1 ∪ (Ioo 0 1 • (Subtype.val '' (Subtype.val ⁻¹' C)))`,
    -- each of which has Lebesgue measure 0!
    have hK_sub : K ⊆ ({0} : Set E5) ∪ Metric.sphere (0 : E5) 1 ∪
        (Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' (Subtype.val ⁻¹' C : Set S4))) := by
      rintro _ ⟨r, ⟨hr0, hr1⟩, u, huC, rfl⟩
      rcases eq_or_lt_of_le hr0 with rfl | hr0'
      · exact Or.inl (Or.inl (by simp))
      · rcases eq_or_lt_of_le hr1 with rfl | hr1'
        · exact Or.inl (Or.inr (by dsimp only; rw [one_smul]; exact hC_sub huC))
        · exact Or.inr ⟨r, ⟨hr0', hr1'⟩, u, ⟨⟨u, hC_sub huC⟩, huC, rfl⟩, rfl⟩
    have hsig0 : sigma4 (Subtype.val ⁻¹' C : Set S4) = 0 := by
      rw [Measure.real] at hC_zero
      exact (ENNReal.toReal_eq_zero_iff _).mp hC_zero |>.resolve_right (measure_ne_top sigma4 _)
    have hS_meas : MeasurableSet (Subtype.val ⁻¹' C : Set S4) :=
      (hC_comp.isClosed.preimage continuous_subtype_val).measurableSet
    have hcone0 : (volume : Measure E5)
        (Ioo (0 : ℝ) 1 • ((Subtype.val : S4 → E5) '' (Subtype.val ⁻¹' C : Set S4))) = 0 := by
      have h1 := Measure.toSphere_apply' (μ := (volume : Measure E5)) (s := Subtype.val ⁻¹' C) hS_meas
      change sigma4 (Subtype.val ⁻¹' C : Set S4) = _ at h1
      rw [hsig0] at h1
      have hdim_ne : (Module.finrank ℝ E5 : ℝ≥0∞) ≠ 0 := by
        rw [finrank_euclideanSpace_fin]; norm_num
      exact (mul_eq_zero.mp h1.symm).resolve_left hdim_ne
    have hsphere0 : (volume : Measure E5) (Metric.sphere (0 : E5) 1) = 0 :=
      Measure.addHaar_sphere volume 0 1
    have h00 : (volume : Measure E5) ({0} : Set E5) = 0 := measure_singleton 0
    have hK_zero : (volume : Measure E5) K = 0 := by
      refine measure_mono_null hK_sub ?_
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨h00, hsphere0⟩, hcone0⟩
    rw [hK_zero] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hS_orth : (Ssubᗮ : Submodule ℝ E5) ≠ ⊥ := by
    intro hbot
    apply hS_ne
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := Ssub)
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn, inv_mul_cancel₀ hvn.ne'],
    fun u hu ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_comm]
  have horth : inner ℝ u v = 0 := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hu) hvS
  rw [horth, mul_zero]

/-- **Antipodal Smoothness in `ℝ⁵`**:
If `u ∈ interior_{S⁴}(N_W(x))`, then `N_W(x - 2 u) = {-u}`. -/
lemma cw2_antipodal_smooth {W : Set E5} (hW : IsConstantWidth5 W 2)
    {x : E5} (hx : x ∈ frontier W) {u : S4}
    (hu_int : u ∈ interior (Subtype.val ⁻¹' normalCone W x : Set S4)) :
    normalCone W (x - (2 : ℝ) • u.1) = {-u.1} := by
  have hu_nc : u.1 ∈ normalCone W x :=
    interior_subset (s := Subtype.val ⁻¹' normalCone W x) hu_int
  have hopp := cw2_opposite_mem hW hx hu_nc
  apply Subset.antisymm
  · intro v hv
    rw [mem_singleton_iff]
    by_contra hne
    have hvu_neg : inner ℝ v (-u.1) ≥ 1 / 2 := cw2_normal_cone_diam hW hopp.1 hv hopp.2
    rw [inner_neg_right] at hvu_neg
    set c : ℝ := -inner ℝ v u.1
    have hc_ge : 1 / 2 ≤ c := by linarith
    have hc_lt : c < 1 := by
      have hle : c ≤ 1 := by
        have := abs_real_inner_le_norm v u.1
        rw [hv.1, hu_nc.1, mul_one] at this
        linarith [(abs_le.mp this).1]
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      have hsq : ‖v + u.1‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hv.1, hu_nc.1]; dsimp only [c] at heq; linarith
      have h0 : v + u.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v + u.1)])
      exact eq_neg_of_add_eq_zero_left h0
    set s2 : ℝ := 1 - c ^ 2
    have hs2_pos : 0 < s2 := by dsimp only [s2]; nlinarith
    let w : E5 := -(v + c • u.1)
    have hwu : inner ℝ w u.1 = 0 := by
      simp only [w, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu_nc.1, one_pow, mul_one]; dsimp only [c]; ring
    have hvw : inner ℝ v w = -s2 := by
      simp only [w, inner_neg_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv.1, one_pow]; dsimp only [c, s2]; ring
    have huv_eq : inner ℝ u.1 v = -c := by rw [real_inner_comm]; dsimp only [c]; ring
    have hvu_eq : inner ℝ v u.1 = -c := by dsimp only [c]; ring
    have hw_sq : ‖w‖ ^ 2 = s2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hv.1, hu_nc.1, huv_eq, hvu_eq]
      dsimp only [s2]; ring
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
    set t : ℝ := min (1 / 2) (ε / (2 * (‖w‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_eps : t * ‖w‖ < ε / 2 := by
      have h1 : t ≤ ε / (2 * (‖w‖ + 1)) := min_le_right _ _
      have h2 : t * (‖w‖ + 1) ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖w‖ + 1)
        have heq : ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) = ε / 2 := by field_simp [(by positivity : ‖w‖ + 1 ≠ 0)]
        linarith
      nlinarith
    let raw : E5 := u.1 + t • w
    have huw : inner ℝ u.1 w = 0 := by rw [real_inner_comm]; exact hwu
    have hraw_sq : ‖raw‖ ^ 2 = 1 + t ^ 2 * s2 := by
      rw [norm_add_sq_real, hu_nc.1, one_pow, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, hw_sq, real_inner_smul_right, huw, mul_zero, mul_zero, add_zero]
    have hraw_ge1 : 1 ≤ ‖raw‖ := by nlinarith [norm_nonneg raw, hraw_sq, mul_nonneg (sq_nonneg t) hs2_pos.le]
    have hraw_pos : 0 < ‖raw‖ := by linarith
    let u' : S4 := ⟨‖raw‖⁻¹ • raw, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hraw_pos, inv_mul_cancel₀ hraw_pos.ne']⟩
    have hu'_mem : u' ∈ Subtype.val ⁻¹' normalCone W x := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hdiff : u'.1 - u.1 = (‖raw‖⁻¹ - 1) • u.1 + (‖raw‖⁻¹ * t) • w := by
        dsimp only [u', raw]; rw [smul_add, smul_smul, sub_smul, one_smul]; abel
      rw [hdiff]
      have hnorm1 : ‖(‖raw‖⁻¹ - 1) • u.1‖ ≤ t * ‖w‖ := by
        rw [norm_smul, hu_nc.1, mul_one, Real.norm_eq_abs]
        have hinv_le : ‖raw‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hraw_ge1
        rw [abs_of_nonpos (sub_nonpos.mpr hinv_le)]
        have hraw_le : ‖raw‖ ≤ 1 + t * ‖w‖ := by
          calc ‖raw‖ = ‖u.1 + t • w‖ := rfl
            _ ≤ ‖u.1‖ + ‖t • w‖ := norm_add_le _ _
            _ = 1 + t * ‖w‖ := by rw [hu_nc.1, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hstep : 1 - ‖raw‖⁻¹ = (‖raw‖ - 1) / ‖raw‖ := by field_simp [hraw_pos.ne']
        rw [neg_sub, hstep, div_le_iff₀ hraw_pos]
        nlinarith [norm_nonneg w]
      have hnorm2 : ‖(‖raw‖⁻¹ * t) • w‖ ≤ t * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hraw_pos) ht_pos)]
        have hinv_le : ‖raw‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hraw_ge1
        have hmt : ‖raw‖⁻¹ * t ≤ t := mul_le_of_le_one_left ht_pos.le hinv_le
        exact mul_le_mul_of_nonneg_right hmt (norm_nonneg w)
      calc ‖(‖raw‖⁻¹ - 1) • u.1 + (‖raw‖⁻¹ * t) • w‖
          ≤ ‖(‖raw‖⁻¹ - 1) • u.1‖ + ‖(‖raw‖⁻¹ * t) • w‖ := norm_add_le _ _
        _ ≤ t * ‖w‖ + t * ‖w‖ := add_le_add hnorm1 hnorm2
        _ < ε := by linarith
    have hy'_W : x - (2 : ℝ) • u'.1 ∈ W := by
      have := (cw2_opposite_mem hW hx hu'_mem).1
      rw [hW.isConvexBody.frontier_eq] at this; exact this.1
    have hle := hv.2 (x - (2 : ℝ) • u'.1) hy'_W
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hle
    have hvu'_ge : -c ≤ inner ℝ v u'.1 := by
      have h2 : inner ℝ v u'.1 = ‖raw‖⁻¹ * inner ℝ v raw := by dsimp only [u']; rw [real_inner_smul_right]
      have h3 : inner ℝ v ((2 : ℝ) • u.1) = 2 * inner ℝ v u.1 := real_inner_smul_right v u.1 2
      rw [← h2, h3] at hle
      dsimp only [c]; linarith
    have hvu'_eq : inner ℝ v u'.1 = (-c - t * s2) / ‖raw‖ := by
      dsimp only [u', raw]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hvw]
      dsimp only [c]; ring
    rw [hvu'_eq, le_div_iff₀ hraw_pos] at hvu'_ge
    have hsq_in : (c + t * s2) ^ 2 ≤ (c * ‖raw‖) ^ 2 := by
      have hl : 0 ≤ c + t * s2 := by positivity
      have hr : 0 ≤ c * ‖raw‖ := by positivity
      nlinarith
    rw [mul_pow, hraw_sq] at hsq_in
    have hbad : 2 * c * t * s2 + t ^ 2 * s2 ^ 2 ≤ c ^ 2 * t ^ 2 * s2 := by linarith
    have hts2 : 0 < t * s2 := mul_pos ht_pos hs2_pos
    have h2c : 2 * c ≤ (2 * c ^ 2 - 1) * t := by
      have hfac : t * s2 * (2 * c - (2 * c ^ 2 - 1) * t) ≤ 0 := by
        dsimp only [s2] at hbad ⊢; nlinarith
      nlinarith
    nlinarith
  · intro v hv
    rw [mem_singleton_iff] at hv; subst hv; exact hopp.2

/-- **Half-Sphere 4-Volume Bound in `ℝ⁵`**:
For any constant-width-2 body `W ⊂ ℝ⁵`, `V_+ = {x ∈ ∂W | σ₄(N_W(x)) > 0}` is countable and
`∑' x : V_+, σ₄(N_W(x)) ≤ 4π² / 3 = σ₄(S⁴) / 2`. -/
theorem cw2_half_sphere_volume_bound {W : Set E5} (hW : IsConstantWidth5 W 2) :
    let Vpos : Set E5 := {x ∈ frontier W | 0 < sigma4.real (Subtype.val ⁻¹' normalCone W x)}
    Vpos.Countable ∧
    (∑' x : Vpos, sigma4.real (Subtype.val ⁻¹' normalCone W x.1)) ≤ 4 * Real.pi ^ 2 / 3 := by
  intro Vpos
  let U : E5 → Set S4 := fun x ↦ interior (Subtype.val ⁻¹' normalCone W x)
  have hmp_neg : MeasurePreserving negS4 sigma4 sigma4 :=
    measurePreserving_sigma4_isometry (LinearIsometryEquiv.neg ℝ (E := E5))
  have hU_eq : ∀ x ∈ frontier W, sigma4 (U x) = sigma4 (Subtype.val ⁻¹' normalCone W x) := fun x hx ↦
    (sconv_measure_interior_eq
      (fun u hu ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hu.1)
      (normalCone_isCompact x) (normalCone_sconv hW hx)
      (fun u hu v hv ↦ by linarith [cw2_normal_cone_diam hW hx hu hv])).symm
  have hdisj_U : Pairwise (fun x y : Vpos ↦ Disjoint (U x.1) (U y.1)) := by
    intro x y hne
    rw [Set.disjoint_left]
    intro u hux huy
    have h1 : u.1 ∈ normalCone W x.1 := interior_subset (s := Subtype.val ⁻¹' normalCone W x.1) hux
    have h2 : u.1 ∈ normalCone W y.1 := interior_subset (s := Subtype.val ⁻¹' normalCone W y.1) huy
    exact hne (Subtype.ext (cw2_normal_unique hW x.2.1 y.2.1 h1 h2))
  have hdisj_anti : ∀ x ∈ Vpos, ∀ y ∈ Vpos, Disjoint (U x) (negS4 '' U y) := by
    intro x hx y hy
    rw [Set.disjoint_left]
    rintro u hux ⟨v, hvy, rfl⟩
    have hsmooth := cw2_antipodal_smooth hW hx.1 hux
    have hv_nc : v.1 ∈ normalCone W y := interior_subset (s := Subtype.val ⁻¹' normalCone W y) hvy
    have hnegv_nc : (negS4 v).1 ∈ normalCone W x :=
      interior_subset (s := Subtype.val ⁻¹' normalCone W x) hux
    have hopp := cw2_opposite_mem hW hx.1 hnegv_nc
    have hv_opp : v.1 ∈ normalCone W (x - (2 : ℝ) • (negS4 v).1) := by
      rw [hsmooth]; simp [negS4]
    have hyeq : y = x - (2 : ℝ) • (negS4 v).1 := cw2_normal_unique hW hy.1 hopp.1 hv_nc hv_opp
    have hpre_sing : (Subtype.val ⁻¹' normalCone W y : Set S4) = {v} := by
      ext w
      change w.1 ∈ normalCone W y ↔ w = v
      rw [hyeq, hsmooth, mem_singleton_iff]
      have hneg_eq : -(negS4 v).1 = v.1 := by simp [negS4]
      rw [hneg_eq]
      exact Subtype.ext_iff.symm
    have h0 : sigma4 (Subtype.val ⁻¹' normalCone W y) = 0 := by
      rw [hpre_sing]; exact sigma4_singleton_zero v
    have hpos := hy.2
    rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcount : Vpos.Countable := by
    have hcount_type : Countable Vpos := by
      have hS_fin : ∀ k : ℕ, ({x : Vpos | (1 : ℝ) / ((k : ℝ) + 1) ≤ sigma4.real (U x.1)}).Finite := by
        intro k
        by_contra hinf
        obtain ⟨F, hF_sub, hF_card⟩ :=
          Set.Infinite.exists_subset_card_eq hinf (Nat.ceil ((8 * Real.pi ^ 2 / 3) * ((k : ℝ) + 1)) + 1)
        have hdisjF : (F : Set Vpos).PairwiseDisjoint (fun x ↦ U x.1) := fun a _ b _ hab ↦ hdisj_U hab
        have hsum_le : ∑ x ∈ F, sigma4 (U x.1) ≤ sigma4 univ := by
          rw [← measure_biUnion_finset hdisjF (fun _ _ ↦ isOpen_interior.measurableSet)]
          exact measure_mono (subset_univ _)
        have hsum_real : ∑ x ∈ F, sigma4.real (U x.1) ≤ 8 * Real.pi ^ 2 / 3 := by
          have h1 : (∑ x ∈ F, sigma4 (U x.1)).toReal ≤ (sigma4 univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top sigma4 univ) hsum_le
          rw [ENNReal.toReal_sum (fun x _ ↦ measure_ne_top sigma4 _)] at h1
          have hu : (sigma4 univ).toReal = 8 * Real.pi ^ 2 / 3 := sigma4_real_univ
          rw [hu] at h1; exact h1
        have hsum_ge : (F.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤ ∑ x ∈ F, sigma4.real (U x.1) := by
          calc (F.card : ℝ) * (1 / ((k : ℝ) + 1)) = ∑ _x ∈ F, (1 : ℝ) / ((k : ℝ) + 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ F, sigma4.real (U x.1) := Finset.sum_le_sum fun x hx ↦ hF_sub hx
        rw [hF_card] at hsum_ge
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hceil := Nat.le_ceil ((8 * Real.pi ^ 2 / 3) * ((k : ℝ) + 1))
        have hle2 : ((Nat.ceil ((8 * Real.pi ^ 2 / 3) * ((k : ℝ) + 1)) + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤
            8 * Real.pi ^ 2 / 3 := by
          simpa [div_eq_mul_inv] using hsum_ge.trans hsum_real
        have hmul := (div_le_iff₀ hk_pos).mp hle2
        push_cast at hmul; linarith
      have hunion : (univ : Set Vpos) = ⋃ k : ℕ, {x : Vpos | (1 : ℝ) / ((k : ℝ) + 1) ≤ sigma4.real (U x.1)} := by
        ext x
        simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
        have hpos : 0 < sigma4.real (U x.1) := by rw [Measure.real, hU_eq x.1 x.2.1]; exact x.2.2
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / sigma4.real (U x.1))
        refine ⟨k, ?_⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h1 : 1 / sigma4.real (U x.1) < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hct : (univ : Set Vpos).Countable := by
        rw [hunion]; exact Set.countable_iUnion fun k ↦ (hS_fin k).countable
      exact Set.countable_univ_iff.mp hct
    exact Set.countable_coe_iff.mp hcount_type
  refine ⟨hcount, ?_⟩
  have hfin_bound : ∀ F : Finset Vpos,
      ∑ x ∈ F, sigma4.real (Subtype.val ⁻¹' normalCone W x.1) ≤ 4 * Real.pi ^ 2 / 3 := by
    intro F
    have hdisj1 : (F : Set Vpos).PairwiseDisjoint (fun x ↦ U x.1) := fun a _ b _ hab ↦ hdisj_U hab
    have hneg_inj : Function.Injective negS4 := fun a b hab ↦ by
      ext i; have := congrArg (fun u : S4 ↦ u.1 i) hab; simp [negS4] at this; linarith
    have hdisj2 : (F : Set Vpos).PairwiseDisjoint (fun x ↦ negS4 '' U x.1) := fun a _ b _ hab ↦
      Set.disjoint_image_of_injective hneg_inj (hdisj_U hab)
    have hdisj12 : Disjoint (⋃ x ∈ F, U x.1) (⋃ x ∈ F, negS4 '' U x.1) := by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      intro y _ x _; exact hdisj_anti x.1 x.2 y.1 y.2
    have hneg_pre : ∀ x : Vpos, negS4 '' U x.1 = negS4 ⁻¹' U x.1 := fun x ↦ by
      ext u; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩; simpa [negS4] using hv
      · intro hu; exact ⟨negS4 u, hu, by ext; simp [negS4]⟩
    have hmeas_neg : ∀ x : Vpos, MeasurableSet (negS4 '' U x.1) := fun x ↦ by
      rw [hneg_pre]; exact hmp_neg.measurable isOpen_interior.measurableSet
    have hsig_neg : ∀ x : Vpos, sigma4 (negS4 '' U x.1) = sigma4 (U x.1) := fun x ↦ by
      rw [hneg_pre]; exact hmp_neg.measure_preimage isOpen_interior.measurableSet.nullMeasurableSet
    have htot : (∑ x ∈ F, sigma4 (U x.1)) + (∑ x ∈ F, sigma4 (U x.1)) ≤ sigma4 univ := by
      calc (∑ x ∈ F, sigma4 (U x.1)) + (∑ x ∈ F, sigma4 (U x.1))
          = sigma4 (⋃ x ∈ F, U x.1) + sigma4 (⋃ x ∈ F, negS4 '' U x.1) := by
            rw [measure_biUnion_finset hdisj1 (fun _ _ ↦ isOpen_interior.measurableSet),
              measure_biUnion_finset hdisj2 (fun x _ ↦ hmeas_neg x)]
            congr 1; exact Finset.sum_congr rfl fun x _ ↦ (hsig_neg x).symm
        _ = sigma4 ((⋃ x ∈ F, U x.1) ∪ (⋃ x ∈ F, negS4 '' U x.1)) := by
            rw [measure_union hdisj12 (Finset.measurableSet_biUnion F fun x _ ↦ hmeas_neg x)]
        _ ≤ sigma4 univ := measure_mono (subset_univ _)
    have hreal : (∑ x ∈ F, sigma4.real (U x.1)) + (∑ x ∈ F, sigma4.real (U x.1)) ≤ 8 * Real.pi ^ 2 / 3 := by
      have h1 := ENNReal.toReal_mono (measure_ne_top sigma4 univ) htot
      rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun x _ ↦ measure_ne_top sigma4 _)
        (ENNReal.sum_ne_top.mpr fun x _ ↦ measure_ne_top sigma4 _),
        ENNReal.toReal_sum (fun x _ ↦ measure_ne_top sigma4 _)] at h1
      have hu : (sigma4 univ).toReal = 8 * Real.pi ^ 2 / 3 := sigma4_real_univ
      rw [hu] at h1; exact h1
    have heq_sum : ∑ x ∈ F, sigma4.real (Subtype.val ⁻¹' normalCone W x.1) =
        ∑ x ∈ F, sigma4.real (U x.1) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Measure.real, Measure.real, hU_eq x.1 x.2.1]
    linarith
  have hsumm : Summable (fun x : Vpos ↦ sigma4.real (Subtype.val ⁻¹' normalCone W x.1)) :=
    summable_of_sum_le (fun _ ↦ measureReal_nonneg) hfin_bound
  exact le_of_tendsto hsumm.hasSum (Eventually.of_forall hfin_bound)

/-! ### 2. Compact Topological Group Structure and Haar Measure on `SO(5)` -/

lemma so5_coe_inv (Q : SO5) : (Q⁻¹ : SO5).1 = Q.1.transpose := by
  have h : Q.1 * (Q⁻¹ : SO5).1 = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  have h2 : Q.1.transpose * Q.1 = 1 := by
    have hm := (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).1
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hm
  calc (Q⁻¹ : SO5).1 = 1 * (Q⁻¹ : SO5).1 := (Matrix.one_mul _).symm
    _ = (Q.1.transpose * Q.1) * (Q⁻¹ : SO5).1 := by rw [h2]
    _ = Q.1.transpose * (Q.1 * (Q⁻¹ : SO5).1) := Matrix.mul_assoc _ _ _
    _ = Q.1.transpose * 1 := by rw [h]
    _ = Q.1.transpose := Matrix.mul_one _

instance instIsTopologicalGroupSO5 : IsTopologicalGroup SO5 where
  continuous_mul :=
    continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun Q : SO5 ↦ (Q⁻¹ : SO5).1)
    have heq : (fun Q : SO5 ↦ (Q⁻¹ : SO5).1) = fun Q : SO5 ↦ Q.1.transpose := funext so5_coe_inv
    rw [heq]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

lemma continuous_matrix_det5 : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A.det) := by
  have hdet : (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A.det) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, A (σ i) i := by
    ext A; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))

instance instCompactSpaceSO5 : CompactSpace SO5 := by
  let box : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Icc (-1 : ℝ) 1
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : (Matrix.specialOrthogonalGroup (Fin 5) ℝ : Set (Matrix (Fin 5) (Fin 5) ℝ)) ⊆ box := by
    intro A hA i _ j _
    have horth : A.transpose * A = 1 := by
      have hm := (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hm
    have hdiag : (A.transpose * A) j j = 1 := by rw [horth, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hsum_sq : ∑ r : Fin 5, A r j ^ 2 = 1 := by
      have heq : ∑ r : Fin 5, A r j ^ 2 = ∑ r : Fin 5, A.transpose j r * A r j :=
        Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.transpose_apply, sq]
      rw [heq, hdiag]
    have hsq : A i j ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun r : Fin 5 ↦ A r j ^ 2)
        (fun r _ ↦ sq_nonneg (A r j)) (Finset.mem_univ i)
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed (Matrix.specialOrthogonalGroup (Fin 5) ℝ : Set (Matrix (Fin 5) (Fin 5) ℝ)) := by
    have heq : (Matrix.specialOrthogonalGroup (Fin 5) ℝ : Set (Matrix (Fin 5) (Fin 5) ℝ)) =
        {A | A.transpose * A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, mem_inter_iff, mem_ofPred_eq,
        Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]
    have hcont_t : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A.transpose) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    exact (isClosed_eq (hcont_t.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_matrix_det5 continuous_const)
  exact isCompact_iff_compactSpace.mp (hbox_comp.of_isClosed_subset hclosed hsub)

/-- **Existence and Uniqueness of Normalized Haar Probability Measure on `SO(5)`**. -/
theorem so5_haar_exists_unique :
    ∃! (μ : @Measure SO5 (borel SO5)),
      @Measure.IsMulLeftInvariant SO5 (borel SO5) _ μ ∧
      @IsProbabilityMeasure SO5 (borel SO5) μ := by
  let _ : MeasurableSpace SO5 := borel SO5
  have _ : BorelSpace SO5 := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts SO5 :=
    ⟨⟨univ, isCompact_univ⟩, by rw [interior_univ]; exact ⟨1, trivial⟩⟩
  let μ0 : Measure SO5 := Measure.haarMeasure K0
  have hμ0_haar : μ0.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K0
  have hμ0_univ : μ0 univ = 1 := by
    change Measure.haarMeasure K0 (K0 : Set SO5) = 1
    exact Measure.haarMeasure_self
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨hμ0_univ⟩
  refine ⟨μ0, ⟨inferInstance, hμ0_prob⟩, fun μ ⟨hinv, hprob⟩ ↦ ?_⟩
  have hsmul : μ = μ.haarScalarFactor μ0 • μ0 :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μ μ0
  have huniv : μ univ = 1 := hprob.measure_univ
  have hc : ((μ.haarScalarFactor μ0 : NNReal) : ℝ≥0∞) = 1 := by
    have h1 := congrArg (fun m : Measure SO5 ↦ m univ) hsmul
    rw [huniv, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hμ0_univ, mul_one] at h1
    exact h1.symm
  rw [hsmul]
  ext s _
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, one_mul]

/-- The failure event for a 12-line configuration `L : Fin 12 → S⁴` on a normal cone `C ⊂ S⁴`. -/
def configFailEvent (L : Fin 12 → E5) (C : Set E5) : Set SO5 :=
  {Q : SO5 | ∀ j : Fin 12, ∃ u ∈ C, inner ℝ (actSO5 Q (L j)) u = 0}

lemma isClosed_configFailEvent (L : Fin 12 → E5) {C : Set E5} (hC : IsCompact C) :
    IsClosed (configFailEvent L C) := by
  have heq : configFailEvent L C = ⋂ j : Fin 12, {Q : SO5 | ∃ u ∈ C, inner ℝ (actSO5 Q (L j)) u = 0} := by
    ext Q; simp [configFailEvent]
  rw [heq]
  refine isClosed_iInter fun j ↦ ?_
  have hcont_act : Continuous (fun Q : SO5 ↦ actSO5 Q (L j)) := by
    have hcomp : (fun Q : SO5 ↦ actSO5 Q (L j)) =
        (EuclideanSpace.equiv (Fin 5) ℝ).symm ∘
          fun Q : SO5 ↦ fun i : Fin 5 ↦ ∑ k : Fin 5, Q.1 i k * (L j) k := by
      ext Q i; exact actSO5_apply Q (L j) i
    rw [hcomp]
    refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    refine continuous_finsetSum _ fun k _ ↦ ?_
    have hent : Continuous (fun Q : SO5 ↦ Q.1 i k) :=
      (continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val)
    exact hent.mul continuous_const
  have hS_closed : IsClosed {p : SO5 × E5 | inner ℝ (actSO5 p.1 (L j)) p.2 = 0} :=
    isClosed_eq ((hcont_act.comp continuous_fst).inner continuous_snd) continuous_const
  have himg : {Q : SO5 | ∃ u ∈ C, inner ℝ (actSO5 Q (L j)) u = 0} =
      Prod.fst '' ({p : SO5 × E5 | inner ℝ (actSO5 p.1 (L j)) p.2 = 0} ∩ (univ ×ˢ C)) := by
    ext Q; simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨u, hu, h0⟩; exact ⟨Q, u, ⟨h0, hu⟩, rfl⟩
    · rintro ⟨_, u, ⟨h0, hu⟩, rfl⟩; exact ⟨u, hu, h0⟩
  rw [himg]
  exact ((isCompact_univ.prod hC).of_isClosed_subset
    (hS_closed.inter (isClosed_univ.prod hC.isClosed)) inter_subset_right).image continuous_fst
    |>.isClosed

/-! ### 3. Unconditional `B₀(W) = ∅` and Top-Level `SO(5)` Haar-Averaging Reduction -/

/-- **Unconditional Empty Zero-Volume Bad Set (`B₀(W) = ∅`)**:
If `L : Fin 12 → S⁴` has antipodal covering threshold `s₀ > 3/8`, then EVERY rotation `Q ∈ SO(5)`
X-rays EVERY zero-volume normal cone `N_W(x)` of EVERY 5D constant-width body `W`! -/
theorem zero_volume_bad_set_empty
    {L : Fin 12 → E5} (hL_norm : ∀ j : Fin 12, ‖L j‖ = 1)
    (hCov : ∃ s₀ : ℝ, (3 / 8 : ℝ) < s₀ ∧ ∀ u : E5, ‖u‖ = 1 →
      ∃ j : Fin 12, Real.sqrt s₀ ≤ |inner ℝ u (L j)|)
    {W : Set E5} {d : ℝ} (hW : IsConstantWidth5 W d)
    {x : E5} (hx : x ∈ frontier W)
    (hzero : sigma4.real (Subtype.val ⁻¹' normalCone W x) = 0)
    (Q : SO5) :
    ∃ j : Fin 12, ∀ u ∈ normalCone W x, inner ℝ (actSO5 Q (L j)) u ≠ 0 := by
  let c_sc : ℝ := 2 / d
  have hc_sc : 0 < c_sc := div_pos (by norm_num) hW.1
  let W2 : Set E5 := (fun z : E5 ↦ c_sc • z) '' W
  have hW2 : IsConstantWidth5 W2 2 := cw_scale_to_two hW
  let hhomeo : Homeomorph E5 E5 := Homeomorph.smulOfNeZero c_sc hc_sc.ne'
  have hfr2 : frontier W2 = (fun z : E5 ↦ c_sc • z) '' frontier W := (hhomeo.image_frontier W).symm
  have hx2 : c_sc • x ∈ frontier W2 := by rw [hfr2]; exact ⟨x, hx, rfl⟩
  have hnc_eq : normalCone W2 (c_sc • x) = normalCone W x := normalCone_scale hc_sc
  have hC_sub : normalCone W x ⊆ Metric.sphere (0 : E5) 1 := fun u hu ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; exact hu.1
  have hC_comp : IsCompact (normalCone W x) := normalCone_isCompact x
  have hC_ne : (normalCone W x).Nonempty := normalCone_nonempty hW.isConvexBody hx
  have hC_sconv : ∀ u ∈ normalCone W x, ∀ v ∈ normalCone W x, ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ normalCone W x := by
    rw [← hnc_eq]; exact normalCone_sconv hW2 hx2
  have hC_diam : ∀ u ∈ normalCone W x, ∀ v ∈ normalCone W x, (1 / 2 : ℝ) ≤ inner ℝ u v := by
    rw [← hnc_eq]; exact fun u hu v hv ↦ cw2_normal_cone_diam hW2 hx2 hu hv
  have hC_pos : ∀ u ∈ normalCone W x, ∀ v ∈ normalCone W x, 0 < inner ℝ u v :=
    fun u hu v hv ↦ by linarith [hC_diam u hu v hv]
  -- Step 1: Zero volume implies `normalCone W x ⊆ n^⊥` for some unit vector `n`.
  obtain ⟨n, hn1, hC_plane⟩ :=
    zero_volume_lies_in_hyperplane hC_sub hC_comp hC_ne hC_sconv hC_pos hzero
  -- Step 2: General-d Spherical Jung hyperplane bound (`d = 5` ⇒ `s ≤ 3/8`).
  obtain ⟨c, hc1, _, hC_cap⟩ :=
    spherical_jung_hyperplane_bound_all_d_proof (d := 5) (by decide) n hn1
      (normalCone W x) hC_sub hC_comp hC_ne hC_plane hC_diam
  -- Step 3: Covering threshold `s₀ > 3/8` applied to `Q⁻¹ c` produces `j` avoiding the `3/8`-cap.
  obtain ⟨s₀, hs₀_gt, hcov_all⟩ := hCov
  have hQinv_c : ‖actSO5 Q⁻¹ c‖ = 1 := by rw [actSO5_norm, hc1]
  obtain ⟨j, hj⟩ := hcov_all (actSO5 Q⁻¹ c) hQinv_c
  refine ⟨j, fun u hu ↦ ?_⟩
  have hinner_eq : inner ℝ (actSO5 Q⁻¹ c) (L j) = inner ℝ (actSO5 Q (L j)) c := by
    rw [real_inner_comm, actSO5_inner_inv]
  rw [hinner_eq] at hj
  have hgt : Real.sqrt (3 / 8 : ℝ) < |inner ℝ (actSO5 Q (L j)) c| :=
    lt_of_lt_of_le (Real.sqrt_lt_sqrt (by norm_num) hs₀_gt) hj
  have hq1 : ‖actSO5 Q (L j)‖ = 1 := by rw [actSO5_norm, hL_norm j]
  have hcap_u : Real.sqrt (1 - (3 / 8 : ℝ)) ≤ inner ℝ c u := by
    have h1 := hC_cap u hu
    have heq : (1 - (((5 : ℕ) : ℝ) - 2) / (2 * (((5 : ℕ) : ℝ) - 1))) = 1 - (3 / 8 : ℝ) := by norm_num
    rwa [heq] at h1
  exact small_cap_kill_general_d_proof c (actSO5 Q (L j)) hc1 hq1 (3 / 8)
    (by norm_num) (by norm_num) hgt u hu.1 hcap_u

/-- **Top-Level `SO(5)` Haar-Averaging Reduction (`B₀(W) = ∅`, `5 ≤ X(W) ≤ 12`, `I(W) ≤ 24`, `c(W) ≤ 24`)**. -/
theorem constant_width_5d_x12_main_proof
    (μ : @Measure SO5 (borel SO5))
    (_hμ_inv : @Measure.IsMulLeftInvariant SO5 (borel SO5) _ μ)
    (hμ_prob : @IsProbabilityMeasure SO5 (borel SO5) μ)
    (L : Fin 12 → E5) (hL_norm : ∀ j : Fin 12, ‖L j‖ = 1)
    (hCov : ∃ s₀ : ℝ, (3 / 8 : ℝ) < s₀ ∧ ∀ u : E5, ‖u‖ = 1 →
      ∃ j : Fin 12, Real.sqrt s₀ ≤ |inner ℝ u (L j)|)
    (hPosVol : ∀ C : Set E5,
      C ⊆ Metric.sphere (0 : E5) 1 →
      IsCompact C → C.Nonempty →
      (∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
        ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) →
      0 < sigma4.real (Subtype.val ⁻¹' C) →
      (8 * Real.pi ^ 2 / 3) * (@Measure.real SO5 (borel SO5) μ (configFailEvent L C)) <
      2 * sigma4.real (Subtype.val ⁻¹' C))
    (W : Set E5) (d : ℝ) (hd : 0 < d)
    (hW_compact : IsCompact W) (hW_convex : Convex ℝ W) (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : E5, ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = d) :
    (∀ x ∈ frontier W, sigma4.real (Subtype.val ⁻¹' normalCone W x) = 0 →
      ∀ Q : SO5, ∃ j : Fin 12, ∀ u ∈ normalCone W x, inner ℝ (actSO5 Q (L j)) u ≠ 0) ∧
    0 < μ {Q : SO5 |
      ∀ x ∈ frontier W, ∃ j : Fin 12, ∃ t : ℝ, x + t • actSO5 Q (L j) ∈ interior W} ∧
    (∃ dir12 : Fin 12 → E5, (∀ j, dir12 j ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ j : Fin 12, ∃ t : ℝ, x + t • dir12 j ∈ interior W) ∧
    (∀ dir4 : Fin 4 → E5,
      ¬ (∀ x ∈ frontier W, ∃ i : Fin 4, ∃ t : ℝ, x + t • dir4 i ∈ interior W)) ∧
    (∃ dir24 : Fin 24 → E5, (∀ i, dir24 i ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ i : Fin 24, ∃ t : ℝ, 0 < t ∧ x + t • dir24 i ∈ interior W) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 24 → E5,
      W ⊆ ⋃ i : Fin 24, (fun x ↦ r • x + v i) '' W) := by
  let _ : MeasurableSpace SO5 := borel SO5
  have _ : BorelSpace SO5 := ⟨rfl⟩
  have hW : IsConstantWidth5 W d := ⟨hd, hW_compact, hW_convex, hW_nonempty, hW_cw⟩
  have hW_body : IsConvexBody5 W := hW.isConvexBody
  have hB0_empty : ∀ x ∈ frontier W, sigma4.real (Subtype.val ⁻¹' normalCone W x) = 0 →
      ∀ Q : SO5, ∃ j : Fin 12, ∀ u ∈ normalCone W x, inner ℝ (actSO5 Q (L j)) u ≠ 0 :=
    fun x hx hz Q ↦ zero_volume_bad_set_empty hL_norm hCov hW hx hz Q
  let c : ℝ := 2 / d
  have hc : 0 < c := by positivity
  let W2 : Set E5 := (fun x : E5 ↦ c • x) '' W
  have hW2 : IsConstantWidth5 W2 2 := cw_scale_to_two hW
  have hW2_body : IsConvexBody5 W2 := hW2.isConvexBody
  let hhomeo : Homeomorph E5 E5 := Homeomorph.smulOfNeZero c hc.ne'
  have hcoe : (⇑hhomeo : E5 → E5) = fun x ↦ c • x := rfl
  have hfr2 : frontier W2 = (fun x ↦ c • x) '' frontier W := by
    rw [← hcoe]; exact (hhomeo.image_frontier W).symm
  have hint2 : interior W2 = (fun x ↦ c • x) '' interior W := by
    rw [← hcoe]; exact (hhomeo.image_interior W).symm
  let G : Set SO5 := {Q : SO5 |
    ∀ x ∈ frontier W, ∃ j : Fin 12, ∃ t : ℝ, x + t • actSO5 Q (L j) ∈ interior W}
  let Vpos : Set E5 := {y ∈ frontier W2 | 0 < sigma4.real (Subtype.val ⁻¹' normalCone W2 y)}
  let Bpos : Set SO5 := ⋃ y : Vpos, configFailEvent L (normalCone W2 y.1)
  have hgood_of_not_bad : ∀ Q : SO5, Q ∉ Bpos →
      Q ∈ G ∧ ∀ x ∈ frontier W, ∃ j : Fin 12,
        Illuminates W (actSO5 Q (L j)) x ∨ Illuminates W (-actSO5 Q (L j)) x := by
    intro Q hnotp
    have hall : ∀ x ∈ frontier W, ∃ j : Fin 12,
        (Illuminates W (actSO5 Q (L j)) x ∨ Illuminates W (-actSO5 Q (L j)) x) ∧
        (∃ t : ℝ, x + t • actSO5 Q (L j) ∈ interior W) := by
      intro x hx
      have hy2 : c • x ∈ frontier W2 := by rw [hfr2]; exact ⟨x, hx, rfl⟩
      have hnc_eq : normalCone W2 (c • x) = normalCone W x := normalCone_scale hc
      have hnot_fail : Q ∉ configFailEvent L (normalCone W2 (c • x)) := by
        intro hfail
        by_cases hpos : 0 < sigma4.real (Subtype.val ⁻¹' normalCone W2 (c • x))
        · exact hnotp (mem_iUnion.mpr ⟨⟨c • x, ⟨hy2, hpos⟩⟩, hfail⟩)
        · have h0 : sigma4.real (Subtype.val ⁻¹' normalCone W x) = 0 := by
            rw [← hnc_eq]
            exact le_antisymm (le_of_not_gt hpos) measureReal_nonneg
          obtain ⟨j, hj⟩ := hB0_empty x hx h0 Q
          obtain ⟨u, hu, hqu⟩ := hfail j
          rw [hnc_eq] at hu
          exact hj u hu hqu
      simp only [configFailEvent, mem_ofPred_eq, not_forall, not_exists, not_and] at hnot_fail
      obtain ⟨j, hj⟩ := hnot_fail
      have hq_ne : actSO5 Q (L j) ≠ 0 := fun h0 ↦ by
        have h1 : ‖actSO5 Q (L j)‖ = 1 := by rw [actSO5_norm, hL_norm j]
        rw [h0, norm_zero] at h1; norm_num at h1
      obtain ⟨hill2, t2, ht2⟩ := xray_and_illum_of_disjoint_normalCone hW2 hy2 hq_ne hj
      have pull_int : ∀ {t : ℝ} {v : E5}, c • x + t • v ∈ interior W2 →
          x + (t / c) • v ∈ interior W := by
        intro t v hv
        rw [hint2] at hv
        obtain ⟨z, hz, hcz⟩ := hv
        have hz_eq : z = x + (t / c) • v := by
          have := congrArg (c⁻¹ • ·) hcz
          simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_add] at this
          have hmul : c⁻¹ * t = t / c := by ring
          rw [hmul] at this; exact this
        rwa [← hz_eq]
      refine ⟨j, ?_, ⟨t2 / c, pull_int ht2⟩⟩
      rcases hill2 with ⟨_, t, ht, hmem⟩ | ⟨_, t, ht, hmem⟩
      · exact Or.inl ⟨hq_ne, t / c, div_pos ht hc, pull_int hmem⟩
      · exact Or.inr ⟨neg_ne_zero.mpr hq_ne, t / c, div_pos ht hc, pull_int hmem⟩
    exact ⟨fun x hx ↦ let ⟨j, _, hxray⟩ := hall x hx; ⟨j, hxray⟩,
      fun x hx ↦ let ⟨j, hill, _⟩ := hall x hx; ⟨j, hill⟩⟩
  -- Half-sphere 4-volume bound + countable union bound on `Bpos`:
  obtain ⟨hV_count, hV_sum⟩ := cw2_half_sphere_volume_bound hW2
  have _ : Countable Vpos := Set.countable_coe_iff.mpr hV_count
  have hBpos_lt1 : μ Bpos < 1 := by
    by_cases hV_empty : IsEmpty Vpos
    · have : Bpos = ∅ := iUnion_of_empty _
      rw [this, measure_empty]; exact zero_lt_one
    rw [not_isEmpty_iff] at hV_empty
    obtain ⟨y0⟩ := hV_empty
    have hpt_strict : ∀ y : Vpos,
        μ.real (configFailEvent L (normalCone W2 y.1)) <
          sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1) / (4 * Real.pi ^ 2 / 3) := by
      intro y
      have hp := hPosVol (normalCone W2 y.1)
        (fun u hu ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hu.1)
        (normalCone_isCompact y.1) (normalCone_nonempty hW2_body y.2.1)
        (normalCone_sconv hW2 y.2.1)
        (fun u hu v hv ↦ cw2_normal_cone_diam hW2 y.2.1 hu hv) y.2.2
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 / 3)]
      linarith
    have hsumm_sig : Summable (fun y : Vpos ↦ sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1)) := by
      have hfin : ∀ F : Finset Vpos,
          ∑ y ∈ F, sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1) ≤ 8 * Real.pi ^ 2 / 3 := by
        intro F
        have hdisj : (F : Set Vpos).PairwiseDisjoint
            (fun y ↦ Subtype.val ⁻¹' normalCone W2 y.1 : Vpos → Set S4) := by
          intro a _ b _ hab
          change Disjoint _ _
          rw [Set.disjoint_left]
          intro u hua hub
          exact hab (Subtype.ext (cw2_normal_unique hW2 a.2.1 b.2.1 hua hub))
        have hle_univ : ∑ y ∈ F, sigma4 (Subtype.val ⁻¹' normalCone W2 y.1) ≤ sigma4 univ := by
          rw [← measure_biUnion_finset hdisj (fun y _ ↦
            (normalCone_isCompact y.1).isClosed.preimage continuous_subtype_val |>.measurableSet)]
          exact measure_mono (subset_univ _)
        have htoReal := ENNReal.toReal_mono (measure_ne_top sigma4 univ) hle_univ
        rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top sigma4 _),
          show (sigma4 univ).toReal = 8 * Real.pi ^ 2 / 3 from sigma4_real_univ] at htoReal
        exact htoReal
      exact summable_of_sum_le (fun _ ↦ measureReal_nonneg) hfin
    have hsumm_rhs : Summable (fun y : Vpos ↦
        sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1) / (4 * Real.pi ^ 2 / 3)) :=
      hsumm_sig.div_const (4 * Real.pi ^ 2 / 3)
    have hsumm_lhs : Summable (fun y : Vpos ↦ μ.real (configFailEvent L (normalCone W2 y.1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun y ↦ (hpt_strict y).le) hsumm_rhs
    have htsum_strict :
        ∑' y : Vpos, μ.real (configFailEvent L (normalCone W2 y.1)) <
        ∑' y : Vpos, sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1) / (4 * Real.pi ^ 2 / 3) :=
      hsumm_lhs.tsum_lt_tsum (fun y ↦ (hpt_strict y).le) (hpt_strict y0) hsumm_rhs
    have htsum_rhs_le :
        ∑' y : Vpos, sigma4.real (Subtype.val ⁻¹' normalCone W2 y.1) / (4 * Real.pi ^ 2 / 3) ≤ 1 := by
      rw [tsum_div_const, div_le_one (by positivity)]; exact hV_sum
    have htsum_enn : (∑' y : Vpos, μ (configFailEvent L (normalCone W2 y.1))) =
        ENNReal.ofReal (∑' y : Vpos, μ.real (configFailEvent L (normalCone W2 y.1))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_lhs]
      refine tsum_congr fun y ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    calc μ Bpos ≤ ∑' y : Vpos, μ (configFailEvent L (normalCone W2 y.1)) := measure_iUnion_le _
      _ = ENNReal.ofReal (∑' y : Vpos, μ.real (configFailEvent L (normalCone W2 y.1))) := htsum_enn
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (htsum_strict.trans_le htsum_rhs_le)
      _ = 1 := ENNReal.ofReal_one
  have hG_pos : 0 < μ G := by
    have hcomp : μ Bposᶜ + μ Bpos ≥ 1 := by
      calc (1 : ℝ≥0∞) = μ univ := hμ_prob.measure_univ.symm
        _ = μ (Bposᶜ ∪ Bpos) := by rw [compl_union_self]
        _ ≤ μ Bposᶜ + μ Bpos := measure_union_le _ _
    have hsub_good : Bposᶜ ⊆ G := fun Q hQ ↦ (hgood_of_not_bad Q hQ).1
    have hpos_c : 0 < μ Bposᶜ := by
      by_contra hle; push Not at hle
      have h0 : μ Bposᶜ = 0 := le_antisymm hle bot_le
      rw [h0, zero_add] at hcomp
      exact not_lt_of_ge hcomp hBpos_lt1
    exact lt_of_lt_of_le hpos_c (measure_mono hsub_good)
  have hgood_ne : Bposᶜ.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have huniv : Bpos = univ := compl_empty_iff.mp hempty
    rw [huniv, hμ_prob.measure_univ] at hBpos_lt1
    exact lt_irrefl 1 hBpos_lt1
  obtain ⟨Q, hQ⟩ := hgood_ne
  obtain ⟨hQ_xray, hQ_illum⟩ := hgood_of_not_bad Q hQ
  let dir12 : Fin 12 → E5 := fun j ↦ actSO5 Q (L j)
  have hdir12_ne : ∀ j : Fin 12, dir12 j ≠ 0 := fun j h0 ↦ by
    have h1 : ‖dir12 j‖ = 1 := by simp [dir12, actSO5_norm, hL_norm j]
    rw [h0, norm_zero] at h1; norm_num at h1
  let dir24 : Fin 24 → E5 := fun i ↦
    if h : i.1 < 12 then actSO5 Q (L ⟨i.1, h⟩)
    else -actSO5 Q (L ⟨i.1 - 12, by omega⟩)
  have hdir24_ne : ∀ i : Fin 24, dir24 i ≠ 0 := fun i ↦ by
    dsimp only [dir24]
    split_ifs with h
    · exact hdir12_ne ⟨i.1, h⟩
    · exact neg_ne_zero.mpr (hdir12_ne ⟨i.1 - 12, by omega⟩)
  have hill24 : IlluminatesBoundary W dir24 := by
    refine ⟨hdir24_ne, fun x hx ↦ ?_⟩
    obtain ⟨j, hj⟩ := hQ_illum x hx
    rcases hj with ⟨_, t, ht, hmem⟩ | ⟨_, t, ht, hmem⟩
    · refine ⟨⟨j.1, by omega⟩, t, ht, ?_⟩
      simpa [dir24, j.2] using hmem
    · refine ⟨⟨j.1 + 12, by omega⟩, t, ht, ?_⟩
      have hnot : ¬ (j.1 + 12 < 12) := by omega
      have hsub : j.1 + 12 - 12 = j.1 := by omega
      simpa [dir24, hnot, hsub] using hmem
  obtain ⟨r, hr0, hr1, v, hcov⟩ := covering_of_illuminatesBoundary hW_body (by decide : 0 < 24) hill24
  exact ⟨hB0_empty, hG_pos, ⟨dir12, hdir12_ne, hQ_xray⟩, fun dir4 ↦ lower_bound_xray hW_body dir4,
    ⟨dir24, hdir24_ne, hill24.2⟩, ⟨r, hr0, hr1, v, hcov⟩⟩

end

end ConstantWidth5D
