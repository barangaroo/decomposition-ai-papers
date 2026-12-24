import Solution.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise ENNReal

namespace HadwigerHighDim

namespace Theorem2

noncomputable section

/-- Volume of `{0}` in `ℝⁿ` (`n ≥ 1`) is zero (via scaling invariance). -/
lemma volume_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    volume ({(0 : Rn n)} : Set (Rn n)) = 0 := by
  have hfix : (fun x : Rn n ↦ (1 / 2 : ℝ) • x) '' ({(0 : Rn n)} : Set (Rn n)) = {0} := by
    ext z; simp
  have heq : volume ({(0 : Rn n)} : Set (Rn n)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume ({(0 : Rn n)} : Set (Rn n)) := by
    conv_lhs => rw [← hfix]
    exact volume_smul_image_of_nonneg (by norm_num) {0}
  have hfin : volume ({(0 : Rn n)} : Set (Rn n)) ≠ ⊤ :=
    (isCompact_singleton.measure_lt_top).ne
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpow_lt : (1 / 2 : ℝ) ^ n < 1 := by
    have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith [pow_one (1 / 2 : ℝ)]
  have hz : (volume ({(0 : Rn n)} : Set (Rn n))).toReal = 0 := by
    nlinarith [ENNReal.toReal_nonneg (a := volume ({(0 : Rn n)} : Set (Rn n)))]
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hfin

/-- **Lemma 3.1 (Radial Intersection Lemma)**:
For centrally symmetric `K = -K ⊂ ℝⁿ` with `vol(K) = 1`, `α > 0`, `R > α`, and `w` with
`0 < ρ = ‖w‖_K < R + α`, letting `s = min α ((R + α - ρ) / 2)`, there exists `c` such that
`c + s K ⊆ (w + α K) ∩ (R K)`, hence `vol((w + α K) ∩ (R K)) ≥ s^n`. -/
lemma radial_intersection_volume {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) (hvol : volume K = 1)
    {α R : ℝ} (hα : 0 < α) (hR : α < R)
    {w : Rn n} (hρ0 : 0 < gauge K w) (hρ_lt : gauge K w < R + α) :
    ENNReal.ofReal ((min α ((R + α - gauge K w) / 2)) ^ n) ≤
      volume (((fun k : Rn n ↦ w + α • k) '' K) ∩ ((fun k : Rn n ↦ R • k) '' K)) := by
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  set ρ := gauge K w with hρ_def
  set s := min α ((R + α - ρ) / 2)
  have hs0 : 0 < s := lt_min hα (by linarith)
  have hball_vol : ∀ c : Rn n,
      volume ((fun k : Rn n ↦ c + s • k) '' K) = ENNReal.ofReal (s ^ n) := fun c ↦ by
    have heq : (fun k : Rn n ↦ c + s • k) '' K =
        (fun z : Rn n ↦ z + c) '' ((fun k : Rn n ↦ s • k) '' K) := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨s • k, ⟨k, hk, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, by abel⟩
    rw [heq, volume_translate_image, volume_smul_image_of_nonneg hs0.le, hvol, mul_one]
  suffices h : ∃ c : Rn n,
      (fun k : Rn n ↦ c + s • k) '' K ⊆
        ((fun k : Rn n ↦ w + α • k) '' K) ∩ ((fun k : Rn n ↦ R • k) '' K) by
    obtain ⟨c, hc⟩ := h
    rw [← hball_vol c]
    exact measure_mono hc
  by_cases hcase : ρ + α ≤ R
  · have hs_eq : s = α := min_eq_left (by linarith)
    refine ⟨w, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨k, hk, by rw [hs_eq]⟩, ?_⟩
    rw [mem_smul_iff_gauge_le hK h0 (by linarith)]
    have htri := gauge_add_le_of_body hK h0 w (s • k)
    rw [gauge_smul_of_nonneg hs0.le, smul_eq_mul] at htri
    have hk1 : gauge K k ≤ 1 := (gauge_le_one_iff hK h0 k).mpr hk
    nlinarith
  · push Not at hcase
    have hs_eq : s = (R + α - ρ) / 2 := min_eq_right (by linarith)
    let c : Rn n := ((R - α + ρ) / (2 * ρ)) • w
    have hcoef_pos : 0 < (R - α + ρ) / (2 * ρ) := div_pos (by linarith) (by linarith)
    have hgc : gauge K c = (R - α + ρ) / 2 := by
      dsimp only [c]
      rw [gauge_smul_of_nonneg hcoef_pos.le, smul_eq_mul, ← hρ_def]
      field_simp [hρ0.ne']
    have hcw : c - w = -(((ρ + α - R) / (2 * ρ)) • w) := by
      dsimp only [c]
      have hsub : (R - α + ρ) / (2 * ρ) - 1 = -((ρ + α - R) / (2 * ρ)) := by
        field_simp [hρ0.ne']; ring
      calc ((R - α + ρ) / (2 * ρ)) • w - w
          = ((R - α + ρ) / (2 * ρ)) • w - (1 : ℝ) • w := by rw [one_smul]
        _ = ((R - α + ρ) / (2 * ρ) - 1) • w := (sub_smul _ _ _).symm
        _ = -(((ρ + α - R) / (2 * ρ)) • w) := by rw [hsub, neg_smul]
    have hgcw : gauge K (c - w) = (ρ + α - R) / 2 := by
      have hpos2 : 0 < (ρ + α - R) / (2 * ρ) := div_pos (by linarith) (by linarith)
      rw [hcw, gauge_neg_of_symm hK_symm, gauge_smul_of_nonneg hpos2.le, smul_eq_mul, ← hρ_def]
      field_simp [hρ0.ne']
    refine ⟨c, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hk1 : gauge K k ≤ 1 := (gauge_le_one_iff hK h0 k).mpr hk
    constructor
    · refine ⟨α⁻¹ • (c - w + s • k), ?_, ?_⟩
      · rw [← gauge_le_one_iff hK h0, gauge_smul_of_nonneg (inv_nonneg.mpr hα.le), smul_eq_mul]
        have htri := gauge_add_le_of_body hK h0 (c - w) (s • k)
        rw [gauge_smul_of_nonneg hs0.le, smul_eq_mul, hgcw] at htri
        have hleα : gauge K (c - w + s • k) ≤ α := by nlinarith
        calc α⁻¹ * gauge K (c - w + s • k) ≤ α⁻¹ * α :=
              mul_le_mul_of_nonneg_left hleα (inv_nonneg.mpr hα.le)
          _ = 1 := inv_mul_cancel₀ hα.ne'
      · dsimp only
        rw [smul_inv_smul₀ hα.ne']
        abel
    · rw [mem_smul_iff_gauge_le hK h0 (by linarith)]
      have htri := gauge_add_le_of_body hK h0 c (s • k)
      rw [gauge_smul_of_nonneg hs0.le, smul_eq_mul, hgc] at htri
      nlinarith

/-- Volume of a Minkowski shell `{w | u < gauge K w ≤ v}` when `vol(K) = 1`. -/
lemma volume_gauge_Ioc {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (hvol : volume K = 1)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    volume {w : Rn n | u < gauge K w ∧ gauge K w ≤ v} = ENNReal.ofReal (v ^ n - u ^ n) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hset : {w : Rn n | u < gauge K w ∧ gauge K w ≤ v} =
      ((fun z : Rn n ↦ v • z) '' K) \ ((fun z : Rn n ↦ u • z) '' K) := by
    ext w
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_smul_iff_gauge_le hK h0 hv,
      mem_smul_iff_gauge_le hK h0 hu, not_le]
    exact and_comm
  have hsub : (fun z : Rn n ↦ u • z) '' K ⊆ (fun z : Rn n ↦ v • z) '' K := by
    intro w hw
    rw [mem_smul_iff_gauge_le hK h0 hu] at hw
    rw [mem_smul_iff_gauge_le hK h0 hv]
    exact hw.trans huv
  have hKu : IsConvexBody ((fun z : Rn n ↦ u • z) '' K) := isConvexBody_smul hK hu
  rw [hset, measure_sdiff hsub hKu.measurableSet.nullMeasurableSet (volume_convexBody_ne_top hKu),
    volume_smul_image_of_nonneg hv.le, volume_smul_image_of_nonneg hu.le, hvol, mul_one, mul_one,
    ← ENNReal.ofReal_sub _ (by positivity)]

lemma volume_gauge_eq_zero {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) {v : ℝ} (hv : 0 < v) :
    volume {w : Rn n | gauge K w = v} = 0 := by
  have hset : {w : Rn n | gauge K w = v} = frontier ((fun z : Rn n ↦ v • z) '' K) := by
    rw [convexBody_frontier_eq (isConvexBody_smul hK hv), interior_smul_image hv]
    ext w
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_smul_iff_gauge_le hK h0 hv,
      mem_smul_interior_iff_gauge_lt hK h0 hv, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [hset]
  exact volume_frontier_eq_zero (isConvexBody_smul hK hv)

lemma volume_gauge_Ioo {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (hvol : volume K = 1)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    volume {w : Rn n | u < gauge K w ∧ gauge K w < v} = ENNReal.ofReal (v ^ n - u ^ n) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hdiff : {w : Rn n | u < gauge K w ∧ gauge K w ≤ v} \
      {w : Rn n | u < gauge K w ∧ gauge K w < v} ⊆ {w : Rn n | gauge K w = v} := by
    rintro w ⟨⟨_, hle⟩, hnot⟩
    simp only [mem_ofPred_eq, not_and, not_lt] at hnot ⊢
    exact le_antisymm hle (hnot ‹u < gauge K w›)
  have hsub : {w : Rn n | u < gauge K w ∧ gauge K w < v} ⊆
      {w : Rn n | u < gauge K w ∧ gauge K w ≤ v} :=
    fun w ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩
  have hopen : IsOpen {w : Rn n | u < gauge K w ∧ gauge K w < v} :=
    (isOpen_lt continuous_const (gauge_continuous hK h0)).inter
      (isOpen_lt (gauge_continuous hK h0) continuous_const)
  have h0diff : volume ({w : Rn n | u < gauge K w ∧ gauge K w ≤ v} \
      {w : Rn n | u < gauge K w ∧ gauge K w < v}) = 0 :=
    measure_mono_null hdiff (volume_gauge_eq_zero hK h0 hv)
  have hadd := measure_inter_add_sdiff (μ := volume) {w : Rn n | u < gauge K w ∧ gauge K w ≤ v}
    (t := {w : Rn n | u < gauge K w ∧ gauge K w < v}) hopen.measurableSet
  rw [inter_eq_right.mpr hsub, h0diff, add_zero] at hadd
  rw [hadd, volume_gauge_Ioc hK h0 hvol hu huv]

lemma lintegral_pow_deriv_Ioc {n : ℕ} (hn : 1 ≤ n) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫⁻ ρ in Ioc u v, ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1)) ∂volume =
      ENNReal.ofReal (v ^ n - u ^ n) := by
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (n : ℝ) * ρ ^ (n - 1)) (Icc u v) :=
    (continuous_const.mul (continuous_pow (n - 1))).continuousOn
  have hnonneg : ∀ ρ ∈ Ioc u v, 0 ≤ (n : ℝ) * ρ ^ (n - 1) := fun ρ hρ ↦ by
    have : 0 ≤ ρ := hu.trans hρ.1.le
    positivity
  have hint : IntegrableOn (fun ρ : ℝ ↦ (n : ℝ) * ρ ^ (n - 1)) (Ioc u v) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
  congr 1
  rw [← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ uIcc u v, HasDerivAt (fun ρ : ℝ ↦ ρ ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
    fun x _ ↦ by simpa using hasDerivAt_pow n x
  have hint_iv : IntervalIntegrable (fun ρ : ℝ ↦ (n : ℝ) * ρ ^ (n - 1)) volume u v :=
    (continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable u v
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv

/-- **Radial Pushforward Lemma**: The pushforward of Lebesgue measure on `{w | a < ‖w‖_K < b}`
under `w ↦ ‖w‖_K` equals `n ρ^{n-1} dρ` on `(a, b)` when `vol(K) = 1`. -/
lemma lintegral_radial_shell {n : ℕ} (hn : 1 ≤ n) {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (hvol : volume K = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in {w : Rn n | a < gauge K w ∧ gauge K w < b}, f (gauge K w) ∂volume =
      ∫⁻ ρ in Ioo a b, f ρ * ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1)) ∂volume := by
  let W : Set (Rn n) := {w : Rn n | a < gauge K w ∧ gauge K w < b}
  let μ : Measure ℝ := Measure.map (gauge K) (volume.restrict W)
  let ν : Measure ℝ :=
    (volume.restrict (Ioo a b)).withDensity (fun ρ ↦ ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1)))
  have hμ_univ : μ univ = ENNReal.ofReal (b ^ n - a ^ n) := by
    rw [Measure.map_apply (gauge_continuous hK h0).measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact volume_gauge_Ioo hK h0 hvol ha hab.le
  have hν_Ioo : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      ∫⁻ ρ in Ioo u v, ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1)) ∂volume =
        ENNReal.ofReal (v ^ n - u ^ n) := by
    intro u v hu huv
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact lintegral_pow_deriv_Ioc hn hu huv
  have hν_univ : ν univ = ENNReal.ofReal (b ^ n - a ^ n) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hν_Ioo ha.le hab.le
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμν : μ = ν := by
    refine Measure.ext_of_Ioc_finite μ ν (by rw [hμ_univ, hν_univ]) fun x y hxy ↦ ?_
    rw [Measure.map_apply (gauge_continuous hK h0).measurable measurableSet_Ioc,
      Measure.restrict_apply ((gauge_continuous hK h0).measurable measurableSet_Ioc),
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    let u : ℝ := max x a
    let v : ℝ := min y b
    by_cases hvu : v ≤ u
    · have hL : gauge K ⁻¹' Ioc x y ∩ W = ∅ := by
        ext w; simp only [mem_inter_iff, mem_preimage, mem_Ioc, W, mem_ofPred_eq,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have hlt : u < gauge K w := max_lt h1 h3
        have hle : gauge K w ≤ v := le_min h2 h4.le
        linarith
      have hR : Ioc x y ∩ Ioo a b = ∅ := by
        ext ρ; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have hlt : u < ρ := max_lt h1 h3
        have hle : ρ ≤ v := le_min h2 h4.le
        linarith
      rw [hL, hR, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
    · push Not at hvu
      have hu_pos : 0 < u := lt_of_lt_of_le ha (le_max_right x a)
      by_cases hyb : y < b
      · have hv_eq : v = y := min_eq_left hyb.le
        have hL : gauge K ⁻¹' Ioc x y ∩ W = {w : Rn n | u < gauge K w ∧ gauge K w ≤ v} := by
          ext w; simp only [mem_inter_iff, mem_preimage, mem_Ioc, W, mem_ofPred_eq, u, v, hv_eq,
            max_lt_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
          · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h3, lt_of_le_of_lt h2 hyb⟩⟩
        have hR : Ioc x y ∩ Ioo a b = Ioc u v := by
          ext ρ; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, u, v, hv_eq, max_lt_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
          · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h3, lt_of_le_of_lt h2 hyb⟩⟩
        rw [hL, hR, volume_gauge_Ioc hK h0 hvol hu_pos hvu.le,
          lintegral_pow_deriv_Ioc hn hu_pos.le hvu.le]
      · push Not at hyb
        have hv_eq : v = b := min_eq_right hyb
        have hL : gauge K ⁻¹' Ioc x y ∩ W = {w : Rn n | u < gauge K w ∧ gauge K w < v} := by
          ext w; simp only [mem_inter_iff, mem_preimage, mem_Ioc, W, mem_ofPred_eq, u, v, hv_eq,
            max_lt_iff]
          constructor
          · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, h4⟩
          · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, h4.le.trans hyb⟩, ⟨h3, h4⟩⟩
        have hR : Ioc x y ∩ Ioo a b = Ioo u v := by
          ext ρ; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, u, v, hv_eq, max_lt_iff]
          constructor
          · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, h4⟩
          · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, h4.le.trans hyb⟩, ⟨h3, h4⟩⟩
        rw [hL, hR, volume_gauge_Ioo hK h0 hvol hu_pos hvu.le, hν_Ioo hu_pos.le hvu.le]
  have h1 : ∫⁻ w in W, f (gauge K w) ∂volume = ∫⁻ ρ, f ρ ∂μ := by
    rw [lintegral_map hf (gauge_continuous hK h0).measurable]
  rw [h1, hμν]
  dsimp only [ν]
  have hdens_meas : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_pow (n - 1))).measurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hf.aemeasurable]
  congr 1; ext ρ; exact mul_comm _ _

/-- Probabilistic expectation step of Theorem 2: for fixed small `ε > 0`, there exists a tuple
`t : Fin M_p → Rn n` with `t i ≠ 0` for all `i` whose uncovered open shell volume satisfies
`vol(V t) < targetR`. -/
private lemma symm_radial_shell_exists_tuple {n : ℕ} (hn : 3 ≤ n) {K' : Set (Rn n)}
    (hK' : IsConvexBody K') (hK'_symm : IsSymm K') (hvol' : volume K' = 1)
    {γ R ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hε0 : 0 < ε)
    (hα_gt_γ : γ < 1 - ε - γ) (hα_lt_R : 1 - ε - γ < R)
    (hRα_gt : 1 + γ < R + (1 - ε - γ))
    (hp_lt : 2 * ((1 - γ) / R) ^ n < 1)
    {M_p B : ℕ}
    (hIε_lt : (2 * M_p : ℝ) + (1 / γ ^ n) *
      (∫ ρ in (1 - γ)..(1 + γ),
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - ε - γ) ((R + 1 - ε - γ - ρ) / 2) / R) ^ n) ^ M_p) < (B : ℝ) + 2) :
    let α := 1 - ε - γ
    let W₀ : Set (Rn n) := {w : Rn n | 1 - γ < gauge K' w ∧ gauge K' w < 1 + γ}
    let αK : Set (Rn n) := (fun x : Rn n ↦ α • x) '' K'
    let V : (Fin M_p → Rn n) → Set (Rn n) := fun t ↦
      W₀ \ ⋃ i : Fin M_p, ((fun x : Rn n ↦ t i + x) '' αK ∪ (fun x : Rn n ↦ -t i + x) '' αK)
    ∃ t : Fin M_p → Rn n, (∀ i, t i ≠ 0) ∧
      volume (V t) < ENNReal.ofReal (((B : ℝ) + 2 - (2 * M_p : ℝ)) * γ ^ n) := by
  intro α W₀ αK V
  have h0 : (0 : Rn n) ∈ interior K' := zero_mem_interior_of_symm hK' hK'_symm
  have hα_pos : 0 < α := lt_trans hγ0 hα_gt_γ
  have hR_pos : 0 < R := lt_trans hα_pos hα_lt_R
  have h1mg_pos : 0 < 1 - γ := by linarith
  have h1mg_lt : 1 - γ < 1 + γ := by linarith
  let RK : Set (Rn n) := (fun x : Rn n ↦ R • x) '' K'
  have hRK_vol : volume RK = ENNReal.ofReal (R ^ n) := by
    rw [volume_smul_image_of_nonneg hR_pos.le, hvol', mul_one]
  let μ₀ : Measure (Rn n) := (ENNReal.ofReal (R ^ n))⁻¹ • volume.restrict RK
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hRK_vol]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top⟩
  let μ_prod : Measure (Fin M_p → Rn n) := Measure.pi fun _ : Fin M_p ↦ μ₀
  have hW₀_open : IsOpen W₀ :=
    (isOpen_lt continuous_const (gauge_continuous hK' h0)).inter
      (isOpen_lt (gauge_continuous hK' h0) continuous_const)
  have hαK_closed : IsClosed αK := (isConvexBody_smul hK' hα_pos).isClosed
  let goodPair : Set (Rn n × (Fin M_p → Rn n)) :=
    {p | p.1 ∈ W₀ ∧ ∀ i : Fin M_p, p.1 - p.2 i ∉ αK ∧ p.1 + p.2 i ∉ αK}
  have hgood_open : IsOpen goodPair := by
    have h1 : IsOpen {p : Rn n × (Fin M_p → Rn n) | p.1 ∈ W₀} :=
      hW₀_open.preimage continuous_fst
    have h2 : IsOpen {p : Rn n × (Fin M_p → Rn n) |
        ∀ i : Fin M_p, p.1 - p.2 i ∉ αK ∧ p.1 + p.2 i ∉ αK} := by
      have heq : {p : Rn n × (Fin M_p → Rn n) |
          ∀ i : Fin M_p, p.1 - p.2 i ∉ αK ∧ p.1 + p.2 i ∉ αK} =
          ⋂ i : Fin M_p,
            ((fun p : Rn n × (Fin M_p → Rn n) ↦ p.1 - p.2 i) ⁻¹' αKᶜ) ∩
            ((fun p : Rn n × (Fin M_p → Rn n) ↦ p.1 + p.2 i) ⁻¹' αKᶜ) := by
        ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hc1 : Continuous fun p : Rn n × (Fin M_p → Rn n) ↦ p.1 - p.2 i :=
        continuous_fst.sub ((continuous_apply i).comp continuous_snd)
      have hc2 : Continuous fun p : Rn n × (Fin M_p → Rn n) ↦ p.1 + p.2 i :=
        continuous_fst.add ((continuous_apply i).comp continuous_snd)
      exact (hαK_closed.isOpen_compl.preimage hc1).inter (hαK_closed.isOpen_compl.preimage hc2)
    exact h1.inter h2
  have hV_eq_slice : ∀ t w, w ∈ V t ↔ (w, t) ∈ goodPair := by
    intro t w
    simp only [V, goodPair, Set.mem_sdiff, mem_iUnion, mem_union, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hnot⟩
      refine ⟨hw, fun i ↦ ⟨fun hmem ↦ hnot ⟨i, Or.inl ⟨w - t i, hmem, by abel⟩⟩,
        fun hmem ↦ hnot ⟨i, Or.inr ⟨w + t i, hmem, by abel⟩⟩⟩⟩
    · rintro ⟨hw, hall⟩
      refine ⟨hw, fun hmem ↦ ?_⟩
      obtain ⟨i, ⟨x, hx, hxeq⟩ | ⟨x, hx, hxeq⟩⟩ := hmem
      · exact (hall i).1 (by
          have : w - t i = x := by rw [← hxeq]; abel
          rwa [this])
      · exact (hall i).2 (by
          have : w + t i = x := by rw [← hxeq]; abel
          rwa [this])
  have hsingle_miss : ∀ w ∈ W₀,
      μ₀ {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK} ≤
        ENNReal.ofReal (1 - 2 * (min α ((R + α - gauge K' w) / 2) / R) ^ n) := by
    intro w hw
    have hρ_lo : 1 - γ < gauge K' w := hw.1
    have hρ_hi : gauge K' w < 1 + γ := hw.2
    have hρ_pos : 0 < gauge K' w := lt_trans h1mg_pos hρ_lo
    let Epos : Set (Rn n) := {x : Rn n | w - x ∈ αK}
    let Eneg : Set (Rn n) := {x : Rn n | w + x ∈ αK}
    have hEpos_closed : IsClosed Epos := hαK_closed.preimage (continuous_const.sub continuous_id)
    have hEneg_closed : IsClosed Eneg := hαK_closed.preimage (continuous_const.add continuous_id)
    have hdisj : Disjoint Epos Eneg := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : gauge K' (w - x) ≤ α := (mem_smul_iff_gauge_le hK' h0 hα_pos _).mp hx1
      have h2 : gauge K' (w + x) ≤ α := (mem_smul_iff_gauge_le hK' h0 hα_pos _).mp hx2
      have hw_eq : w = (1 / 2 : ℝ) • ((w - x) + (w + x)) := by
        have hadd : (w - x) + (w + x) = (2 : ℝ) • w := by rw [two_smul]; abel
        rw [hadd, smul_smul]; norm_num
      have hgw : gauge K' w ≤ α := by
        conv_lhs => rw [hw_eq]
        rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul]
        linarith [gauge_add_le_of_body hK' h0 (w - x) (w + x)]
      linarith
    have hEpos_eq : Epos = (fun k : Rn n ↦ w + α • k) '' K' := by
      ext x
      simp only [Epos, αK, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨k, hk, hkx⟩
        refine ⟨-k, hK'_symm k hk, ?_⟩
        rw [smul_neg, hkx]; abel
      · rintro ⟨k, hk, rfl⟩
        refine ⟨-k, hK'_symm k hk, ?_⟩
        rw [smul_neg]; abel
    have hEneg_eq : Eneg = (fun z : Rn n ↦ -z) '' Epos := by
      ext x
      simp only [Eneg, Epos, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨-x, by simpa [sub_neg_eq_add] using hx, neg_neg x⟩
      · rintro ⟨y, hy, rfl⟩
        show w + -y ∈ αK
        rwa [← sub_eq_add_neg]
    have hRK_symm : IsSymm RK := isSymm_smul hK'_symm R
    have hvol_neg : volume (Eneg ∩ RK) = volume (Epos ∩ RK) := by
      have hset : Eneg ∩ RK = (fun z : Rn n ↦ -z) '' (Epos ∩ RK) := by
        ext x
        simp only [mem_inter_iff, hEneg_eq, mem_image]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hxRK⟩
          exact ⟨y, ⟨hy, by simpa using hRK_symm (-y) hxRK⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hyRK⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, hRK_symm y hyRK⟩
      rw [hset, volume_neg_image]
    have hμ_Epos : μ₀ Epos = (ENNReal.ofReal (R ^ n))⁻¹ * volume (Epos ∩ RK) := by
      simp only [μ₀, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hEpos_closed.measurableSet]
    have hμ_Eneg : μ₀ Eneg = μ₀ Epos := by
      simp only [μ₀, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hEneg_closed.measurableSet, hvol_neg, hμ_Epos]
    have hμ_union : μ₀ (Epos ∪ Eneg) =
        (ENNReal.ofReal (R ^ n))⁻¹ * (2 * volume (Epos ∩ RK)) := by
      rw [measure_union hdisj hEneg_closed.measurableSet, hμ_Eneg, hμ_Epos, ← two_mul,
        mul_left_comm]
    have hrad := radial_intersection_volume hK' hK'_symm hvol' hα_pos hα_lt_R hρ_pos
      (lt_trans hρ_hi hRα_gt)
    rw [← hEpos_eq] at hrad
    set s := min α ((R + α - gauge K' w) / 2)
    have hs0 : 0 ≤ s := le_min hα_pos.le (by linarith)
    have hhit_ge : ENNReal.ofReal (2 * (s / R) ^ n) ≤ μ₀ (Epos ∪ Eneg) := by
      rw [hμ_union]
      have h1' : ENNReal.ofReal (2 * (s / R) ^ n) =
          (ENNReal.ofReal (R ^ n))⁻¹ * (2 * ENNReal.ofReal (s ^ n)) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow]; ring
      rw [h1']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad bot_le) bot_le
    have hcompl_eq : {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK} = (Epos ∪ Eneg)ᶜ := by
      ext x; simp [Epos, Eneg]
    rw [hcompl_eq, prob_compl_eq_one_sub (hEpos_closed.union hEneg_closed).measurableSet]
    calc (1 : ℝ≥0∞) - μ₀ (Epos ∪ Eneg)
        ≤ 1 - ENNReal.ofReal (2 * (s / R) ^ n) := tsub_le_tsub_left hhit_ge 1
      _ = ENNReal.ofReal (1 - 2 * (s / R) ^ n) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  let F_eps : ℝ → ℝ := fun ρ ↦
    (n : ℝ) * ρ ^ (n - 1) * (1 - 2 * (min α ((R + α - ρ) / 2) / R) ^ n) ^ M_p
  have hE_vol : ∫⁻ t, volume (V t) ∂μ_prod ≤
      ENNReal.ofReal (∫ ρ in (1 - γ)..(1 + γ), F_eps ρ) := by
    have hV_lint : ∀ t, volume (V t) =
        ∫⁻ w, goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t) ∂volume := by
      intro t
      have hind : (fun w ↦ goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t)) =
          (V t).indicator (1 : Rn n → ℝ≥0∞) := by
        ext w
        by_cases h : w ∈ V t
        · have h' : (w, t) ∈ goodPair := (hV_eq_slice t w).mp h
          simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
        · have h' : (w, t) ∉ goodPair := fun hg ↦ h ((hV_eq_slice t w).mpr hg)
          simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      rw [hind, lintegral_indicator_one]
      have hVt_open : IsOpen (V t) := by
        refine hW₀_open.sdiff (isClosed_iUnion_of_finite fun i ↦ ?_)
        have hc1 : IsClosed ((fun x : Rn n ↦ t i + x) '' αK) :=
          ((isConvexBody_smul hK' hα_pos).isCompact.image (continuous_const.add continuous_id)).isClosed
        have hc2 : IsClosed ((fun x : Rn n ↦ -t i + x) '' αK) :=
          ((isConvexBody_smul hK' hα_pos).isCompact.image (continuous_const.add continuous_id)).isClosed
        exact hc1.union hc2
      exact hVt_open.measurableSet
    simp_rw [hV_lint]
    have hmeas_ind : Measurable (goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞)) :=
      measurable_const.indicator hgood_open.measurableSet
    have hswap : ∫⁻ t, ∫⁻ w, goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t) ∂volume ∂μ_prod =
        ∫⁻ w, ∫⁻ t, goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t) ∂μ_prod ∂volume :=
      lintegral_lintegral_swap (f := fun t w ↦ goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t))
        (hmeas_ind.comp measurable_swap).aemeasurable
    rw [hswap]
    have hinner_eq : ∀ w,
        ∫⁻ t, goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t) ∂μ_prod =
          W₀.indicator (fun w ↦ (μ₀ {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK}) ^ M_p) w := by
      intro w
      by_cases hw : w ∈ W₀
      · rw [Set.indicator_of_mem hw]
        let S : Set (Rn n) := {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK}
        have hS_meas : MeasurableSet S :=
          ((hαK_closed.isOpen_compl.preimage (continuous_const.sub continuous_id)).inter
            (hαK_closed.isOpen_compl.preimage (continuous_const.add continuous_id))).measurableSet
        have hslice : (fun t ↦ goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t)) =
            (Set.univ.pi fun _ : Fin M_p ↦ S).indicator (1 : (Fin M_p → Rn n) → ℝ≥0∞) := by
          ext t
          have hiff : (w, t) ∈ goodPair ↔ t ∈ Set.univ.pi fun _ : Fin M_p ↦ S := by
            simp [goodPair, S, hw]
          by_cases h : (w, t) ∈ goodPair
          · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
          · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
        rw [hslice, lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hS_meas), Measure.pi_pi]
        simp [S]
      · rw [Set.indicator_of_notMem hw]
        have hzero : ∀ t, goodPair.indicator (1 : Rn n × (Fin M_p → Rn n) → ℝ≥0∞) (w, t) = 0 :=
          fun t ↦ Set.indicator_of_notMem (fun hg ↦ hw hg.1) _
        simp [hzero]
    simp_rw [hinner_eq]
    rw [lintegral_indicator hW₀_open.measurableSet]
    let g_rad : ℝ → ℝ≥0∞ := fun ρ ↦
      ENNReal.ofReal ((1 - 2 * (min α ((R + α - ρ) / 2) / R) ^ n) ^ M_p)
    have hg_meas : Measurable g_rad := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      refine Continuous.measurable ?_
      refine (continuous_const.sub (continuous_const.mul ?_)).pow M_p
      refine (Continuous.div_const (continuous_const.min ?_) R).pow n
      exact (continuous_const.sub continuous_id).div_const 2
    have hle_rad : ∫⁻ w in W₀, (μ₀ {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK}) ^ M_p ∂volume ≤
        ∫⁻ w in W₀, g_rad (gauge K' w) ∂volume := by
      refine setLIntegral_mono_ae
        (hg_meas.comp (gauge_continuous hK' h0).measurable).aemeasurable
        (Eventually.of_forall fun w hw ↦ ?_)
      have h1 := hsingle_miss w hw
      have h2 : (μ₀ {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK}) ^ M_p ≤
          (ENNReal.ofReal (1 - 2 * (min α ((R + α - gauge K' w) / 2) / R) ^ n)) ^ M_p :=
        pow_le_pow_left' h1 M_p
      have hs_le : min α ((R + α - gauge K' w) / 2) ≤ 1 - γ :=
        (min_le_left _ _).trans (by linarith)
      have hs_nn : 0 ≤ min α ((R + α - gauge K' w) / 2) :=
        le_min hα_pos.le (by linarith [hw.2])
      have hbase_nn : 0 ≤ 1 - 2 * (min α ((R + α - gauge K' w) / 2) / R) ^ n := by
        have hp : (min α ((R + α - gauge K' w) / 2) / R) ^ n ≤ ((1 - γ) / R) ^ n :=
          pow_le_pow_left₀ (div_nonneg hs_nn hR_pos.le)
            (div_le_div_of_nonneg_right hs_le hR_pos.le) n
        linarith
      rwa [← ENNReal.ofReal_pow hbase_nn] at h2
    calc ∫⁻ w in W₀, (μ₀ {x : Rn n | w - x ∉ αK ∧ w + x ∉ αK}) ^ M_p ∂volume
        ≤ ∫⁻ w in W₀, g_rad (gauge K' w) ∂volume := hle_rad
      _ = ∫⁻ ρ in Ioo (1 - γ) (1 + γ),
            g_rad ρ * ENNReal.ofReal ((n : ℝ) * ρ ^ (n - 1)) ∂volume :=
          lintegral_radial_shell (by omega) hK' h0 hvol' h1mg_pos h1mg_lt hg_meas
      _ = ENNReal.ofReal (∫ ρ in (1 - γ)..(1 + γ), F_eps ρ) := by
          rw [intervalIntegral.integral_of_le h1mg_lt.le]
          have hcont : ContinuousOn F_eps (Icc (1 - γ) (1 + γ)) := by
            refine Continuous.continuousOn ?_
            refine (continuous_const.mul (continuous_pow (n - 1))).mul ?_
            refine (continuous_const.sub (continuous_const.mul ?_)).pow M_p
            refine (Continuous.div_const (continuous_const.min ?_) R).pow n
            exact (continuous_const.sub continuous_id).div_const 2
          have hnn : ∀ ρ ∈ Ioc (1 - γ) (1 + γ), 0 ≤ F_eps ρ := fun ρ hρ ↦ by
            have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
            have hs_nn : 0 ≤ min α ((R + α - ρ) / 2) := le_min hα_pos.le (by linarith [hρ.2])
            have hs_le : min α ((R + α - ρ) / 2) ≤ 1 - γ := (min_le_left _ _).trans (by linarith)
            have hp : (min α ((R + α - ρ) / 2) / R) ^ n ≤ ((1 - γ) / R) ^ n :=
              pow_le_pow_left₀ (div_nonneg hs_nn hR_pos.le)
                (div_le_div_of_nonneg_right hs_le hR_pos.le) n
            have hbase_nn : 0 ≤ 1 - 2 * (min α ((R + α - ρ) / 2) / R) ^ n := by linarith
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ0 _))
              (pow_nonneg hbase_nn M_p)
          rw [ofReal_integral_eq_lintegral_ofReal
            (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          refine setLIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ ?_
          have hs_nn : 0 ≤ min α ((R + α - ρ) / 2) := le_min hα_pos.le (by linarith [hρ.2])
          have hs_le : min α ((R + α - ρ) / 2) ≤ 1 - γ := (min_le_left _ _).trans (by linarith)
          have hp : (min α ((R + α - ρ) / 2) / R) ^ n ≤ ((1 - γ) / R) ^ n :=
            pow_le_pow_left₀ (div_nonneg hs_nn hR_pos.le)
              (div_le_div_of_nonneg_right hs_le hR_pos.le) n
          have hbase_nn : 0 ≤ 1 - 2 * (min α ((R + α - ρ) / 2) / R) ^ n := by linarith
          dsimp only [g_rad, F_eps]
          rw [← ENNReal.ofReal_mul (pow_nonneg hbase_nn M_p), mul_comm]
  -- Existence of `t ∈ E₀` with `volume (V t) < ENNReal.ofReal targetR`.
  let E₀ : Set (Fin M_p → Rn n) := {t | ∀ i : Fin M_p, t i ≠ 0}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋂ i : Fin M_p, (fun t : Fin M_p → Rn n ↦ t i) ⁻¹' ({0}ᶜ) := by
      ext t; simp [E₀]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_singleton.isOpen_compl.measurableSet).preimage (measurable_pi_apply i)
  have hμ₀_zero : μ₀ {0} = 0 := by
    have hvol0 : volume ({(0 : Rn n)} : Set (Rn n)) = 0 := volume_singleton_zero (by omega)
    simp only [μ₀, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.singleton (0 : Rn n))]
    rw [measure_mono_null inter_subset_left hvol0, mul_zero]
  have hE₀_compl_zero : μ_prod E₀ᶜ = 0 := by
    have hsub : E₀ᶜ ⊆ ⋃ i : Fin M_p, (fun t : Fin M_p → Rn n ↦ t i) ⁻¹' {0} := by
      intro t ht
      simp only [E₀, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at ht
      obtain ⟨i, hi⟩ := ht
      exact mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hpre : (fun t : Fin M_p → Rn n ↦ t i) ⁻¹' {0} =
        Set.univ.pi (Function.update (fun _ : Fin M_p ↦ (univ : Set (Rn n))) i {0}) := by
      ext t; simp [Function.update]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hμ₀_zero]
  have hE₀_prob : μ_prod E₀ = 1 := by
    have h1 : μ_prod E₀ + μ_prod E₀ᶜ = μ_prod univ := measure_add_measure_compl hE₀_meas
    rw [hE₀_compl_zero, add_zero, measure_univ] at h1
    exact h1
  let targetR : ℝ := ((B : ℝ) + 2 - (2 * M_p : ℝ)) * γ ^ n
  have hlint_lt : ∫⁻ t in E₀, volume (V t) ∂μ_prod < ENNReal.ofReal targetR := by
    have hrestrict : ∫⁻ t in E₀, volume (V t) ∂μ_prod ≤ ∫⁻ t, volume (V t) ∂μ_prod :=
      setLIntegral_le_lintegral E₀ _
    have hlt_real : ∫ ρ in (1 - γ)..(1 + γ), F_eps ρ < targetR := by
      dsimp only [targetR]
      have hγn : 0 < γ ^ n := pow_pos hγ0 n
      have h1 : (1 / γ ^ n) * (∫ ρ in (1 - γ)..(1 + γ), F_eps ρ) < (B : ℝ) + 2 - 2 * M_p := by
        have hFeq : F_eps = fun ρ ↦ (n : ℝ) * ρ ^ (n - 1) *
            (1 - 2 * (min (1 - ε - γ) ((R + 1 - ε - γ - ρ) / 2) / R) ^ n) ^ M_p := by
          funext ρ
          dsimp only [F_eps, α]
          have hsub : R + (1 - ε - γ) - ρ = R + 1 - ε - γ - ρ := by ring
          rw [hsub]
        rw [hFeq]
        linarith [hIε_lt]
      have h2 := mul_lt_mul_of_pos_right h1 hγn
      have hcancel : (1 / γ ^ n) * (∫ ρ in (1 - γ)..(1 + γ), F_eps ρ) * γ ^ n =
          ∫ ρ in (1 - γ)..(1 + γ), F_eps ρ := by field_simp [hγn.ne']
      linarith
    have htarget_pos : 0 < targetR := by
      have hnn : 0 ≤ ∫ ρ in (1 - γ)..(1 + γ), F_eps ρ := by
        rw [intervalIntegral.integral_of_le h1mg_lt.le]
        refine setIntegral_nonneg measurableSet_Ioc fun ρ hρ ↦ ?_
        have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
        have hs_nn : 0 ≤ min α ((R + α - ρ) / 2) := le_min hα_pos.le (by linarith [hρ.2])
        have hs_le : min α ((R + α - ρ) / 2) ≤ 1 - γ := (min_le_left _ _).trans (by linarith)
        have hp : (min α ((R + α - ρ) / 2) / R) ^ n ≤ ((1 - γ) / R) ^ n :=
          pow_le_pow_left₀ (div_nonneg hs_nn hR_pos.le)
            (div_le_div_of_nonneg_right hs_le hR_pos.le) n
        have hbase_nn : 0 ≤ 1 - 2 * (min α ((R + α - ρ) / 2) / R) ^ n := by linarith
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ0 _))
          (pow_nonneg hbase_nn M_p)
      linarith
    exact lt_of_le_of_lt (hrestrict.trans hE_vol)
      ((ENNReal.ofReal_lt_ofReal_iff htarget_pos).mpr hlt_real)
  by_contra hall
  push Not at hall
  have hge : ENNReal.ofReal targetR ≤ ∫⁻ t in E₀, volume (V t) ∂μ_prod := by
    calc ENNReal.ofReal targetR
        = ENNReal.ofReal targetR * μ_prod E₀ := by rw [hE₀_prob, mul_one]
      _ = ∫⁻ _ in E₀, ENNReal.ofReal targetR ∂μ_prod := (setLIntegral_const E₀ _).symm
      _ ≤ ∫⁻ t in E₀, volume (V t) ∂μ_prod := setLIntegral_mono' hE₀_meas fun t ht ↦ hall t ht
  exact not_lt_of_ge hge hlint_lt

/-- Deterministic packing step of Theorem 2: given a nonzero tuple `t : Fin M_p → Rn n` with
`vol(V t) < ((B + 2) - 2 M_p) * γ^n`, maximal symmetric packing in `U` gives `B / 2` opposite pairs
illuminating `∂K'`. -/
private lemma symm_radial_shell_packing {n : ℕ} (hn : 3 ≤ n) {K' : Set (Rn n)}
    (hK' : IsConvexBody K') (hK'_symm : IsSymm K') (hvol' : volume K' = 1)
    {γ ε : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1 / 2) (hε0 : 0 < ε) (hα_gt_γ : γ < 1 - ε - γ)
    {M_p B : ℕ} (hB_even : Even B)
    (t : Fin M_p → Rn n) (htE₀ : ∀ i, t i ≠ 0)
    (ht_vol : volume ({w : Rn n | 1 - γ < gauge K' w ∧ gauge K' w < 1 + γ} \
        ⋃ i : Fin M_p,
          ((fun x : Rn n ↦ t i + x) '' ((fun x : Rn n ↦ (1 - ε - γ) • x) '' K') ∪
           (fun x : Rn n ↦ -t i + x) '' ((fun x : Rn n ↦ (1 - ε - γ) • x) '' K'))) <
      ENNReal.ofReal (((B : ℝ) + 2 - (2 * M_p : ℝ)) * γ ^ n)) :
    OppositePairIlluminates K' (B / 2) := by
  classical
  have h0 : (0 : Rn n) ∈ interior K' := zero_mem_interior_of_symm hK' hK'_symm
  set α : ℝ := 1 - ε - γ
  have hα_pos : 0 < α := lt_trans hγ0 hα_gt_γ
  let W₀ : Set (Rn n) := {w : Rn n | 1 - γ < gauge K' w ∧ gauge K' w < 1 + γ}
  let αK : Set (Rn n) := (fun x : Rn n ↦ α • x) '' K'
  let V : Set (Rn n) := W₀ \
    ⋃ i : Fin M_p, ((fun x : Rn n ↦ t i + x) '' αK ∪ (fun x : Rn n ↦ -t i + x) '' αK)
  let targetR : ℝ := ((B : ℝ) + 2 - (2 * M_p : ℝ)) * γ ^ n
  have ht_vol' : volume V < ENNReal.ofReal targetR := ht_vol
  let U : Set (Rn n) := frontier K' \
    ⋃ i : Fin M_p,
      ((fun k : Rn n ↦ t i + (1 - ε) • k) '' interior K' ∪
       (fun k : Rn n ↦ -t i + (1 - ε) • k) '' interior K')
  have hU_symm : ∀ z ∈ U, -z ∈ U := by
    rintro z ⟨hzfr, hznot⟩
    refine ⟨neg_mem_frontier_of_symm hK' hK'_symm hzfr, fun hmem ↦ hznot ?_⟩
    simp only [mem_iUnion, mem_union, mem_image] at hmem ⊢
    obtain ⟨i, ⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩⟩ := hmem
    · refine ⟨i, Or.inr ⟨-k, neg_mem_interior_of_symm hK'_symm hk, ?_⟩⟩
      rw [smul_neg]; calc -t i + -((1 - ε) • k) = -(t i + (1 - ε) • k) := by abel
        _ = -(-z) := by rw [hkeq]
        _ = z := neg_neg z
    · refine ⟨i, Or.inl ⟨-k, neg_mem_interior_of_symm hK'_symm hk, ?_⟩⟩
      rw [smul_neg]; calc t i + -((1 - ε) • k) = -(-t i + (1 - ε) • k) := by abel
        _ = -(-z) := by rw [hkeq]
        _ = z := neg_neg z
  let IsAdmZ : Finset (Rn n) → Prop := fun Z ↦
    (∀ z ∈ Z, z ∈ U) ∧
    (∀ z ∈ Z, -z ∈ Z) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
      Disjoint ((fun k : Rn n ↦ z₁ + γ • k) '' interior K')
               ((fun k : Rn n ↦ z₂ + γ • k) '' interior K'))
  have hZ_sub_V : ∀ z ∈ U, (fun k : Rn n ↦ z + γ • k) '' interior K' ⊆ V := by
    intro z hzU
    rintro _ ⟨k, hk, rfl⟩
    have hzfr : z ∈ frontier K' := hzU.1
    have hgz : gauge K' z = 1 := (gauge_eq_one_iff hK' h0 z).mpr hzfr
    have hgk : gauge K' k < 1 := (gauge_lt_one_iff hK' h0 k).mpr hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have htri : gauge K' z ≤ gauge K' (z + γ • k) + gauge K' (-(γ • k)) := by
        simpa [add_neg_cancel_right] using
          gauge_add_le_of_body hK' h0 (z + γ • k) (-(γ • k))
      rw [gauge_neg_of_symm hK'_symm, gauge_smul_of_nonneg hγ0.le, smul_eq_mul, hgz] at htri
      nlinarith
    · have htri := gauge_add_le_of_body hK' h0 z (γ • k)
      rw [gauge_smul_of_nonneg hγ0.le, smul_eq_mul, hgz] at htri
      nlinarith
    · intro hmem
      simp only [mem_iUnion, mem_union, mem_image] at hmem
      obtain ⟨i, ⟨_, ⟨k₂, hk₂, rfl⟩, heq⟩ | ⟨_, ⟨k₂, hk₂, rfl⟩, heq⟩⟩ := hmem
      · have hdiff : z - t i = α • k₂ + -(γ • k) := by
          have h1 : z + γ • k = t i + α • k₂ := heq.symm
          calc z - t i = (z + γ • k) - (t i + γ • k) := by abel
            _ = (t i + α • k₂) - (t i + γ • k) := by rw [h1]
            _ = α • k₂ + -(γ • k) := by abel
        have hg_lt : gauge K' (z - t i) < 1 - ε := by
          rw [hdiff]
          have htri := gauge_add_le_of_body hK' h0 (α • k₂) (-(γ • k))
          rw [gauge_neg_of_symm hK'_symm, gauge_smul_of_nonneg hα_pos.le,
            gauge_smul_of_nonneg hγ0.le, smul_eq_mul, smul_eq_mul] at htri
          have hk₂1 : gauge K' k₂ ≤ 1 := (gauge_le_one_iff hK' h0 k₂).mpr hk₂
          nlinarith
        have h1me : 0 < 1 - ε := by linarith
        apply hzU.2
        refine mem_iUnion.mpr ⟨i, Or.inl ⟨(1 - ε)⁻¹ • (z - t i), ?_, ?_⟩⟩
        · rw [← gauge_lt_one_iff hK' h0, gauge_smul_of_nonneg (inv_nonneg.mpr h1me.le), smul_eq_mul]
          calc (1 - ε)⁻¹ * gauge K' (z - t i) < (1 - ε)⁻¹ * (1 - ε) :=
                mul_lt_mul_of_pos_left hg_lt (inv_pos.mpr h1me)
            _ = 1 := inv_mul_cancel₀ h1me.ne'
        · dsimp only; rw [smul_inv_smul₀ h1me.ne']; abel
      · have hdiff : z - -t i = α • k₂ + -(γ • k) := by
          have h1 : z + γ • k = -t i + α • k₂ := heq.symm
          calc z - -t i = (z + γ • k) - (-t i + γ • k) := by abel
            _ = (-t i + α • k₂) - (-t i + γ • k) := by rw [h1]
            _ = α • k₂ + -(γ • k) := by abel
        have hg_lt : gauge K' (z - -t i) < 1 - ε := by
          rw [hdiff]
          have htri := gauge_add_le_of_body hK' h0 (α • k₂) (-(γ • k))
          rw [gauge_neg_of_symm hK'_symm, gauge_smul_of_nonneg hα_pos.le,
            gauge_smul_of_nonneg hγ0.le, smul_eq_mul, smul_eq_mul] at htri
          have hk₂1 : gauge K' k₂ ≤ 1 := (gauge_le_one_iff hK' h0 k₂).mpr hk₂
          nlinarith
        have h1me : 0 < 1 - ε := by linarith
        apply hzU.2
        refine mem_iUnion.mpr ⟨i, Or.inr ⟨(1 - ε)⁻¹ • (z - -t i), ?_, ?_⟩⟩
        · rw [← gauge_lt_one_iff hK' h0, gauge_smul_of_nonneg (inv_nonneg.mpr h1me.le), smul_eq_mul]
          calc (1 - ε)⁻¹ * gauge K' (z - -t i) < (1 - ε)⁻¹ * (1 - ε) :=
                mul_lt_mul_of_pos_left hg_lt (inv_pos.mpr h1me)
            _ = 1 := inv_mul_cancel₀ h1me.ne'
        · dsimp only; rw [smul_inv_smul₀ h1me.ne']; abel
  have hZ_vol_bound : ∀ Z : Finset (Rn n), IsAdmZ Z →
      (Z.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ n) ≤ volume V := by
    intro Z hZ
    let g : Rn n → Set (Rn n) := fun z ↦ (fun k : Rn n ↦ z + γ • k) '' interior K'
    have hg_open : ∀ z, IsOpen (g z) := fun z ↦ by
      let e : Rn n ≃ₜ Rn n := (Homeomorph.smulOfNeZero γ hγ0.ne').trans (Homeomorph.addLeft z)
      exact e.isOpenMap _ isOpen_interior
    have hg_vol : ∀ z, volume (g z) = ENNReal.ofReal (γ ^ n) := fun z ↦ by
      have heq : g z = (fun w : Rn n ↦ w + z) '' ((fun k : Rn n ↦ γ • k) '' interior K') := by
        ext w; simp only [g, mem_image]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨γ • k, ⟨k, hk, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, by abel⟩
      rw [heq, volume_translate_image, volume_smul_image_of_nonneg hγ0.le,
        volume_interior_eq hK', hvol', mul_one]
    have hmeas : volume (⋃ z ∈ Z, g z) = (Z.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ n) := by
      rw [measure_biUnion_finset (fun z₁ hz₁ z₂ hz₂ hne ↦ hZ.2.2 z₁ hz₁ z₂ hz₂ hne)
        (fun z _ ↦ (hg_open z).measurableSet)]
      calc ∑ z ∈ Z, volume (g z) = ∑ _z ∈ Z, ENNReal.ofReal (γ ^ n) :=
            Finset.sum_congr rfl fun z _ ↦ hg_vol z
        _ = (Z.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hmeas]
    exact measure_mono (iUnion₂_subset fun z hz ↦ hZ_sub_V z (hZ.1 z hz))
  have htarget_pos : 0 < targetR := by
    by_contra h; push Not at h
    have h0' : ENNReal.ofReal targetR = 0 := ENNReal.ofReal_eq_zero.mpr h
    rw [h0'] at ht_vol'; exact not_lt_bot ht_vol'
  have hZ_card_bound : ∀ Z : Finset (Rn n), IsAdmZ Z → Z.card ≤ B + 2 := by
    intro Z hZ
    have h1 := (hZ_vol_bound Z hZ).trans_lt ht_vol'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff htarget_pos] at h1
    have hγn : 0 < γ ^ n := pow_pos hγ0 n
    have h3 : (Z.card : ℝ) < (B : ℝ) + 2 - (2 * M_p : ℝ) := by
      dsimp only [targetR] at h1; nlinarith
    have h4 : (Z.card : ℝ) < ((B + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast h4)
  have hAdmZ0 : IsAdmZ ∅ := ⟨fun z h ↦ by simp at h, fun z h ↦ by simp at h, fun z h ↦ by simp at h⟩
  obtain ⟨Z, hZ, hZmax⟩ := exists_max_card_finset IsAdmZ hAdmZ0 (B + 2) hZ_card_bound
  have htotal_lt : 2 * M_p + Z.card < B + 2 := by
    have h1 := (hZ_vol_bound Z hZ).trans_lt ht_vol'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff htarget_pos] at h1
    have hγn : 0 < γ ^ n := pow_pos hγ0 n
    have hreal : (2 * M_p + Z.card : ℝ) < (B : ℝ) + 2 := by
      dsimp only [targetR] at h1; nlinarith
    have hnat : ((2 * M_p + Z.card : ℕ) : ℝ) < ((B + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hnat
  have h0_notZ : (0 : Rn n) ∉ Z := fun h ↦ (convexBody_frontier_eq hK' ▸ (hZ.1 0 h).1).2 h0
  obtain ⟨N_p, z_pair, hNp_card, hz_mem, hz_cov⟩ := symm_finset_even_and_pairs Z hZ.2.1 h0_notZ
  have hdisj_antipodal : ∀ u ∈ frontier K',
      Disjoint ((fun k : Rn n ↦ u + γ • k) '' interior K')
               ((fun k : Rn n ↦ -u + γ • k) '' interior K') := by
    intro u hufr
    rw [Set.disjoint_left]
    rintro w ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hkeq⟩
    have h2u : (2 : ℝ) • u = γ • (k₂ + -k₁) := by
      have hkeq' : -u + γ • k₂ = u + γ • k₁ := hkeq
      rw [two_smul, smul_add, smul_neg]
      calc u + u = (u + γ • k₁) - (-u + γ • k₁) := by abel
        _ = (-u + γ • k₂) - (-u + γ • k₁) := by rw [← hkeq']
        _ = γ • k₂ + -(γ • k₁) := by abel
    have hgu : gauge K' u = 1 := (gauge_eq_one_iff hK' h0 u).mpr hufr
    have h1 : gauge K' ((2 : ℝ) • u) = 2 := by
      rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgu]; norm_num
    have h2 : gauge K' (γ • (k₂ + -k₁)) < 2 * γ := by
      rw [gauge_smul_of_nonneg hγ0.le, smul_eq_mul]
      have htri := gauge_add_le_of_body hK' h0 k₂ (-k₁)
      rw [gauge_neg_of_symm hK'_symm] at htri
      have hk1 : gauge K' k₁ < 1 := (gauge_lt_one_iff hK' h0 k₁).mpr hk₁
      have hk2 : gauge K' k₂ < 1 := (gauge_lt_one_iff hK' h0 k₂).mpr hk₂
      nlinarith
    rw [h2u] at h1
    linarith
  have hsum_le : M_p + N_p ≤ B / 2 := by
    obtain ⟨k, hk⟩ := hB_even; omega
  have hsum_pos : 0 < M_p + N_p := by
    by_contra h0sum
    have hMp0 : M_p = 0 := by omega
    have hZempty : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    let e : Rn n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he_ne : e ≠ 0 := by
      intro h; have := congrArg (fun v : Rn n ↦ v ⟨0, by omega⟩) h; simp [e] at this
    have hge : 0 < gauge K' e := gauge_pos_of_ne_zero hK' h0 he_ne
    let u : Rn n := (gauge K' e)⁻¹ • e
    have hufr : u ∈ frontier K' := by
      rw [← gauge_eq_one_iff hK' h0, gauge_smul_of_nonneg (inv_nonneg.mpr hge.le), smul_eq_mul,
        inv_mul_cancel₀ hge.ne']
    have huU : u ∈ U := ⟨hufr, by
      simp only [mem_iUnion, not_exists]
      intro i
      have hi : i.val < 0 := by rw [← hMp0]; exact i.isLt
      exact absurd hi (Nat.not_lt_zero _)⟩
    have hnuU : -u ∈ U := hU_symm u huU
    have hdisj_un := hdisj_antipodal u hufr
    have hun_ne : u ≠ -u := by
      intro h
      have hmem1 : u ∈ (fun k : Rn n ↦ u + γ • k) '' interior K' := ⟨0, h0, by simp⟩
      have hmem2 : u ∈ (fun k : Rn n ↦ -u + γ • k) '' interior K' := ⟨0, h0, by simp [← h]⟩
      exact Set.disjoint_left.mp hdisj_un hmem1 hmem2
    have hYadm : IsAdmZ {u, -u} := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg u)
      · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1
        · exact absurd (ha1.trans hb1.symm) hab
        · rw [ha1, hb1]; exact hdisj_un
        · rw [ha1, hb1]; exact hdisj_un.symm
        · exact absurd (ha1.trans hb1.symm) hab
    have hle := hZmax {u, -u} hYadm
    rw [hZempty, Finset.card_empty, Finset.card_pair hun_ne] at hle
    omega
  apply oppositePairIlluminates_mono hsum_pos hsum_le
  let dirs : Fin (M_p + N_p) → Rn n := fun i ↦
    if hi : i.val < M_p then t ⟨i.val, hi⟩ else z_pair ⟨i.val - M_p, by omega⟩
  apply opposite_pair_illuminates_of_nonzero (u := dirs)
  · intro i
    dsimp only [dirs]
    split_ifs with hi
    · exact htE₀ ⟨i.val, hi⟩
    · intro h0z; exact h0_notZ (h0z ▸ hz_mem ⟨i.val - M_p, by omega⟩)
  · intro u hufr
    have huK : u ∈ K' := (convexBody_frontier_eq hK' ▸ hufr).1
    by_cases huU : u ∈ U
    · have hex_z : ∃ z ∈ Z, ¬ Disjoint ((fun k : Rn n ↦ u + γ • k) '' interior K')
          ((fun k : Rn n ↦ z + γ • k) '' interior K') := by
        by_contra hall
        push Not at hall
        have hu_notZ : u ∉ Z := fun huZ ↦ by
          have hmem : u ∈ (fun k : Rn n ↦ u + γ • k) '' interior K' := ⟨0, h0, by simp⟩
          exact Set.disjoint_left.mp (hall u huZ) hmem hmem
        have hnu_notZ : -u ∉ Z := fun hnuZ ↦ hu_notZ (by simpa using hZ.2.1 (-u) hnuZ)
        have hdisj_un := hdisj_antipodal u hufr
        have hun_ne : u ≠ -u := by
          intro h
          have hmem1 : u ∈ (fun k : Rn n ↦ u + γ • k) '' interior K' := ⟨0, h0, by simp⟩
          have hmem2 : u ∈ (fun k : Rn n ↦ -u + γ • k) '' interior K' := ⟨0, h0, by simp [← h]⟩
          exact Set.disjoint_left.mp hdisj_un hmem1 hmem2
        have hdisj_neg : ∀ z ∈ Z, Disjoint ((fun k : Rn n ↦ -u + γ • k) '' interior K')
            ((fun k : Rn n ↦ z + γ • k) '' interior K') := by
          intro z hz
          rw [Set.disjoint_left]
          rintro w ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hkeq⟩
          apply Set.disjoint_left.mp (hall (-z) (hZ.2.1 z hz))
            ⟨-k₁, neg_mem_interior_of_symm hK'_symm hk₁, rfl⟩
          refine ⟨-k₂, neg_mem_interior_of_symm hK'_symm hk₂, ?_⟩
          dsimp only at hkeq ⊢
          rw [smul_neg, smul_neg]
          calc -z + -(γ • k₂) = -(z + γ • k₂) := by abel
            _ = -(-u + γ • k₁) := by rw [hkeq]
            _ = u + -(γ • k₁) := by abel
        let Y : Finset (Rn n) := insert u (insert (-u) Z)
        have hYadm : IsAdmZ Y := by
          refine ⟨?_, ?_, ?_⟩
          · intro x hx; simp only [Y, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hxZ
            · exact huU
            · exact hU_symm u huU
            · exact hZ.1 x hxZ
          · intro x hx; simp only [Y, Finset.mem_insert] at hx ⊢
            rcases hx with rfl | rfl | hxZ
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (neg_neg u)
            · exact Or.inr (Or.inr (hZ.2.1 x hxZ))
          · intro a ha b hb hab; simp only [Y, Finset.mem_insert] at ha hb
            rcases ha with ha1 | ha1 | haZ <;> rcases hb with hb1 | hb1 | hbZ
            · exact absurd (ha1.trans hb1.symm) hab
            · rw [ha1, hb1]; exact hdisj_un
            · rw [ha1]; exact hall b hbZ
            · rw [ha1, hb1]; exact hdisj_un.symm
            · exact absurd (ha1.trans hb1.symm) hab
            · rw [ha1]; exact hdisj_neg b hbZ
            · rw [hb1]; exact (hall a haZ).symm
            · rw [hb1]; exact (hdisj_neg a haZ).symm
            · exact hZ.2.2 a haZ b hbZ hab
        have hYcard : Y.card = Z.card + 2 := by
          have hu_not1 : u ∉ insert (-u) Z := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hun_ne, hu_notZ⟩
          rw [Finset.card_insert_of_notMem hu_not1, Finset.card_insert_of_notMem hnu_notZ]
        have hle := hZmax Y hYadm
        omega
      obtain ⟨z, hzZ, hnotdisj⟩ := hex_z
      rw [Set.not_disjoint_iff] at hnotdisj
      obtain ⟨w, ⟨k₁, hk₁, hwk₁⟩, ⟨k₂, hk₂, hwk₂⟩⟩ := hnotdisj
      have huz_int : u - z ∈ interior K' := by
        have hdiff : u - z = γ • (k₂ + -k₁) := by
          dsimp only at hwk₁ hwk₂
          rw [smul_add, smul_neg]
          calc u - z = (u + γ • k₁) - (z + γ • k₁) := by abel
            _ = (z + γ • k₂) - (z + γ • k₁) := by rw [hwk₁, ← hwk₂]
            _ = γ • k₂ + -(γ • k₁) := by abel
        rw [← gauge_lt_one_iff hK' h0, hdiff, gauge_smul_of_nonneg hγ0.le, smul_eq_mul]
        have htri := gauge_add_le_of_body hK' h0 k₂ (-k₁)
        rw [gauge_neg_of_symm hK'_symm] at htri
        have hk1 : gauge K' k₁ < 1 := (gauge_lt_one_iff hK' h0 k₁).mpr hk₁
        have hk2 : gauge K' k₂ < 1 := (gauge_lt_one_iff hK' h0 k₂).mpr hk₂
        nlinarith
      have hz_ne0 : z ≠ 0 := fun h ↦ h0_notZ (h ▸ hzZ)
      obtain ⟨_, s, hs, hus⟩ := illuminates_of_sub_mem_interior hK' huK hz_ne0 huz_int
      obtain ⟨j, hj⟩ := hz_cov z hzZ
      refine ⟨⟨M_p + j.val, by omega⟩, s, hs, ?_⟩
      have hdir_eq : dirs ⟨M_p + j.val, by omega⟩ = z_pair j := by
        have hnot : ¬ (M_p + j.val < M_p) := by omega
        have hsub : M_p + j.val - M_p = j.val := by omega
        simp [dirs, hnot]
      rw [hdir_eq]
      rcases hj with rfl | rfl
      · exact Or.inr hus
      · exact Or.inl (by simpa using hus)
    · simp only [U, Set.mem_sdiff, hufr, true_and, not_not, mem_iUnion, mem_union, mem_image] at huU
      obtain ⟨i, ⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩⟩ := huU
      · have hdiff : u - t i ∈ interior K' := by
          have heq : u - t i = (1 - ε) • k := by rw [← hkeq]; abel
          rw [← gauge_lt_one_iff hK' h0, heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul]
          have hk1 : gauge K' k < 1 := (gauge_lt_one_iff hK' h0 k).mpr hk
          nlinarith
        obtain ⟨_, s, hs, hus⟩ := illuminates_of_sub_mem_interior hK' huK (htE₀ i) hdiff
        refine ⟨⟨i.val, by omega⟩, s, hs, Or.inr ?_⟩
        simpa [dirs, i.isLt] using hus
      · have hdiff : u - -t i ∈ interior K' := by
          have heq : u - -t i = (1 - ε) • k := by rw [← hkeq]; abel
          rw [← gauge_lt_one_iff hK' h0, heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul]
          have hk1 : gauge K' k < 1 := (gauge_lt_one_iff hK' h0 k).mpr hk
          nlinarith
        obtain ⟨_, s, hs, hus⟩ :=
          illuminates_of_sub_mem_interior hK' huK (neg_ne_zero.mpr (htE₀ i)) hdiff
        refine ⟨⟨i.val, by omega⟩, s, hs, Or.inl ?_⟩
        simpa [dirs, i.isLt] using hus

/-- **Theorem 2 (Symmetric-Pair Radial-Shell Direct Covering, all `n ≥ 3`)**:
For every centrally symmetric convex body `K = -K ⊂ ℝⁿ` (`n ≥ 3`), every `γ ∈ (0, 1/2)`,
every `R ∈ (1 - γ, 2]` with `1 + γ < R + (1 - γ)` and `2 * ((1 - γ) / R)^n < 1`, every `M_p : ℕ`,
and every positive even integer `B` with `I_n(γ, R, M_p) < B + 2`, `∂K` is opposite-pair
illuminated by `B / 2` antipodal unit pairs and `K` is covered by `B` smaller positive homothets. -/
theorem symm_radial_shell {n : ℕ} (hn : 3 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (hK_symm : IsSymm K)
    {γ R : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hR_lo : 1 - γ < R) (_hR_hi : R ≤ 2) (hR_sum : 1 + γ < R + (1 - γ))
    (hp_lt : 2 * ((1 - γ) / R) ^ n < 1)
    {M_p B : ℕ} (hB_pos : 0 < B) (hB_even : Even B)
    (hI_lt : (2 * M_p : ℝ) + (1 / γ ^ n) *
      (∫ ρ in (1 - γ)..(1 + γ),
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ M_p) < (B : ℝ) + 2) :
    OppositePairIlluminates K (B / 2) ∧ CoveredByHomothets K B := by
  have hR_pos : 0 < R := by linarith
  have h1mg_lt : 1 - γ < 1 + γ := by linarith
  let δ₀ : ℝ := min ((1 - 2 * γ) / 2) ((R + (1 - γ) - (1 + γ)) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  let F_int : ℝ → ℝ → ℝ := fun ε ρ ↦
    (n : ℝ) * ρ ^ (n - 1) *
      (1 - 2 * (min (1 - ε - γ) ((R + 1 - ε - γ - ρ) / 2) / R) ^ n) ^ M_p
  let epsSeq : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have heps_pos : ∀ k : ℕ, 0 < epsSeq k := fun k ↦ div_pos hδ₀ (by positivity)
  have heps_le : ∀ k : ℕ, epsSeq k ≤ δ₀ := fun k ↦
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have heps_tend : Tendsto epsSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : epsSeq = fun k : ℕ ↦ δ₀ * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      ext k; dsimp only [epsSeq]; ring
    rw [h2]; simpa using tendsto_const_nhds.mul h1
  have hF_tend : Tendsto (fun k : ℕ ↦ ∫ ρ in (1 - γ)..(1 + γ), F_int (epsSeq k) ρ)
      atTop (𝓝 (∫ ρ in (1 - γ)..(1 + γ), F_int 0 ρ)) := by
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F_int (epsSeq k))
        (volume.restrict (uIoc (1 - γ) (1 + γ))) := fun k ↦ by
      refine Continuous.aestronglyMeasurable ?_
      refine (continuous_const.mul (continuous_pow (n - 1))).mul ?_
      refine (continuous_const.sub (continuous_const.mul ?_)).pow M_p
      refine (Continuous.div_const (continuous_const.min ?_) R).pow n
      exact (continuous_const.sub continuous_id).div_const 2
    have hbound : ∀ k : ℕ, ∀ᵐ ρ ∂volume, ρ ∈ uIoc (1 - γ) (1 + γ) →
        ‖F_int (epsSeq k) ρ‖ ≤ (n : ℝ) * (1 + γ) ^ (n - 1) := by
      intro k
      refine Eventually.of_forall fun ρ hρ ↦ ?_
      rw [uIoc_of_le h1mg_lt.le] at hρ
      have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
      have hρ1 : ρ ≤ 1 + γ := hρ.2
      have hε_le : epsSeq k ≤ δ₀ := heps_le k
      have hα_pos : 0 < 1 - epsSeq k - γ := by
        have : δ₀ ≤ (1 - 2 * γ) / 2 := min_le_left _ _
        linarith
      have hsum_pos : 0 < R + 1 - epsSeq k - γ - ρ := by
        have : δ₀ ≤ (R + (1 - γ) - (1 + γ)) / 2 := min_le_right _ _
        linarith
      set s := min (1 - epsSeq k - γ) ((R + 1 - epsSeq k - γ - ρ) / 2)
      have hs0 : 0 ≤ s := le_min hα_pos.le (by linarith)
      have hs_le : s ≤ 1 - γ := (min_le_left _ _).trans (by linarith [heps_pos k])
      have hpow_le : (s / R) ^ n ≤ ((1 - γ) / R) ^ n :=
        pow_le_pow_left₀ (div_nonneg hs0 hR_pos.le) (div_le_div_of_nonneg_right hs_le hR_pos.le) n
      have hbase_nn : 0 ≤ 1 - 2 * (s / R) ^ n := by linarith
      have hbase_le1 : 1 - 2 * (s / R) ^ n ≤ 1 := by
        have : 0 ≤ 2 * (s / R) ^ n := by positivity
        linarith
      have hpowM_le1 : (1 - 2 * (s / R) ^ n) ^ M_p ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
      have hval_nn : 0 ≤ F_int (epsSeq k) ρ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ0 _)) (pow_nonneg hbase_nn M_p)
      rw [Real.norm_eq_abs, abs_of_nonneg hval_nn]
      have hρpow : ρ ^ (n - 1) ≤ (1 + γ) ^ (n - 1) := pow_le_pow_left₀ hρ0 hρ1 (n - 1)
      have h1 : (n : ℝ) * ρ ^ (n - 1) ≤ (n : ℝ) * (1 + γ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hρpow (Nat.cast_nonneg n)
      have h2 : (n : ℝ) * ρ ^ (n - 1) * (1 - 2 * (s / R) ^ n) ^ M_p ≤
          (n : ℝ) * ρ ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left hpowM_le1 (by positivity)
      linarith
    have hpt : ∀ᵐ ρ ∂volume, ρ ∈ uIoc (1 - γ) (1 + γ) →
        Tendsto (fun k : ℕ ↦ F_int (epsSeq k) ρ) atTop (𝓝 (F_int 0 ρ)) := by
      refine Eventually.of_forall fun ρ _ ↦ ?_
      have hc1 : Continuous (fun ε : ℝ ↦ 1 - ε - γ) :=
        (continuous_const.sub continuous_id).sub continuous_const
      have hc2 : Continuous (fun ε : ℝ ↦ (R + 1 - ε - γ - ρ) / 2) :=
        (((continuous_const.sub continuous_id).sub continuous_const).sub continuous_const).div_const 2
      have hcont : Continuous (fun ε : ℝ ↦ F_int ε ρ) :=
        continuous_const.mul ((continuous_const.sub
          (continuous_const.mul (((hc1.min hc2).div_const R).pow n))).pow M_p)
      exact (hcont.tendsto 0).comp heps_tend
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (n : ℝ) * (1 + γ) ^ (n - 1)) (Eventually.of_forall hmeas)
      (Eventually.of_forall hbound) intervalIntegrable_const hpt
  have hI_tend : Tendsto (fun k : ℕ ↦
      (2 * M_p : ℝ) + (1 / γ ^ n) * ∫ ρ in (1 - γ)..(1 + γ), F_int (epsSeq k) ρ)
      atTop (𝓝 ((2 * M_p : ℝ) + (1 / γ ^ n) * ∫ ρ in (1 - γ)..(1 + γ), F_int 0 ρ)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hF_tend)
  have hI0_lt : (2 * M_p : ℝ) + (1 / γ ^ n) * ∫ ρ in (1 - γ)..(1 + γ), F_int 0 ρ < (B : ℝ) + 2 := by
    have hF0 : ∀ ρ, F_int 0 ρ = (n : ℝ) * ρ ^ (n - 1) *
        (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ M_p := fun ρ ↦ by simp [F_int]
    simpa only [hF0] using hI_lt
  obtain ⟨k₀, hk₀⟩ := ((tendsto_order.mp hI_tend).2 ((B : ℝ) + 2) hI0_lt).exists
  set ε : ℝ := epsSeq k₀
  have hε0 : 0 < ε := heps_pos k₀
  have hε_le : ε ≤ δ₀ := heps_le k₀
  have hα_gt_γ : γ < 1 - ε - γ := by
    have : δ₀ ≤ (1 - 2 * γ) / 2 := min_le_left _ _; linarith
  have hα_lt_R : 1 - ε - γ < R := by linarith
  have hRα_gt : 1 + γ < R + (1 - ε - γ) := by
    have : δ₀ ≤ (R + (1 - γ) - (1 + γ)) / 2 := min_le_right _ _; linarith
  obtain ⟨c, hc, hc_vol⟩ := exists_scale_volume_eq_one (by omega) hK
  let K' : Set (Rn n) := (fun x : Rn n ↦ c • x) '' K
  have hK' : IsConvexBody K' := isConvexBody_smul hK hc
  have hK'_symm : IsSymm K' := isSymm_smul hK_symm c
  obtain ⟨t, ht0, ht_vol⟩ := symm_radial_shell_exists_tuple hn hK' hK'_symm hc_vol
    hγ0 hγ1 hε0 hα_gt_γ hα_lt_R hRα_gt hp_lt hk₀
  have hopp' : OppositePairIlluminates K' (B / 2) :=
    symm_radial_shell_packing hn hK' hK'_symm hc_vol hγ0 hγ1 hε0 hα_gt_γ hB_even t ht0 ht_vol
  have hopp : OppositePairIlluminates K (B / 2) := oppositePairIlluminates_of_smul hc hopp'
  refine ⟨hopp, ?_⟩
  have hunit : UnitIlluminates K (2 * (B / 2)) := unitIlluminates_of_oppositePair hopp
  obtain ⟨k, hk⟩ := hB_even
  have h2B : 2 * (B / 2) = B := by omega
  rw [h2B] at hunit
  exact coveredByHomothets_of_unitIlluminates hK hB_pos hunit

/-! ### Lemma 3.2: Log-Concave Midpoint-Tangent Bound and Rational `sinh(x)/x` Upper Bound -/

/-- **Lemma 3.2(3) (Elementary ODE proof)**: For all `x ∈ (0, 1)`,
`sinh(x) / x ≤ 1 + x^2 / 6 + x^4 / 120 + x^6 / (5040 * (1 - x^2 / 72))`. -/
theorem sinh_div_le_rational {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sinh x / x ≤ 1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / (5040 * (1 - x ^ 2 / 72)) := by
  rw [div_le_iff₀ hx0]
  let B : ℝ → ℝ := fun t ↦
    t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / (5040 * (1 - t ^ 2 / 72))
  let B' : ℝ → ℝ := fun t ↦
    1 + t ^ 2 / 2 + t ^ 4 / 24 +
      t ^ 6 * (7 - 5 * (t ^ 2 / 72)) / (5040 * (1 - t ^ 2 / 72) ^ 2)
  let B'' : ℝ → ℝ := fun t ↦
    t + t ^ 3 / 6 +
      t ^ 5 * (42 - 54 * (t ^ 2 / 72) + 20 * (t ^ 2 / 72) ^ 2) /
        (5040 * (1 - t ^ 2 / 72) ^ 3)
  let f : ℝ → ℝ := fun t ↦ B t - Real.sinh t
  let f' : ℝ → ℝ := fun t ↦ B' t - Real.cosh t
  let f'' : ℝ → ℝ := fun t ↦ B'' t - Real.sinh t
  have hD_pos : ∀ t ∈ Icc (0 : ℝ) x, 0 < 1 - t ^ 2 / 72 := fun t ht ↦ by
    have ht1 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    linarith
  have hB_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt B (B' t) t := by
    intro t ht
    have hD : (1 - t ^ 2 / 72 : ℝ) ≠ 0 := (hD_pos t ht).ne'
    have hD72 : (72 - t ^ 2 : ℝ) ≠ 0 := by linarith [hD_pos t ht]
    have hden_d : HasDerivAt (fun s : ℝ ↦ 5040 * (1 - s ^ 2 / 72)) (-140 * t) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 72).const_sub 1
      have h2 := h1.const_mul 5040
      refine h2.congr_deriv ?_; push_cast; ring
    have hrat_d := (hasDerivAt_pow 7 t).div hden_d (mul_ne_zero (by norm_num) hD)
    have hpoly_d : HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 6 + s ^ 5 / 120)
        (1 + t ^ 2 / 2 + t ^ 4 / 24) t := by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 3 t).div_const 6
      have h3 := (hasDerivAt_pow 5 t).div_const 120
      refine ((h1.add h2).add h3).congr_deriv ?_; push_cast; ring
    refine (hpoly_d.add hrat_d).congr_deriv ?_
    dsimp only [B']
    push_cast
    field_simp [hD, hD72]
    ring
  have hB'_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt B' (B'' t) t := by
    intro t ht
    have hD : (1 - t ^ 2 / 72 : ℝ) ≠ 0 := (hD_pos t ht).ne'
    have hD72 : (72 - t ^ 2 : ℝ) ≠ 0 := by linarith [hD_pos t ht]
    have hnum_d : HasDerivAt (fun s : ℝ ↦ s ^ 6 * (7 - 5 * (s ^ 2 / 72)))
        (42 * t ^ 5 - 40 * t ^ 7 / 72) t := by
      have h1 := hasDerivAt_pow 6 t
      have h2 := (((hasDerivAt_pow 2 t).div_const 72).const_mul 5).const_sub 7
      refine (h1.mul h2).congr_deriv ?_; push_cast; ring
    have hden_d : HasDerivAt (fun s : ℝ ↦ 5040 * (1 - s ^ 2 / 72) ^ 2)
        (-280 * t * (1 - t ^ 2 / 72)) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 72).const_sub 1
      have h2 := (h1.pow 2).const_mul 5040
      refine h2.congr_deriv ?_; push_cast; ring
    have hrat_d := hnum_d.div hden_d (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))
    have hpoly_d : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2 + s ^ 4 / 24) (t + t ^ 3 / 6) t := by
      have h1 := hasDerivAt_const t (1 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := (hasDerivAt_pow 4 t).div_const 24
      refine ((h1.add h2).add h3).congr_deriv ?_; push_cast; ring
    refine (hpoly_d.add hrat_d).congr_deriv ?_
    dsimp only [B'']
    field_simp [hD, hD72]
    ring
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt f (f' t) t := fun t ht ↦
    (hB_deriv t ht).sub (Real.hasDerivAt_sinh t)
  have hf'_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt f' (f'' t) t := fun t ht ↦
    (hB'_deriv t ht).sub (Real.hasDerivAt_cosh t)
  have hB''_ge : ∀ t ∈ Icc (0 : ℝ) x, 0 ≤ f'' t - f t := by
    intro t ht
    have hD : 0 < 1 - t ^ 2 / 72 := hD_pos t ht
    have hD72 : (72 - t ^ 2 : ℝ) ≠ 0 := by linarith
    have ht0 : 0 ≤ t := ht.1
    have hu_lt : t ^ 2 / 72 < 1 := by linarith
    have heq : f'' t - f t =
        t ^ 5 * (t ^ 2 / 72) ^ 2 * (38 - 30 * (t ^ 2 / 72)) /
          (5040 * (1 - t ^ 2 / 72) ^ 3) := by
      dsimp only [f'', f, B'', B]
      field_simp [hD.ne', hD72]
      ring
    rw [heq]
    have hnum_nn : 0 ≤ t ^ 5 * (t ^ 2 / 72) ^ 2 * (38 - 30 * (t ^ 2 / 72)) := by
      have h38 : 0 ≤ 38 - 30 * (t ^ 2 / 72) := by linarith
      positivity
    exact div_nonneg hnum_nn (by positivity)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * (f' t + f t)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt g (Real.exp (-t) * (f'' t - f t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hsum : HasDerivAt (fun s : ℝ ↦ f' s + f s) (f'' t + f' t) t :=
      (hf'_deriv t ht).add (hf_deriv t ht)
    refine (hexp.mul hsum).congr_deriv ?_; ring
  have hg_mono : MonotoneOn g (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le (hB''_ge t ht')
  have hsum_nn : ∀ t ∈ Icc (0 : ℝ) x, 0 ≤ f' t + f t := by
    intro t ht
    have hg0 : g 0 = 0 := by simp [g, f', f, B', B]
    have hge := hg_mono ⟨le_rfl, hx0.le⟩ ht ht.1
    rw [hg0] at hge
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos (-t))).mp hge
  let h : ℝ → ℝ := fun t ↦ Real.exp t * f t
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt h (Real.exp t * (f' t + f t)) t := by
    intro t ht
    refine ((Real.hasDerivAt_exp t).mul (hf_deriv t ht)).congr_deriv ?_; ring
  have hh_mono : MonotoneOn h (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      rw [(hh_deriv t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le (hsum_nn t ht')
  have hfx_nn : 0 ≤ f x := by
    have hh0 : h 0 = 0 := by simp [h, f, B]
    have hge := hh_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    rw [hh0] at hge
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos x)).mp hge
  have hBx_eq : B x = (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / (5040 * (1 - x ^ 2 / 72))) * x := by
    dsimp only [B]; ring
  dsimp only [f] at hfx_nn
  linarith

/-- **Lemma 3.2(2) (Log-Concave Midpoint-Tangent Subinterval Integral Bound)**:
On `[a, b] ⊆ [1 - γ, 1 + γ]` with midpoint `m = (a + b) / 2` and half-width `Δ = (b - a) / 2 > 0`,
with `u(ρ) = (R + 1 - γ - ρ) / (2 * R)` and `h(ρ) = n * ρ^{n-1} * (1 - 2 * u(ρ)^n)^{M_p}`,
we have `∫ ρ in a..b, h ρ ≤ h m * (b - a) * (sinh (Λ * Δ) / (Λ * Δ))`. -/
theorem log_concave_subinterval_bound {n M_p : ℕ} (hn : 3 ≤ n)
    {γ R a b : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hR_pos : 0 < R) (hab : a < b)
    (ha_lo : 1 - γ ≤ a) (hb_hi : b ≤ 1 + γ) (hR_sum : 1 + γ < R + (1 - γ))
    (h2u_lt : ∀ ρ ∈ Icc a b, 2 * ((R + 1 - γ - ρ) / (2 * R)) ^ n < 1) :
    let u : ℝ → ℝ := fun ρ ↦ (R + 1 - γ - ρ) / (2 * R)
    let h : ℝ → ℝ := fun ρ ↦ (n : ℝ) * ρ ^ (n - 1) * (1 - 2 * (u ρ) ^ n) ^ M_p
    let m : ℝ := (a + b) / 2
    let Δ : ℝ := (b - a) / 2
    let Λ : ℝ := ((n : ℝ) - 1) / m +
      (M_p : ℝ) * (n : ℝ) * (u m) ^ (n - 1) / (R * (1 - 2 * (u m) ^ n))
    0 < Λ ∧
    ∫ ρ in a..b, h ρ ≤ h m * (b - a) * (Real.sinh (Λ * Δ) / (Λ * Δ)) := by
  intro u h m Δ Λ
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hρ_pos : ∀ ρ ∈ Icc a b, 0 < ρ := fun ρ hρ ↦ by linarith [hρ.1]
  have hu_pos : ∀ ρ ∈ Icc a b, 0 < u ρ := fun ρ hρ ↦
    div_pos (by linarith [hρ.2]) (by linarith)
  have hq_pos : ∀ ρ ∈ Icc a b, 0 < 1 - 2 * (u ρ) ^ n := fun ρ hρ ↦ sub_pos.mpr (h2u_lt ρ hρ)
  have hh_pos : ∀ ρ ∈ Icc a b, 0 < h ρ := fun ρ hρ ↦
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (pow_pos (hρ_pos ρ hρ) _))
      (pow_pos (hq_pos ρ hρ) M_p)
  let ψ : ℝ → ℝ := fun ρ ↦ Real.log (h ρ)
  let ψ' : ℝ → ℝ := fun ρ ↦ ((n : ℝ) - 1) / ρ +
    (M_p : ℝ) * (n : ℝ) * (u ρ) ^ (n - 1) / (R * (1 - 2 * (u ρ) ^ n))
  have hΛ_eq : Λ = ψ' m := rfl
  have hΛ_pos : 0 < Λ := by
    rw [hΛ_eq]
    have h1 : 0 < ((n : ℝ) - 1) / m := by
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact div_pos hn1 (hρ_pos m hm_mem)
    have hum_nn : 0 ≤ (u m) ^ (n - 1) := pow_nonneg (hu_pos m hm_mem).le _
    have h2 : 0 ≤ (M_p : ℝ) * (n : ℝ) * (u m) ^ (n - 1) / (R * (1 - 2 * (u m) ^ n)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hum_nn)
        (mul_pos hR_pos (hq_pos m hm_mem)).le
    linarith
  have hψ_deriv : ∀ ρ ∈ Icc a b, HasDerivAt ψ (ψ' ρ) ρ := by
    intro ρ hρ
    have hρp : 0 < ρ := hρ_pos ρ hρ
    have hup : 0 < u ρ := hu_pos ρ hρ
    have hqp : 0 < 1 - 2 * (u ρ) ^ n := hq_pos ρ hρ
    have hu_d : HasDerivAt u (-(1 / (2 * R))) ρ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ R + 1 - γ - s) (-1) ρ := by
        simpa using (hasDerivAt_id ρ).const_sub (R + 1 - γ)
      refine (h1.div_const (2 * R)).congr_deriv ?_; ring
    have hq_d : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (u s) ^ n)
        ((n : ℝ) * (u ρ) ^ (n - 1) / R) ρ := by
      have h1 := ((hu_d.pow n).const_mul 2).const_sub 1
      refine h1.congr_deriv ?_
      field_simp [hR_pos.ne']
    have hqM_d : HasDerivAt (fun s : ℝ ↦ (1 - 2 * (u s) ^ n) ^ M_p)
        ((M_p : ℝ) * (1 - 2 * (u ρ) ^ n) ^ (M_p - 1) * ((n : ℝ) * (u ρ) ^ (n - 1) / R)) ρ := by
      exact (hq_d.pow M_p).congr_deriv (by ring)
    have hρ_d : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s ^ (n - 1))
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)) ρ := by
      have h1 := (hasDerivAt_pow (n - 1) ρ).const_mul (n : ℝ)
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at h1
      exact h1.congr_deriv (by ring)
    have hh_d : HasDerivAt h
        (((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)) * (1 - 2 * (u ρ) ^ n) ^ M_p +
          ((n : ℝ) * ρ ^ (n - 1)) *
            ((M_p : ℝ) * (1 - 2 * (u ρ) ^ n) ^ (M_p - 1) *
              ((n : ℝ) * (u ρ) ^ (n - 1) / R))) ρ := hρ_d.mul hqM_d
    have hlog_d := hh_d.log (hh_pos ρ hρ).ne'
    refine hlog_d.congr_deriv ?_
    dsimp only [ψ', h]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hρ_pow : ρ ^ (n - 1) = ρ * ρ ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ']
    by_cases hMp0 : M_p = 0
    · subst hMp0
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, pow_zero, mul_one]
      rw [hn1_cast, hρ_pow]
      field_simp [hn_pos.ne', hρp.ne', (pow_pos hρp (n - 2)).ne']
      ring
    · have hq_pow : (1 - 2 * (u ρ) ^ n) ^ M_p =
          (1 - 2 * (u ρ) ^ n) * (1 - 2 * (u ρ) ^ n) ^ (M_p - 1) := by
        have : M_p = (M_p - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hn1_cast, hρ_pow, hq_pow]
      field_simp [hn_pos.ne', hρp.ne', (pow_pos hρp (n - 2)).ne', hR_pos.ne', hqp.ne',
        (pow_pos hqp (M_p - 1)).ne']
  have hψ'_anti : AntitoneOn ψ' (Icc a b) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hle
    dsimp only [ψ']
    have hterm1 : ((n : ℝ) - 1) / ρ₂ ≤ ((n : ℝ) - 1) / ρ₁ := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact div_le_div_of_nonneg_left hn1 (hρ_pos ρ₁ hρ₁) hle
    have hu_le : u ρ₂ ≤ u ρ₁ := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hu_pow_le : (u ρ₂) ^ (n - 1) ≤ (u ρ₁) ^ (n - 1) :=
      pow_le_pow_left₀ (hu_pos ρ₂ hρ₂).le hu_le (n - 1)
    have hq_le : 1 - 2 * (u ρ₁) ^ n ≤ 1 - 2 * (u ρ₂) ^ n := by
      have : (u ρ₂) ^ n ≤ (u ρ₁) ^ n := pow_le_pow_left₀ (hu_pos ρ₂ hρ₂).le hu_le n
      linarith
    have hnum_nn : 0 ≤ (M_p : ℝ) * (n : ℝ) * (u ρ₁) ^ (n - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (hu_pos ρ₁ hρ₁).le _)
    have hterm2 : (M_p : ℝ) * (n : ℝ) * (u ρ₂) ^ (n - 1) / (R * (1 - 2 * (u ρ₂) ^ n)) ≤
        (M_p : ℝ) * (n : ℝ) * (u ρ₁) ^ (n - 1) / (R * (1 - 2 * (u ρ₁) ^ n)) := by
      have hnum_le : (M_p : ℝ) * (n : ℝ) * (u ρ₂) ^ (n - 1) ≤
          (M_p : ℝ) * (n : ℝ) * (u ρ₁) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hu_pow_le (by positivity)
      have hden_le : R * (1 - 2 * (u ρ₁) ^ n) ≤ R * (1 - 2 * (u ρ₂) ^ n) :=
        mul_le_mul_of_nonneg_left hq_le hR_pos.le
      calc (M_p : ℝ) * (n : ℝ) * (u ρ₂) ^ (n - 1) / (R * (1 - 2 * (u ρ₂) ^ n))
          ≤ (M_p : ℝ) * (n : ℝ) * (u ρ₁) ^ (n - 1) / (R * (1 - 2 * (u ρ₂) ^ n)) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hR_pos (hq_pos ρ₂ hρ₂)).le
        _ ≤ (M_p : ℝ) * (n : ℝ) * (u ρ₁) ^ (n - 1) / (R * (1 - 2 * (u ρ₁) ^ n)) :=
            div_le_div_of_nonneg_left hnum_nn (mul_pos hR_pos (hq_pos ρ₁ hρ₁)) hden_le
    linarith
  have htan : ∀ ρ ∈ Icc a b, h ρ ≤ h m * Real.exp (Λ * (ρ - m)) := by
    intro ρ hρ
    let φ : ℝ → ℝ := fun s ↦ ψ s - ψ m - Λ * (s - m)
    have hφ_deriv : ∀ s ∈ Icc a b, HasDerivAt φ (ψ' s - Λ) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Λ * (t - m)) Λ s := by
        simpa using ((hasDerivAt_id s).sub_const m).const_mul Λ
      exact ((hψ_deriv s hs).sub_const (ψ m)).sub hlin
    have hφ_le0 : φ ρ ≤ 0 := by
      have hφm : φ m = 0 := by simp [φ]
      rcases le_total ρ m with hle | hle
      · have hmono : MonotoneOn φ (Icc a m) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc a m) ?_ ?_ ?_
          · exact fun s hs ↦
              (hφ_deriv s ⟨hs.1, hs.2.trans hm_mem.2⟩).continuousAt.continuousWithinAt
          · exact fun s hs ↦
              (hφ_deriv s ⟨(interior_subset hs).1, (interior_subset hs).2.trans hm_mem.2⟩).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs' : s ∈ Icc a m := interior_subset hs
            have hsab : s ∈ Icc a b := ⟨hs'.1, hs'.2.trans hm_mem.2⟩
            rw [(hφ_deriv s hsab).deriv, hΛ_eq]
            linarith [hψ'_anti hsab hm_mem hs'.2]
        rw [← hφm]
        exact hmono ⟨hρ.1, hle⟩ ⟨hm_mem.1, le_rfl⟩ hle
      · have hanti : AntitoneOn φ (Icc m b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc m b) ?_ ?_ ?_
          · exact fun s hs ↦
              (hφ_deriv s ⟨hm_mem.1.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt
          · exact fun s hs ↦
              (hφ_deriv s ⟨hm_mem.1.trans (interior_subset hs).1, (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs' : s ∈ Icc m b := interior_subset hs
            have hsab : s ∈ Icc a b := ⟨hm_mem.1.trans hs'.1, hs'.2⟩
            rw [(hφ_deriv s hsab).deriv, hΛ_eq]
            linarith [hψ'_anti hm_mem hsab hs'.1]
        rw [← hφm]
        exact hanti ⟨le_rfl, hm_mem.2⟩ ⟨hle, hρ.2⟩ hle
    have hlog_le : Real.log (h ρ) ≤ Real.log (h m) + Λ * (ρ - m) := by
      dsimp only [φ, ψ] at hφ_le0; linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (hh_pos ρ hρ), Real.exp_add, Real.exp_log (hh_pos m hm_mem)] at hexp_le
    exact hexp_le
  refine ⟨hΛ_pos, ?_⟩
  have hh_int : IntervalIntegrable h volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine (continuous_const.mul (continuous_pow (n - 1))).mul ?_
    refine (continuous_const.sub (continuous_const.mul ?_)).pow M_p
    exact ((continuous_const.sub continuous_id).div_const (2 * R)).pow n
  have hexp_int : IntervalIntegrable (fun ρ ↦ h m * Real.exp (Λ * (ρ - m))) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hint_le : ∫ ρ in a..b, h ρ ≤ ∫ ρ in a..b, h m * Real.exp (Λ * (ρ - m)) :=
    intervalIntegral.integral_mono_on hab.le hh_int hexp_int htan
  have hexp_eval : ∫ ρ in a..b, h m * Real.exp (Λ * (ρ - m)) =
      h m * (b - a) * (Real.sinh (Λ * Δ) / (Λ * Δ)) := by
    have hderiv : ∀ ρ ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (h m / Λ) * Real.exp (Λ * (s - m)))
          (h m * Real.exp (Λ * (ρ - m))) ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun s : ℝ ↦ Λ * (s - m)) Λ ρ := by
        simpa using ((hasDerivAt_id ρ).sub_const m).const_mul Λ
      have h2 := (h1.exp).const_mul (h m / Λ)
      refine h2.congr_deriv ?_
      field_simp [hΛ_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hexp_int]
    rw [Real.sinh_eq]
    have hbm : b - m = Δ := by dsimp only [m, Δ]; ring
    have ham : a - m = -Δ := by dsimp only [m, Δ]; ring
    have hba : b - a = 2 * Δ := by dsimp only [Δ]; ring
    rw [hbm, ham, hba, mul_neg]
    field_simp [hΛ_pos.ne', hΔ.ne']
  rw [← hexp_eval]
  exact hint_le

/-! ### Corollary 2A: Asymptotic Symmetric Bound (`∀ n ≥ 4`) -/

/-- Mean-value upper bound `(1 + γ)^n - (1 - γ)^n ≤ 2 * n * γ * (1 + γ)^(n - 1)` for `γ ∈ [0, 1)`. -/
lemma pow_sub_pow_le_mvt (n : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 + γ) ^ n - (1 - γ) ^ n ≤ 2 * (n : ℝ) * γ * (1 + γ) ^ (n - 1) := by
  by_cases hγz : γ = 0
  · subst hγz; simp
  have hlt : 1 - γ < 1 + γ := by linarith [lt_of_le_of_ne hγ0 (Ne.symm hγz)]
  have hderiv : ∀ x ∈ Ioo (1 - γ) (1 + γ),
      HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
    fun x _ ↦ by simpa using hasDerivAt_pow n x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ n)
    (fun x ↦ (n : ℝ) * x ^ (n - 1)) hlt (continuous_pow n).continuousOn hderiv
  have hc0 : 0 ≤ c := by linarith [hc.1]
  have hcpow : c ^ (n - 1) ≤ (1 + γ) ^ (n - 1) := pow_le_pow_left₀ hc0 hc.2.le (n - 1)
  have hsub : (1 + γ) - (1 - γ) = 2 * γ := by ring
  rw [hsub, eq_div_iff (by linarith [lt_of_le_of_ne hγ0 (Ne.symm hγz)])] at hslope
  have h1 : (n : ℝ) * c ^ (n - 1) * (2 * γ) ≤ (n : ℝ) * (1 + γ) ^ (n - 1) * (2 * γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (Nat.cast_nonneg n)) (by linarith)
  linarith

/-- Elementary inequality `(1 - γ)^(-n) ≤ exp(n * γ + n * γ^2)` for `γ ∈ (0, 1/2]`. -/
lemma inv_one_sub_pow_le_exp (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ((1 - γ) ^ n)⁻¹ ≤ Real.exp ((n : ℝ) * γ + (n : ℝ) * γ ^ 2) := by
  have h1mg : 0 < 1 - γ := by linarith
  have hstep : (1 - γ)⁻¹ ≤ Real.exp (γ + γ ^ 2) := by
    have hexp_ge : 1 + (γ + γ ^ 2) + (γ + γ ^ 2) ^ 2 / 2 ≤ Real.exp (γ + γ ^ 2) := by
      have h := Real.sum_le_exp_of_nonneg (x := γ + γ ^ 2) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    have hprod : 1 ≤ (1 - γ) * (1 + (γ + γ ^ 2) + (γ + γ ^ 2) ^ 2 / 2) := by
      have h1 : (1 - γ) * (1 + (γ + γ ^ 2) + (γ + γ ^ 2) ^ 2 / 2) - 1 =
          γ ^ 2 * (1 / 2 - γ / 2 - γ ^ 2 / 2 - γ ^ 3 / 2) := by ring
      have h2 : 0 ≤ 1 / 2 - γ / 2 - γ ^ 2 / 2 - γ ^ 3 / 2 := by nlinarith
      nlinarith [sq_nonneg γ]
    rw [inv_le_iff_one_le_mul₀' h1mg]
    exact hprod.trans (mul_le_mul_of_nonneg_left hexp_ge h1mg.le)
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr h1mg.le) hstep n
  rw [inv_pow, ← Real.exp_nat_mul] at hpow
  rwa [mul_add] at hpow

/-- Elementary inequality `exp u ≤ 1 + u + u^2` for `0 ≤ u ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h1 := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at h1
  rw [abs_le] at h1
  have h2 := h1.2
  rw [abs_of_nonneg hu0] at h2
  have h3 : u ^ 2 * ((2 : ℝ) + 1) / (2 * 2) ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  norm_num at h2
  linarith

/-- Basic parameter bounds for Corollary 2A (`n ≥ 4`). -/
private lemma cor2a_params (n : ℕ) (hn : 4 ≤ n) :
    let γ : ℝ := 1 / ((n : ℝ) * Real.log n)
    let A : ℝ := ((1 + γ) ^ n - (1 - γ) ^ n) / γ ^ n
    let p : ℝ := 2 * ((1 - γ) / 2) ^ n
    0 < γ ∧ γ ≤ 1 / 5 ∧ 0 < p ∧ p < 1 ∧ 0 < A ∧ 1 < A * p / 2 ∧
    A * p / 2 ≤ 2 * (n : ℝ) * γ / (2 * γ) ^ n := by
  intro γ A p
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log n := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc 2 * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
      _ = Real.log 4 := by rw [← h4]
      _ ≤ Real.log n := Real.log_le_log (by norm_num) hn_r
  have hlogn_gt1 : 1.38 < Real.log n := by linarith
  have hlogn_pos : 0 < Real.log n := by linarith
  have hγ0 : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 5 := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1mg_pos : 0 < 1 - γ := by linarith
  have hp0 : 0 < p := mul_pos (by norm_num) (pow_pos (div_pos h1mg_pos (by norm_num)) n)
  have hp_lt : p < 1 := by
    dsimp only [p]
    have hle : (1 - γ) / 2 ≤ 1 / 2 := by linarith
    have hpow : ((1 - γ) / 2) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hle n
    have h2n : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h16 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
    linarith
  have hA_pos : 0 < A := by
    dsimp only [A]
    apply div_pos _ (pow_pos hγ0 n)
    have : (1 - γ) ^ n < (1 + γ) ^ n := pow_lt_pow_left₀ (by linarith) h1mg_pos.le (by omega)
    linarith
  have hAp_eq_gen : ∀ g : ℝ, g ≠ 0 →
      (((1 + g) ^ n - (1 - g) ^ n) / g ^ n) * (2 * ((1 - g) / 2) ^ n) / 2 =
        (((1 + g) ^ n - (1 - g) ^ n) * (1 - g) ^ n) / (2 * g) ^ n := by
    intro g hg
    rw [div_pow, mul_pow]
    field_simp [hg]
  have hAp_eq : A * p / 2 = (((1 + γ) ^ n - (1 - γ) ^ n) * (1 - γ) ^ n) / (2 * γ) ^ n :=
    hAp_eq_gen γ hγ0.ne'
  have hAp_le : A * p / 2 ≤ 2 * (n : ℝ) * γ / (2 * γ) ^ n := by
    have hmvt := pow_sub_pow_le_mvt n hγ0.le (by linarith)
    have hprod_le : (1 + γ) ^ (n - 1) * (1 - γ) ^ n ≤ 1 := by
      have h1 : (1 - γ) ^ n = (1 - γ) * (1 - γ) ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [h1, ← mul_assoc, mul_comm ((1 + γ) ^ (n - 1)) (1 - γ), mul_assoc, ← mul_pow]
      have hsq : (1 + γ) * (1 - γ) ≤ 1 := by nlinarith
      have hpow1 : ((1 + γ) * (1 - γ)) ^ (n - 1) ≤ 1 := pow_le_one₀ (by nlinarith) hsq
      nlinarith
    rw [hAp_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc ((1 + γ) ^ n - (1 - γ) ^ n) * (1 - γ) ^ n
        ≤ (2 * (n : ℝ) * γ * (1 + γ) ^ (n - 1)) * (1 - γ) ^ n :=
          mul_le_mul_of_nonneg_right hmvt (pow_nonneg h1mg_pos.le n)
      _ = 2 * (n : ℝ) * γ * ((1 + γ) ^ (n - 1) * (1 - γ) ^ n) := by ring
      _ ≤ 2 * (n : ℝ) * γ * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 2 * (n : ℝ) * γ := mul_one _
  have hAp_gt1 : 1 < A * p / 2 := by
    have hdiff_ge : 2 * γ * (1 - γ) ^ (n - 1) ≤ (1 + γ) ^ n - (1 - γ) ^ n := by
      have hderiv : ∀ x ∈ Ioo (1 - γ) (1 + γ),
          HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
        fun x _ ↦ by simpa using hasDerivAt_pow n x
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ n)
        (fun x ↦ (n : ℝ) * x ^ (n - 1)) (by linarith) (continuous_pow n).continuousOn hderiv
      have hsub : (1 + γ) - (1 - γ) = 2 * γ := by ring
      rw [hsub, eq_div_iff (by linarith)] at hslope
      have hcpow : (1 - γ) ^ (n - 1) ≤ c ^ (n - 1) :=
        pow_le_pow_left₀ h1mg_pos.le hc.1.le (n - 1)
      have hmul1 : (1 - γ) ^ (n - 1) ≤ (n : ℝ) * c ^ (n - 1) := by
        have h1 : (1 - γ) ^ (n - 1) ≤ (n : ℝ) * (1 - γ) ^ (n - 1) := by
          nlinarith [pow_nonneg h1mg_pos.le (n - 1)]
        have h2 : (n : ℝ) * (1 - γ) ^ (n - 1) ≤ (n : ℝ) * c ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hcpow (by linarith)
        exact h1.trans h2
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by linarith : 0 ≤ 2 * γ)
      linarith
    rw [hAp_eq, one_lt_div (by positivity)]
    have hbase_ge : (1.6 : ℝ) * (2 * γ) ≤ (1 - γ) ^ 2 := by nlinarith
    have hfactor : 2 * γ * (1 - γ) ^ (n - 1) * (1 - γ) ^ n =
        (2 * γ) * ((1 - γ) * ((1 - γ) ^ 2) ^ (n - 1)) := by
      rw [← pow_mul]
      have he : (n - 1) + n = 1 + 2 * (n - 1) := by omega
      calc 2 * γ * (1 - γ) ^ (n - 1) * (1 - γ) ^ n
          = 2 * γ * ((1 - γ) ^ (n - 1) * (1 - γ) ^ n) := by ring
        _ = 2 * γ * (1 - γ) ^ ((n - 1) + n) := by rw [← pow_add]
        _ = 2 * γ * (1 - γ) ^ (1 + 2 * (n - 1)) := by rw [he]
        _ = 2 * γ * ((1 - γ) ^ 1 * (1 - γ) ^ (2 * (n - 1))) := by rw [pow_add]
        _ = 2 * γ * ((1 - γ) * (1 - γ) ^ (2 * (n - 1))) := by rw [pow_one]
    have hpow_nm1 : (1.6 : ℝ) ^ (n - 1) * (2 * γ) ^ (n - 1) ≤ ((1 - γ) ^ 2) ^ (n - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase_ge (n - 1)
    have h16_3 : (4 : ℝ) ≤ (1.6 : ℝ) ^ (n - 1) := by
      calc (4 : ℝ) ≤ (1.6 : ℝ) ^ 3 := by norm_num
        _ ≤ (1.6 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos_g : 0 < (2 * γ) ^ (n - 1) := by positivity
    have h4 : 4 * (2 * γ) ^ (n - 1) ≤ ((1 - γ) ^ 2) ^ (n - 1) :=
      le_trans (mul_le_mul_of_nonneg_right h16_3 hpos_g.le) hpow_nm1
    have h1mg_ge : (0.8 : ℝ) ≤ 1 - γ := by linarith
    have h5 : (2 * γ) ^ (n - 1) < (1 - γ) * ((1 - γ) ^ 2) ^ (n - 1) := by nlinarith
    have h2g_pow : (2 * γ) ^ n = (2 * γ) * (2 * γ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h3 : (2 * γ) ^ n < 2 * γ * (1 - γ) ^ (n - 1) * (1 - γ) ^ n := by
      rw [h2g_pow, hfactor]
      exact mul_lt_mul_of_pos_left h5 (by positivity)
    exact lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_right hdiff_ge (pow_nonneg h1mg_pos.le n))
  exact ⟨hγ0, hγ_le, hp0, hp_lt, hA_pos, hAp_gt1, hAp_le⟩

/-- Pure real-analytic bound for Corollary 2A (`n ≥ 4`). -/
private lemma cor2a_algebra_bound (n : ℕ) (hn : 4 ≤ n) :
    let γ : ℝ := 1 / ((n : ℝ) * Real.log n)
    let A : ℝ := ((1 + γ) ^ n - (1 - γ) ^ n) / γ ^ n
    let p : ℝ := 2 * ((1 - γ) / 2) ^ n
    0 < γ ∧ γ < 1 / 2 ∧ 0 < p ∧ p < 1 ∧ 0 < A ∧ 1 < A * p / 2 ∧
    2 + (2 / p) * (1 + Real.log (A * p / 2)) ≤ (2 : ℝ) ^ n *
      ((n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) +
        (1 - Real.log 2) * (n : ℝ) +
        35 * ((n : ℝ) * Real.log (Real.log n) / Real.log n)) := by
  intro γ A p
  obtain ⟨hγ0, hγ_le, hp0, hp_lt, hA_pos, hAp_gt1, hAp_le⟩ := cor2a_params n hn
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log n := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc 2 * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
      _ = Real.log 4 := by rw [← h4]
      _ ≤ Real.log n := Real.log_le_log (by norm_num) hn_r
  have hlogn_gt1 : 1.38 < Real.log n := by linarith only [hlog2_gt, hlogn_ge]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_gt1]
  have hloglogn_pos : 0.27 < Real.log (Real.log n) := by
    have h1 : Real.log 1.38 ≤ Real.log (Real.log n) :=
      Real.log_le_log (by norm_num) hlogn_gt1.le
    have h2 := Real.log_le_sub_one_of_pos (x := (1.38 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h2
    linarith only [h1, h2]
  have hγ1 : γ < 1 / 2 := by linarith only [hγ_le]
  have h1mg_pos : 0 < 1 - γ := by linarith only [hγ_le]
  refine ⟨hγ0, hγ1, hp0, hp_lt, hA_pos, hAp_gt1, ?_⟩
  have h2p_eq : 2 / p = (2 : ℝ) ^ n * ((1 - γ) ^ n)⁻¹ := by
    change 2 / (2 * ((1 - γ) / 2) ^ n) = _
    rw [div_pow]
    field_simp [(pow_pos h1mg_pos n).ne']
  have hinv_le : ((1 - γ) ^ n)⁻¹ ≤ 1 + 1 / Real.log n + 3 / (Real.log n) ^ 2 := by
    have hu_eq : (n : ℝ) * γ + (n : ℝ) * γ ^ 2 =
        1 / Real.log n + 1 / ((n : ℝ) * (Real.log n) ^ 2) := by
      dsimp only [γ]; field_simp [hlogn_pos.ne', (by linarith only [hn_r] : (n : ℝ) ≠ 0)]
    have hu_le1 : (n : ℝ) * γ + (n : ℝ) * γ ^ 2 ≤ 1 := by
      rw [hu_eq]
      have h1 : 1 / Real.log n ≤ 1 / 1.38 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn_gt1.le
      have h2 : 1 / ((n : ℝ) * (Real.log n) ^ 2) ≤ 1 / (4 * 1.38 ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hn_r (pow_le_pow_left₀ (by norm_num) hlogn_gt1.le 2) (by norm_num)
            (by linarith only [hn_r]))
      linarith only [h1, h2]
    have hcomb := (inv_one_sub_pow_le_exp n hγ0 (by linarith only [hγ_le])).trans
      (exp_le_one_add_add_sq (by positivity) hu_le1)
    rw [hu_eq] at hcomb
    have hpos2 : 0 < (Real.log n) ^ 2 := sq_pos_of_pos hlogn_pos
    have hinv_n : 1 / ((n : ℝ) * (Real.log n) ^ 2) ≤ 1 / (4 * (Real.log n) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hn_r hpos2.le)
    have hinv_n1 : 1 / ((n : ℝ) * (Real.log n) ^ 2) ≤ 1 / (4 * Real.log n) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hn_r (by nlinarith only [hlogn_gt1]) hlogn_pos.le (by linarith only [hn_r]))
    have hsum_le : 1 / Real.log n + 1 / ((n : ℝ) * (Real.log n) ^ 2) ≤ 5 / (4 * Real.log n) := by
      have : 1 / Real.log n + 1 / (4 * Real.log n) = 5 / (4 * Real.log n) := by
        field_simp [hlogn_pos.ne']; ring
      linarith only [hinv_n1, this]
    have hsq : (1 / Real.log n + 1 / ((n : ℝ) * (Real.log n) ^ 2)) ^ 2 ≤
        25 / (16 * (Real.log n) ^ 2) := by
      calc (1 / Real.log n + 1 / ((n : ℝ) * (Real.log n) ^ 2)) ^ 2
          ≤ (5 / (4 * Real.log n)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_le 2
        _ = 25 / (16 * (Real.log n) ^ 2) := by ring
    have htot : 25 / (16 * (Real.log n) ^ 2) + 1 / (4 * (Real.log n) ^ 2) ≤
        3 / (Real.log n) ^ 2 := by
      have heq_l : 25 / (16 * (Real.log n) ^ 2) + 1 / (4 * (Real.log n) ^ 2) =
          29 / (16 * (Real.log n) ^ 2) := by field_simp [hpos2.ne']; ring
      have heq_r : 3 / (Real.log n) ^ 2 = 48 / (16 * (Real.log n) ^ 2) := by
        field_simp [hpos2.ne']; ring
      rw [heq_l, heq_r]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcomb, hinv_n, hsq, htot]
  have hlogAp_le : 1 + Real.log (A * p / 2) ≤
      (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) - Real.log 2 * (n : ℝ) + 2 := by
    have hlog_mono := Real.log_le_log (by linarith only [hAp_gt1]) hAp_le
    have h2ng : 2 * (n : ℝ) * γ = 2 / Real.log n := by
      dsimp only [γ]; field_simp [(by linarith only [hn_r] : (n : ℝ) ≠ 0), hlogn_pos.ne']
    have hlog2g : Real.log (2 * γ) = Real.log 2 - (Real.log n + Real.log (Real.log n)) := by
      have h2g : 2 * γ = 2 / ((n : ℝ) * Real.log n) := by dsimp only [γ]; ring
      rw [h2g, Real.log_div (by norm_num) (by positivity),
        Real.log_mul (by linarith only [hn_r]) hlogn_pos.ne']
    have hrhs : Real.log (2 * (n : ℝ) * γ / (2 * γ) ^ n) =
        Real.log (2 / Real.log n) + (n : ℝ) * (Real.log n + Real.log (Real.log n) - Real.log 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, h2ng, hlog2g]
      ring
    have hlog2div : Real.log (2 / Real.log n) ≤ 1 := by
      have hle : 2 / Real.log n ≤ 2 := by rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn_gt1]
      calc Real.log (2 / Real.log n) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
        _ ≤ 1 := by linarith only [hlog2_lt]
    linarith only [hlog_mono, hrhs, hlog2div]
  set L := Real.log n
  set LL := Real.log (Real.log n)
  have hQ_nn : 0 ≤ 1 + Real.log (A * p / 2) := by linarith [Real.log_nonneg hAp_gt1.le]
  have h1 : (2 / p) * (1 + Real.log (A * p / 2)) ≤
      (2 : ℝ) ^ n * ((1 + 1 / L + 3 / L ^ 2) *
        ((n : ℝ) * L + (n : ℝ) * LL - Real.log 2 * (n : ℝ) + 2)) := by
    rw [h2p_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hinv_le hlogAp_le hQ_nn (by positivity)
  have hL_half : L ≤ (n : ℝ) / 2 := by
    have h1' : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hn_r])
    have h2' : L = Real.log 2 + Real.log ((n : ℝ) / 2) := by
      dsimp only [L]
      rw [← Real.log_mul (by norm_num) (by linarith only [hn_r])]
      congr 1; ring
    linarith only [h1', h2', hlog2_lt]
  have hfrac : (0.54 : ℝ) ≤ (n : ℝ) * LL / L := by
    rw [le_div_iff₀ hlogn_pos]; nlinarith only [hL_half, hloglogn_pos, hn_r]
  have h2_small : (2 : ℝ) ≤ (2 : ℝ) ^ n * (1 * ((n : ℝ) * LL / L)) := by
    have h2n : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    nlinarith only [h2n, hfrac]
  have hprod_expand :
      (1 + 1 / L + 3 / L ^ 2) * ((n : ℝ) * L + (n : ℝ) * LL - Real.log 2 * (n : ℝ) + 2) ≤
        (n : ℝ) * L + (n : ℝ) * LL + (1 - Real.log 2) * (n : ℝ) + 34 * ((n : ℝ) * LL / L) := by
    have hmain : (1 + 1 / L + 3 / L ^ 2) * ((n : ℝ) * L + (n : ℝ) * LL - Real.log 2 * (n : ℝ) + 2) -
        ((n : ℝ) * L + (n : ℝ) * LL + (1 - Real.log 2) * (n : ℝ)) =
        ((n : ℝ) * LL / L) + 3 * (n : ℝ) / L + 3 * (n : ℝ) * LL / L ^ 2
        - Real.log 2 * (n : ℝ) / L - 3 * Real.log 2 * (n : ℝ) / L ^ 2
        + 2 + 2 / L + 6 / L ^ 2 := by
      field_simp [hlogn_pos.ne']
      ring
    have ht1 : 3 * (n : ℝ) / L ≤ 12 * ((n : ℝ) * LL / L) := by
      rw [show 12 * ((n : ℝ) * LL / L) = (12 * LL) * (n : ℝ) / L by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hloglogn_pos, hn_r]) hlogn_pos.le
    have ht2 : 3 * (n : ℝ) * LL / L ^ 2 ≤ 3 * ((n : ℝ) * LL / L) := by
      rw [show 3 * (n : ℝ) * LL / L ^ 2 = (3 / L) * ((n : ℝ) * LL / L) by
        field_simp [hlogn_pos.ne']]
      have h3L : 3 / L ≤ 3 := by rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn_gt1]
      exact mul_le_mul_of_nonneg_right h3L (by positivity)
    have ht3 : 2 + 2 / L + 6 / L ^ 2 ≤ 18 * ((n : ℝ) * LL / L) := by
      have h2L : 2 / L ≤ 2 := by rw [div_le_iff₀ hlogn_pos]; linarith only [hlogn_gt1]
      have h6L : 6 / L ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
        nlinarith only [hlogn_gt1]
      linarith only [h2L, h6L, hfrac]
    have hneg1 : 0 ≤ Real.log 2 * (n : ℝ) / L := by positivity
    have hneg2 : 0 ≤ 3 * Real.log 2 * (n : ℝ) / L ^ 2 := by positivity
    linarith only [hmain, ht1, ht2, ht3, hneg1, hneg2]
  have hmul := mul_le_mul_of_nonneg_left hprod_expand (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
  linarith only [h1, h2_small, hmul]

/-- **Corollary 2A (Asymptotic Symmetric Bound, all `n ≥ 4`)**:
`∃ C : ℝ, ∀ n ≥ 4, ∀ K = -K ⊂ ℝⁿ`, `K` admits an opposite-pair unit illumination by `m` pairs
(hence a covering by `2m` homothets) with
`2m ≤ 2^n * (n ln n + n ln ln n + (1 - ln 2) n + C * n ln ln n / ln n)`. -/
theorem symm_asymptotic :
    ∃ C : ℝ, ∀ (n : ℕ), 4 ≤ n →
      ∀ (K : Set (Rn n)), IsConvexBody K → IsSymm K →
        ∃ m : ℕ, 0 < m ∧
          (2 * m : ℝ) ≤ (2 : ℝ) ^ n *
            ((n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) +
              (1 - Real.log 2) * (n : ℝ) +
              C * ((n : ℝ) * Real.log (Real.log n) / Real.log n)) ∧
          OppositePairIlluminates K m ∧ CoveredByHomothets K (2 * m) := by
  refine ⟨35, fun n hn K hK hK_symm ↦ ?_⟩
  obtain ⟨hγ0, hγ1, hp0, hp_lt, hA_pos, hAp_gt1, hRHS_le⟩ := cor2a_algebra_bound n hn
  set γ : ℝ := 1 / ((n : ℝ) * Real.log n)
  set A : ℝ := ((1 + γ) ^ n - (1 - γ) ^ n) / γ ^ n
  set p : ℝ := 2 * ((1 - γ) / 2) ^ n
  have hint_R2 : ∀ M_p : ℕ,
      (1 / γ ^ n) * (∫ ρ in (1 - γ)..(1 + γ),
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - γ) ((2 + 1 - γ - ρ) / 2) / 2) ^ n) ^ M_p) =
        A * (1 - p) ^ M_p := by
    intro M_p
    have hcongr : ∫ ρ in (1 - γ)..(1 + γ),
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - γ) ((2 + 1 - γ - ρ) / 2) / 2) ^ n) ^ M_p =
        ∫ ρ in (1 - γ)..(1 + γ), ((n : ℝ) * ρ ^ (n - 1)) * (1 - p) ^ M_p := by
      refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
      rw [uIcc_of_le (by linarith)] at hρ
      have hmin : min (1 - γ) ((2 + 1 - γ - ρ) / 2) = 1 - γ := min_eq_left (by linarith [hρ.2])
      rw [hmin]
    rw [hcongr, intervalIntegral.integral_mul_const]
    have hderiv : ∀ x ∈ uIcc (1 - γ) (1 + γ),
        HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
      fun x _ ↦ by simpa using hasDerivAt_pow n x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable _ _)]
    dsimp only [A]
    ring
  let M_p : ℕ := Nat.ceil (Real.log (A * p / 2) / p)
  have hMp_ge : Real.log (A * p / 2) / p ≤ (M_p : ℝ) := Nat.le_ceil _
  have hMp_lt : (M_p : ℝ) < Real.log (A * p / 2) / p + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hAp_gt1.le) hp0.le)
  have htail_le : A * (1 - p) ^ M_p ≤ 2 / p := by
    have h1mp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow : (1 - p) ^ M_p ≤ Real.exp (-(M_p : ℝ) * p) := by
      have h := pow_le_pow_left₀ (by linarith) h1mp M_p
      rw [← Real.exp_nat_mul] at h
      simpa [mul_neg, neg_mul] using h
    have hexp_le : Real.exp (-(M_p : ℝ) * p) ≤ Real.exp (-Real.log (A * p / 2)) := by
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hp0).mp hMp_ge
      linarith
    rw [Real.exp_neg, Real.exp_log (by linarith)] at hexp_le
    calc A * (1 - p) ^ M_p ≤ A * (A * p / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp_le) hA_pos.le
      _ = 2 / p := by field_simp [hA_pos.ne', hp0.ne']
  have hMp_pos : 1 ≤ M_p := by
    have hpos_q : 0 < Real.log (A * p / 2) / p := div_pos (Real.log_pos hAp_gt1) hp0
    by_contra h
    have h0' : M_p = 0 := by omega
    rw [h0', Nat.cast_zero] at hMp_ge
    linarith
  let m : ℕ := Nat.floor (((2 * M_p : ℝ) + A * (1 - p) ^ M_p) / 2)
  have hm_pos : 0 < m := by
    have hge1 : (1 : ℝ) ≤ ((2 * M_p : ℝ) + A * (1 - p) ^ M_p) / 2 := by
      have hMp1 : (1 : ℝ) ≤ (M_p : ℝ) := by exact_mod_cast hMp_pos
      have hAt : 0 ≤ A * (1 - p) ^ M_p := mul_nonneg hA_pos.le (pow_nonneg (by linarith) M_p)
      linarith
    exact Nat.floor_pos.mpr hge1
  have hm_le : (2 * m : ℝ) ≤ (2 * M_p : ℝ) + A * (1 - p) ^ M_p := by
    have hfl : (m : ℝ) ≤ ((2 * M_p : ℝ) + A * (1 - p) ^ M_p) / 2 :=
      Nat.floor_le (by positivity)
    linarith
  have hm_strict : (2 * M_p : ℝ) + A * (1 - p) ^ M_p < ((2 * m : ℕ) : ℝ) + 2 := by
    have hlt := Nat.lt_floor_add_one (((2 * M_p : ℝ) + A * (1 - p) ^ M_p) / 2)
    push_cast
    linarith
  have hthm2 := symm_radial_shell (by omega) hK hK_symm hγ0 hγ1 (by linarith) le_rfl
    (by linarith) hp_lt (M_p := M_p) (B := 2 * m) (by omega) ⟨m, by omega⟩
    (by rw [hint_R2]; exact hm_strict)
  have h2m_div : (2 * m) / 2 = m := by omega
  rw [h2m_div] at hthm2
  refine ⟨m, hm_pos, ?_, hthm2.1, hthm2.2⟩
  have h2Mp : (2 * M_p : ℝ) ≤ (2 / p) * Real.log (A * p / 2) + 2 := by
    have : (2 : ℝ) * (M_p : ℝ) ≤ 2 * (Real.log (A * p / 2) / p + 1) := by linarith
    linarith [show 2 * (Real.log (A * p / 2) / p + 1) = (2 / p) * Real.log (A * p / 2) + 2 by ring]
  have h2m_le_RHS : (2 * m : ℝ) ≤ 2 + (2 / p) * (1 + Real.log (A * p / 2)) := by linarith
  exact h2m_le_RHS.trans hRHS_le

end

end Theorem2

end HadwigerHighDim
