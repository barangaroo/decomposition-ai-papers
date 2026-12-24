import Solution.Basic
import Solution.Theorem2
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Group.Integral

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise ENNReal

namespace HadwigerHighDim

namespace Theorem3

noncomputable section

/-- **Lemma 4.1 (Stein Symmetry Core, Stein 1956)**:
Every convex body `K ⊂ ℝᵈ` (`d ≥ 1`) with `vol(K) = 1` admits a translate `K' = K - c`
with `vol(K') = 1` whose centrally symmetric core `S = K' ∩ (-K')` is a centrally symmetric
convex body containing `0 ∈ int(S) ⊆ int(K')` with `vol(S) ≥ 2⁻ᵈ`. -/
theorem stein_symmetry_core {d : ℕ} (_hd : 1 ≤ d) {K : Set (Rn d)}
    (hK : IsConvexBody K) (hvol : volume K = 1) :
    ∃ c : Rn d,
      let K' : Set (Rn d) := (fun x : Rn d ↦ x + (-c)) '' K
      let S : Set (Rn d) := K' ∩ ((fun x : Rn d ↦ -x) '' K')
      IsConvexBody K' ∧ volume K' = 1 ∧ IsConvexBody S ∧ IsSymm S ∧
        (0 : Rn d) ∈ interior S ∧ S ⊆ K' ∧ ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤ volume S := by
  -- Step 1: Tonelli gives `∫⁻ x, vol(K ∩ (x - K)) = 1`.
  let B : Set (Rn d × Rn d) := {p | p.2 ∈ K ∧ p.1 - p.2 ∈ K}
  have hB_closed : IsClosed B :=
    (hK.isClosed.preimage continuous_snd).inter
      (hK.isClosed.preimage (continuous_fst.sub continuous_snd))
  have hB_meas : MeasurableSet B := hB_closed.measurableSet
  let f : Rn d → ℝ≥0∞ := fun x ↦ volume {y : Rn d | y ∈ K ∧ x - y ∈ K}
  have hf_eq : ∀ x, f x = ∫⁻ y, B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y) ∂volume := by
    intro x
    have hslice : (fun y ↦ B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y)) =
        ({y : Rn d | y ∈ K ∧ x - y ∈ K}).indicator (1 : Rn d → ℝ≥0∞) := by
      ext y
      have hmem : (x, y) ∈ B ↔ y ∈ {y : Rn d | y ∈ K ∧ x - y ∈ K} := Iff.rfl
      by_cases h : y ∈ {y : Rn d | y ∈ K ∧ x - y ∈ K}
      · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
    rw [hslice, lintegral_indicator_one]
    exact (hK.isClosed.inter (hK.isClosed.preimage (continuous_const.sub continuous_id))).measurableSet
  have hf_meas : Measurable f := by
    have heq : f = fun x ↦ ∫⁻ y, B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y) ∂volume :=
      funext hf_eq
    rw [heq]
    exact (measurable_const.indicator hB_meas).lintegral_prod_right'
  have hint_f : ∫⁻ x, f x ∂volume = 1 := by
    simp_rw [hf_eq]
    rw [lintegral_lintegral_swap (f := fun x y ↦ B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y))
      (measurable_const.indicator hB_meas).aemeasurable]
    have hinner : ∀ y, ∫⁻ x, B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y) ∂volume =
        K.indicator (1 : Rn d → ℝ≥0∞) y := by
      intro y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        have hslice : (fun x ↦ B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y)) =
            ((fun z : Rn d ↦ z + y) '' K).indicator (1 : Rn d → ℝ≥0∞) := by
          ext x
          have hiff : (x, y) ∈ B ↔ x ∈ (fun z : Rn d ↦ z + y) '' K := by
            simp only [B, mem_ofPred_eq, hy, true_and, mem_image]
            exact ⟨fun hx ↦ ⟨x - y, hx, sub_add_cancel x y⟩,
              fun ⟨z, hz, hzx⟩ ↦ by
                have : x - y = z := by rw [← hzx]; abel
                rwa [this]⟩
          by_cases hx : (x, y) ∈ B
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]; rfl
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
        rw [hslice, lintegral_indicator_one (isConvexBody_translate hK y).measurableSet,
          volume_translate_image, hvol]
        rfl
      · rw [Set.indicator_of_notMem hy]
        have hz : ∀ x, B.indicator (1 : Rn d × Rn d → ℝ≥0∞) (x, y) = 0 :=
          fun x ↦ Set.indicator_of_notMem (fun h ↦ hy h.1) _
        simp [hz]
    simp_rw [hinner]
    rw [lintegral_indicator_one hK.measurableSet, hvol]
  -- Step 2: `f` is supported on `2 • K`, whose volume is `2^d`.
  let K2 : Set (Rn d) := (fun z : Rn d ↦ (2 : ℝ) • z) '' K
  have hK2_body : IsConvexBody K2 := isConvexBody_smul hK (by norm_num)
  have hK2_vol : volume K2 = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    rw [volume_smul_image_of_nonneg (by norm_num), hvol, mul_one]
  have hf_zero_outside : ∀ x, x ∉ K2 → f x = 0 := by
    intro x hx
    have hempty : {y : Rn d | y ∈ K ∧ x - y ∈ K} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hyK, hxyK⟩
      apply hx
      refine ⟨(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x - y),
        hK.convex hyK hxyK (by norm_num) (by norm_num) (by norm_num), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    simp [f, hempty]
  have hint_K2 : ∫⁻ x in K2, f x ∂volume = 1 := by
    rw [← hint_f, ← lintegral_indicator hK2_body.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ K2
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, hf_zero_outside x hx]
  -- Step 3: There exists `x* ∈ 2 • K` with `f x* ≥ (1/2)^d`.
  have hex_x : ∃ x ∈ K2, ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤ f x := by
    by_contra hall
    push Not at hall
    let c0 : ℝ := (1 / 2 : ℝ) ^ d
    have hc0_pos : 0 < c0 := by positivity
    let A : ℕ → Set (Rn d) := fun k ↦
      {x ∈ K2 | f x ≤ ENNReal.ofReal (c0 - c0 / ((k : ℝ) + 2))}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
      hK2_body.measurableSet.inter (measurableSet_le hf_meas measurable_const)
    have hA_cover : K2 ⊆ ⋃ k : ℕ, A k := by
      intro x hx
      have hlt : f x < ENNReal.ofReal c0 := hall x hx
      have hfx_ne_top : f x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt ENNReal.ofReal_lt_top.le)
      have hlt_r : (f x).toReal < c0 := by
        have := (ENNReal.toReal_lt_toReal hfx_ne_top ENNReal.ofReal_ne_top).mpr hlt
        rwa [ENNReal.toReal_ofReal hc0_pos.le] at this
      obtain ⟨k, hk⟩ := exists_nat_gt (c0 / (c0 - (f x).toReal))
      refine mem_iUnion.mpr ⟨k, hx, ?_⟩
      have hgap : 0 < c0 - (f x).toReal := sub_pos.mpr hlt_r
      have hdiv_lt : c0 / ((k : ℝ) + 2) < c0 - (f x).toReal := by
        have h1 : c0 / (c0 - (f x).toReal) < (k : ℝ) + 2 := by linarith
        have h2 : c0 < ((k : ℝ) + 2) * (c0 - (f x).toReal) := (div_lt_iff₀ hgap).mp h1
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hle_r : (f x).toReal ≤ c0 - c0 / ((k : ℝ) + 2) := by linarith
      rw [← ENNReal.ofReal_toReal hfx_ne_top]
      exact ENNReal.ofReal_le_ofReal hle_r
    have hex_k : ∃ k : ℕ, 0 < volume (A k) := by
      by_contra h0all
      push Not at h0all
      have h0u : volume (⋃ k : ℕ, A k) = 0 :=
        measure_iUnion_null fun k ↦ le_antisymm (h0all k) bot_le
      have hK2_0 : volume K2 = 0 := measure_mono_null hA_cover h0u
      exact (volume_convexBody_pos hK2_body).ne' hK2_0
    obtain ⟨k, hk_pos⟩ := hex_k
    have hAk_sub : A k ⊆ K2 := fun x hx ↦ hx.1
    have hAk_fin : volume (A k) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_convexBody_ne_top hK2_body) (measure_mono hAk_sub)
    let δ : ℝ := c0 / ((k : ℝ) + 2)
    have hδ_pos : 0 < δ := div_pos hc0_pos (by positivity)
    have hc0_sub_nn : 0 ≤ c0 - δ := by
      have : δ ≤ c0 / 2 := div_le_div_of_nonneg_left hc0_pos.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hsplit : ∫⁻ x in K2, f x ∂volume =
        (∫⁻ x in A k, f x ∂volume) + (∫⁻ x in K2 \ A k, f x ∂volume) := by
      have hunion : K2 = A k ∪ (K2 \ A k) := (union_sdiff_cancel hAk_sub).symm
      conv_lhs => rw [hunion]
      exact lintegral_union (hK2_body.measurableSet.diff (hA_meas k)) disjoint_sdiff_self_right
    have h1 : ∫⁻ x in A k, f x ∂volume ≤ ENNReal.ofReal (c0 - δ) * volume (A k) := by
      calc ∫⁻ x in A k, f x ∂volume
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (c0 - δ) ∂volume :=
            setLIntegral_mono' (hA_meas k) fun x hx ↦ hx.2
        _ = ENNReal.ofReal (c0 - δ) * volume (A k) := setLIntegral_const (A k) _
    have h2 : ∫⁻ x in K2 \ A k, f x ∂volume ≤ ENNReal.ofReal c0 * volume (K2 \ A k) := by
      calc ∫⁻ x in K2 \ A k, f x ∂volume
          ≤ ∫⁻ _ in K2 \ A k, ENNReal.ofReal c0 ∂volume :=
            setLIntegral_mono' (hK2_body.measurableSet.diff (hA_meas k))
              fun x hx ↦ (hall x hx.1).le
        _ = ENNReal.ofReal c0 * volume (K2 \ A k) := setLIntegral_const (K2 \ A k) _
    have hlt_part : ENNReal.ofReal (c0 - δ) * volume (A k) < ENNReal.ofReal c0 * volume (A k) := by
      have hlt_c : ENNReal.ofReal (c0 - δ) < ENNReal.ofReal c0 :=
        (ENNReal.ofReal_lt_ofReal_iff hc0_pos).mpr (by linarith)
      simpa [mul_comm] using ENNReal.mul_lt_mul_right hk_pos.ne' hAk_fin hlt_c
    have hsum_lt : (∫⁻ x in A k, f x ∂volume) + (∫⁻ x in K2 \ A k, f x ∂volume) <
        ENNReal.ofReal c0 * volume (A k) + ENNReal.ofReal c0 * volume (K2 \ A k) := by
      have hfin2 : ENNReal.ofReal c0 * volume (K2 \ A k) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top (volume_convexBody_ne_top hK2_body) (measure_mono sdiff_subset))
      exact lt_of_le_of_lt (add_le_add_right h2 _)
        (lt_of_lt_of_le (ENNReal.add_lt_add_right hfin2 (lt_of_le_of_lt h1 hlt_part)) le_rfl)
    have hrhs_eq : ENNReal.ofReal c0 * volume (A k) + ENNReal.ofReal c0 * volume (K2 \ A k) = 1 := by
      rw [← mul_add, ← measure_union disjoint_sdiff_self_right
        (hK2_body.measurableSet.diff (hA_meas k)), union_sdiff_cancel hAk_sub, hK2_vol,
        ← ENNReal.ofReal_mul hc0_pos.le]
      have hprod : c0 * (2 : ℝ) ^ d = 1 := by
        dsimp only [c0]; rw [div_pow, one_pow]; field_simp
      rw [hprod, ENNReal.ofReal_one]
    rw [← hsplit, hint_K2, hrhs_eq] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  -- Step 4: Translate by `c = (1/2) • x*` and show `S = K' ∩ (-K')` is a symmetric convex body.
  obtain ⟨xstar, _, hxstar⟩ := hex_x
  let c : Rn d := (1 / 2 : ℝ) • xstar
  refine ⟨c, ?_⟩
  let K' : Set (Rn d) := (fun x : Rn d ↦ x + (-c)) '' K
  let S : Set (Rn d) := K' ∩ ((fun x : Rn d ↦ -x) '' K')
  have hK' : IsConvexBody K' := isConvexBody_translate hK (-c)
  have hvolK' : volume K' = 1 := by rw [volume_translate_image, hvol]
  have hS_eq : S = (fun z : Rn d ↦ z + (-c)) '' {y : Rn d | y ∈ K ∧ xstar - y ∈ K} := by
    ext w
    simp only [S, K', mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, hyK, rfl⟩, ⟨_, ⟨z, hzK, rfl⟩, hneg⟩⟩
      refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
      have h2c : c + c = xstar := by
        dsimp only [c]; rw [← two_smul ℝ, smul_smul]; norm_num
      have hzy : xstar - y = z := by
        have h1 : -z + c = y - c := by
          calc -z + c = -(z + -c) := by abel
            _ = y + -c := hneg
            _ = y - c := by abel
        calc xstar - y = (c + c) - y := by rw [h2c]
          _ = -((y - c) - c) := by abel
          _ = -((-z + c) - c) := by rw [← h1]
          _ = z := by abel
      rwa [hzy]
    · rintro ⟨y, ⟨hyK, hxyK⟩, rfl⟩
      refine ⟨⟨y, hyK, rfl⟩, ⟨xstar - y + -c, ⟨xstar - y, hxyK, rfl⟩, ?_⟩⟩
      have h2c : c + c = xstar := by
        dsimp only [c]; rw [← two_smul ℝ, smul_smul]; norm_num
      calc -(xstar - y + -c) = -((c + c) - y + -c) := by rw [h2c]
        _ = y + -c := by abel
  have hS_vol : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤ volume S := by
    rw [hS_eq, volume_translate_image]
    exact hxstar
  have hS_symm : IsSymm S := by
    rintro w ⟨hw1, ⟨z, hz, hzw⟩⟩
    have hzw' : -z = w := hzw
    have hnw : -w = z := by rw [← hzw', neg_neg]
    exact ⟨hnw ▸ hz, ⟨w, hw1, rfl⟩⟩
  have hS_compact : IsCompact S :=
    hK'.isCompact.inter (hK'.isCompact.image continuous_neg)
  have hS_convex : Convex ℝ S := by
    refine hK'.convex.inter ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hK'.convex hx hy ha hb hab, by dsimp only; rw [smul_neg, smul_neg]; abel⟩
  have hS_int_ne : (interior S).Nonempty := by
    rw [hS_convex.interior_nonempty_iff_affineSpan_eq_top]
    by_contra hspan
    have hvol0 : volume S = 0 :=
      measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _ hspan)
    have hpos : (0 : ℝ≥0∞) < volume S :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hS_vol
    rw [hvol0] at hpos
    exact lt_irrefl 0 hpos
  have hS_body : IsConvexBody S := ⟨hS_compact, hS_convex, hS_int_ne⟩
  have h0S : (0 : Rn d) ∈ interior S := zero_mem_interior_of_symm hS_body hS_symm
  exact ⟨hK', hvolK', hS_body, hS_symm, h0S, inter_subset_left, hS_vol⟩

/-- **Finite-Set Gorodzha Overlap-Energy Lemma (Lemma 4.2')**:
For any nonempty finite set `F ⊂ ℝᵈ`, compact `T ⊂ ℝᵈ` with `0 < vol(T)`, and compact `C ⊂ ℝᵈ`
containing `a + T` for every `a ∈ F`, there exists a nonnegative integrable density `h : ℝᵈ → ℝ`
with `0 < ∫ h ≤ vol(C) / vol(T)` and `(h * 1_T)(a) ≥ 1` for every `a ∈ F`. -/
theorem finite_gorodzha_overlap_energy {d : ℕ}
    (F : Finset (Rn d)) (hF : F.Nonempty)
    {T C : Set (Rn d)} (hT_comp : IsCompact T) (hT_pos : 0 < volume T)
    (hC_comp : IsCompact C) (hFT_sub : ∀ a ∈ F, (fun x : Rn d ↦ x + a) '' T ⊆ C) :
    ∃ h : Rn d → ℝ,
      (∀ y, 0 ≤ h y) ∧
      Integrable h volume ∧
      0 < ∫ y, h y ∂volume ∧
      ∫ y, h y ∂volume ≤ (volume C).toReal / (volume T).toReal ∧
      ∀ a ∈ F, 1 ≤ ∫ y, T.indicator (1 : Rn d → ℝ) (a - y) * h y ∂volume := by
  classical
  have hT_meas : MeasurableSet T := hT_comp.isClosed.measurableSet
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hT_ne_top : volume T ≠ ⊤ := hT_comp.measure_lt_top.ne
  have hC_ne_top : volume C ≠ ⊤ := hC_comp.measure_lt_top.ne
  have hT_rpos : 0 < (volume T).toReal := ENNReal.toReal_pos hT_pos.ne' hT_ne_top
  obtain ⟨a₀, ha₀⟩ := hF
  have hC_pos : 0 < volume C := by
    have hvol_eq : volume ((fun x : Rn d ↦ x + a₀) '' T) = volume T := volume_translate_image a₀ T
    exact lt_of_lt_of_le (hvol_eq ▸ hT_pos) (measure_mono (hFT_sub a₀ ha₀))
  have hC_rpos : 0 < (volume C).toReal := ENNReal.toReal_pos hC_pos.ne' hC_ne_top
  -- Covariogram `g z = ∫ x, 1_T(x) * 1_T(x - z)`.
  let indT : Rn d → ℝ := T.indicator 1
  have hindT_int : ∀ a : Rn d, Integrable (fun x : Rn d ↦ indT (x - a)) volume := fun a ↦ by
    have heq : (fun x : Rn d ↦ indT (x - a)) = ((fun z : Rn d ↦ z + a) '' T).indicator 1 := by
      ext x
      have hiff : x - a ∈ T ↔ x ∈ (fun z : Rn d ↦ z + a) '' T := by
        simp only [mem_image]
        exact ⟨fun h ↦ ⟨x - a, h, sub_add_cancel x a⟩,
          fun ⟨z, hz, hzx⟩ ↦ by
            have : x - a = z := by rw [← hzx]; abel
            rwa [this]⟩
      dsimp only [indT]
      by_cases h : x - a ∈ T
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [heq]
    have hcomp_img : IsCompact ((fun z : Rn d ↦ z + a) '' T) :=
      hT_comp.image (continuous_add_const a)
    exact (integrable_indicator_iff hcomp_img.isClosed.measurableSet).mpr
      (integrableOn_const (by rw [volume_translate_image]; exact hT_ne_top))
  have hindT_prod_int : ∀ a b : Rn d,
      Integrable (fun x : Rn d ↦ indT (x - a) * indT (x - b)) volume := by
    intro a b
    refine Integrable.mono' (hindT_int a) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((hindT_int a).aestronglyMeasurable.mul (hindT_int b).aestronglyMeasurable)
    · have ha : 0 ≤ indT (x - a) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hb0 : 0 ≤ indT (x - b) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hb1 : indT (x - b) ≤ 1 := by
        dsimp only [indT]; by_cases h : x - b ∈ T <;> simp [h]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hb0)]
      nlinarith
  let g : Rn d → ℝ := fun z ↦ ∫ x, indT x * indT (x - z) ∂volume
  have hg_pair : ∀ a b : Rn d, ∫ x, indT (x - a) * indT (x - b) ∂volume = g (b - a) := by
    intro a b
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun x : Rn d ↦ indT x * indT (x - (b - a))) a
    dsimp only [g]
    rw [← hshift]
    congr 1; ext x
    have : x - a - (b - a) = x - b := by abel
    rw [this]
  have hg_symm : ∀ a b : Rn d, g (a - b) = g (b - a) := by
    intro a b
    rw [← hg_pair b a, ← hg_pair a b]
    congr 1; ext x; exact mul_comm _ _
  -- Minimize quadratic energy `E(p) = ∑ a ∈ F, ∑ b ∈ F, p a * p b * g (a - b)` on the simplex `Δ`.
  let ΔF : Set (F → ℝ) := {p | (∀ a : F, 0 ≤ p a) ∧ ∑ a : F, p a = 1}
  have hΔF_ne : ΔF.Nonempty := by
    refine ⟨fun a ↦ if a.1 = a₀ then 1 else 0, fun a ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩]
    · simp
    · intro b _ hb; have hne : b.1 ≠ a₀ := fun h ↦ hb (Subtype.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΔF_compact : IsCompact ΔF := by
    have hclosed : IsClosed ΔF := by
      have heq : ΔF = (⋂ a : F, {p : F → ℝ | 0 ≤ p a}) ∩ {p : F → ℝ | ∑ a : F, p a = 1} := by
        ext p; simp [ΔF]
      rw [heq]
      refine (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const)
    have hsub : ΔF ⊆ Set.pi Set.univ fun _ : F ↦ Icc (0 : ℝ) 1 := by
      intro p ⟨hp0, hpsum⟩ a _
      refine ⟨hp0 a, ?_⟩
      calc p a ≤ ∑ b : F, p b := Finset.single_le_sum (fun b _ ↦ hp0 b) (Finset.mem_univ a)
        _ = 1 := hpsum
    exact (isCompact_univ_pi fun _ : F ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  let E : (F → ℝ) → ℝ := fun p ↦ ∑ a : F, ∑ b : F, p a * p b * g (a.1 - b.1)
  have hE_cont : Continuous E := by
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
    exact ((continuous_apply a).mul (continuous_apply b)).mul continuous_const
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ := hΔF_compact.exists_isMinOn hΔF_ne hE_cont.continuousOn
  -- Cauchy–Schwarz lower bound: `E pstar ≥ vol(T)^2 / vol(C) > 0`.
  let f : Rn d → ℝ := fun x ↦ ∑ a : F, pstar a * indT (x - a.1)
  have hf_int : Integrable f volume :=
    integrable_finsetSum _ fun a _ ↦ (hindT_int a.1).const_mul (pstar a)
  have hf_zero_outside : ∀ x, x ∉ C → f x = 0 := by
    intro x hxC
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hnotT : x - a.1 ∉ T := fun h ↦ hxC (hFT_sub a.1 a.2 ⟨x - a.1, h, sub_add_cancel x a.1⟩)
    simp [indT, Set.indicator_of_notMem hnotT]
  have hf_int_val : ∫ x in C, f x ∂volume = (volume T).toReal := by
    have hfull : ∫ x in C, f x ∂volume = ∫ x, f x ∂volume := by
      rw [← integral_indicator hC_meas]
      congr 1; ext x
      by_cases hx : x ∈ C
      · exact Set.indicator_of_mem hx f
      · rw [Set.indicator_of_notMem hx, hf_zero_outside x hx]
    rw [hfull, integral_finsetSum _ fun a _ ↦ (hindT_int a.1).const_mul (pstar a)]
    have hterm : ∀ a : F, ∫ x, pstar a * indT (x - a.1) ∂volume = pstar a * (volume T).toReal := by
      intro a
      rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) indT a.1]
      dsimp only [indT]
      rw [integral_indicator_one hT_meas, Measure.real_def]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hpstar_mem.2, one_mul]
  have hf_sq_int : Integrable (fun x : Rn d ↦ (f x) ^ 2) volume := by
    have heq : (fun x : Rn d ↦ (f x) ^ 2) =
        fun x ↦ ∑ a : F, ∑ b : F, (pstar a * pstar b) * (indT (x - a.1) * indT (x - b.1)) := by
      ext x
      dsimp only [f]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [heq]
    refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
    exact (hindT_prod_int a.1 b.1).const_mul _
  have hf_sq_val : ∫ x in C, (f x) ^ 2 ∂volume = E pstar := by
    have hfull : ∫ x in C, (f x) ^ 2 ∂volume = ∫ x, (f x) ^ 2 ∂volume := by
      rw [← integral_indicator hC_meas]
      congr 1; ext x
      by_cases hx : x ∈ C
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hf_zero_outside x hx, zero_pow (by norm_num)]
    rw [hfull]
    have heq : (fun x : Rn d ↦ (f x) ^ 2) =
        fun x ↦ ∑ a : F, ∑ b : F, (pstar a * pstar b) * (indT (x - a.1) * indT (x - b.1)) := by
      ext x; dsimp only [f]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [heq, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ (hindT_prod_int a.1 b.1).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hindT_prod_int a.1 b.1).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, hg_pair a.1 b.1, hg_symm b.1 a.1]
  have hE_lower : (volume T).toReal ^ 2 / (volume C).toReal ≤ E pstar := by
    let c : ℝ := (volume T).toReal / (volume C).toReal
    have hnonneg : 0 ≤ ∫ x in C, (f x - c) ^ 2 ∂volume :=
      setIntegral_nonneg hC_meas fun x _ ↦ sq_nonneg _
    have hexpand : (fun x : Rn d ↦ (f x - c) ^ 2) =
        fun x ↦ ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 := by ext x; ring
    have hsub_int : IntegrableOn (fun x : Rn d ↦ (f x) ^ 2 - (2 * c) * f x) C volume :=
      hf_sq_int.integrableOn.sub (hf_int.const_mul (2 * c)).integrableOn
    have hconst_int : IntegrableOn (fun _ : Rn d ↦ c ^ 2) C volume :=
      integrableOn_const hC_ne_top
    have hstep1 : ∫ x in C, ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 ∂volume =
        (∫ x in C, (f x) ^ 2 - (2 * c) * f x ∂volume) + (∫ x in C, c ^ 2 ∂volume) :=
      integral_add hsub_int hconst_int
    have hstep2 : ∫ x in C, (f x) ^ 2 - (2 * c) * f x ∂volume =
        (∫ x in C, (f x) ^ 2 ∂volume) - (∫ x in C, (2 * c) * f x ∂volume) :=
      integral_sub hf_sq_int.integrableOn (hf_int.const_mul (2 * c)).integrableOn
    rw [hexpand, hstep1, hstep2, integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real_def, hf_sq_val, hf_int_val] at hnonneg
    have hcalc : (2 * c) * (volume T).toReal - (volume C).toReal * c ^ 2 =
        (volume T).toReal ^ 2 / (volume C).toReal := by
      dsimp only [c]; field_simp [hC_rpos.ne']; ring
    linarith
  have hE_pos : 0 < E pstar := lt_of_lt_of_le (div_pos (sq_pos_of_pos hT_rpos) hC_rpos) hE_lower
  -- First-order optimality: `∀ a : F, E pstar ≤ ∑ b : F, pstar b * g (a.1 - b.1)`.
  have hopt : ∀ a : F, E pstar ≤ ∑ b : F, pstar b * g (a.1 - b.1) := by
    intro a
    set S_a := ∑ b : F, pstar b * g (a.1 - b.1)
    have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 ≤ t * (2 * (S_a - E pstar) + t * (E pstar - 2 * S_a + g 0)) := by
      intro t ht0 ht1
      let pt : F → ℝ := fun b ↦ (1 - t) * pstar b + if b = a then t else 0
      have hpt_mem : pt ∈ ΔF := by
        refine ⟨fun b ↦ ?_, ?_⟩
        · dsimp only [pt]
          split_ifs
          · linarith [mul_nonneg (sub_nonneg.mpr ht1) (hpstar_mem.1 b)]
          · rw [add_zero]; exact mul_nonneg (sub_nonneg.mpr ht1) (hpstar_mem.1 b)
        · dsimp only [pt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpstar_mem.2, mul_one,
            Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
          ring
      have hmin : E pstar ≤ E pt := hpstar_min hpt_mem
      have hEpt : E pt = (1 - t) ^ 2 * E pstar + 2 * t * (1 - t) * S_a + t ^ 2 * g 0 := by
        dsimp only [E, pt]
        have hcross1 : ∑ x : F, ∑ y : F,
            ((1 - t) * pstar x) * (if y = a then t else 0) * g (x.1 - y.1) =
            t * (1 - t) * S_a := by
          have hinner : ∀ x : F,
              ∑ y : F, ((1 - t) * pstar x) * (if y = a then t else 0) * g (x.1 - y.1) =
              t * (1 - t) * (pstar x * g (a.1 - x.1)) := by
            intro x
            rw [Finset.sum_eq_single a]
            · simp only [ite_true, hg_symm x.1 a.1]; ring
            · intro y _ hya; simp [hya]
            · intro h; exact absurd (Finset.mem_univ a) h
          simp_rw [hinner, ← Finset.mul_sum]
          rfl
        have hcross2 : ∑ x : F, ∑ y : F,
            (if x = a then t else 0) * ((1 - t) * pstar y) * g (x.1 - y.1) =
            t * (1 - t) * S_a := by
          rw [Finset.sum_eq_single a]
          · simp only [ite_true]
            calc ∑ y : F, t * ((1 - t) * pstar y) * g (a.1 - y.1)
                = ∑ y : F, t * (1 - t) * (pstar y * g (a.1 - y.1)) := by
                  refine Finset.sum_congr rfl fun y _ ↦ by ring
              _ = t * (1 - t) * S_a := by rw [← Finset.mul_sum]
          · intro x _ hxa; simp [hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hdiag : ∑ x : F, ∑ y : F,
            (if x = a then t else 0) * (if y = a then t else 0) * g (x.1 - y.1) =
            t ^ 2 * g 0 := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp [sub_self, sq]
            · intro y _ hya; simp [hya]
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro x _ hxa; simp [hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hmain : ∑ x : F, ∑ y : F,
            ((1 - t) * pstar x) * ((1 - t) * pstar y) * g (x.1 - y.1) =
            (1 - t) ^ 2 * E pstar := by
          dsimp only [E]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
        have hexp : ∀ x y : F,
            ((1 - t) * pstar x + if x = a then t else 0) *
              ((1 - t) * pstar y + if y = a then t else 0) * g (x.1 - y.1) =
            ((1 - t) * pstar x) * ((1 - t) * pstar y) * g (x.1 - y.1) +
            ((1 - t) * pstar x) * (if y = a then t else 0) * g (x.1 - y.1) +
            (if x = a then t else 0) * ((1 - t) * pstar y) * g (x.1 - y.1) +
            (if x = a then t else 0) * (if y = a then t else 0) * g (x.1 - y.1) := by
          intro x y; ring
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [hmain, hcross1, hcross2, hdiag]
        ring
      have hdiff : E pt - E pstar = t * (2 * (S_a - E pstar) + t * (E pstar - 2 * S_a + g 0)) := by
        rw [hEpt]; ring
      linarith
    by_contra hlt
    push Not at hlt
    let M : ℝ := |E pstar - 2 * S_a + g 0| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min 1 ((E pstar - S_a) / M)
    have ht0 : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hlt) hM_pos)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hq := hquad t ht0.le ht1
    have hq2 : 0 ≤ 2 * (S_a - E pstar) + t * (E pstar - 2 * S_a + g 0) :=
      (mul_nonneg_iff_of_pos_left ht0).mp hq
    have htle : t ≤ (E pstar - S_a) / M := min_le_right _ _
    have hcoef_le : E pstar - 2 * S_a + g 0 ≤ M := by
      dsimp only [M]; linarith [le_abs_self (E pstar - 2 * S_a + g 0)]
    have htmul : t * (E pstar - 2 * S_a + g 0) ≤ E pstar - S_a := by
      calc t * (E pstar - 2 * S_a + g 0) ≤ t * M := mul_le_mul_of_nonneg_left hcoef_le ht0.le
        _ ≤ ((E pstar - S_a) / M) * M := mul_le_mul_of_nonneg_right htle hM_pos.le
        _ = E pstar - S_a := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  -- Construct density `h(y) = (E pstar)⁻¹ * ∑ b : F, pstar b * 1_T(b - y)`.
  let h : Rn d → ℝ := fun y ↦ (E pstar)⁻¹ * ∑ b : F, pstar b * indT (b.1 - y)
  have hindT_neg_int : ∀ b : Rn d, Integrable (fun y : Rn d ↦ indT (b - y)) volume := fun b ↦ by
    have heq : (fun y : Rn d ↦ indT (b - y)) = (fun y : Rn d ↦ indT (-(y - b))) := by
      ext y; congr 1; abel
    have heq2 : (fun y : Rn d ↦ indT (b - y)) =
        ((fun z : Rn d ↦ -z + b) '' T).indicator 1 := by
      ext y
      have hiff : b - y ∈ T ↔ y ∈ (fun z : Rn d ↦ -z + b) '' T := by
        simp only [mem_image]
        exact ⟨fun hy ↦ ⟨b - y, hy, by abel⟩,
          fun ⟨z, hz, hzy⟩ ↦ by
            have : b - y = z := by rw [← hzy]; abel
            rwa [this]⟩
      dsimp only [indT]
      by_cases hy : b - y ∈ T
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]; rfl
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
    rw [heq2]
    have hcomp_img : IsCompact ((fun z : Rn d ↦ -z + b) '' T) :=
      hT_comp.image (continuous_neg.add continuous_const)
    exact (integrable_indicator_iff hcomp_img.isClosed.measurableSet).mpr
      (integrableOn_const hcomp_img.measure_lt_top.ne)
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ by
    apply mul_nonneg (inv_nonneg.mpr hE_pos.le)
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hpstar_mem.1 b)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hh_int : Integrable h volume :=
    (integrable_finsetSum _ fun b _ ↦ (hindT_neg_int b.1).const_mul (pstar b)).const_mul _
  have _hneg : (volume : Measure (Rn d)).IsNegInvariant := ⟨by
    ext s hs
    change Measure.map Neg.neg volume s = volume s
    rw [Measure.map_apply measurable_neg hs]
    have hpre : Neg.neg ⁻¹' s = (fun x : Rn d ↦ -x) '' s := by
      ext x; simp only [mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy⟩
    rw [hpre, volume_neg_image]⟩
  have hh_mass : ∫ y, h y ∂volume = (volume T).toReal / E pstar := by
    dsimp only [h]
    rw [integral_const_mul,
      integral_finsetSum _ fun b _ ↦ (hindT_neg_int b.1).const_mul (pstar b)]
    have hterm : ∀ b : F, ∫ y, pstar b * indT (b.1 - y) ∂volume = pstar b * (volume T).toReal := by
      intro b
      rw [integral_const_mul, integral_sub_left_eq_self (μ := volume) indT b.1]
      dsimp only [indT]
      rw [integral_indicator_one hT_meas, Measure.real_def]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hpstar_mem.2, one_mul, div_eq_inv_mul]
  refine ⟨h, hh_nn, hh_int, ?_, ?_, ?_⟩
  · rw [hh_mass]; exact div_pos hT_rpos hE_pos
  · rw [hh_mass, div_le_div_iff₀ hE_pos hT_rpos]
    have := mul_le_mul_of_nonneg_right hE_lower hC_rpos.le
    rw [div_mul_cancel₀ _ hC_rpos.ne'] at this
    linarith
  · intro a haF
    have hterm_int : ∀ b : F,
        Integrable (fun y : Rn d ↦ indT (a - y) * (pstar b * indT (b.1 - y))) volume := by
      intro b
      refine Integrable.mono' ((hindT_neg_int b.1).const_mul (pstar b)) ?_
        (Eventually.of_forall fun y ↦ ?_)
      · exact (hindT_neg_int a).aestronglyMeasurable.mul
          ((hindT_neg_int b.1).const_mul (pstar b)).aestronglyMeasurable
      · have ha0 : 0 ≤ indT (a - y) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have ha1 : indT (a - y) ≤ 1 := by
          dsimp only [indT]; by_cases hy : a - y ∈ T <;> simp [hy]
        have hb0 : 0 ≤ pstar b * indT (b.1 - y) :=
          mul_nonneg (hpstar_mem.1 b) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha0 hb0)]
        nlinarith
    have hconv_eq : (fun y : Rn d ↦ T.indicator (1 : Rn d → ℝ) (a - y) * h y) =
        fun y ↦ (E pstar)⁻¹ * ∑ b : F, indT (a - y) * (pstar b * indT (b.1 - y)) := by
      ext y; dsimp only [h, indT]; rw [mul_left_comm, Finset.mul_sum]
    rw [hconv_eq, integral_const_mul, integral_finsetSum _ fun b _ ↦ hterm_int b]
    have hinner : ∀ b : F,
        ∫ y, indT (a - y) * (pstar b * indT (b.1 - y)) ∂volume = pstar b * g (a - b.1) := by
      intro b
      have hpull : (fun y : Rn d ↦ indT (a - y) * (pstar b * indT (b.1 - y))) =
          fun y ↦ pstar b * (indT (a - y) * indT (b.1 - y)) := by ext y; ring
      rw [hpull, integral_const_mul]
      congr 1
      have hsub := integral_sub_left_eq_self (μ := volume)
        (fun u : Rn d ↦ indT u * indT (u - (a - b.1))) a
      dsimp only [g]
      rw [← hsub]
      congr 1; ext y
      have h1 : a - y - (a - b.1) = b.1 - y := by abel
      rw [h1]
    simp_rw [hinner]
    have hopt_a := hopt ⟨a, haF⟩
    rw [← div_eq_inv_mul, one_le_div hE_pos]
    exact hopt_a

/-- Probabilistic expectation step of Theorem 3: for fixed small `ε > 0`, there exists a nonzero
tuple `t : Fin M → Rn d` whose uncovered shell volume `V(t)` satisfies
`vol(V t) < ((B + 1) - M) * (γ / 2)^d`. -/
private lemma asym_thin_shell_exists_tuple {d : ℕ} (hd : 3 ≤ d)
    {K' : Set (Rn d)} (hK' : IsConvexBody K') (hvol' : volume K' = 1)
    (h0K' : (0 : Rn d) ∈ interior K')
    {γ ε : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1 / 2) (hε0 : 0 < ε) (hβ_gt : γ < 1 - 2 * ε - γ)
    {M B : ℕ}
    (hΦε_lt : (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - ε - γ) ^ d) *
      (1 - ((1 - 2 * ε - γ) / (2 - 2 * ε)) ^ d) ^ M < (B : ℝ) + 1) :
    let α := 1 - ε - γ
    let W : Set (Rn d) := closure (((fun x : Rn d ↦ (1 + γ) • x) '' K') \
      ((fun x : Rn d ↦ α • x) '' K'))
    let αK : Set (Rn d) := (fun x : Rn d ↦ α • x) '' K'
    let V : (Fin M → Rn d) → Set (Rn d) := fun t ↦
      W \ ⋃ i : Fin M, (fun x : Rn d ↦ t i + x) '' αK
    ∃ t : Fin M → Rn d, (∀ i, t i ≠ 0) ∧
      volume (V t) < ENNReal.ofReal (((B : ℝ) + 1 - (M : ℝ)) * (γ / 2) ^ d) := by
  intro α W αK V
  set β : ℝ := 1 - 2 * ε - γ
  have hβ_pos : 0 < β := lt_trans hγ0 hβ_gt
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have h1pg_pos : 0 < 1 + γ := by linarith
  have hα_lt : α < 1 + γ := by dsimp only [α]; linarith
  have h2m2ε_pos : 0 < 2 - 2 * ε := by linarith
  have hW_sub_outer : W ⊆ (fun x : Rn d ↦ (1 + γ) • x) '' K' :=
    closure_minimal sdiff_subset (isConvexBody_smul hK' h1pg_pos).isClosed
  have hW_compact : IsCompact W :=
    (isConvexBody_smul hK' h1pg_pos).isCompact.of_isClosed_subset isClosed_closure hW_sub_outer
  -- `vol(W) = (1 + γ)^d - α^d > 0`, hence `W` is nonempty.
  have hW_vol : volume W = ENNReal.ofReal ((1 + γ) ^ d - α ^ d) := by
    have hsub1 : ((fun x : Rn d ↦ (1 + γ) • x) '' K') \ αK ⊆ W := subset_closure
    have hsub2 : W ⊆ ((fun x : Rn d ↦ (1 + γ) • x) '' K') \
        ((fun x : Rn d ↦ α • x) '' interior K') := by
      have hcl : IsClosed (((fun x : Rn d ↦ (1 + γ) • x) '' K') \
          ((fun x : Rn d ↦ α • x) '' interior K')) := by
        rw [← interior_smul_image hα_pos]
        exact (isConvexBody_smul hK' h1pg_pos).isClosed.sdiff isOpen_interior
      exact closure_minimal (sdiff_subset_sdiff_right (image_mono interior_subset)) hcl
    have hαK_sub : αK ⊆ (fun x : Rn d ↦ (1 + γ) • x) '' K' := by
      intro w hw
      rw [mem_smul_iff_gauge_le hK' h0K' hα_pos] at hw
      rw [mem_smul_iff_gauge_le hK' h0K' h1pg_pos]
      linarith
    have hvol_lo : volume (((fun x : Rn d ↦ (1 + γ) • x) '' K') \ αK) =
        ENNReal.ofReal ((1 + γ) ^ d - α ^ d) := by
      have hαK_body : IsConvexBody αK := isConvexBody_smul hK' hα_pos
      rw [measure_sdiff hαK_sub hαK_body.measurableSet.nullMeasurableSet
        (volume_convexBody_ne_top hαK_body),
        volume_smul_image_of_nonneg h1pg_pos.le, volume_smul_image_of_nonneg hα_pos.le,
        hvol', mul_one, mul_one, ← ENNReal.ofReal_sub _ (by positivity)]
    have hvol_hi : volume (((fun x : Rn d ↦ (1 + γ) • x) '' K') \
        ((fun x : Rn d ↦ α • x) '' interior K')) = ENNReal.ofReal ((1 + γ) ^ d - α ^ d) := by
      have hsub_int : (fun x : Rn d ↦ α • x) '' interior K' ⊆
          (fun x : Rn d ↦ (1 + γ) • x) '' K' :=
        (image_mono interior_subset).trans hαK_sub
      have hopen : IsOpen ((fun x : Rn d ↦ α • x) '' interior K') := by
        rw [← interior_smul_image hα_pos]; exact isOpen_interior
      have hfin : volume ((fun x : Rn d ↦ α • x) '' interior K') ≠ ⊤ := by
        rw [volume_smul_image_of_nonneg hα_pos.le, volume_interior_eq hK', hvol', mul_one]
        exact ENNReal.ofReal_ne_top
      rw [measure_sdiff hsub_int hopen.measurableSet.nullMeasurableSet hfin,
        volume_smul_image_of_nonneg h1pg_pos.le, volume_smul_image_of_nonneg hα_pos.le,
        volume_interior_eq hK', hvol', mul_one, mul_one, ← ENNReal.ofReal_sub _ (by positivity)]
    exact le_antisymm ((measure_mono hsub2).trans_eq hvol_hi)
      (hvol_lo.symm.trans_le (measure_mono hsub1))
  have hW_ne : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hW_vol
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 + γ) ^ d - α ^ d) := by
      refine ENNReal.ofReal_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hα_lt hα_pos.le (by omega)))
    rw [← hW_vol] at hpos
    exact lt_irrefl 0 hpos
  -- Finite `ε`-net `F ⊆ W` such that `W ⊆ ⋃ a ∈ F, a + ε • int(K')`.
  have hcover_net : W ⊆ ⋃ a : W, (fun k : Rn d ↦ a.1 + ε • k) '' interior K' := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, 0, h0K', by simp⟩
  have hopen_net : ∀ a : W, IsOpen ((fun k : Rn d ↦ a.1 + ε • k) '' interior K') := fun a ↦ by
    let e : Rn d ≃ₜ Rn d := (Homeomorph.smulOfNeZero ε hε0.ne').trans (Homeomorph.addLeft a.1)
    exact e.isOpenMap _ isOpen_interior
  obtain ⟨s_sub, hs_cov⟩ := hW_compact.elim_finite_subcover _ hopen_net hcover_net
  let F : Finset (Rn d) := s_sub.image Subtype.val
  have hF_sub_W : (F : Set (Rn d)) ⊆ W := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact a.2
  have hF_cov : ∀ w ∈ W, ∃ a ∈ F, w - a ∈ (fun k : Rn d ↦ ε • k) '' K' := by
    intro w hw
    have hmem := hs_cov hw
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨a, ha_s, k, hk, hkeq⟩ := hmem
    refine ⟨a.1, Finset.mem_image.mpr ⟨a, ha_s, rfl⟩, k, interior_subset hk, ?_⟩
    dsimp only at hkeq ⊢; rw [← hkeq]; abel
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hw⟩ := hW_ne
    obtain ⟨a, ha, _⟩ := hF_cov w hw
    exact ⟨a, ha⟩
  -- Apply `finite_gorodzha_overlap_energy` to `F`, `T = β • K'`, `C = (2 - 2 * ε) • K'`.
  let T : Set (Rn d) := (fun x : Rn d ↦ β • x) '' K'
  let C : Set (Rn d) := (fun x : Rn d ↦ (2 - 2 * ε) • x) '' K'
  have hT_body : IsConvexBody T := isConvexBody_smul hK' hβ_pos
  have hC_body : IsConvexBody C := isConvexBody_smul hK' h2m2ε_pos
  have hT_vol : volume T = ENNReal.ofReal (β ^ d) := by
    rw [volume_smul_image_of_nonneg hβ_pos.le, hvol', mul_one]
  have hC_vol : volume C = ENNReal.ofReal ((2 - 2 * ε) ^ d) := by
    rw [volume_smul_image_of_nonneg h2m2ε_pos.le, hvol', mul_one]
  have hFT_sub : ∀ a ∈ F, (fun x : Rn d ↦ x + a) '' T ⊆ C := by
    intro a ha
    have ha_out : a ∈ (fun x : Rn d ↦ (1 + γ) • x) '' K' := hW_sub_outer (hF_sub_W ha)
    rintro _ ⟨_, ⟨k₁, hk₁, rfl⟩, rfl⟩
    obtain ⟨k₂, hk₂, rfl⟩ := ha_out
    have hga : gauge K' ((1 + γ) • k₂) ≤ 1 + γ :=
      (mem_smul_iff_gauge_le hK' h0K' h1pg_pos _).mp ⟨k₂, hk₂, rfl⟩
    have hgb : gauge K' (β • k₁) ≤ β :=
      (mem_smul_iff_gauge_le hK' h0K' hβ_pos _).mp ⟨k₁, hk₁, rfl⟩
    rw [mem_smul_iff_gauge_le hK' h0K' h2m2ε_pos]
    have htri := gauge_add_le_of_body hK' h0K' (β • k₁) ((1 + γ) • k₂)
    dsimp only [β] at hgb
    linarith
  obtain ⟨h, hh_nn, hh_int, hh_pos, hh_mass_le, hh_covF⟩ :=
    finite_gorodzha_overlap_energy F hF_ne hT_body.isCompact (volume_convexBody_pos hT_body)
      hC_body.isCompact hFT_sub
  let Fmass : ℝ := ∫ y, h y ∂volume
  have hFmass_pos : 0 < Fmass := hh_pos
  have hFmass_le : Fmass ≤ ((2 - 2 * ε) / β) ^ d := by
    calc Fmass ≤ (volume C).toReal / (volume T).toReal := hh_mass_le
      _ = (2 - 2 * ε) ^ d / β ^ d := by
        rw [hC_vol, hT_vol, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
      _ = ((2 - 2 * ε) / β) ^ d := (div_pow _ _ _).symm
  -- Step 2: Covering bound lifts from `F` with `T = β K'` to EVERY `w ∈ W` with `α K' = (β + ε) K'`.
  have hh_covW : ∀ w ∈ W, 1 ≤ ∫ y, αK.indicator (1 : Rn d → ℝ) (w - y) * h y ∂volume := by
    intro w hw
    obtain ⟨a, haF, hwa⟩ := hF_cov w hw
    have hga_le : gauge K' (w - a) ≤ ε := (mem_smul_iff_gauge_le hK' h0K' hε0 _).mp hwa
    have hpt : ∀ y : Rn d, T.indicator (1 : Rn d → ℝ) (a - y) * h y ≤
        αK.indicator (1 : Rn d → ℝ) (w - y) * h y := by
      intro y
      refine mul_le_mul_of_nonneg_right ?_ (hh_nn y)
      by_cases hy : a - y ∈ T
      · have h1 : gauge K' (a - y) ≤ β := (mem_smul_iff_gauge_le hK' h0K' hβ_pos _).mp hy
        have hwy : w - y ∈ αK := by
          rw [mem_smul_iff_gauge_le hK' h0K' hα_pos]
          have hadd : w - y = (w - a) + (a - y) := by abel
          rw [hadd]
          have htri := gauge_add_le_of_body hK' h0K' (w - a) (a - y)
          dsimp only [α, β] at h1 ⊢
          linarith
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hwy]
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hint_T : Integrable (fun y : Rn d ↦ T.indicator (1 : Rn d → ℝ) (a - y) * h y) volume := by
      refine Integrable.mono' hh_int ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((measurable_const.indicator
          (hT_body.measurableSet.preimage (measurable_const.sub measurable_id))).aestronglyMeasurable.mul
          hh_int.aestronglyMeasurable)
      · have h1 : 0 ≤ T.indicator (1 : Rn d → ℝ) (a - y) :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have h2 : T.indicator (1 : Rn d → ℝ) (a - y) ≤ 1 := by
          by_cases hy : a - y ∈ T <;> simp [hy]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hh_nn y))]
        nlinarith [hh_nn y]
    have hint_αK : Integrable (fun y : Rn d ↦ αK.indicator (1 : Rn d → ℝ) (w - y) * h y) volume := by
      refine Integrable.mono' hh_int ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((measurable_const.indicator
          ((isConvexBody_smul hK' hα_pos).measurableSet.preimage
            (measurable_const.sub measurable_id))).aestronglyMeasurable.mul
          hh_int.aestronglyMeasurable)
      · have h1 : 0 ≤ αK.indicator (1 : Rn d → ℝ) (w - y) :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have h2 : αK.indicator (1 : Rn d → ℝ) (w - y) ≤ 1 := by
          by_cases hy : w - y ∈ αK <;> simp [hy]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hh_nn y))]
        nlinarith [hh_nn y]
    exact (hh_covF a haF).trans (integral_mono hint_T hint_αK hpt)
  -- Step 3: Probability measure `μ₀ = volume.withDensity (ENNReal.ofReal (h / Fmass))`.
  let dens : Rn d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y / Fmass)
  have hdens_aemeas : AEMeasurable dens volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hh_int.aestronglyMeasurable.aemeasurable.div_const Fmass)
  let μ₀ : Measure (Rn d) := volume.withDensity dens
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint_d : Integrable (fun y ↦ h y / Fmass) volume := hh_int.div_const Fmass
    rw [← ofReal_integral_eq_lintegral_ofReal hint_d
      (Eventually.of_forall fun y ↦ div_nonneg (hh_nn y) hFmass_pos.le)]
    rw [integral_div, div_self hFmass_pos.ne', ENNReal.ofReal_one]⟩
  let μ_prod : Measure (Fin M → Rn d) := Measure.pi fun _ : Fin M ↦ μ₀
  set p_ε : ℝ := (β / (2 - 2 * ε)) ^ d
  have hpε_pos : 0 < p_ε := by positivity
  have hpε_lt1 : p_ε < 1 := by
    dsimp only [p_ε]
    have hlt : β / (2 - 2 * ε) < 1 := by rw [div_lt_one h2m2ε_pos]; dsimp only [β]; linarith
    exact pow_lt_one₀ (div_nonneg hβ_pos.le h2m2ε_pos.le) hlt (by omega)
  have hαK_closed : IsClosed αK := (isConvexBody_smul hK' hα_pos).isClosed
  have hsingle_miss : ∀ w ∈ W,
      μ₀ {y : Rn d | w - y ∉ αK} ≤ ENNReal.ofReal (1 - p_ε) := by
    intro w hw
    let Hit : Set (Rn d) := {y : Rn d | w - y ∈ αK}
    have hHit_meas : MeasurableSet Hit :=
      (hαK_closed.preimage (continuous_const.sub continuous_id)).measurableSet
    have hhit_ge : ENNReal.ofReal p_ε ≤ μ₀ Hit := by
      rw [withDensity_apply _ hHit_meas]
      have hint_hit : Integrable (fun y ↦ αK.indicator (1 : Rn d → ℝ) (w - y) * (h y / Fmass)) volume := by
        refine Integrable.mono' (hh_int.div_const Fmass) ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact ((measurable_const.indicator hHit_meas).aestronglyMeasurable.mul
            (hh_int.div_const Fmass).aestronglyMeasurable)
        · have h1 : 0 ≤ αK.indicator (1 : Rn d → ℝ) (w - y) :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have h2 : αK.indicator (1 : Rn d → ℝ) (w - y) ≤ 1 := by
            by_cases hy : w - y ∈ αK <;> simp [hy]
          have h3 : 0 ≤ h y / Fmass := div_nonneg (hh_nn y) hFmass_pos.le
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3)]
          nlinarith
      have hlint_eq : ∫⁻ y in Hit, dens y ∂volume =
          ENNReal.ofReal (∫ y, αK.indicator (1 : Rn d → ℝ) (w - y) * (h y / Fmass) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_hit
          (Eventually.of_forall fun y ↦ mul_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (div_nonneg (hh_nn y) hFmass_pos.le))]
        rw [← lintegral_indicator hHit_meas]
        congr 1; ext y
        by_cases hy : y ∈ Hit
        · have hy' : w - y ∈ αK := hy
          simp [dens, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · have hy' : w - y ∉ αK := hy
          simp [dens, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      rw [hlint_eq]
      apply ENNReal.ofReal_le_ofReal
      have hpull : ∫ y, αK.indicator (1 : Rn d → ℝ) (w - y) * (h y / Fmass) ∂volume =
          (∫ y, αK.indicator (1 : Rn d → ℝ) (w - y) * h y ∂volume) / Fmass := by
        rw [← integral_div]
        congr 1; ext y; ring
      rw [hpull]
      calc p_ε = ((((2 - 2 * ε) / β) ^ d)⁻¹) := by
            dsimp only [p_ε]; rw [div_pow, div_pow, inv_div]
        _ ≤ 1 / Fmass := by
            rw [one_div]; exact inv_anti₀ hFmass_pos hFmass_le
        _ ≤ (∫ y, αK.indicator (1 : Rn d → ℝ) (w - y) * h y ∂volume) / Fmass :=
            div_le_div_of_nonneg_right (hh_covW w hw) hFmass_pos.le
    have hcompl : {y : Rn d | w - y ∉ αK} = Hitᶜ := by ext y; simp [Hit]
    rw [hcompl, prob_compl_eq_one_sub hHit_meas]
    calc (1 : ℝ≥0∞) - μ₀ Hit ≤ 1 - ENNReal.ofReal p_ε := tsub_le_tsub_left hhit_ge 1
      _ = ENNReal.ofReal (1 - p_ε) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpε_pos.le]
  -- Step 4: Tonelli gives `E[vol(V t)] ≤ vol(W) * (1 - p_ε)^M`.
  let goodPair : Set (Rn d × (Fin M → Rn d)) :=
    {p | p.1 ∈ W ∧ ∀ i : Fin M, p.1 - p.2 i ∉ αK}
  have hgood_meas : MeasurableSet goodPair := by
    have h1 : MeasurableSet {p : Rn d × (Fin M → Rn d) | p.1 ∈ W} :=
      isClosed_closure.measurableSet.preimage measurable_fst
    have h2 : MeasurableSet {p : Rn d × (Fin M → Rn d) | ∀ i : Fin M, p.1 - p.2 i ∉ αK} := by
      have heq : {p : Rn d × (Fin M → Rn d) | ∀ i : Fin M, p.1 - p.2 i ∉ αK} =
          ⋂ i : Fin M, (fun p : Rn d × (Fin M → Rn d) ↦ p.1 - p.2 i) ⁻¹' αKᶜ := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        hαK_closed.isOpen_compl.measurableSet.preimage
          (measurable_fst.sub ((measurable_pi_apply i).comp measurable_snd))
    exact h1.inter h2
  have hV_eq_slice : ∀ t w, w ∈ V t ↔ (w, t) ∈ goodPair := by
    intro t w
    simp only [V, goodPair, Set.mem_sdiff, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hnot⟩
      refine ⟨hw, fun i hmem ↦ hnot ⟨i, w - t i, hmem, by abel⟩⟩
    · rintro ⟨hw, hall⟩
      refine ⟨hw, fun ⟨i, x, hx, hxeq⟩ ↦ hall i ?_⟩
      have : w - t i = x := by rw [← hxeq]; abel
      rwa [this]
  have hE_vol : ∫⁻ t, volume (V t) ∂μ_prod ≤
      ENNReal.ofReal (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) := by
    have hV_lint : ∀ t, volume (V t) =
        ∫⁻ w, goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t) ∂volume := by
      intro t
      have hind : (fun w ↦ goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t)) =
          (V t).indicator (1 : Rn d → ℝ≥0∞) := by
        ext w
        by_cases h : w ∈ V t
        · simp [Set.indicator_of_mem h, Set.indicator_of_mem ((hV_eq_slice t w).mp h)]
        · simp [Set.indicator_of_notMem h,
            Set.indicator_of_notMem (fun hg ↦ h ((hV_eq_slice t w).mpr hg))]
      rw [hind, lintegral_indicator_one]
      refine isClosed_closure.measurableSet.diff (MeasurableSet.iUnion fun i ↦ ?_)
      exact ((isConvexBody_smul hK' hα_pos).isCompact.image
        (continuous_const.add continuous_id)).isClosed.measurableSet
    simp_rw [hV_lint]
    have hmeas_ind : Measurable (goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞)) :=
      measurable_const.indicator hgood_meas
    have hswap : ∫⁻ t, ∫⁻ w, goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t) ∂volume ∂μ_prod =
        ∫⁻ w, ∫⁻ t, goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t) ∂μ_prod ∂volume :=
      lintegral_lintegral_swap (f := fun t w ↦ goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t))
        (hmeas_ind.comp measurable_swap).aemeasurable
    rw [hswap]
    have hinner_eq : ∀ w,
        ∫⁻ t, goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t) ∂μ_prod =
          W.indicator (fun w ↦ (μ₀ {y : Rn d | w - y ∉ αK}) ^ M) w := by
      intro w
      by_cases hw : w ∈ W
      · rw [Set.indicator_of_mem hw]
        let S : Set (Rn d) := {y : Rn d | w - y ∉ αK}
        have hS_meas : MeasurableSet S :=
          (hαK_closed.isOpen_compl.preimage (continuous_const.sub continuous_id)).measurableSet
        have hslice : (fun t ↦ goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t)) =
            (Set.univ.pi fun _ : Fin M ↦ S).indicator (1 : (Fin M → Rn d) → ℝ≥0∞) := by
          ext t
          have hiff : (w, t) ∈ goodPair ↔ t ∈ Set.univ.pi fun _ : Fin M ↦ S := by
            simp [goodPair, S, hw]
          by_cases h : (w, t) ∈ goodPair
          · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
          · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
        rw [hslice, lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hS_meas), Measure.pi_pi]
        simp [S]
      · rw [Set.indicator_of_notMem hw]
        have hz : ∀ t, goodPair.indicator (1 : Rn d × (Fin M → Rn d) → ℝ≥0∞) (w, t) = 0 :=
          fun t ↦ Set.indicator_of_notMem (fun hg ↦ hw hg.1) _
        simp [hz]
    simp_rw [hinner_eq]
    rw [lintegral_indicator isClosed_closure.measurableSet]
    calc ∫⁻ w in W, (μ₀ {y : Rn d | w - y ∉ αK}) ^ M ∂volume
        ≤ ∫⁻ _ in W, ENNReal.ofReal ((1 - p_ε) ^ M) ∂volume := by
          refine setLIntegral_mono' isClosed_closure.measurableSet fun w hw ↦ ?_
          rw [ENNReal.ofReal_pow (by linarith)]
          exact pow_le_pow_left' (hsingle_miss w hw) M
      _ = ENNReal.ofReal ((1 - p_ε) ^ M) * volume W := setLIntegral_const W _
      _ = ENNReal.ofReal (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) := by
          rw [hW_vol, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  -- Step 5: `μ_prod (E₀) = 1` gives `t ∈ E₀` with `volume (V t) < targetR`.
  let E₀ : Set (Fin M → Rn d) := {t | ∀ i : Fin M, t i ≠ 0}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋂ i : Fin M, (fun t : Fin M → Rn d ↦ t i) ⁻¹' ({0}ᶜ) := by
      ext t; simp [E₀]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_singleton.isOpen_compl.measurableSet).preimage (measurable_pi_apply i)
  have hμ₀_zero : μ₀ {0} = 0 := by
    rw [withDensity_apply _ (MeasurableSet.singleton (0 : Rn d))]
    have hvol0 : volume ({(0 : Rn d)} : Set (Rn d)) = 0 :=
      Theorem2.volume_singleton_zero (by omega)
    rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
  have hE₀_compl_zero : μ_prod E₀ᶜ = 0 := by
    have hsub : E₀ᶜ ⊆ ⋃ i : Fin M, (fun t : Fin M → Rn d ↦ t i) ⁻¹' {0} := by
      intro t ht
      simp only [E₀, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at ht
      obtain ⟨i, hi⟩ := ht
      exact mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hpre : (fun t : Fin M → Rn d ↦ t i) ⁻¹' {0} =
        Set.univ.pi (Function.update (fun _ : Fin M ↦ (univ : Set (Rn d))) i {0}) := by
      ext t; simp [Function.update]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hμ₀_zero]
  have hE₀_prob : μ_prod E₀ = 1 := by
    have h1 : μ_prod E₀ + μ_prod E₀ᶜ = μ_prod univ := measure_add_measure_compl hE₀_meas
    rw [hE₀_compl_zero, add_zero, measure_univ] at h1
    exact h1
  let targetR : ℝ := ((B : ℝ) + 1 - (M : ℝ)) * (γ / 2) ^ d
  have hlt_real : ((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M < targetR := by
    have hγ2_pos : 0 < (γ / 2) ^ d := by positivity
    have h1 : (2 / γ) ^ d * (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) < (B : ℝ) + 1 - (M : ℝ) := by
      dsimp only [α, p_ε, β]; linarith
    have h2 := mul_lt_mul_of_pos_right h1 hγ2_pos
    have hinv : (2 / γ) ^ d * (γ / 2) ^ d = 1 := by
      rw [← mul_pow]; field_simp [hγ0.ne']; norm_num
    have hcancel : (2 / γ) ^ d * (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) * (γ / 2) ^ d =
        ((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M := by
      calc (2 / γ) ^ d * (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) * (γ / 2) ^ d
          = ((2 / γ) ^ d * (γ / 2) ^ d) * (((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M) := by ring
        _ = ((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M := by rw [hinv, one_mul]
    dsimp only [targetR]
    linarith
  have htarget_pos : 0 < targetR := by
    have hnn : 0 ≤ ((1 + γ) ^ d - α ^ d) * (1 - p_ε) ^ M := by
      have h1 : α ^ d ≤ (1 + γ) ^ d := pow_le_pow_left₀ hα_pos.le hα_lt.le d
      have h2 : 0 ≤ (1 - p_ε) ^ M := pow_nonneg (by linarith) M
      exact mul_nonneg (sub_nonneg.mpr h1) h2
    linarith
  have hlint_lt : ∫⁻ t in E₀, volume (V t) ∂μ_prod < ENNReal.ofReal targetR :=
    lt_of_le_of_lt ((setLIntegral_le_lintegral E₀ _).trans hE_vol)
      ((ENNReal.ofReal_lt_ofReal_iff htarget_pos).mpr hlt_real)
  by_contra hall
  push Not at hall
  have hge : ENNReal.ofReal targetR ≤ ∫⁻ t in E₀, volume (V t) ∂μ_prod := by
    calc ENNReal.ofReal targetR
        = ENNReal.ofReal targetR * μ_prod E₀ := by rw [hE₀_prob, mul_one]
      _ = ∫⁻ _ in E₀, ENNReal.ofReal targetR ∂μ_prod := (setLIntegral_const E₀ _).symm
      _ ≤ ∫⁻ t in E₀, volume (V t) ∂μ_prod := setLIntegral_mono' hE₀_meas fun t ht ↦ hall t ht
  exact not_lt_of_ge hge hlint_lt

/-- Deterministic packing step of Theorem 3: given `t : Fin M → Rn d` with `t i ≠ 0` and
`vol(V t) < ((B + 1) - M) * (γ / 2)^d`, maximal disjoint packing of `z + γ int(S)` in `U` gives
`UnitIlluminates K' B`. -/
private lemma asym_thin_shell_packing {d : ℕ} (hd : 3 ≤ d)
    {K' S : Set (Rn d)} (hK' : IsConvexBody K') (hS : IsConvexBody S) (hS_symm : IsSymm S)
    (h0S : (0 : Rn d) ∈ interior S) (hSK' : S ⊆ K')
    (hS_vol : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤ volume S)
    {γ ε : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1 / 2) (hε0 : 0 < ε) (hα_gt : 0 < 1 - ε - γ)
    (h2γ_lt : 2 * γ < 1 - ε)
    {M B : ℕ} (_hB_pos : 0 < B)
    (t : Fin M → Rn d) (htE₀ : ∀ i, t i ≠ 0)
    (ht_vol : volume (closure (((fun x : Rn d ↦ (1 + γ) • x) '' K') \
          ((fun x : Rn d ↦ (1 - ε - γ) • x) '' K')) \
        ⋃ i : Fin M, (fun x : Rn d ↦ t i + x) '' ((fun x : Rn d ↦ (1 - ε - γ) • x) '' K')) <
      ENNReal.ofReal (((B : ℝ) + 1 - (M : ℝ)) * (γ / 2) ^ d)) :
    UnitIlluminates K' B := by
  classical
  have h0K' : (0 : Rn d) ∈ interior K' := interior_mono hSK' h0S
  set α : ℝ := 1 - ε - γ
  have h1me_pos : 0 < 1 - ε := by linarith
  have h1pg_pos : 0 < 1 + γ := by linarith
  let W : Set (Rn d) := closure (((fun x : Rn d ↦ (1 + γ) • x) '' K') \
    ((fun x : Rn d ↦ α • x) '' K'))
  let αK : Set (Rn d) := (fun x : Rn d ↦ α • x) '' K'
  let V : Set (Rn d) := W \ ⋃ i : Fin M, (fun x : Rn d ↦ t i + x) '' αK
  let targetR : ℝ := ((B : ℝ) + 1 - (M : ℝ)) * (γ / 2) ^ d
  have ht_vol' : volume V < ENNReal.ofReal targetR := ht_vol
  let U : Set (Rn d) := frontier K' \
    ⋃ i : Fin M, (fun k : Rn d ↦ t i + (1 - ε) • k) '' interior K'
  let IsAdmZ : Finset (Rn d) → Prop := fun Z ↦
    (∀ z ∈ Z, z ∈ U) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
      Disjoint ((fun s : Rn d ↦ z₁ + γ • s) '' interior S)
               ((fun s : Rn d ↦ z₂ + γ • s) '' interior S))
  -- Containment: `∀ z ∈ U, z + γ • int(S) ⊆ V`.
  have hZ_sub_V : ∀ z ∈ U, (fun s : Rn d ↦ z + γ • s) '' interior S ⊆ V := by
    intro z hzU
    rintro _ ⟨s, hs, rfl⟩
    have hzfr : z ∈ frontier K' := hzU.1
    have hzK : z ∈ K' := (convexBody_frontier_eq hK' ▸ hzfr).1
    have hsK : s ∈ K' := hSK' (interior_subset hs)
    have hns_intK : -s ∈ interior K' := interior_mono hSK' (neg_mem_interior_of_symm hS_symm hs)
    refine ⟨subset_closure ⟨?_, ?_⟩, ?_⟩
    · refine ⟨(1 + γ)⁻¹ • (z + γ • s), ?_, smul_inv_smul₀ h1pg_pos.ne' _⟩
      have hconv : (1 + γ)⁻¹ • z + (γ / (1 + γ)) • s ∈ K' :=
        hK'.convex hzK hsK (by positivity) (by positivity) (by field_simp [h1pg_pos.ne'])
      have heq : (1 + γ)⁻¹ • (z + γ • s) = (1 + γ)⁻¹ • z + (γ / (1 + γ)) • s := by
        rw [smul_add, smul_smul, div_eq_inv_mul]
      rwa [heq]
    · rintro ⟨k, hk, hkeq⟩
      have hz_eq : z = α • k + γ • (-s) := by
        rw [smul_neg]
        have h1 : α • k = z + γ • s := hkeq
        calc z = (z + γ • s) + -(γ • s) := by abel
          _ = α • k + -(γ • s) := by rw [← h1]
      have hmem_int := smul_add_smul_mem_interior hK'.convex hα_gt.le hγ0 hk hns_intK
      rw [← hz_eq] at hmem_int
      obtain ⟨q, hq, hqeq⟩ := hmem_int
      have hαg : α + γ = 1 - ε := by dsimp only [α]; ring
      rw [hαg] at hqeq
      have hz_int : z ∈ interior K' := by
        rw [← gauge_lt_one_iff hK' h0K', ← hqeq, gauge_smul_of_nonneg h1me_pos.le, smul_eq_mul]
        have hq1 : gauge K' q < 1 := (gauge_lt_one_iff hK' h0K' q).mpr hq
        nlinarith
      exact (convexBody_frontier_eq hK' ▸ hzfr).2 hz_int
    · intro hmem
      simp only [mem_iUnion, mem_image] at hmem
      obtain ⟨i, _, ⟨k, hk, rfl⟩, hkeq⟩ := hmem
      have hdiff : z - t i = α • k + γ • (-s) := by
        rw [smul_neg]
        have h1 : t i + α • k = z + γ • s := hkeq
        calc z - t i = (z + γ • s) - (t i + γ • s) := by abel
          _ = (t i + α • k) - (t i + γ • s) := by rw [← h1]
          _ = α • k + -(γ • s) := by abel
      have hmem_int := smul_add_smul_mem_interior hK'.convex hα_gt.le hγ0 hk hns_intK
      rw [← hdiff] at hmem_int
      obtain ⟨q, hq, hqeq⟩ := hmem_int
      have hαg : α + γ = 1 - ε := by dsimp only [α]; ring
      rw [hαg] at hqeq
      apply hzU.2
      refine mem_iUnion.mpr ⟨i, q, hq, ?_⟩
      dsimp only at hqeq ⊢
      rw [hqeq]; abel
  -- Volume packing bound on `Z`.
  have hZ_vol_bound : ∀ Z : Finset (Rn d), IsAdmZ Z →
      (Z.card : ℝ≥0∞) * ENNReal.ofReal ((γ / 2) ^ d) ≤ volume V := by
    intro Z hZ
    let g : Rn d → Set (Rn d) := fun z ↦ (fun s : Rn d ↦ z + γ • s) '' interior S
    have hg_open : ∀ z, IsOpen (g z) := fun z ↦ by
      let e : Rn d ≃ₜ Rn d := (Homeomorph.smulOfNeZero γ hγ0.ne').trans (Homeomorph.addLeft z)
      exact e.isOpenMap _ isOpen_interior
    have hg_vol_ge : ∀ z, ENNReal.ofReal ((γ / 2) ^ d) ≤ volume (g z) := fun z ↦ by
      have heq : g z = (fun w : Rn d ↦ w + z) '' ((fun s : Rn d ↦ γ • s) '' interior S) := by
        ext w; simp only [g, mem_image]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨γ • s, ⟨s, hs, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by abel⟩
      rw [heq, volume_translate_image, volume_smul_image_of_nonneg hγ0.le, volume_interior_eq hS]
      have hprod : ENNReal.ofReal ((γ / 2) ^ d) =
          ENNReal.ofReal (γ ^ d) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 1; ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_left hS_vol bot_le
    have hmeas : (Z.card : ℝ≥0∞) * ENNReal.ofReal ((γ / 2) ^ d) ≤ volume (⋃ z ∈ Z, g z) := by
      rw [measure_biUnion_finset (fun z₁ hz₁ z₂ hz₂ hne ↦ hZ.2 z₁ hz₁ z₂ hz₂ hne)
        (fun z _ ↦ (hg_open z).measurableSet)]
      calc (Z.card : ℝ≥0∞) * ENNReal.ofReal ((γ / 2) ^ d)
          = ∑ _z ∈ Z, ENNReal.ofReal ((γ / 2) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z, volume (g z) := Finset.sum_le_sum fun z _ ↦ hg_vol_ge z
    exact hmeas.trans (measure_mono (iUnion₂_subset fun z hz ↦ hZ_sub_V z (hZ.1 z hz)))
  have htarget_pos : 0 < targetR := by
    by_contra h; push Not at h
    have h0' : ENNReal.ofReal targetR = 0 := ENNReal.ofReal_eq_zero.mpr h
    rw [h0'] at ht_vol'; exact not_lt_bot ht_vol'
  have hZ_card_bound : ∀ Z : Finset (Rn d), IsAdmZ Z → Z.card ≤ B + 1 := by
    intro Z hZ
    have h1 := (hZ_vol_bound Z hZ).trans_lt ht_vol'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff htarget_pos] at h1
    have hγ2 : 0 < (γ / 2) ^ d := by positivity
    have h3 : (Z.card : ℝ) < (B : ℝ) + 1 - (M : ℝ) := by dsimp only [targetR] at h1; nlinarith
    have h4 : (Z.card : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast h4)
  have hAdmZ0 : IsAdmZ ∅ := ⟨fun z h ↦ by simp at h, fun z h ↦ by simp at h⟩
  obtain ⟨Z, hZ, hZmax⟩ := exists_max_card_finset IsAdmZ hAdmZ0 (B + 1) hZ_card_bound
  have htotal_le : M + Z.card ≤ B := by
    have h1 := (hZ_vol_bound Z hZ).trans_lt ht_vol'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff htarget_pos] at h1
    have hγ2 : 0 < (γ / 2) ^ d := by positivity
    have hreal : (M + Z.card : ℝ) < (B : ℝ) + 1 := by dsimp only [targetR] at h1; nlinarith
    have hnat : ((M + Z.card : ℕ) : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlt : M + Z.card < B + 1 := by exact_mod_cast hnat
    omega
  have h0_notZ : (0 : Rn d) ∉ Z := fun h ↦ (convexBody_frontier_eq hK' ▸ (hZ.1 0 h).1).2 h0K'
  have hsum_pos : 0 < M + Z.card := by
    by_contra h0sum
    have hM0 : M = 0 := by omega
    have hZ0 : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    let e : Rn d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he_ne : e ≠ 0 := by
      intro h; have := congrArg (fun v : Rn d ↦ v ⟨0, by omega⟩) h; simp [e] at this
    have hge : 0 < gauge K' e := gauge_pos_of_ne_zero hK' h0K' he_ne
    let u : Rn d := (gauge K' e)⁻¹ • e
    have hufr : u ∈ frontier K' := by
      rw [← gauge_eq_one_iff hK' h0K', gauge_smul_of_nonneg (inv_nonneg.mpr hge.le), smul_eq_mul,
        inv_mul_cancel₀ hge.ne']
    have huU : u ∈ U := ⟨hufr, by
      simp only [mem_iUnion, not_exists]
      intro i
      have hi : i.val < 0 := by rw [← hM0]; exact i.isLt
      exact absurd hi (Nat.not_lt_zero _)⟩
    have hYadm : IsAdmZ {u} := by
      refine ⟨fun x hx ↦ by simp only [Finset.mem_singleton] at hx; rwa [hx],
        fun a ha b hb hab ↦ by
          simp only [Finset.mem_singleton] at ha hb
          exact absurd (ha.trans hb.symm) hab⟩
    have hle := hZmax {u} hYadm
    rw [hZ0, Finset.card_empty, Finset.card_singleton] at hle
    omega
  let zEnum : Fin Z.card ≃ {z // z ∈ Z} := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let dirs : Fin (M + Z.card) → Rn d := fun i ↦
    if hi : i.val < M then -t ⟨i.val, hi⟩ else -(zEnum ⟨i.val - M, by omega⟩).1
  apply unitIlluminates_mono hsum_pos htotal_le
  apply unit_illuminates_of_nonzero (u := dirs)
  · intro i
    dsimp only [dirs]
    split_ifs with hi
    · exact neg_ne_zero.mpr (htE₀ ⟨i.val, hi⟩)
    · exact neg_ne_zero.mpr fun h ↦ h0_notZ (h ▸ (zEnum ⟨i.val - M, by omega⟩).2)
  · intro u hufr
    have huK : u ∈ K' := (convexBody_frontier_eq hK' ▸ hufr).1
    by_cases huU : u ∈ U
    · have hex_z : ∃ z ∈ Z, ¬ Disjoint ((fun s : Rn d ↦ u + γ • s) '' interior S)
          ((fun s : Rn d ↦ z + γ • s) '' interior S) := by
        by_contra hall
        push Not at hall
        have hu_notZ : u ∉ Z := fun huZ ↦ by
          have hmem : u ∈ (fun s : Rn d ↦ u + γ • s) '' interior S := ⟨0, h0S, by simp⟩
          exact Set.disjoint_left.mp (hall u huZ) hmem hmem
        have hYadm : IsAdmZ (insert u Z) := by
          refine ⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hxZ
            · exact huU
            · exact hZ.1 x hxZ
          · rcases Finset.mem_insert.mp ha with ha1 | haZ <;>
              rcases Finset.mem_insert.mp hb with hb1 | hbZ
            · exact absurd (ha1.trans hb1.symm) hab
            · rw [ha1]; exact hall b hbZ
            · rw [hb1]; exact (hall a haZ).symm
            · exact hZ.2 a haZ b hbZ hab
        have hle := hZmax (insert u Z) hYadm
        rw [Finset.card_insert_of_notMem hu_notZ] at hle
        omega
      obtain ⟨z, hzZ, hnotdisj⟩ := hex_z
      rw [Set.not_disjoint_iff] at hnotdisj
      obtain ⟨w, ⟨s₁, hs₁, hws₁⟩, ⟨s₂, hs₂, hws₂⟩⟩ := hnotdisj
      have huz_int : u - z ∈ interior K' := by
        have hdiff : u - z = γ • s₂ + γ • (-s₁) := by
          dsimp only at hws₁ hws₂
          rw [smul_neg]
          calc u - z = (u + γ • s₁) - (z + γ • s₁) := by abel
            _ = (z + γ • s₂) - (z + γ • s₁) := by rw [hws₁, ← hws₂]
            _ = γ • s₂ + -(γ • s₁) := by abel
        have hs₂K : s₂ ∈ K' := hSK' (interior_subset hs₂)
        have hns₁_intK : -s₁ ∈ interior K' := interior_mono hSK' (neg_mem_interior_of_symm hS_symm hs₁)
        have hmem := smul_add_smul_mem_interior hK'.convex hγ0.le hγ0 hs₂K hns₁_intK
        rw [← hdiff] at hmem
        obtain ⟨q, hq, hqeq⟩ := hmem
        rw [← gauge_lt_one_iff hK' h0K', ← hqeq, gauge_smul_of_nonneg (by linarith), smul_eq_mul]
        have hq1 : gauge K' q < 1 := (gauge_lt_one_iff hK' h0K' q).mpr hq
        nlinarith
      have hz_ne0 : z ≠ 0 := fun h ↦ h0_notZ (h ▸ hzZ)
      obtain ⟨_, s, hs, hus⟩ := illuminates_of_sub_mem_interior hK' huK hz_ne0 huz_int
      let j : Fin Z.card := zEnum.symm ⟨z, hzZ⟩
      refine ⟨⟨M + j.val, by omega⟩, s, hs, ?_⟩
      have hdir_eq : dirs ⟨M + j.val, by omega⟩ = -z := by
        have hnot : ¬ (M + j.val < M) := by omega
        have hsub : (⟨M + j.val - M, by omega⟩ : Fin Z.card) = j := Fin.ext (by dsimp only; omega)
        simp only [dirs, hnot, dite_false]
        rw [hsub]
        change -(zEnum (zEnum.symm ⟨z, hzZ⟩)).1 = -z
        simp
      rwa [hdir_eq]
    · simp only [U, Set.mem_sdiff, hufr, true_and, not_not, mem_iUnion, mem_image] at huU
      obtain ⟨i, k, hk, hkeq⟩ := huU
      have hdiff : u - t i ∈ interior K' := by
        have heq : u - t i = (1 - ε) • k := by rw [← hkeq]; abel
        rw [← gauge_lt_one_iff hK' h0K', heq, gauge_smul_of_nonneg h1me_pos.le, smul_eq_mul]
        have hk1 : gauge K' k < 1 := (gauge_lt_one_iff hK' h0K' k).mpr hk
        nlinarith
      obtain ⟨_, s, hs, hus⟩ := illuminates_of_sub_mem_interior hK' huK (htE₀ i) hdiff
      refine ⟨⟨i.val, by omega⟩, s, hs, ?_⟩
      simpa [dirs, i.isLt] using hus

/-- **Theorem 3 (General Asymmetric Continuous Thin-Shell + Overlap-Energy Covering, all `d ≥ 3`)**:
For every compact convex body `K ⊂ ℝᵈ` (`d ≥ 3`, no symmetry assumption), every `γ ∈ (0, 1/2)`,
every `M : ℕ`, and every positive integer `B` satisfying
`M + (2 / γ)^d * ((1 + γ)^d - (1 - γ)^d) * (1 - ((1 - γ) / 2)^d)^M < B + 1`,
`∂K` is illuminated by `B` unit directions and `K` is covered by `B` smaller positive homothets. -/
theorem asym_thin_shell {d : ℕ} (hd : 3 ≤ d) {K : Set (Rn d)}
    (hK : IsConvexBody K)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {M B : ℕ} (hB_pos : 0 < B)
    (hΦ_lt : (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) *
      (1 - ((1 - γ) / 2) ^ d) ^ M < (B : ℝ) + 1) :
    UnitIlluminates K B ∧ CoveredByHomothets K B := by
  -- Step 1: Choose small `ε > 0` by continuity of `Φ_d(γ, M; ε)` at `ε = 0`.
  let Φ : ℝ → ℝ := fun ε ↦
    (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - ε - γ) ^ d) *
      (1 - ((1 - 2 * ε - γ) / (2 - 2 * ε)) ^ d) ^ M
  have hΦ_cont : ContinuousAt Φ 0 := by
    dsimp only [Φ]
    have hc1 : ContinuousAt (fun ε : ℝ ↦ (1 + γ) ^ d - (1 - ε - γ) ^ d) 0 :=
      continuousAt_const.sub (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).pow d)
    have hc2 : ContinuousAt (fun ε : ℝ ↦ (1 - 2 * ε - γ) / (2 - 2 * ε)) 0 :=
      ContinuousAt.div
        (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const))
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by norm_num)
    exact continuousAt_const.add
      ((continuousAt_const.mul hc1).mul ((continuousAt_const.sub (hc2.pow d)).pow M))
  have hΦ0 : Φ 0 < (B : ℝ) + 1 := by
    dsimp only [Φ]
    have heq : (1 - (0 : ℝ) - γ) = 1 - γ := by ring
    have heq2 : (1 - 2 * (0 : ℝ) - γ) / (2 - 2 * (0 : ℝ)) = (1 - γ) / 2 := by ring
    rw [heq, heq2]
    exact hΦ_lt
  let δ₀ : ℝ := (1 - 2 * γ) / 4
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hev := (tendsto_order.mp hΦ_cont.tendsto).2 ((B : ℝ) + 1) hΦ0
  obtain ⟨r, hr, hr_lt⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min δ₀ (r / 2)
  have hε0 : 0 < ε := lt_min hδ₀ (half_pos hr)
  have hε_lt_r : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  have hΦε : Φ ε < (B : ℝ) + 1 := hr_lt hε_lt_r
  have hε_le : ε ≤ δ₀ := min_le_left _ _
  have hβ_gt : γ < 1 - 2 * ε - γ := by dsimp only [δ₀] at hε_le; linarith
  have hα_gt : 0 < 1 - ε - γ := by linarith
  have h2γ_lt : 2 * γ < 1 - ε := by linarith
  -- Step 2: Scale `K` to volume `1`, apply Stein symmetry core to get `K'`, `S`.
  obtain ⟨c_sc, hc_sc, hc_vol⟩ := exists_scale_volume_eq_one (by omega) hK
  let K₁ : Set (Rn d) := (fun x : Rn d ↦ c_sc • x) '' K
  have hK₁ : IsConvexBody K₁ := isConvexBody_smul hK hc_sc
  obtain ⟨c_tr, hK', hvol', hS, hS_symm, h0S, hSK', hS_vol⟩ :=
    stein_symmetry_core (by omega) hK₁ hc_vol
  let K' : Set (Rn d) := (fun x : Rn d ↦ x + (-c_tr)) '' K₁
  let S : Set (Rn d) := K' ∩ ((fun x : Rn d ↦ -x) '' K')
  have h0K' : (0 : Rn d) ∈ interior K' := interior_mono hSK' h0S
  obtain ⟨t, ht0, ht_vol⟩ := asym_thin_shell_exists_tuple hd hK' hvol' h0K'
    hγ0 hγ1 hε0 hβ_gt hΦε
  have hillK' : UnitIlluminates K' B :=
    asym_thin_shell_packing hd hK' hS hS_symm h0S hSK' hS_vol
      hγ0 hγ1 hε0 hα_gt h2γ_lt hB_pos t ht0 ht_vol
  have hillK : UnitIlluminates K B :=
    unitIlluminates_of_smul hc_sc (unitIlluminates_of_translate (-c_tr) hillK')
  exact ⟨hillK, coveredByHomothets_of_unitIlluminates hK hB_pos hillK⟩

/-! ### Corollary 3A: Asymptotic General Asymmetric Bound (`∀ d ≥ 3`) -/

/-- Basic parameter bounds for Corollary 3A (`d ≥ 3`). -/
private lemma cor3a_params (d : ℕ) (hd : 3 ≤ d) :
    let γ : ℝ := 1 / ((d : ℝ) * Real.log d)
    let A : ℝ := (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d)
    let p : ℝ := ((1 - γ) / 2) ^ d
    1.08 < Real.log d ∧ 0 < γ ∧ γ ≤ 1 / 3 ∧ 0 < p ∧ p < 1 ∧ 0 < A ∧ 1 < A * p ∧
    A * p ≤ 2 * (d : ℝ) * γ / γ ^ d := by
  intro γ A p
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog32_gt : (0.39 : ℝ) < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (0.39 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  have hlog3_gt : (1.08 : ℝ) < Real.log 3 := by
    have h3 : (3 : ℝ) = 2 * (3 / 2) := by norm_num
    rw [h3, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlogd_gt : 1.08 < Real.log d :=
    lt_of_lt_of_le hlog3_gt (Real.log_le_log (by norm_num) hd_r)
  have hlogd_pos : 0 < Real.log d := by linarith
  have hγ0 : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 3 := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1mg_pos : 0 < 1 - γ := by linarith
  have hp0 : 0 < p := pow_pos (div_pos h1mg_pos (by norm_num)) d
  have hp_lt : p < 1 := by
    dsimp only [p]
    exact pow_lt_one₀ (div_nonneg h1mg_pos.le (by norm_num)) (by linarith) (by omega)
  have hA_pos : 0 < A := by
    dsimp only [A]
    apply mul_pos (by positivity)
    have : (1 - γ) ^ d < (1 + γ) ^ d := pow_lt_pow_left₀ (by linarith) h1mg_pos.le (by omega)
    linarith
  have hAp_eq_gen : ∀ g : ℝ, g ≠ 0 →
      (2 / g) ^ d * ((1 + g) ^ d - (1 - g) ^ d) * ((1 - g) / 2) ^ d =
        (((1 + g) ^ d - (1 - g) ^ d) * (1 - g) ^ d) / g ^ d := by
    intro g hg
    rw [div_pow, div_pow]
    field_simp [hg]
  have hAp_eq : A * p = (((1 + γ) ^ d - (1 - γ) ^ d) * (1 - γ) ^ d) / γ ^ d :=
    hAp_eq_gen γ hγ0.ne'
  have hAp_le : A * p ≤ 2 * (d : ℝ) * γ / γ ^ d := by
    have hmvt := Theorem2.pow_sub_pow_le_mvt d hγ0.le (by linarith)
    have hprod_le : (1 + γ) ^ (d - 1) * (1 - γ) ^ d ≤ 1 := by
      have h1 : (1 - γ) ^ d = (1 - γ) * (1 - γ) ^ (d - 1) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [h1, ← mul_assoc, mul_comm ((1 + γ) ^ (d - 1)) (1 - γ), mul_assoc, ← mul_pow]
      have hsq : (1 + γ) * (1 - γ) ≤ 1 := by nlinarith
      have hpow1 : ((1 + γ) * (1 - γ)) ^ (d - 1) ≤ 1 := pow_le_one₀ (by nlinarith) hsq
      nlinarith
    rw [hAp_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc ((1 + γ) ^ d - (1 - γ) ^ d) * (1 - γ) ^ d
        ≤ (2 * (d : ℝ) * γ * (1 + γ) ^ (d - 1)) * (1 - γ) ^ d :=
          mul_le_mul_of_nonneg_right hmvt (pow_nonneg h1mg_pos.le d)
      _ = 2 * (d : ℝ) * γ * ((1 + γ) ^ (d - 1) * (1 - γ) ^ d) := by ring
      _ ≤ 2 * (d : ℝ) * γ * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 2 * (d : ℝ) * γ := mul_one _
  have hAp_gt1 : 1 < A * p := by
    have hdiff_ge : 2 * γ * (1 - γ) ^ (d - 1) ≤ (1 + γ) ^ d - (1 - γ) ^ d := by
      have hderiv : ∀ x ∈ Ioo (1 - γ) (1 + γ),
          HasDerivAt (fun t : ℝ ↦ t ^ d) ((d : ℝ) * x ^ (d - 1)) x :=
        fun x _ ↦ by simpa using hasDerivAt_pow d x
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ d)
        (fun x ↦ (d : ℝ) * x ^ (d - 1)) (by linarith) (continuous_pow d).continuousOn hderiv
      have hsub : (1 + γ) - (1 - γ) = 2 * γ := by ring
      rw [hsub, eq_div_iff (by linarith)] at hslope
      have hcpow : (1 - γ) ^ (d - 1) ≤ c ^ (d - 1) :=
        pow_le_pow_left₀ h1mg_pos.le hc.1.le (d - 1)
      have hmul1 : (1 - γ) ^ (d - 1) ≤ (d : ℝ) * c ^ (d - 1) := by
        have h1 : (1 - γ) ^ (d - 1) ≤ (d : ℝ) * (1 - γ) ^ (d - 1) := by
          nlinarith [pow_nonneg h1mg_pos.le (d - 1)]
        have h2 : (d : ℝ) * (1 - γ) ^ (d - 1) ≤ (d : ℝ) * c ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hcpow (by linarith)
        exact h1.trans h2
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by linarith : 0 ≤ 2 * γ)
      linarith
    rw [hAp_eq, one_lt_div (by positivity)]
    have hbase_ge : (4 / 3 : ℝ) * γ ≤ (1 - γ) ^ 2 := by nlinarith
    have hfactor : 2 * γ * (1 - γ) ^ (d - 1) * (1 - γ) ^ d =
        γ * (2 * (1 - γ) * ((1 - γ) ^ 2) ^ (d - 1)) := by
      rw [← pow_mul]
      have he : (d - 1) + d = 1 + 2 * (d - 1) := by omega
      calc 2 * γ * (1 - γ) ^ (d - 1) * (1 - γ) ^ d
          = 2 * γ * ((1 - γ) ^ (d - 1) * (1 - γ) ^ d) := by ring
        _ = 2 * γ * (1 - γ) ^ ((d - 1) + d) := by rw [← pow_add]
        _ = 2 * γ * (1 - γ) ^ (1 + 2 * (d - 1)) := by rw [he]
        _ = 2 * γ * ((1 - γ) ^ 1 * (1 - γ) ^ (2 * (d - 1))) := by rw [pow_add]
        _ = γ * (2 * (1 - γ) * (1 - γ) ^ (2 * (d - 1))) := by rw [pow_one]; ring
    have hpow_dm1 : (4 / 3 : ℝ) ^ (d - 1) * γ ^ (d - 1) ≤ ((1 - γ) ^ 2) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase_ge (d - 1)
    have h43 : (16 / 9 : ℝ) ≤ (4 / 3 : ℝ) ^ (d - 1) := by
      calc (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 / 3 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos_g : 0 < γ ^ (d - 1) := by positivity
    have h4 : (16 / 9 : ℝ) * γ ^ (d - 1) ≤ ((1 - γ) ^ 2) ^ (d - 1) :=
      le_trans (mul_le_mul_of_nonneg_right h43 hpos_g.le) hpow_dm1
    have h1mg_ge : (2 / 3 : ℝ) ≤ 1 - γ := by linarith
    have h5 : γ ^ (d - 1) < 2 * (1 - γ) * ((1 - γ) ^ 2) ^ (d - 1) := by nlinarith
    have hg_pow : γ ^ d = γ * γ ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h3 : γ ^ d < 2 * γ * (1 - γ) ^ (d - 1) * (1 - γ) ^ d := by
      rw [hg_pow, hfactor]
      exact mul_lt_mul_of_pos_left h5 hγ0
    exact lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_right hdiff_ge (pow_nonneg h1mg_pos.le d))
  exact ⟨hlogd_gt, hγ0, hγ_le, hp0, hp_lt, hA_pos, hAp_gt1, hAp_le⟩

/-- Pure real-analytic bound for Corollary 3A (`d ≥ 3`). -/
private lemma cor3a_algebra_bound (d : ℕ) (hd : 3 ≤ d) :
    let γ : ℝ := 1 / ((d : ℝ) * Real.log d)
    let A : ℝ := (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d)
    let p : ℝ := ((1 - γ) / 2) ^ d
    0 < γ ∧ γ < 1 / 2 ∧ 0 < p ∧ p < 1 ∧ 0 < A ∧ 1 < A * p ∧
    1 + (1 / p) * (1 + Real.log (A * p)) ≤ (2 : ℝ) ^ d *
      ((d : ℝ) * Real.log d + (d : ℝ) * Real.log (Real.log d) + (d : ℝ) +
        170 * ((d : ℝ) * Real.log (Real.log d) / Real.log d)) := by
  intro γ A p
  obtain ⟨hlogd_gt, hγ0, hγ_le, hp0, hp_lt, hA_pos, hAp_gt1, hAp_le⟩ := cor3a_params d hd
  change 0 < γ at hγ0
  change γ ≤ 1 / 3 at hγ_le
  change 0 < p at hp0
  change p < 1 at hp_lt
  change 0 < A at hA_pos
  change 1 < A * p at hAp_gt1
  change A * p ≤ 2 * (d : ℝ) * γ / γ ^ d at hAp_le
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogd_pos : 0 < Real.log d := by linarith only [hlogd_gt]
  have hloglogd_pos : 0.07 < Real.log (Real.log d) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (1.08 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h1
    have h2 : Real.log 1.08 ≤ Real.log (Real.log d) := Real.log_le_log (by norm_num) hlogd_gt.le
    linarith only [h1, h2]
  have hγ1 : γ < 1 / 2 := by linarith only [hγ_le]
  have h1mg_pos : 0 < 1 - γ := by linarith only [hγ_le]
  refine ⟨hγ0, hγ1, hp0, hp_lt, hA_pos, hAp_gt1, ?_⟩
  have h1p_eq : 1 / p = (2 : ℝ) ^ d * ((1 - γ) ^ d)⁻¹ := by
    change 1 / ((1 - γ) / 2) ^ d = _
    rw [div_pow]
    field_simp [(pow_pos h1mg_pos d).ne']
  have hinv_le : ((1 - γ) ^ d)⁻¹ ≤ 1 + 1 / Real.log d + 5 / (Real.log d) ^ 2 := by
    have hu_eq : (d : ℝ) * γ + (d : ℝ) * γ ^ 2 =
        1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2) := by
      dsimp only [γ]; field_simp [hlogd_pos.ne', (by linarith only [hd_r] : (d : ℝ) ≠ 0)]
    set u := (d : ℝ) * γ + (d : ℝ) * γ ^ 2
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hu_le2 : u ≤ 2 := by
      rw [show u = 1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2) from hu_eq]
      have h1 : 1 / Real.log d ≤ 1 / 1.08 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogd_gt.le
      have h2 : 1 / ((d : ℝ) * (Real.log d) ^ 2) ≤ 1 / (3 * 1.08 ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hd_r (pow_le_pow_left₀ (by norm_num) hlogd_gt.le 2) (by norm_num)
            (by linarith only [hd_r]))
      linarith only [h1, h2]
    have hexp_u : Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
      have hhalf := Theorem2.exp_le_one_add_add_sq (u := u / 2) (by linarith only [hu_nn])
        (by linarith only [hu_le2])
      have hsq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      have h1 : (Real.exp (u / 2)) ^ 2 ≤ (1 + u / 2 + (u / 2) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
      have h2 : (1 + u / 2 + (u / 2) ^ 2) ^ 2 ≤ 1 + u + 2 * u ^ 2 := by
        have hdiff : (1 + u + 2 * u ^ 2) - (1 + u / 2 + (u / 2) ^ 2) ^ 2 =
            u ^ 2 * (5 / 4 - u / 4 - u ^ 2 / 16) := by ring
        have hpos_f : 0 ≤ 5 / 4 - u / 4 - u ^ 2 / 16 := by nlinarith only [hu_nn, hu_le2]
        nlinarith only [hdiff, hpos_f, sq_nonneg u]
      exact h1.trans h2
    have hcomb : ((1 - γ) ^ d)⁻¹ ≤ 1 + u + 2 * u ^ 2 :=
      (Theorem2.inv_one_sub_pow_le_exp d hγ0 (by linarith only [hγ_le])).trans hexp_u
    rw [show u = 1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2) from hu_eq] at hcomb
    have hpos2 : 0 < (Real.log d) ^ 2 := sq_pos_of_pos hlogd_pos
    have hinv_d : 1 / ((d : ℝ) * (Real.log d) ^ 2) ≤ 1 / (3 * (Real.log d) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hd_r hpos2.le)
    have hinv_d1 : 1 / ((d : ℝ) * (Real.log d) ^ 2) ≤ 1 / (3 * Real.log d) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hd_r (by nlinarith only [hlogd_gt]) hlogd_pos.le (by linarith only [hd_r]))
    have hsum_le : 1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2) ≤ 4 / (3 * Real.log d) := by
      have : 1 / Real.log d + 1 / (3 * Real.log d) = 4 / (3 * Real.log d) := by
        field_simp [hlogd_pos.ne']; ring
      linarith only [hinv_d1, this]
    have hsq : (1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2)) ^ 2 ≤
        16 / (9 * (Real.log d) ^ 2) := by
      calc (1 / Real.log d + 1 / ((d : ℝ) * (Real.log d) ^ 2)) ^ 2
          ≤ (4 / (3 * Real.log d)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_le 2
        _ = 16 / (9 * (Real.log d) ^ 2) := by ring
    have htot : 2 * (16 / (9 * (Real.log d) ^ 2)) + 1 / (3 * (Real.log d) ^ 2) ≤
        5 / (Real.log d) ^ 2 := by
      have hrew : 2 * (16 / (9 * (Real.log d) ^ 2)) + 1 / (3 * (Real.log d) ^ 2) =
          35 / (9 * (Real.log d) ^ 2) := by field_simp [hpos2.ne']; ring
      have hrew2 : 5 / (Real.log d) ^ 2 = 45 / (9 * (Real.log d) ^ 2) := by
        field_simp [hpos2.ne']; ring
      rw [hrew, hrew2]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcomb, hinv_d, hsq, htot]
  have hlogAp_le : 1 + Real.log (A * p) ≤
      (d : ℝ) * Real.log d + (d : ℝ) * Real.log (Real.log d) + 2 := by
    have hlog_mono := Real.log_le_log (by linarith only [hAp_gt1]) hAp_le
    have h2dg : 2 * (d : ℝ) * γ = 2 / Real.log d := by
      dsimp only [γ]; field_simp [(by linarith only [hd_r] : (d : ℝ) ≠ 0), hlogd_pos.ne']
    have hrhs : Real.log (2 * (d : ℝ) * γ / γ ^ d) =
        Real.log (2 / Real.log d) + (d : ℝ) * (Real.log d + Real.log (Real.log d)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, h2dg]
      have hg_log : Real.log γ = -(Real.log d + Real.log (Real.log d)) := by
        dsimp only [γ]
        rw [one_div, Real.log_inv, Real.log_mul (by linarith only [hd_r]) hlogd_pos.ne']
      rw [hg_log]; ring
    have hlog2div : Real.log (2 / Real.log d) ≤ 1 := by
      have hle : 2 / Real.log d ≤ 2 := by rw [div_le_iff₀ hlogd_pos]; linarith only [hlogd_gt]
      calc Real.log (2 / Real.log d) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
        _ ≤ 1 := by linarith only [hlog2_lt]
    linarith only [hlog_mono, hrhs, hlog2div]
  set L := Real.log d
  set LL := Real.log (Real.log d)
  have hQ_nn : 0 ≤ 1 + Real.log (A * p) := by linarith [Real.log_nonneg hAp_gt1.le]
  have h1 : (1 / p) * (1 + Real.log (A * p)) ≤
      (2 : ℝ) ^ d * ((1 + 1 / L + 5 / L ^ 2) * ((d : ℝ) * L + (d : ℝ) * LL + 2)) := by
    rw [h1p_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hinv_le hlogAp_le hQ_nn (by positivity)
  have hL_half : L ≤ (d : ℝ) / 2 := by
    have h1' : Real.log ((d : ℝ) / 2) ≤ (d : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hd_r])
    have h2' : L = Real.log 2 + Real.log ((d : ℝ) / 2) := by
      dsimp only [L]
      rw [← Real.log_mul (by norm_num) (by linarith only [hd_r])]
      congr 1; ring
    linarith only [h1', h2', hlog2_lt]
  have hfrac : (0.14 : ℝ) ≤ (d : ℝ) * LL / L := by
    rw [le_div_iff₀ hlogd_pos]; nlinarith only [hL_half, hloglogd_pos, hd_r]
  have h1_small : (1 : ℝ) ≤ (2 : ℝ) ^ d * (1 * ((d : ℝ) * LL / L)) := by
    have h2d : (8 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    nlinarith only [h2d, hfrac]
  have hprod_expand :
      (1 + 1 / L + 5 / L ^ 2) * ((d : ℝ) * L + (d : ℝ) * LL + 2) ≤
        (d : ℝ) * L + (d : ℝ) * LL + (d : ℝ) + 169 * ((d : ℝ) * LL / L) := by
    have hmain : (1 + 1 / L + 5 / L ^ 2) * ((d : ℝ) * L + (d : ℝ) * LL + 2) -
        ((d : ℝ) * L + (d : ℝ) * LL + (d : ℝ)) =
        ((d : ℝ) * LL / L) + 5 * (d : ℝ) / L + 5 * (d : ℝ) * LL / L ^ 2 +
        2 + 2 / L + 10 / L ^ 2 := by
      field_simp [hlogd_pos.ne']
      ring
    have ht1 : 5 * (d : ℝ) / L ≤ 72 * ((d : ℝ) * LL / L) := by
      rw [show 72 * ((d : ℝ) * LL / L) = (72 * LL) * (d : ℝ) / L by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hloglogd_pos, hd_r]) hlogd_pos.le
    have ht2 : 5 * (d : ℝ) * LL / L ^ 2 ≤ 5 * ((d : ℝ) * LL / L) := by
      rw [show 5 * (d : ℝ) * LL / L ^ 2 = (5 / L) * ((d : ℝ) * LL / L) by
        field_simp [hlogd_pos.ne']]
      have h5L : 5 / L ≤ 5 := by rw [div_le_iff₀ hlogd_pos]; linarith only [hlogd_gt]
      exact mul_le_mul_of_nonneg_right h5L (by positivity)
    have ht3 : 2 + 2 / L + 10 / L ^ 2 ≤ 91 * ((d : ℝ) * LL / L) := by
      have h2L : 2 / L ≤ 2 := by rw [div_le_iff₀ hlogd_pos]; linarith only [hlogd_gt]
      have h10L : 10 / L ^ 2 ≤ 8.6 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogd_pos)]
        nlinarith only [hlogd_gt]
      linarith only [h2L, h10L, hfrac]
    linarith only [hmain, ht1, ht2, ht3]
  have hmul := mul_le_mul_of_nonneg_left hprod_expand (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
  linarith only [h1, h1_small, hmul]

/-- **Corollary 3A (Asymptotic General Asymmetric Bound, all `d ≥ 3`)**:
`∃ C : ℝ, ∀ d ≥ 3, ∀ K ⊂ ℝᵈ` convex body, `K` is illuminated by `m` unit directions and covered
by `m` smaller positive homothets with `m ≤ 2^d * (d ln d + d ln ln d + d + C * d ln ln d / ln d)`. -/
theorem asym_asymptotic :
    ∃ C : ℝ, ∀ (d : ℕ), 3 ≤ d →
      ∀ (K : Set (Rn d)), IsConvexBody K →
        ∃ m : ℕ, 0 < m ∧
          (m : ℝ) ≤ (2 : ℝ) ^ d *
            ((d : ℝ) * Real.log d + (d : ℝ) * Real.log (Real.log d) + (d : ℝ) +
              C * ((d : ℝ) * Real.log (Real.log d) / Real.log d)) ∧
          UnitIlluminates K m ∧ CoveredByHomothets K m := by
  refine ⟨170, fun d hd K hK ↦ ?_⟩
  obtain ⟨hγ0, hγ1, hp0, hp_lt, hA_pos, hAp_gt1, hRHS_le⟩ := cor3a_algebra_bound d hd
  set γ : ℝ := 1 / ((d : ℝ) * Real.log d)
  set A : ℝ := (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d)
  set p : ℝ := ((1 - γ) / 2) ^ d
  let M : ℕ := Nat.ceil (Real.log (A * p) / p)
  have hM_ge : Real.log (A * p) / p ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < Real.log (A * p) / p + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hAp_gt1.le) hp0.le)
  have htail_le : A * (1 - p) ^ M ≤ 1 / p := by
    have h1mp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow : (1 - p) ^ M ≤ Real.exp (-(M : ℝ) * p) := by
      have h := pow_le_pow_left₀ (by linarith) h1mp M
      rw [← Real.exp_nat_mul] at h
      simpa [mul_neg, neg_mul] using h
    have hexp_le : Real.exp (-(M : ℝ) * p) ≤ Real.exp (-Real.log (A * p)) := by
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hp0).mp hM_ge
      linarith
    rw [Real.exp_neg, Real.exp_log (by linarith)] at hexp_le
    calc A * (1 - p) ^ M ≤ A * (A * p)⁻¹ :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp_le) hA_pos.le
      _ = 1 / p := by field_simp [hA_pos.ne', hp0.ne']
  have hM_pos : 1 ≤ M := by
    have hpos_q : 0 < Real.log (A * p) / p := div_pos (Real.log_pos hAp_gt1) hp0
    by_contra h
    have h0' : M = 0 := by omega
    rw [h0', Nat.cast_zero] at hM_ge
    linarith
  let m : ℕ := Nat.floor ((M : ℝ) + A * (1 - p) ^ M)
  have hm_pos : 0 < m := by
    have hge1 : (1 : ℝ) ≤ (M : ℝ) + A * (1 - p) ^ M := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hAt : 0 ≤ A * (1 - p) ^ M := mul_nonneg hA_pos.le (pow_nonneg (by linarith) M)
      linarith
    exact Nat.floor_pos.mpr hge1
  have hm_le : (m : ℝ) ≤ (M : ℝ) + A * (1 - p) ^ M := Nat.floor_le (by positivity)
  have hm_strict : (M : ℝ) + A * (1 - p) ^ M < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hthm3 := asym_thin_shell hd hK hγ0 hγ1 hm_pos (M := M) (B := m) hm_strict
  refine ⟨m, hm_pos, ?_, hthm3.1, hthm3.2⟩
  have hM_le_rhs : (M : ℝ) + A * (1 - p) ^ M ≤ 1 + (1 / p) * (1 + Real.log (A * p)) := by
    have h1 : (M : ℝ) ≤ (1 / p) * Real.log (A * p) + 1 := by
      linarith [show Real.log (A * p) / p + 1 = (1 / p) * Real.log (A * p) + 1 by ring]
    linarith
  exact (hm_le.trans hM_le_rhs).trans hRHS_le

end

end Theorem3

end HadwigerHighDim
