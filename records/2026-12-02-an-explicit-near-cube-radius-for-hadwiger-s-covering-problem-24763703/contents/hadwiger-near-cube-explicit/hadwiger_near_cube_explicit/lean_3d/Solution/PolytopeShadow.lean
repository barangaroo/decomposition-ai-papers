import Solution.Interfaces
import Solution.Prelims
import Solution.Spherical
import Solution.Polytope.Approx
import Solution.Polytope.Combinatorics
import Solution.Polytope.GoodDirs
import Solution.Polytope.Planar2D
import Solution.Polytope.ShadowCurve
import Solution.Polytope.Cauchy2D

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-! ### Lemma 6.4(i): Generic directions `G(P)` -/

/-- `σSphere P.goodDirs = 1` for every irredundant polytope `P`. -/
theorem IrredundantPolytope.goodDirs_measure_one (P : IrredundantPolytope) :
    σSphere P.goodDirs = 1 := by
  have hcompl_zero : σSphere P.goodDirsᶜ = 0 := by
    rw [P.goodDirs_compl]
    refine measure_iUnion_null fun i => ?_
    have hne : P.n i ≠ 0 := by
      intro h0; have := P.hn i; rw [h0, norm_zero] at this; norm_num at this
    exact σSphere_greatCircle_eq_zero hne
  have hmeas : MeasurableSet P.goodDirs := P.goodDirs_isOpen.measurableSet
  have hsum : σSphere P.goodDirs + σSphere P.goodDirsᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [hcompl_zero, add_zero] at hsum
  exact hsum

/-- Almost every direction on `S²` lies in `P.goodDirs`. -/
lemma IrredundantPolytope.goodDirs_ae (P : IrredundantPolytope) :
    ∀ᵐ w ∂σSphere, w ∈ P.goodDirs := by
  rw [ae_iff]
  have hmeas : MeasurableSet P.goodDirs := P.goodDirs_isOpen.measurableSet
  have hsum : σSphere P.goodDirs + σSphere P.goodDirsᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [P.goodDirs_measure_one] at hsum
  have h0 : σSphere P.goodDirsᶜ = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < σSphere P.goodDirsᶜ := pos_iff_ne_zero.mpr hne
    have hgt : (1 : ℝ≥0∞) < 1 + σSphere P.goodDirsᶜ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hne
    rw [hsum] at hgt
    exact lt_irrefl 1 hgt
  exact h0

/-- Lemma 6.4(i): For any irredundant polytope `P`, `P.goodDirs` is open in `S²`, has spherical
measure `1`, and is contained in `segmentFreeSet P.carrier`. -/
theorem goodDirs_isOpen_and_measure_one (P : IrredundantPolytope) :
    IsOpen P.goodDirs ∧ σSphere P.goodDirs = 1 ∧ P.goodDirs ⊆ segmentFreeSet P.carrier :=
  ⟨P.goodDirs_isOpen, P.goodDirs_measure_one, P.goodDirs_subset_segmentFreeSet⟩

/-! ### Self-contained radial curve specification for `P.carrier` in good directions -/

/-- Self-contained specification of `radialShadowCurve P.carrier w.1 e1 e2` for `w ∈ P.goodDirs`. -/
private lemma polytope_radialShadowCurve_spec (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    Continuous (radialShadowCurve P.carrier w.1 e1 e2) ∧
    radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1 ∧
    (∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have h0nhds : D ∈ 𝓝 (0 : Perp w.1) := mem_interior_iff_mem_nhds.mp h0D
  have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h0 => by
    have := polytope_norm_uVec horth θ; rw [h0, norm_zero] at this; norm_num at this
  have hproj_fr : ∀ θ, radialShadowProj P.carrier w.1 e1 e2 θ ∈ frontier D := by
    intro θ
    have hgpos : 0 < gauge D (uVec e1 e2 θ) := P.gauge_piW_pos w (hu_ne θ)
    have hgeq : gauge D (radialShadowProj P.carrier w.1 e1 e2 θ) = 1 := by
      simp only [radialShadowProj]
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgpos.le), smul_eq_mul, inv_mul_cancel₀ hgpos.ne']
    exact (gauge_eq_one_iff_mem_frontier hDconv h0nhds).mp hgeq
  have hmem_sb : ∀ x ∈ P.carrier, piW w.1 x ∈ frontier D → x ∈ shadowBoundary P.carrier w.1 := by
    intro x hxP hpx
    have hcl : IsClosed P.carrier := P.compact.isClosed
    refine ⟨?_, hpx⟩
    rw [frontier, hcl.closure_eq]
    exact ⟨hxP, fun hint => hpx.2 (piW_image_interior_subset w.1 P.carrier ⟨x, hint, rfl⟩)⟩
  have hfib_ex : ∀ z ∈ frontier D, ∃ x : R3, x ∈ P.carrier ∧ piW w.1 x = z := by
    intro z hz
    have hzD : z ∈ D := by have := hz.1; rwa [hDcomp.isClosed.closure_eq] at this
    exact hzD
  have hcurve_prop : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ P.carrier ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ := fun θ =>
    Classical.epsilon_spec (hfib_ex _ (hproj_fr θ))
  have hcurve_sb : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ := fun θ =>
    ⟨hmem_sb _ (hcurve_prop θ).1 ((hcurve_prop θ).2.symm ▸ hproj_fr θ), (hcurve_prop θ).2⟩
  have hproj_cont : Continuous (radialShadowProj P.carrier w.1 e1 e2) := by
    unfold radialShadowProj
    have hu_cont : Continuous (uVec e1 e2) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hg_cont : Continuous (fun θ => gauge D (uVec e1 e2 θ)) :=
      (continuous_gauge hDconv h0nhds).comp hu_cont
    have hg_ne : ∀ θ, gauge D (uVec e1 e2 θ) ≠ 0 := fun θ => (P.gauge_piW_pos w (hu_ne θ)).ne'
    exact (hg_cont.inv₀ hg_ne).smul hu_cont
  -- Compact-to-Hausdorff homeomorphism `π_w : Σ(P, w) ≃ₜ ∂D`
  have hsb_closed : IsClosed (shadowBoundary P.carrier w.1) :=
    isClosed_frontier.inter (isClosed_frontier.preimage (piW w.1).continuous)
  have hsb_sub : shadowBoundary P.carrier w.1 ⊆ P.carrier := fun x hx =>
    ((P.mem_frontier_iff x).mp hx.1).1
  have : CompactSpace (shadowBoundary P.carrier w.1) :=
    isCompact_iff_compactSpace.mp (P.compact.of_isClosed_subset hsb_closed hsb_sub)
  let f : shadowBoundary P.carrier w.1 → frontier D := fun x => ⟨piW w.1 x.1, x.2.2⟩
  have hf_cont : Continuous f :=
    ((piW w.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      exact Subtype.ext (P.piW_injOn_shadowBoundary hw hx₁ hx₂ (congrArg Subtype.val hfeq))
    · rintro ⟨z, hz⟩
      rcases hfib_ex z hz with ⟨x, hxP, hpx⟩
      exact ⟨⟨x, hmem_sb x hxP (hpx.symm ▸ hz)⟩, Subtype.ext hpx⟩
  let homeo : shadowBoundary P.carrier w.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  have hcurve_eq : radialShadowCurve P.carrier w.1 e1 e2 =
      fun θ => (homeo.symm ⟨radialShadowProj P.carrier w.1 e1 e2 θ, hproj_fr θ⟩).1 := by
    funext θ
    have h1 : homeo ⟨radialShadowCurve P.carrier w.1 e1 e2 θ, (hcurve_sb θ).1⟩ =
        ⟨radialShadowProj P.carrier w.1 e1 e2 θ, hproj_fr θ⟩ :=
      Subtype.ext (hcurve_sb θ).2
    have h2 := congrArg homeo.symm h1
    rw [Homeomorph.symm_apply_apply] at h2
    exact congrArg Subtype.val h2
  have hcont : Continuous (radialShadowCurve P.carrier w.1 e1 e2) := by
    rw [hcurve_eq]
    exact continuous_subtype_val.comp (homeo.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
  have himg : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, _, rfl⟩; exact (hcurve_sb θ).1
    · intro x hx
      have hpx_ne : piW w.1 x ≠ 0 := fun h0 => hx.2.2 (h0.symm ▸ h0D)
      obtain ⟨α, hα⟩ := exists_angle_of_ne_zero horth hpx_ne
      have hpi : 0 < 2 * Real.pi := by positivity
      let k : ℤ := ⌊α / (2 * Real.pi)⌋
      let θ : ℝ := α - k * (2 * Real.pi)
      have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
        have h1 := (le_div_iff₀ hpi).mp (Int.floor_le (α / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (α / (2 * Real.pi)))
        exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
      have hα_eq : piW w.1 x = ‖piW w.1 x‖ • uVec e1 e2 θ := by
        have : α = θ + k * (2 * Real.pi) := by simp [θ]
        conv_lhs => rw [hα]
        rw [this, uVec_add_int_mul_two_pi]
      have hproj_eq := P.radialShadowProj_eq_of_mem_frontier w hx.2 (norm_pos_iff.mpr hpx_ne) hα_eq
      refine ⟨θ, hθ_mem, ?_⟩
      exact P.piW_injOn_shadowBoundary hw (hcurve_sb θ).1 hx ((hcurve_sb θ).2.trans hproj_eq)
  exact ⟨hcont, himg, hcurve_sb⟩

/-! ### Lemma 6.4(ii): Shadow boundary decomposition & curve variation -/

/-- Exact decomposition `Σ(P, w) = ⋃_{e ∈ E_w} e_{ij}` for every `w ∈ P.goodDirs`. -/
theorem polytope_shadowBoundary_eq (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  obtain ⟨hcont, himg, hmem⟩ := polytope_radialShadowCurve_spec P hw horth
  exact P.shadowBoundary_eq_biUnion_shadowEdges hw horth hcont himg hmem

/-- Lemma 6.4(ii): For every `w ∈ P.goodDirs`, orthonormal `(e1, e2)` in `Perp w.1`, and centrally
symmetric convex body `C` with `0 ∈ interior C`, the `C`-variation of the radial shadow curve
equals the sum of `C`-lengths of the shadow edges. -/
theorem polytope_shadowCurve_var (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {C : Set R3} (hC : IsConvexBody C) (hC0 : (0 : R3) ∈ interior C)
    (hCsym : ∀ x, x ∈ C ↔ -x ∈ C) :
    curveVar C (radialShadowCurve P.carrier w.1 e1 e2) 0 (2 * Real.pi) =
      ENNReal.ofReal (∑ e ∈ P.edgeFinset,
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) := by
  obtain ⟨hcont, himg, hmem⟩ := polytope_radialShadowCurve_spec P hw horth
  exact polytope_shadowCurve_var_aux P hw horth
    (fun x => gauge_nonneg x)
    (fun r hr x => convexBody_gauge_smul_of_nonneg C hr x)
    (fun x => gauge_neg_of_symm hCsym x)
    (fun a b c hab hbc => curveVar_add hC hC0 _ hab hbc)
    hcont himg hmem

/-! ### Lemma 6.4(iii): Spherical expectation & Euclidean mean-width identity -/

/-- Step function giving the `C`-length of the shadow boundary of `P` in direction `w ∈ S²`. -/
noncomputable def polytopeShadowVar (P : IrredundantPolytope) (C : Set R3) (w : S2) : ℝ :=
  ∑ e ∈ P.edgeFinset,
    if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
      gauge C (P.edgeQ e - P.edgeP e)
    else 0

lemma polytopeShadowVar_nonneg (P : IrredundantPolytope) (C : Set R3) (w : S2) :
    0 ≤ polytopeShadowVar P C w := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact gauge_nonneg _
  · exact le_rfl

lemma polytopeShadowVar_measurable (P : IrredundantPolytope) (C : Set R3) :
    Measurable (polytopeShadowVar P C) := by
  unfold polytopeShadowVar
  refine Finset.measurable_sum P.edgeFinset fun e _ => ?_
  have hopen : IsOpen {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
    isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)) continuous_const
  exact measurable_const.ite hopen.measurableSet measurable_const

lemma polytopeShadowVar_integrable (P : IrredundantPolytope) (C : Set R3) :
    Integrable (polytopeShadowVar P C) σSphere := by
  refine Integrable.of_bound (polytopeShadowVar_measurable P C).aestronglyMeasurable
    (∑ e ∈ P.edgeFinset, gauge C (P.edgeQ e - P.edgeP e)) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (polytopeShadowVar_nonneg P C w)]
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact le_rfl
  · exact gauge_nonneg _

/-- Lemma 6.4(iii), part 1: Exact spherical integral of `polytopeShadowVar P C`. -/
theorem polytopeShadowVar_integral (P : IrredundantPolytope) (C : Set R3) :
    ∫ w : S2, polytopeShadowVar P C w ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset, gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2 := by
  unfold polytopeShadowVar
  have hint : ∀ e ∈ P.edgeFinset,
      Integrable (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) σSphere := by
    intro e _
    have hopen : IsOpen {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
      isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const
    refine Integrable.of_bound
      (measurable_const.ite hopen.measurableSet measurable_const).aestronglyMeasurable
      (gauge C (P.edgeQ e - P.edgeP e)) (Filter.Eventually.of_forall fun w => ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (gauge_nonneg _)]
    · rw [norm_zero]; exact gauge_nonneg _
  rw [integral_finsetSum P.edgeFinset hint]
  have hterm : ∀ e ∈ P.edgeFinset,
      (∫ w : S2,
        (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) ∂σSphere) =
        (1 / Real.pi) * (gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) := by
    intro e he
    let W : Set S2 := {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0}
    have hWmeas : MeasurableSet W :=
      (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
    have hind : (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) = W.indicator (fun _ => gauge C (P.edgeQ e - P.edgeP e)) := by
      ext w; simp [Set.indicator_apply, W]
    rw [hind, integral_indicator_const _ hWmeas, smul_eq_mul, Measure.real]
    have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
    have hne : P.n e.1 ≠ P.n e.2 := fun h => (ne_of_lt hlt) (P.n_injective h)
    have hne_neg : P.n e.1 ≠ -P.n e.2 :=
      P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
    have hmeas_W : σSphere W = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi) :=
      σSphere_dihedral_wedge (P.hn e.1) (P.hn e.2) hne hne_neg
    have hnn : 0 ≤ P.dihedralAngle e.1 e.2 / Real.pi :=
      div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    rw [hmeas_W, ENNReal.toReal_ofReal hnn]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- `ENNReal` (`lintegral`) form of `polytopeShadowVar_integral`, convenient for Fatou's lemma. -/
theorem polytope_avg_shadow_length (P : IrredundantPolytope) (C : Set R3) :
    ∫⁻ w : S2, ENNReal.ofReal (polytopeShadowVar P C w) ∂σSphere =
      ENNReal.ofReal
        ((1 / Real.pi) * ∑ e ∈ P.edgeFinset,
          gauge C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (polytopeShadowVar_integrable P C)
    (Filter.Eventually.of_forall (polytopeShadowVar_nonneg P C))]
  rw [polytopeShadowVar_integral P C]

/-- 2D Cauchy perimeter formula for an irredundant polytope in any good direction `w ∈ P.goodDirs`. -/
theorem polytope_cauchy_2d (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    ∑ e ∈ P.edgeFinset,
      (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ else 0) =
      2 * Real.pi * greatCircleAvg (fun u : S2 => supportFn P.carrier u.1) w := by
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  rw [greatCircleAvg_eq_of_orthonormalPair (fun u : S2 => supportFn P.carrier u.1) w horth]
  have hcancel : 2 * Real.pi * ((1 / (2 * Real.pi)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVecS2 horth α).1) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
    rfl
  rw [hcancel]
  exact polytope_cauchy_2d_aux P hw horth (polytope_shadowBoundary_eq P hw)

/-- Lemma 6.4(iii), part 2 (Euclidean mean-width identity):
`(1 / π) * ∑ e ∈ E(P), ‖q_e - p_e‖ * θ(e) = 8 * ∫_{S²} h_{S_P}(u) dσ̃(u)`. -/
theorem polytope_euclid_meanWidth_identity (P : IrredundantPolytope) :
    (1 / Real.pi) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
      8 * ∫ u : S2, supportFn (halvedDiff P.carrier) u.1 ∂σSphere := by
  let lhsFn : S2 → ℝ := fun w =>
    ∑ e ∈ P.edgeFinset,
      if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
      else 0
  let rhsFn : S2 → ℝ := fun w =>
    2 * Real.pi * greatCircleAvg (fun u : S2 => supportFn P.carrier u.1) w
  have hae : lhsFn =ᵐ[σSphere] rhsFn := by
    filter_upwards [P.goodDirs_ae] with w hw
    exact polytope_cauchy_2d P hw
  have hint_eq : ∫ w : S2, lhsFn w ∂σSphere = ∫ w : S2, rhsFn w ∂σSphere :=
    integral_congr_ae hae
  -- Evaluate LHS by summing `integral_proj_norm_dihedral_wedge` over `e ∈ P.edgeFinset`
  have hlhs_int : ∀ e ∈ P.edgeFinset,
      Integrable (fun w : S2 =>
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
        else 0) σSphere := by
    intro e _
    set d : R3 := P.edgeQ e - P.edgeP e
    have hnorm_eq : ∀ w : S2, ‖piW w.1 d‖ = Real.sqrt (‖d‖ ^ 2 - (inner ℝ w.1 d) ^ 2) := by
      intro w
      have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcont_norm : Continuous (fun w : S2 => ‖piW w.1 d‖) := by
      simp_rw [hnorm_eq]
      exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2))
    have hWmeas : MeasurableSet {w : S2 | inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0} :=
      (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
    refine Integrable.of_bound
      (hcont_norm.measurable.ite hWmeas measurable_const).aestronglyMeasurable
      ‖d‖ (Filter.Eventually.of_forall fun w => ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
      nlinarith [norm_nonneg (piW w.1 d), norm_nonneg d, sq_nonneg (inner ℝ w.1 d)]
    · rw [norm_zero]; exact norm_nonneg d
  have hlhs_val : ∫ w : S2, lhsFn w ∂σSphere =
      (1 / 4 : ℝ) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 := by
    dsimp only [lhsFn]
    rw [integral_finsetSum P.edgeFinset hlhs_int]
    have hterm : ∀ e ∈ P.edgeFinset,
        (∫ w : S2,
          (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
            ‖piW w.1 (P.edgeQ e - P.edgeP e)‖
          else 0) ∂σSphere) =
          (1 / 4 : ℝ) * (‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2) := by
      intro e he
      have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
      have hne : P.n e.1 ≠ P.n e.2 := fun h => (ne_of_lt hlt) (P.n_injective h)
      have hne_neg : P.n e.1 ≠ -P.n e.2 :=
        P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
      have hd := P.inner_n_edgeQ_sub_edgeP he
      rw [integral_proj_norm_dihedral_wedge (P.hn e.1) (P.hn e.2) hne hne_neg hd.1 hd.2]
      dsimp only [IrredundantPolytope.dihedralAngle]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Evaluate RHS via Lemma 6.3 (`greatCircleAvg_integral`) and `O(3)`-invariance under `-I`
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hsupp_cont : Continuous (fun u : S2 => supportFn P.carrier u.1) :=
    (supportFn_continuous P.compact hPne).comp continuous_subtype_val
  have hrhs_val : ∫ w : S2, rhsFn w ∂σSphere =
      2 * Real.pi * ∫ u : S2, supportFn (halvedDiff P.carrier) u.1 ∂σSphere := by
    dsimp only [rhsFn]
    rw [integral_const_mul, greatCircleAvg_integral hsupp_cont]
    congr 1
    have hneg_eq : ∫ u : S2, supportFn P.carrier (-u.1) ∂σSphere =
        ∫ u : S2, supportFn P.carrier u.1 ∂σSphere := by
      let Q : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
      have := integral_comp_sphereMap Q (fun u : S2 => supportFn P.carrier u.1)
      simpa [Q, sphereMap] using this
    have hhalf_eq : (fun u : S2 => supportFn (halvedDiff P.carrier) u.1) =
        fun u : S2 => (supportFn P.carrier u.1 + supportFn P.carrier (-u.1)) / 2 := by
      ext u; exact supportFn_halvedDiff P.compact hPne u.1
    have hint1 : Integrable (fun u : S2 => supportFn P.carrier u.1) σSphere :=
      hsupp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : S2 => supportFn P.carrier (-u.1)) σSphere :=
      ((supportFn_continuous P.compact hPne).comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hhalf_eq, integral_div, integral_add hint1 hint2, hneg_eq]
    ring
  rw [hlhs_val, hrhs_val] at hint_eq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at hint_eq ⊢
  linarith

end

end Hadwiger3D
