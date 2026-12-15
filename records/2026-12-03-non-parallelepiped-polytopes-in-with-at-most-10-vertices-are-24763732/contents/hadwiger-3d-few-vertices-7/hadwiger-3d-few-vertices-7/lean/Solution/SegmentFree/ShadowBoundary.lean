import Solution.SegmentFree.ConvexHelpers

open Set Metric Topology

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section PiWBasics

namespace SegmentFreeAux

/-- `w` lies in the kernel of `piW w`. -/
lemma piW_self (w : R3) : piW w w = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  intro x hx
  rw [real_inner_comm]
  exact hx w (Submodule.subset_span (mem_singleton w))

/-- `piW w` fixes elements of `Perp w`. -/
lemma piW_of_mem_perp {w : R3} (z : Perp w) : piW w (z : R3) = z :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

/-- For unit `w : S2`, two points have the same `piW w` projection iff they differ by a multiple of `w`. -/
lemma piW_eq_iff_sub_smul (w : S2) (x y : R3) :
    piW w.1 x = piW w.1 y ↔ ∃ s : ℝ, x - y = s • w.1 := by
  have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  constructor
  · intro h
    let d : R3 := x - y
    have hd0 : piW w.1 d = 0 := by
      simp [d, h]
    let v : R3 := d - (inner ℝ w.1 d) • w.1
    have hv_perp : v ∈ Perp w.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [v, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw_norm]
      ring
    have hpv1 : piW w.1 v = ⟨v, hv_perp⟩ := piW_of_mem_perp ⟨v, hv_perp⟩
    have hpv2 : piW w.1 v = 0 := by
      simp [v, hd0, piW_self]
    have hv0 : v = 0 := congrArg Subtype.val (hpv1.symm.trans hpv2)
    refine ⟨inner ℝ w.1 d, ?_⟩
    exact sub_eq_zero.mp hv0
  · rintro ⟨s, hs⟩
    have hsub : piW w.1 (x - y) = 0 := by
      rw [hs, map_smul, piW_self, smul_zero]
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub

/-- `piW w` maps every open ball around `p` onto a set containing the open ball of the same radius. -/
lemma ball_subset_piW_image_ball (w p : R3) {r : ℝ} :
    Metric.ball (piW w p) r ⊆ piW w '' Metric.ball p r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let q : R3 := p + ((z - piW w p : Perp w) : R3)
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = ((z - piW w p : Perp w) : R3) := by simp [q]
    rw [hsub]
    simpa using hz
  · simp [q, piW_of_mem_perp]

/-- `piW w` is an open map: the image of any open set is open in `Perp w`. -/
lemma isOpen_piW_image (w : R3) {U : Set R3} (hU : IsOpen U) : IsOpen (piW w '' U) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨p, hpU, rfl⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨r, hr, hball⟩
  exact ⟨r, hr, (ball_subset_piW_image_ball w p).trans (image_mono hball)⟩

end SegmentFreeAux

end PiWBasics

section Lemma41

/-- Lemma 4.1(i), part 1: For a convex body `K` and `w ∈ S²`, `π_w(int K) = int_{w⊥}(π_w(K))`. -/
theorem piW_image_interior {K : Set R3} (hK : IsConvexBody K) (w : S2) :
    piW w.1 '' interior K = interior (piW w.1 '' K) := by
  rcases hK with ⟨hcomp, hconv, hne⟩
  apply Subset.antisymm
  · exact interior_maximal (image_mono interior_subset) (isOpen_piW_image w.1 isOpen_interior)
  · intro z hz
    rcases hne with ⟨p₀, hp₀⟩
    by_cases hzeq : z = piW w.1 p₀
    · exact ⟨p₀, hp₀, hzeq.symm⟩
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
      rcases hz with ⟨δ, hδ, hball⟩
      have hdist_pos : 0 < ‖z - piW w.1 p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzeq)
      let ε : ℝ := δ / (δ + 2 * ‖z - piW w.1 p₀‖)
      have hden_pos : 0 < δ + 2 * ‖z - piW w.1 p₀‖ := by positivity
      have hε0 : 0 < ε := div_pos hδ hden_pos
      have hε1 : ε < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
      have hratio : ε / (1 - ε) = δ / (2 * ‖z - piW w.1 p₀‖) := by
        dsimp [ε]
        have hne1 : δ + 2 * ‖z - piW w.1 p₀‖ ≠ 0 := hden_pos.ne'
        have hne2 : 2 * ‖z - piW w.1 p₀‖ ≠ 0 := by positivity
        field_simp
        ring
      let z' : Perp w.1 := z + (ε / (1 - ε)) • (z - piW w.1 p₀)
      have hz'_mem : z' ∈ piW w.1 '' K := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z = (ε / (1 - ε)) • (z - piW w.1 p₀) := by simp [z']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε0 h1mε), hratio]
        have hne2 : ‖z - piW w.1 p₀‖ ≠ 0 := hdist_pos.ne'
        field_simp
        linarith
      rcases hz'_mem with ⟨y', hy'K, hy'eq⟩
      let q : R3 := (1 - ε) • y' + ε • p₀
      refine ⟨q, convex_interior_segment_mem hconv hp₀ hy'K hε0 hε1.le, ?_⟩
      simp only [q, map_add, map_smul, hy'eq, z', smul_add, smul_smul,
        mul_div_cancel₀ _ h1mε.ne', smul_sub]
      rw [sub_smul, one_smul]
      abel

/-- Lemma 4.1(i), part 2: Every point in `∂K \ Σ(K, w)` is illuminated by `w` or `-w`. -/
theorem illuminate_outside_shadowBoundary {K : Set R3} (hK : IsConvexBody K) (w : S2)
    {x : R3} (hx : x ∈ frontier K \ shadowBoundary K w.1) :
    Illuminates K w.1 x ∨ Illuminates K (-w.1) x := by
  rcases hx with ⟨hx_fr, hx_not_sb⟩
  have hcompK := hK.1
  have hcompD : IsCompact (piW w.1 '' K) := hcompK.image (piW w.1).continuous
  have hxK : x ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompK.isClosed] at hx_fr
    exact hx_fr.1
  have hx_not_int : x ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompK.isClosed] at hx_fr
    exact hx_fr.2
  have hpx_not_fr : piW w.1 x ∉ frontier (piW w.1 '' K) := fun hfr =>
    hx_not_sb ⟨hx_fr, hfr⟩
  have hpx_int : piW w.1 x ∈ interior (piW w.1 '' K) := by
    rw [frontier_eq_diff_interior_of_isClosed hcompD.isClosed] at hpx_not_fr
    by_contra hnot
    exact hpx_not_fr ⟨⟨x, hxK, rfl⟩, hnot⟩
  rw [← piW_image_interior hK w] at hpx_int
  rcases hpx_int with ⟨q, hq_int, hq_eq⟩
  obtain ⟨s, hs⟩ := (piW_eq_iff_sub_smul w q x).mp hq_eq
  have hq_form : q = x + s • w.1 := eq_add_of_sub_eq' hs
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_smul, add_zero] at hq_form
    exact hx_not_int (hq_form ▸ hq_int)
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · right
    refine ⟨neg_ne_zero.mpr hw_ne, -s, neg_pos.mpr hs_neg, ?_⟩
    simpa [smul_neg, neg_smul, ← hq_form] using hq_int
  · left
    exact ⟨hw_ne, s, hs_pos, hq_form ▸ hq_int⟩

/-- Any point of `K` projecting to `∂(π_w(K))` lies in `Σ(K, w)`. -/
lemma mem_shadowBoundary_of_mem_K_of_piW_mem_frontier {K : Set R3} (hK : IsConvexBody K) (w : S2)
    {x : R3} (hxK : x ∈ K) (hpx : piW w.1 x ∈ frontier (piW w.1 '' K)) :
    x ∈ shadowBoundary K w.1 := by
  have hx_not_int : x ∉ interior K := by
    intro hx_int
    have hmem : piW w.1 x ∈ interior (piW w.1 '' K) := by
      rw [← piW_image_interior hK w]
      exact ⟨x, hx_int, rfl⟩
    exact hpx.2 hmem
  have hx_fr : x ∈ frontier K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed]
    exact ⟨hxK, hx_not_int⟩
  exact ⟨hx_fr, hpx⟩

/-- Lemma 4.1(ii): For `w ∈ S(K)` and `z ∈ ∂_{w⊥}(π_w(K))`, the fiber `K ∩ π_w⁻¹(z)` is a singleton
    (and its unique point lies in `Σ(K, w)`). -/
theorem shadowBoundary_fiber_unique {K : Set R3} (hK : IsConvexBody K) {w : S2}
    (hw : w ∈ segmentFreeSet K) {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' K)) :
    ∃! x : R3, x ∈ K ∧ piW w.1 x = z := by
  have hcompD : IsCompact (piW w.1 '' K) := hK.1.image (piW w.1).continuous
  have hzD : z ∈ piW w.1 '' K := by
    rw [frontier_eq_diff_interior_of_isClosed hcompD.isClosed] at hz
    exact hz.1
  rcases hzD with ⟨x₀, hx₀K, hx₀eq⟩
  refine ⟨x₀, ⟨hx₀K, hx₀eq⟩, ?_⟩
  rintro x ⟨hxK, hxeq⟩
  by_contra hne
  have hx₀_fr : x₀ ∈ frontier K :=
    (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hx₀K (hx₀eq.symm ▸ hz)).1
  have hx_fr : x ∈ frontier K :=
    (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hxK (hxeq.symm ▸ hz)).1
  have hseg : segment ℝ x x₀ ⊆ frontier K := by
    intro y hy
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hyK : a • x + b • x₀ ∈ K := hK.2.1 hxK hx₀K ha hb hab
    have hpy : piW w.1 (a • x + b • x₀) = z := by
      rw [map_add, map_smul, map_smul, hxeq, hx₀eq, ← add_smul, hab, one_smul]
    exact (mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hyK (hpy.symm ▸ hz)).1
  have hpar : ∃ t : ℝ, x₀ - x = t • w.1 :=
    (piW_eq_iff_sub_smul w x₀ x).mp (hx₀eq.trans hxeq.symm)
  exact hw x hx_fr x₀ hx₀_fr hne hseg hpar

/-- `Perp w` has dimension 2 for every unit vector `w : S2`. -/
lemma SegmentFreeAux.finrank_perp_eq_two (w : S2) : Module.finrank ℝ (Perp w.1) = 2 := by
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
    finrank_span_singleton hw_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
  have hr3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
  omega

/-- Existence of an orthonormal pair in `w⊥` for any `w ∈ S²`. -/
theorem exists_orthonormalPair_perp (w : S2) :
    ∃ e1 e2 : Perp w.1, IsOrthonormalPair e1 e2 := by
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := finrank_perp_eq_two w
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w.1) :=
    (stdOrthonormalBasis ℝ (Perp w.1)).reindex (finCongr hfin)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- For an orthonormal pair `(e1, e2)` in `Perp w`, `uVec e1 e2 θ` has norm `1`. -/
lemma SegmentFreeAux.norm_uVec {w : R3} {e1 e2 : Perp w} (he : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  rcases he with ⟨he1, he2, h12⟩
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold uVec
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, h12, he1, he2]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

/-- Every unit vector in `Perp w` is of the form `uVec e1 e2 θ` for some `θ ∈ [0, 2π]`. -/
lemma SegmentFreeAux.exists_angle_uVec {w : S2} {e1 e2 : Perp w.1} (he : IsOrthonormalPair e1 e2)
    {u : Perp w.1} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), uVec e1 e2 θ = u := by
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := finrank_perp_eq_two w
  let v : Fin 2 → Perp w.1 := ![e1, e2]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change inner ℝ e1 e1 = 1
      rw [real_inner_self_eq_norm_sq, he.1, one_pow]
    · change inner ℝ e1 e2 = 0
      exact he.2.2
    · change inner ℝ e2 e1 = 0
      rw [real_inner_comm e1 e2, he.2.2]
    · change inner ℝ e2 e2 = 1
      rw [real_inner_self_eq_norm_sq, he.2.1, one_pow]
  let b : Module.Basis (Fin 2) ℝ (Perp w.1) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hu_basis : u = (b.repr u 0) • e1 + (b.repr u 1) • e2 := by
    have hsum := (b.sum_repr u).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [b, v] using hsum
  have hcoef0 : b.repr u 0 = inner ℝ e1 u := by
    conv_rhs => rw [hu_basis]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he.1, he.2.2]
    ring
  have hcoef1 : b.repr u 1 = inner ℝ e2 u := by
    conv_rhs => rw [hu_basis]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he.2.1, real_inner_comm e1 e2, he.2.2]
    ring
  have hu_repr : u = (inner ℝ e1 u) • e1 + (inner ℝ e2 u) • e2 := by
    rw [← hcoef0, ← hcoef1]; exact hu_basis
  let a : ℝ := inner ℝ e1 u
  let b' : ℝ := inner ℝ e2 u
  have hab : a ^ 2 + b' ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [← real_inner_self_eq_norm_sq, hu_repr] at hnorm
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, he.2.2, he.1, he.2.1] at hnorm
    nlinarith
  let c : ℂ := ⟨a, b'⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [c]
    nlinarith [Real.sqrt_one]
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_norm
    norm_num at hc_norm
  have hcos : Real.cos c.arg = a := by
    rw [Complex.cos_arg hc_ne, hc_norm, div_one]
  have hsin : Real.sin c.arg = b' := by
    rw [Complex.sin_arg, hc_norm, div_one]
  by_cases harg : 0 ≤ c.arg
  · refine ⟨c.arg, ⟨harg, le_trans (Complex.arg_le_pi c) (by linarith [Real.pi_pos])⟩, ?_⟩
    unfold uVec
    rw [hcos, hsin, ← hu_repr]
  · push Not at harg
    refine ⟨c.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c, Real.pi_pos],
      by linarith⟩, ?_⟩
    unfold uVec
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin, ← hu_repr]

/-- Lemma 4.1(iii): Full specification of the radial shadow curve `γ_w(θ)` and projection `z_w(θ)`. -/
theorem radialShadowCurve_spec {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (he : IsOrthonormalPair e1 e2) :
    Continuous (radialShadowCurve K w.1 e1 e2) ∧
    radialShadowCurve K w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) = shadowBoundary K w.1 ∧
    (∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ shadowBoundary K w.1 ∧
          piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ) ∧
    radialShadowCurve K w.1 e1 e2 0 = radialShadowCurve K w.1 e1 e2 (2 * Real.pi) ∧
    (∀ θ, radialShadowProj K w.1 e1 e2 θ ∈ frontier (piW w.1 '' K)) := by
  let D : Set (Perp w.1) := piW w.1 '' K
  have hcompD : IsCompact D := hK.1.image (piW w.1).continuous
  have hconvD : Convex ℝ D := hK.2.1.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]
    exact ⟨0, h0, map_zero _⟩
  have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h => by
    have := norm_uVec he θ
    rw [h, norm_zero] at this
    norm_num at this
  have hproj_fr : ∀ θ, radialShadowProj K w.1 e1 e2 θ ∈ frontier D := fun θ =>
    gauge_inv_smul_mem_frontier hcompD hconvD h0D (hu_ne θ)
  have hcurve_prop : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ K ∧
      piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    have hex : ∃ x : R3, x ∈ K ∧ piW w.1 x = radialShadowProj K w.1 e1 e2 θ :=
      (shadowBoundary_fiber_unique hK hw (hproj_fr θ)).exists
    exact Classical.epsilon_spec hex
  have hcurve_sb : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ shadowBoundary K w.1 ∧
      piW w.1 (radialShadowCurve K w.1 e1 e2 θ) = radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    rcases hcurve_prop θ with ⟨hKmem, hpeq⟩
    exact ⟨mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hKmem (hpeq.symm ▸ hproj_fr θ), hpeq⟩
  have hproj_cont : Continuous (radialShadowProj K w.1 e1 e2) := by
    unfold radialShadowProj
    have hu_cont : Continuous (uVec e1 e2) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hg_cont : Continuous (fun θ => gauge D (uVec e1 e2 θ)) :=
      (gauge_continuous_of_zero_mem_interior hconvD h0D).comp hu_cont
    have hg_ne : ∀ θ, gauge D (uVec e1 e2 θ) ≠ 0 := fun θ =>
      (gauge_pos_of_ne_zero hcompD h0D (hu_ne θ)).ne'
    exact (hg_cont.inv₀ hg_ne).smul hu_cont
  -- Build homeomorphism `π_w|_{Σ(K,w)} : Σ(K, w) ≃ₜ ∂D`
  have hsb_closed : IsClosed (shadowBoundary K w.1) :=
    isClosed_frontier.inter (isClosed_frontier.preimage (piW w.1).continuous)
  have hsb_sub : shadowBoundary K w.1 ⊆ K := by
    intro x hx
    have hx_fr : x ∈ frontier K := hx.1
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hx_fr
    exact hx_fr.1
  have hsb_comp : IsCompact (shadowBoundary K w.1) := hK.1.of_isClosed_subset hsb_closed hsb_sub
  have : CompactSpace (shadowBoundary K w.1) := isCompact_iff_compactSpace.mp hsb_comp
  let f : shadowBoundary K w.1 → frontier D := fun x => ⟨piW w.1 x.1, x.2.2⟩
  have hf_cont : Continuous f :=
    ((piW w.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      have hpeq : piW w.1 x₁ = piW w.1 x₂ := congrArg Subtype.val hfeq
      have huniq := shadowBoundary_fiber_unique hK hw hx₁.2
      exact Subtype.ext (huniq.unique ⟨hsb_sub hx₁, rfl⟩ ⟨hsb_sub hx₂, hpeq.symm⟩)
    · rintro ⟨z, hz⟩
      rcases (shadowBoundary_fiber_unique hK hw hz).exists with ⟨x, hxK, hpx⟩
      refine ⟨⟨x, mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hxK (hpx.symm ▸ hz)⟩, ?_⟩
      exact Subtype.ext hpx
  let homeo : shadowBoundary K w.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  have hcurve_eq : radialShadowCurve K w.1 e1 e2 =
      fun θ => (homeo.symm ⟨radialShadowProj K w.1 e1 e2 θ, hproj_fr θ⟩).1 := by
    funext θ
    have h1 := hcurve_sb θ
    have h2 : homeo ⟨radialShadowCurve K w.1 e1 e2 θ, h1.1⟩ =
        ⟨radialShadowProj K w.1 e1 e2 θ, hproj_fr θ⟩ :=
      Subtype.ext h1.2
    have h3 := congrArg homeo.symm h2
    rw [Homeomorph.symm_apply_apply] at h3
    exact congrArg Subtype.val h3
  have hcurve_cont : Continuous (radialShadowCurve K w.1 e1 e2) := by
    rw [hcurve_eq]
    exact continuous_subtype_val.comp (homeo.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
  have himg : radialShadowCurve K w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) = shadowBoundary K w.1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, _, rfl⟩
      exact (hcurve_sb θ).1
    · intro x hx
      have hpx_fr : piW w.1 x ∈ frontier D := hx.2
      have hpx_ne : piW w.1 x ≠ 0 := fun h0eq => hpx_fr.2 (h0eq.symm ▸ h0D)
      have hnorm_pos : 0 < ‖piW w.1 x‖ := norm_pos_iff.mpr hpx_ne
      let u : Perp w.1 := ‖piW w.1 x‖⁻¹ • piW w.1 x
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨θ, hθ, hθeq⟩ := exists_angle_uVec he hu_norm
      have hz_eq : radialShadowProj K w.1 e1 e2 θ = piW w.1 x := by
        unfold radialShadowProj
        rw [hθeq]
        have hgz : gauge D (piW w.1 x) = 1 :=
          (mem_frontier_iff_gauge_eq_one hcompD.isClosed hconvD h0D _).mp hpx_fr
        have hgu : gauge D u = ‖piW w.1 x‖⁻¹ := by
          dsimp only [u]
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hnorm_pos.le), hgz, smul_eq_mul, mul_one]
        rw [hgu, inv_inv]
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      refine ⟨θ, hθ, ?_⟩
      have huniq := shadowBoundary_fiber_unique hK hw hpx_fr
      exact huniq.unique ⟨(hcurve_prop θ).1, (hcurve_prop θ).2.trans hz_eq⟩ ⟨hsb_sub hx, rfl⟩
  have hper : radialShadowCurve K w.1 e1 e2 0 = radialShadowCurve K w.1 e1 e2 (2 * Real.pi) := by
    have hp0 : radialShadowProj K w.1 e1 e2 0 = radialShadowProj K w.1 e1 e2 (2 * Real.pi) := by
      simp [radialShadowProj, uVec]
    have huniq := shadowBoundary_fiber_unique hK hw (hproj_fr 0)
    exact huniq.unique (hcurve_prop 0) ⟨(hcurve_prop (2 * Real.pi)).1, (hcurve_prop (2 * Real.pi)).2.trans hp0.symm⟩
  exact ⟨hcurve_cont, himg, hcurve_sb, hper, hproj_fr⟩

end Lemma41

end
end Hadwiger3D
