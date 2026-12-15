import Solution.Polytope.GoodDirs

open Set Metric
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- For any convex set `D` with `0 ∈ interior D`, scaling any `y ∈ D` by `0 ≤ r < 1` lands in
`interior D`. -/
lemma convex_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) (h0 : (0 : E) ∈ interior D)
    {y : E} (hy : y ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • y ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0 ⊢
  rcases h0 with ⟨δ, hδ, hball⟩
  refine ⟨(1 - r) * δ, mul_pos (by linarith) hδ, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1r : 0 < 1 - r := by linarith
  have hw : (1 - r)⁻¹ • (z - r • y) ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    calc (1 - r)⁻¹ * ‖z - r • y‖ < (1 - r)⁻¹ * ((1 - r) * δ) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr h1r)
      _ = δ := by field_simp
  have hcomb := hDconv hy hw hr0 h1r.le (by ring)
  have heq : r • y + (1 - r) • ((1 - r)⁻¹ • (z - r • y)) = z := by
    rw [smul_smul, mul_inv_cancel₀ h1r.ne', one_smul, add_sub_cancel]
  rwa [heq] at hcomb

/-- For `w ∈ P.goodDirs`, `piW w.1` is injective on `shadowBoundary P.carrier w.1`. -/
lemma IrredundantPolytope.piW_injOn_shadowBoundary (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) :
    Set.InjOn (piW w.1) (shadowBoundary P.carrier w.1) := by
  intro x hx y hy hxy
  by_contra hne
  have h0 : piW w.1 (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : y - x ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hcl : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hcl]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  have hseg : segment ℝ x y ⊆ frontier P.carrier := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hxP : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx.1).1
    have hyP : y ∈ P.carrier := ((P.mem_frontier_iff y).mp hy.1).1
    have hzP : a • x + b • y ∈ P.carrier := P.carrier_isConvexBody.2.1 hxP hyP ha hb hab
    have hcl : IsClosed P.carrier := P.compact.isClosed
    rw [frontier, hcl.closure_eq]
    refine ⟨hzP, fun hint => ?_⟩
    have hpi : piW w.1 (a • x + b • y) = piW w.1 x := by
      rw [map_add, map_smul, map_smul, ← hxy, ← add_smul, hab, one_smul]
    have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
      hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
    exact hx.2.2 hmem_int
  exact P.goodDirs_subset_segmentFreeSet hw x hx.1 y hy.1 hne hseg ⟨t, ht.symm⟩

lemma uVec_add_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + 2 * Real.pi) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uVec_add_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + Real.pi) = -uVec e1 e2 θ := by
  simp only [uVec, Real.cos_add_pi, Real.sin_add_pi]
  module

lemma uVec_add_int_mul_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) (k : ℤ) :
    uVec e1 e2 (θ + k * (2 * Real.pi)) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma radialShadowProj_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + 2 * Real.pi) = radialShadowProj K w e1 e2 θ := by
  simp [radialShadowProj, uVec_add_two_pi]

lemma radialShadowCurve_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowCurve K w e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w e1 e2 θ := by
  simp [radialShadowCurve, radialShadowProj_periodic]

lemma radialShadowCurve_add_int_mul_two_pi (K : Set R3) (w : R3) (e1 e2 : Perp w)
    (θ : ℝ) (k : ℤ) :
    radialShadowCurve K w e1 e2 (θ + k * (2 * Real.pi)) = radialShadowCurve K w e1 e2 θ := by
  simp [radialShadowCurve, radialShadowProj, uVec_add_int_mul_two_pi]

lemma inner_uVec_e1 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e1 = Real.cos θ := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  simp [uVec, inner_add_left, inner_smul_left, h.1, h21]

lemma inner_uVec_e2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e2 = Real.sin θ := by
  simp [uVec, inner_add_left, inner_smul_left, h.2.1, h.2.2]

lemma polytope_norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
      one_pow, mul_one, mul_zero, add_zero, zero_add]
    have := Real.cos_sq_add_sin_sq θ
    linarith
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

lemma uVec_eq_iff {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    uVec e1 e2 α = uVec e1 e2 β ↔ ∃ k : ℤ, β - α = k * (2 * Real.pi) := by
  constructor
  · intro heq
    have hc : Real.cos α = Real.cos β := by
      have := congrArg (fun z : Perp w => inner ℝ z e1) heq
      rwa [inner_uVec_e1 h, inner_uVec_e1 h] at this
    have hs : Real.sin α = Real.sin β := by
      have := congrArg (fun z : Perp w => inner ℝ z e2) heq
      rwa [inner_uVec_e2 h, inner_uVec_e2 h] at this
    have hcos1 : Real.cos (β - α) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]
      have := Real.cos_sq_add_sin_sq α
      linarith
    have hsin0 : Real.sin ((β - α) / 2) = 0 := by
      have h2 := Real.cos_two_mul ((β - α) / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      have hsq := Real.cos_sq_add_sin_sq ((β - α) / 2)
      nlinarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hβ : β = α + k * (2 * Real.pi) := by linarith
    rw [hβ, uVec_add_int_mul_two_pi]

lemma uVec_eq_of_abs_sub_lt {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2)
    {α β : ℝ} (hdist : |β - α| < 2 * Real.pi) (heq : uVec e1 e2 α = uVec e1 e2 β) :
    α = β := by
  obtain ⟨k, hk⟩ := (uVec_eq_iff h α β).mp heq
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hk, abs_mul, abs_of_pos hpi] at hdist
    nlinarith
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at hk_abs
    have hlt : |k| < 1 := by exact_mod_cast hk_abs
    have h2 := abs_lt.mp hlt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- Any vector in `Perp w` expands in any orthonormal pair `(e1, e2)` of `Perp w` (for `w ∈ S²`). -/
lemma perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) (z : Perp w.1) :
    z = inner ℝ z e1 • e1 + inner ℝ z e2 • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    rw [finrank_span_singleton hw0, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
    omega
  let f : Fin 2 → Perp w.1 := ![e1, e2]
  have h12 : inner ℝ (e1 : R3) (e2 : R3) = 0 := h.2.2
  have h21 : inner ℝ (e2 : R3) (e1 : R3) = 0 := by rw [real_inner_comm]; exact h12
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h.1, h.2.1, h12, h21]
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hdim]
  let r : Perp w.1 := z - inner ℝ z e1 • e1 - inner ℝ z e2 • e2
  have hr_orth : ∀ i : Fin 2, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r e1 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.1]
      rw [real_inner_comm e1 e2, h.2.2]; ring
    · change inner ℝ r e2 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.2.1, h.2.2]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; rw [real_inner_comm]; exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z e1 • e1 + inner ℝ z e2 • e2) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

lemma norm_sq_perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (z : Perp w.1) :
    ‖z‖ ^ 2 = inner ℝ z e1 ^ 2 + inner ℝ z e2 ^ 2 := by
  have h1 := perp_expand h z
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  conv_lhs => rw [← real_inner_self_eq_norm_sq, h1]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
    one_pow, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Polar representation of any nonzero vector `z ∈ Perp w` in the orthonormal basis `(e1, e2)`. -/
lemma exists_angle_of_ne_zero {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {z : Perp w.1} (hz : z ≠ 0) :
    ∃ α : ℝ, z = ‖z‖ • uVec e1 e2 α := by
  let c : ℂ := ⟨inner ℝ z e1, inner ℝ z e2⟩
  have hcnorm : ‖c‖ = ‖z‖ := by
    have h1 : ‖c‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_perp_expand h z]
      simp [c, sq]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcnorm; exact hz (norm_eq_zero.mp hcnorm.symm)
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨Complex.arg c, ?_⟩
  conv_lhs => rw [perp_expand h z]
  simp only [uVec, smul_add, smul_smul]
  have hcos : ‖z‖ * Real.cos (Complex.arg c) = inner ℝ z e1 := by
    rw [Complex.cos_arg hc0, hcnorm]; field_simp [hnpos.ne']; rfl
  have hsin : ‖z‖ * Real.sin (Complex.arg c) = inner ℝ z e2 := by
    rw [Complex.sin_arg, hcnorm]; field_simp [hnpos.ne']; rfl
  rw [hcos, hsin]

/-- Signed 2D cross product (determinant) in `Perp w` with respect to `(e1, e2)`. -/
def cross2D {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ a e1 * inner ℝ b e2 - inner ℝ a e2 * inner ℝ b e1

lemma cross2D_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    cross2D e1 e2 (uVec e1 e2 α) (uVec e1 e2 β) = Real.sin (β - α) := by
  simp only [cross2D, inner_uVec_e1 h, inner_uVec_e2 h, Real.sin_sub]
  ring

lemma cross2D_swap {w : R3} (e1 e2 a b : Perp w) :
    cross2D e1 e2 b a = -cross2D e1 e2 a b := by
  simp only [cross2D]; ring

lemma cross2D_smul_left {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 (r • a) b = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_smul_right {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 a (r • b) = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_ne_zero_of_linIndep {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {a b : Perp w.1} (hli : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    cross2D e1 e2 a b ≠ 0 := by
  intro h0
  have ha0 : a ≠ 0 := fun ha => by
    have := hli 1 0 (by simp [ha]); norm_num at this
  set a₁ := inner ℝ a e1
  set a₂ := inner ℝ a e2
  set b₁ := inner ℝ b e1
  set b₂ := inner ℝ b e2
  have ha_exp : a = a₁ • e1 + a₂ • e2 := perp_expand h a
  have hb_exp : b = b₁ • e1 + b₂ • e2 := perp_expand h b
  have hpair : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero] at ha_exp
    exact ha0 ha_exp
  rcases hpair with ha1 | ha2
  · have hcomb : (-b₁) • a + a₁ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₁) * a₂ + a₁ * b₂ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₁) • (a₁ • e1 + a₂ • e2) + a₁ • (b₁ • e1 + b₂ • e2)
          = ((-b₁) * a₁ + a₁ * b₁) • e1 + ((-b₁) * a₂ + a₁ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha1 (hli _ _ hcomb).2
  · have hcomb : (-b₂) • a + a₂ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₂) * a₁ + a₂ * b₁ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₂) • (a₁ • e1 + a₂ • e2) + a₂ • (b₁ • e1 + b₂ • e2)
          = ((-b₂) * a₁ + a₂ * b₁) • e1 + ((-b₂) * a₂ + a₂ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha2 (hli _ _ hcomb).2

/-- For `w : S²`, the projected polytope `D = π_w(P)` has `0 ∈ interior D` and positive gauge on
every nonzero vector `u ∈ w⊥`. -/
lemma IrredundantPolytope.gauge_piW_pos (P : IrredundantPolytope) (w : S2) {u : Perp w.1}
    (hu : u ≠ 0) :
    0 < gauge (piW w.1 '' P.carrier) u := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have h0int : (0 : Perp w.1) ∈ interior D := by
    have h0 := P.zero_mem_interior
    have := piW_image_interior_subset w.1 P.carrier ⟨0, h0, map_zero _⟩
    exact this
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
  rcases h0int with ⟨r, hr, hball⟩
  obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
  have hRpos : 0 < max R 1 := by positivity
  have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty := by
    let t : ℝ := 2 * ‖u‖ / r
    have htpos : 0 < t := div_pos (mul_pos two_pos (norm_pos_iff.mpr hu)) hr
    refine ⟨t, htpos, t⁻¹ • u, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      have heq : t⁻¹ * ‖u‖ = r / 2 := by simp only [t]; field_simp [hr.ne', (norm_pos_iff.mpr hu).ne']
      rw [heq]; linarith
    · dsimp only
      rw [smul_inv_smul₀ htpos.ne']
  have hlb : ‖u‖ / max R 1 ≤ gauge D u := by
    apply le_csInf hne
    rintro t ⟨htpos, y, hyD, rfl⟩
    have hyR : ‖y‖ ≤ max R 1 := by
      have := hR hyD
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left R 1)
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    rw [div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left hyR htpos.le
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hu) hRpos) hlb

/-- If `z ∈ frontier (π_w(P))` is a positive multiple `c • u` (`c > 0`), then `gauge (π_w(P)) u = c⁻¹`. -/
lemma IrredundantPolytope.gauge_piW_eq_inv_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {z u : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier)) {c : ℝ} (hc : 0 < c)
    (hzu : z = c • u) :
    gauge (piW w.1 '' P.carrier) u = c⁻¹ := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hzD : z ∈ D := by
    have := hz.1; rwa [hDcomp.isClosed.closure_eq] at this
  have hle : gauge D u ≤ c⁻¹ := by
    apply csInf_le ⟨0, fun t ht => le_of_lt ht.1⟩
    refine ⟨inv_pos.mpr hc, z, hzD, ?_⟩
    dsimp only
    rw [hzu, inv_smul_smul₀ hc.ne']
  have hge : c⁻¹ ≤ gauge D u := by
    by_contra hlt
    push Not at hlt
    have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty :=
      ⟨c⁻¹, inv_pos.mpr hc, z, hzD, by dsimp only; rw [hzu, inv_smul_smul₀ hc.ne']⟩
    obtain ⟨t, ⟨htpos, y, hyD, hty⟩, htc⟩ := exists_lt_of_csInf_lt hne hlt
    have hct1 : c * t < 1 := by
      have := mul_lt_mul_of_pos_left htc hc
      rwa [mul_inv_cancel₀ hc.ne'] at this
    have hz_eq : z = (c * t) • y := by rw [hzu, ← hty, smul_smul]
    have hz_int : z ∈ interior D :=
      hz_eq ▸ convex_smul_mem_interior hDconv h0int hyD (mul_nonneg hc.le htpos.le) hct1
    exact hz.2 hz_int
  exact le_antisymm hle hge

/-- Consequently, if `z ∈ frontier (π_w(P))` lies on ray `c • uVec e1 e2 θ` (`c > 0`), then
`radialShadowProj P.carrier w.1 e1 e2 θ = z`. -/
lemma IrredundantPolytope.radialShadowProj_eq_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier))
    {θ c : ℝ} (hc : 0 < c) (hzu : z = c • uVec e1 e2 θ) :
    radialShadowProj P.carrier w.1 e1 e2 θ = z := by
  simp only [radialShadowProj, P.gauge_piW_eq_inv_of_mem_frontier w hz hc hzu, inv_inv]
  exact hzu.symm

/-- `radialShadowProj` is injective on any open interval of length `≤ 2π`. -/
lemma IrredundantPolytope.radialShadowProj_injOn_of_diam_lt (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) {S : Set ℝ}
    (hS : ∀ α ∈ S, ∀ β ∈ S, |β - α| < 2 * Real.pi) :
    Set.InjOn (radialShadowProj P.carrier w.1 e1 e2) S := by
  intro α hα β hβ heq
  have huα : uVec e1 e2 α ≠ 0 := by
    intro h0; have := polytope_norm_uVec h α; rw [h0, norm_zero] at this; norm_num at this
  have huβ : uVec e1 e2 β ≠ 0 := by
    intro h0; have := polytope_norm_uVec h β; rw [h0, norm_zero] at this; norm_num at this
  have hgα : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 α))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huα)
  have hgβ : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 β))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huβ)
  have hnorm := congrArg norm heq
  simp only [radialShadowProj, norm_smul, Real.norm_of_nonneg hgα.le, Real.norm_of_nonneg hgβ.le,
    polytope_norm_uVec h, mul_one] at hnorm
  have hu_eq : uVec e1 e2 α = uVec e1 e2 β := by
    simp only [radialShadowProj] at heq
    rw [hnorm] at heq
    exact smul_right_injective (Perp w.1) hgβ.ne' heq
  exact uVec_eq_of_abs_sub_lt h (hS α hα β hβ) hu_eq

/-- Exact decomposition `Σ(P, w) = ⋃_{e ∈ E_w} e_{ij}` for `w ∈ P.goodDirs`, given continuity
and image properties of `radialShadowCurve`. -/
lemma IrredundantPolytope.shadowBoundary_eq_biUnion_shadowEdges (P : IrredundantPolytope)
    {w : S2} (hw : w ∈ P.goodDirs) {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (hγ_cont : Continuous (radialShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : radialShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, radialShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (radialShadowCurve P.carrier w.1 e1 e2 θ) =
        radialShadowProj P.carrier w.1 e1 e2 θ) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  let γ := radialShadowCurve P.carrier w.1 e1 e2
  let U : Set R3 := ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2
  apply Subset.antisymm
  · intro x hx
    have hUclosed : IsClosed U := by
      apply (P.shadowEdges w).finite_toSet.isClosed_biUnion
      intro e _
      exact P.compact.isClosed.inter
        ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    have hx_img : x ∈ γ '' Set.Icc 0 (2 * Real.pi) := hγ_img.symm ▸ hx
    rcases hx_img with ⟨θ₀, _, rfl⟩
    -- On `Ioo θ₀ (θ₀ + 1)`, `γ` is injective, so `{θ ∈ Ioo θ₀ (θ₀ + 1) | γ θ ∈ P.vertices}` is finite!
    have hγ_inj : Set.InjOn γ (Set.Ioo θ₀ (θ₀ + 1)) := by
      intro α hα β hβ heq
      have hproj : radialShadowProj P.carrier w.1 e1 e2 α =
          radialShadowProj P.carrier w.1 e1 e2 β := by
        rw [← (hγ_mem α).2, ← (hγ_mem β).2]
        exact congrArg (piW w.1) heq
      apply P.radialShadowProj_injOn_of_diam_lt w h (S := Set.Ioo θ₀ (θ₀ + 1)) _ hα hβ hproj
      intro a ha b hb
      rw [abs_lt]
      have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    let B : Set ℝ := {θ ∈ Set.Ioo θ₀ (θ₀ + 1) | γ θ ∈ P.vertices}
    have hBfin : B.Finite := by
      have himg : (γ '' B).Finite := P.vertices_finite.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.2)
      exact Set.Finite.of_finite_image himg (hγ_inj.mono fun _ hθ => hθ.1)
    -- Pick `δ ∈ (0, 1]` such that `Ioo θ₀ (θ₀ + δ)` is disjoint from `B`
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ θ ∈ Set.Ioo θ₀ (θ₀ + δ), γ θ ∉ P.vertices := by
      by_cases hBne : B.Nonempty
      · let Bf : Finset ℝ := hBfin.toFinset
        have hBfne : Bf.Nonempty := by rcases hBne with ⟨b, hb⟩; exact ⟨b, hBfin.mem_toFinset.mpr hb⟩
        let bMin := Bf.min' hBfne
        have hbMin_mem : bMin ∈ B := hBfin.mem_toFinset.mp (Finset.min'_mem Bf hBfne)
        refine ⟨min 1 (bMin - θ₀), lt_min one_pos (by linarith [hbMin_mem.1.1]),
          min_le_left _ _, fun θ hθ hv => ?_⟩
        have hθB : θ ∈ B := ⟨⟨hθ.1, by linarith [hθ.2, min_le_left 1 (bMin - θ₀)]⟩, hv⟩
        have hle : bMin ≤ θ := Finset.min'_le Bf θ (hBfin.mem_toFinset.mpr hθB)
        linarith [hθ.2, min_le_right 1 (bMin - θ₀)]
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨1, one_pos, le_refl 1, fun θ hθ hv => ?_⟩
        have : θ ∈ B := ⟨hθ, hv⟩
        rw [hBne] at this; exact this
    rcases hδ_ex with ⟨δ, hδpos, _, hnoV⟩
    -- Take the sequence `θ_n = θ₀ + δ / (n + 2) → θ₀`; each `γ θ_n ∈ U`
    let seq : ℕ → ℝ := fun n => θ₀ + δ / ((n : ℝ) + 2)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 θ₀) := by
      have h0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    have hγ_tendsto : Filter.Tendsto (fun n => γ (seq n)) Filter.atTop (𝓝 (γ θ₀)) :=
      (hγ_cont.tendsto θ₀).comp hseq_tendsto
    have hmemU : ∀ n : ℕ, γ (seq n) ∈ U := by
      intro n
      have hθ : seq n ∈ Set.Ioo θ₀ (θ₀ + δ) := by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨by simp [seq]; positivity, ?_⟩
        simp only [seq, add_lt_add_iff_left]
        exact div_lt_self hδpos hn2
      have hsub := P.shadowBoundary_subset_vertices_union_shadowEdges hw (hγ_mem (seq n)).1
      rcases hsub with hv | hopen
      · exact absurd hv (hnoV (seq n) hθ)
      · rcases mem_iUnion₂.mp hopen with ⟨e, he, hze⟩
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
        refine mem_biUnion he ?_
        rw [P.edgeSegment_eq_segment he_edge]
        exact openSegment_subset_segment ℝ _ _ hze
    exact hUclosed.mem_of_tendsto hγ_tendsto (Filter.Eventually.of_forall hmemU)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
    exact P.edgeSegment_subset_shadowBoundary he hxe

end

end Hadwiger3D
