import Solution.Lassak.ReachAndPlanar
import Solution.Endgame

open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-! ### 2D determinant helper on `Perp w` -/

/-- Oriented 2D determinant in `Perp w` with respect to orthonormal pair `(e1, e2)`. -/
def det2 {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ e1 a * inner ℝ e2 b - inner ℝ e2 a * inner ℝ e1 b

lemma det2_antisymm {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 b a = -det2 e1 e2 a b := by
  unfold det2; ring

lemma det2_self {w : R3} (e1 e2 a : Perp w) : det2 e1 e2 a a = 0 := by
  unfold det2; ring

lemma det2_add_left {w : R3} (e1 e2 a₁ a₂ b : Perp w) :
    det2 e1 e2 (a₁ + a₂) b = det2 e1 e2 a₁ b + det2 e1 e2 a₂ b := by
  unfold det2; simp only [inner_add_right]; ring

lemma det2_add_right {w : R3} (e1 e2 a b₁ b₂ : Perp w) :
    det2 e1 e2 a (b₁ + b₂) = det2 e1 e2 a b₁ + det2 e1 e2 a b₂ := by
  unfold det2; simp only [inner_add_right]; ring

lemma det2_smul_left {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 (c • a) b = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

lemma det2_smul_right {w : R3} (e1 e2 : Perp w) (c : ℝ) (a b : Perp w) :
    det2 e1 e2 a (c • b) = c * det2 e1 e2 a b := by
  unfold det2; simp only [real_inner_smul_right]; ring

lemma det2_neg_left {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 (-a) b = -det2 e1 e2 a b := by
  unfold det2; simp only [inner_neg_right]; ring

lemma det2_neg_right {w : R3} (e1 e2 a b : Perp w) : det2 e1 e2 a (-b) = -det2 e1 e2 a b := by
  unfold det2; simp only [inner_neg_right]; ring

lemma det2_uVec {w : R3} {e1 e2 : Perp w} (horth : IsOrthonormalPair e1 e2) (θ₁ θ₂ : ℝ) :
    det2 e1 e2 (uVec e1 e2 θ₁) (uVec e1 e2 θ₂) = Real.sin (θ₂ - θ₁) := by
  unfold det2 uVec
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    horth.1, horth.2.1, horth.2.2]
  rw [Real.sin_sub]
  ring

lemma det2_radialShadowProj {K : Set R3} (_hK : IsConvexBody K) (_h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ₁ θ₂ : ℝ) :
    det2 e1 e2 (radialShadowProj K w.1 e1 e2 θ₁) (radialShadowProj K w.1 e1 e2 θ₂) =
      (gauge (piW w.1 '' K) (uVec e1 e2 θ₁))⁻¹ * (gauge (piW w.1 '' K) (uVec e1 e2 θ₂))⁻¹ *
        Real.sin (θ₂ - θ₁) := by
  unfold radialShadowProj
  rw [det2_smul_left, det2_smul_right, det2_uVec horth]
  ring

lemma gauge_piW_uVec_pos {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    0 < gauge (piW w.1 '' K) (uVec e1 e2 θ) := by
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hu_ne : uVec e1 e2 θ ≠ 0 := fun h => by
    have := SegmentFreeAux.norm_uVec horth θ; rw [h, norm_zero] at this; norm_num at this
  exact SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hu_ne

lemma det2_proj_pos_of_lt {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ < θ₂) (h2 : θ₂ < θ₁ + Real.pi) :
    0 < det2 e1 e2 (radialShadowProj K w.1 e1 e2 θ₁) (radialShadowProj K w.1 e1 e2 θ₂) := by
  rw [det2_radialShadowProj hK h0 horth]
  have hg1 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth θ₁)
  have hg2 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth θ₂)
  have hsin : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Expansion in `Perp w` along two basis vectors `(p₁, p₂)` with `det2 e1 e2 p₁ p₂ ≠ 0`. -/
lemma perp_cramer_decomp {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {p₁ p₂ : Perp w.1} (hΔ : det2 e1 e2 p₁ p₂ ≠ 0) (p : Perp w.1) :
    p = (det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂) • p₁ +
        (det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂) • p₂ := by
  -- Check inner products with both `e1` and `e2` (an orthonormal basis of the 2D space `Perp w`)
  have hfin : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := by
      have hw_ne : w.1 ≠ 0 := fun h => by
        have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
      exact finrank_span_singleton hw_ne
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
      Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
    omega
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  have hli : LinearIndependent ℝ ![e1, e2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (inner ℝ e1) hg
    have h2 := congrArg (inner ℝ e2) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
    intro i
    match i with
    | 0 => linarith
    | 1 => linarith
  have hspan_top : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
  have heq_of_inners : ∀ a b : Perp w.1,
      inner ℝ e1 a = inner ℝ e1 b → inner ℝ e2 a = inner ℝ e2 b → a = b := by
    intro a b h1 h2
    apply sub_eq_zero.mp
    have hmem : a - b ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan_top ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 : c 0 = 0 := by
      have h := congrArg (inner ℝ e1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.1, horth.2.2] at h
      linarith
    have hc2 : c 1 = 0 := by
      have h := congrArg (inner ℝ e2) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.2.1, horth21] at h
      linarith
    rw [← hc, Fin.sum_univ_two, hc1, hc2]; simp
  apply heq_of_inners
  · simp only [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    unfold det2; ring
  · simp only [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    unfold det2; ring

/-! ### Lemma 5: Three-Point Supporting Plane of `K_γ = conv(Σ(K, w))` -/

/-- Lemma 5: If `0 ∈ interior (convexHull ℝ (shadowBoundary K w))`, there exists
`n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w))` with `⟨n₀, w⟩ > 0` and three parameters
`t₁ < t₂ < t₃ < t₁ + π` such that `⟨n₀, γ t₁⟩ = 1`, `⟨n₀, γ t₂⟩ = -1`, `⟨n₀, γ t₃⟩ = 1`. -/
theorem three_point_supporting_plane_Kgamma
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (h0Kγ : (0 : R3) ∈ interior (convexHull ℝ (shadowBoundary K w.1))) :
    ∃ n₀ : R3, n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w.1)) ∧
      0 < inner ℝ n₀ w.1 ∧
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + Real.pi ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₁) = 1 ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₂) = -1 ∧
        inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 t₃) = 1 := by
  let S : Set R3 := shadowBoundary K w.1
  let Kγ : Set R3 := convexHull ℝ S
  let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  have hS_comp : IsCompact S := by
    dsimp only [S]; rw [← hspec.2.1]; exact isCompact_Icc.image hspec.1
  have hKγ_comp : IsCompact Kγ := isCompact_convexHull_of_isCompact hS_comp
  have hKγ_body : IsConvexBody Kγ := ⟨hKγ_comp, convex_convexHull ℝ S, ⟨0, h0Kγ⟩⟩
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  -- Take `z_max • w.1 ∈ frontier Kγ` and supporting functional `n₀ ∈ activeFace Kγ (z_max • w.1)`
  have hg_pos : 0 < gauge Kγ w.1 := by
    obtain ⟨R, hR⟩ := hKγ_comp.isBounded.subset_closedBall (0 : R3)
    have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have habs : Absorbent ℝ Kγ := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0Kγ)
    have hlb : ‖w.1‖ / max R 1 ≤ gauge Kγ w.1 :=
      le_gauge_of_subset_closedBall habs hR1.le
        (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [hw1] at hlb
    exact lt_of_lt_of_le (div_pos one_pos hR1) hlb
  let ztop : R3 := (gauge Kγ w.1)⁻¹ • w.1
  have hztop_fr : ztop ∈ frontier Kγ := by
    rw [convexBody_frontier_eq hKγ_body, Set.mem_sdiff, mem_iff_gauge_le_one hKγ_body h0Kγ,
        mem_interior_iff_gauge_lt_one hKγ_body h0Kγ]
    have hgz : gauge Kγ ztop = 1 := by
      dsimp only [ztop]
      rw [convexBody_gauge_smul_of_nonneg Kγ (inv_nonneg.mpr hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne']
    exact ⟨hgz.le, not_lt.mpr hgz.ge⟩
  obtain ⟨n₀, hn₀_face⟩ := activeFace_nonempty hKγ_body h0Kγ hztop_fr
  have hn₀_pol : n₀ ∈ polarBody Kγ := hn₀_face.1
  have hn₀_top : inner ℝ n₀ ztop = 1 := hn₀_face.2
  have hn₀_w_pos : 0 < inner ℝ n₀ w.1 := by
    dsimp only [ztop] at hn₀_top
    rw [real_inner_smul_right] at hn₀_top
    have : inner ℝ n₀ w.1 = gauge Kγ w.1 := by
      have h1 := congrArg (fun x => gauge Kγ w.1 * x) hn₀_top
      rw [← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul, mul_one] at h1
      exact h1
    linarith
  -- Express `ztop ∈ Kγ = conv(S)` as positive combination of points in `E_+ = {x ∈ S | ⟨n₀, x⟩ = 1}`
  have hztop_mem : ztop ∈ Kγ := (convexBody_frontier_eq hKγ_body ▸ hztop_fr).1
  obtain ⟨t_fin, wt, ht_ne, ht_S, hwt_pos, hwt_sum, hwt_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull hztop_mem
  have ht_eq1 : ∀ x ∈ t_fin, inner ℝ n₀ x = 1 := by
    intro x hx
    have hle_all : ∀ y ∈ t_fin, inner ℝ n₀ y ≤ 1 := fun y hy =>
      hn₀_pol y (subset_convexHull ℝ S (ht_S y hy))
    by_contra hne
    have hlt : inner ℝ n₀ x < 1 := lt_of_le_of_ne (hle_all x hx) hne
    have hsum_lt : ∑ y ∈ t_fin, wt y * inner ℝ n₀ y < ∑ y ∈ t_fin, wt y * 1 := by
      apply Finset.sum_lt_sum
      · intro y hy; exact mul_le_mul_of_nonneg_left (hle_all y hy) (hwt_pos y hy).le
      · exact ⟨x, hx, mul_lt_mul_of_pos_left hlt (hwt_pos x hx)⟩
    have hsum_eq : ∑ y ∈ t_fin, wt y * inner ℝ n₀ y = 1 := by
      have h1 := congrArg (inner ℝ n₀) hwt_combo
      rw [inner_sum] at h1
      simp only [real_inner_smul_right] at h1
      rw [h1, hn₀_top]
    simp only [mul_one, hwt_sum] at hsum_lt
    linarith
  -- Project to `Perp w`: `0 ∈ convexHull ℝ (piW w '' E_+)`
  let Eplus : Set R3 := {x ∈ S | inner ℝ n₀ x = 1}
  have h0_mem_proj : (0 : Perp w.1) ∈ convexHull ℝ (piW w.1 '' Eplus) := by
    have hsum0 : ∑ x ∈ t_fin, wt x • piW w.1 x = 0 := by
      have h1 := congrArg (piW w.1) hwt_combo
      rw [map_sum] at h1
      simp only [map_smul, ztop, SegmentFreeAux.piW_self, smul_zero] at h1
      exact h1
    rw [← hsum0, ← Finset.centerMass_eq_of_sum_1 t_fin (piW w.1) hwt_sum]
    exact (convex_convexHull ℝ _).centerMass_mem (fun x hx => (hwt_pos x hx).le)
      (by rw [hwt_sum]; exact zero_lt_one)
      (fun x hx => subset_convexHull ℝ _ ⟨x, ⟨ht_S x hx, ht_eq1 x hx⟩, rfl⟩)
  -- Apply Carathéodory in `Perp w` (dimension 2) to get an affinely independent `s` with `s.card ≤ 3`
  rw [convexHull_eq_union] at h0_mem_proj
  simp only [Set.mem_iUnion, exists_prop] at h0_mem_proj
  obtain ⟨s, hs_sub, hs_ind, h0_s⟩ := h0_mem_proj
  have hfin2 : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have hR3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 := finrank_span_singleton hw_ne
    change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
      Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 at h1
    omega
  have hs_card : s.card ≤ 3 := by
    have hle := hs_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at hle
    exact le_trans hle (Nat.add_le_add_right ((Submodule.finrank_le _).trans hfin2.le) 1)
  obtain ⟨s', α, hs'_ne, hs'_sub_s, hα_pos, hα_sum, hα_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull h0_s
  have hs'_sub_fin : s' ⊆ s := fun p hp => hs'_sub_s p hp
  have hs'_card_le3 : s'.card ≤ 3 := (Finset.card_le_card hs'_sub_fin).trans hs_card
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  -- Every `p ∈ s'` lifts to a unique point in `E_+`, and `p ∈ frontier D` (so `p ≠ 0`, `gauge D p = 1`)
  have hs'_lift : ∀ p ∈ s', ∃ x ∈ Eplus, piW w.1 x = p := fun p hp => hs_sub (hs'_sub_fin hp)
  have hs'_fr : ∀ p ∈ s', p ∈ frontier (piW w.1 '' K) := fun p hp => by
    obtain ⟨x, hxE, hpx⟩ := hs'_lift p hp
    exact hpx ▸ hxE.1.2
  have hs'_ne0 : ∀ p ∈ s', p ≠ 0 := fun p hp h0p => (hs'_fr p hp).2 (h0p ▸ h0D)
  -- Rule out `s'.card = 1` and `s'.card = 2`!
  have hs'_card_eq3 : s'.card = 3 := by
    have hge1 : 1 ≤ s'.card := Finset.Nonempty.card_pos hs'_ne
    by_contra hne3
    have hle2 : s'.card ≤ 2 := by omega
    rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
    · have heq1 : s'.card = 1 := by omega
      obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp heq1
      rw [hp₁, Finset.sum_singleton] at hα_sum hα_combo
      rw [hα_sum, one_smul] at hα_combo
      exact hs'_ne0 p₁ (hp₁ ▸ Finset.mem_singleton_self p₁) hα_combo
    · obtain ⟨p₁, p₂, hpne, hp12⟩ := Finset.card_eq_two.mp heq2
      have hp₁ : p₁ ∈ s' := hp12 ▸ Finset.mem_insert_self p₁ {p₂}
      have hp₂ : p₂ ∈ s' := hp12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      rw [hp12, Finset.sum_pair hpne] at hα_combo
      have hα1 : 0 < α p₁ := hα_pos p₁ hp₁
      have hα2 : 0 < α p₂ := hα_pos p₂ hp₂
      have hp2_eq : p₂ = (-(α p₁ / α p₂)) • p₁ := by
        have h1 : α p₂ • p₂ = -(α p₁ • p₁) := eq_neg_of_add_eq_zero_right hα_combo
        have h2 := congrArg (fun z : Perp w.1 => (α p₂)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hα2.ne', one_smul, smul_neg, smul_smul] at h2
        exact h2.trans (by rw [neg_smul, div_eq_inv_mul])
      have hg1 : gauge (piW w.1 '' K) p₁ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₁).mp (hs'_fr p₁ hp₁)
      have hg2 : gauge (piW w.1 '' K) p₂ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₂).mp (hs'_fr p₂ hp₂)
      have hratio : α p₁ / α p₂ = 1 := by
        have h := hg2
        rw [hp2_eq, neg_smul, gauge_neg_of_symm (piW_symm hsymm w.1),
            gauge_smul_of_nonneg (div_nonneg hα1.le hα2.le), hg1, smul_eq_mul, mul_one] at h
        exact h
      rw [hratio, neg_one_smul] at hp2_eq
      obtain ⟨x₁, hx₁E, hpx₁⟩ := hs'_lift p₁ hp₁
      obtain ⟨x₂, hx₂E, hpx₂⟩ := hs'_lift p₂ hp₂
      have hx₁K : x₁ ∈ K := (convexBody_frontier_eq hK ▸ hx₁E.1.1).1
      have hx₂K : x₂ ∈ K := (convexBody_frontier_eq hK ▸ hx₂E.1.1).1
      have huniq := shadowBoundary_fiber_unique hK hw (hs'_fr p₂ hp₂)
      have hx2_neg : x₂ = -x₁ := huniq.unique ⟨hx₂K, hpx₂⟩
        ⟨(hsymm x₁).mp hx₁K, by rw [map_neg, hpx₁, hp2_eq]⟩
      have h1 := hx₁E.2
      have h2 := hx₂E.2
      rw [hx2_neg, inner_neg_right, h1] at h2
      norm_num at h2
  -- Extract the 3 distinct elements `p₁, p₂, p₃ ∈ s'`
  obtain ⟨p₁, p₂, p₃, h12ne, h13ne, h23ne, hs'3⟩ := Finset.card_eq_three.mp hs'_card_eq3
  have hp₁ : p₁ ∈ s' := hs'3 ▸ by simp
  have hp₂ : p₂ ∈ s' := hs'3 ▸ by simp
  have hp₃ : p₃ ∈ s' := hs'3 ▸ by simp
  have hcomb3 : α p₁ • p₁ + α p₂ • p₂ + α p₃ • p₃ = 0 := by
    rw [hs'3, Finset.sum_insert (by simp [h12ne, h13ne]), Finset.sum_pair h23ne] at hα_combo
    simpa [add_assoc] using hα_combo
  have hα1 : 0 < α p₁ := hα_pos p₁ hp₁
  have hα2 : 0 < α p₂ := hα_pos p₂ hp₂
  have hα3 : 0 < α p₃ := hα_pos p₃ hp₃
  -- Lift `p₁, p₂, p₃` to `v₁, v₂, v₃ ∈ E_+` and then to angles `θ₁, θ₂, θ₃` via `γ`
  obtain ⟨v₁, hv₁E, hpv₁⟩ := hs'_lift p₁ hp₁
  obtain ⟨v₂, hv₂E, hpv₂⟩ := hs'_lift p₂ hp₂
  obtain ⟨v₃, hv₃E, hpv₃⟩ := hs'_lift p₃ hp₃
  have hget_angle : ∀ v ∈ S, ∃ θ : ℝ, γ θ = v := fun v hv => by
    dsimp only [S] at hv
    rw [← hspec.2.1] at hv; obtain ⟨θ, _, hθ⟩ := hv; exact ⟨θ, hθ⟩
  obtain ⟨θ₁, hθ₁⟩ := hget_angle v₁ hv₁E.1
  obtain ⟨θ₂, hθ₂⟩ := hget_angle v₂ hv₂E.1
  obtain ⟨θ₃, hθ₃⟩ := hget_angle v₃ hv₃E.1
  have hp_eq_proj : ∀ (θ : ℝ) (v : R3) (p : Perp w.1), γ θ = v → piW w.1 v = p →
      radialShadowProj K w.1 e1 e2 θ = p := fun θ v p h1 h2 => by
    rw [← h2, ← h1]; exact (hspec.2.2.1 θ).2.symm
  have hproj1 : radialShadowProj K w.1 e1 e2 θ₁ = p₁ := hp_eq_proj θ₁ v₁ p₁ hθ₁ hpv₁
  have hproj2 : radialShadowProj K w.1 e1 e2 θ₂ = p₂ := hp_eq_proj θ₂ v₂ p₂ hθ₂ hpv₂
  have hproj3 : radialShadowProj K w.1 e1 e2 θ₃ = p₃ := hp_eq_proj θ₃ v₃ p₃ hθ₃ hpv₃
  -- Helper: shift any `θ` by `k * π` into `[θ₁, θ₁ + π)`, giving signed representative `σ ∈ {1, -1}`
  have hshift_half : ∀ θ : ℝ, ∃ (s : ℝ) (σ : ℝ),
      θ₁ ≤ s ∧ s < θ₁ + Real.pi ∧ (σ = 1 ∨ σ = -1) ∧
      γ s = σ • γ θ ∧ radialShadowProj K w.1 e1 e2 s = σ • radialShadowProj K w.1 e1 e2 θ := by
    intro θ
    let k : ℤ := ⌊(θ - θ₁) / Real.pi⌋
    let s : ℝ := θ - (k : ℝ) * Real.pi
    have hs_lo : θ₁ ≤ s := by
      dsimp only [s, k]; have := Int.floor_le ((θ - θ₁) / Real.pi)
      rw [le_div_iff₀ Real.pi_pos] at this; linarith
    have hs_hi : s < θ₁ + Real.pi := by
      dsimp only [s, k]; have := Int.lt_floor_add_one ((θ - θ₁) / Real.pi)
      rw [div_lt_iff₀ Real.pi_pos] at this; linarith
    have hstep : ∀ m : ℤ, ∀ a : ℝ,
        γ (a + (m : ℝ) * Real.pi) = ((-1 : ℝ) ^ m) • γ a := by
      intro m a
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have h1 : a + ((n : ℤ) + 1 : ℤ) * Real.pi = (a + ((n : ℤ) : ℝ) * Real.pi) + Real.pi := by push_cast; ring
        rw [h1, hγ_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        rw [mul_comm, mul_smul, neg_one_smul]
      | pred n ih =>
        have h1 : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = a + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
          push_cast; ring
        have h2 := congrArg Neg.neg (hγ_pi (a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi))
        rw [h1, ih, neg_neg] at h2
        rw [← h2, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hinv : (-1 : ℝ)⁻¹ = -1 := by norm_num
        rw [hinv, mul_comm, mul_smul, neg_one_smul]
    let σ : ℝ := (-1 : ℝ) ^ (-k)
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      rcases Int.even_or_odd (-k) with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; dsimp only [σ]; rw [hm, ← two_mul, zpow_mul]; norm_num
      · right; dsimp only [σ]; rw [hm, zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
    have hγs : γ s = σ • γ θ := by
      have h1 : s = θ + ((-k : ℤ) : ℝ) * Real.pi := by dsimp only [s]; push_cast; ring
      rw [h1]; exact hstep (-k) θ
    have hps : radialShadowProj K w.1 e1 e2 s = σ • radialShadowProj K w.1 e1 e2 θ := by
      rw [← (hspec.2.2.1 s).2]
      change piW w.1 (γ s) = σ • radialShadowProj K w.1 e1 e2 θ
      rw [hγs, map_smul]
      exact congrArg (σ • ·) (hspec.2.2.1 θ).2
    exact ⟨s, σ, hs_lo, hs_hi, hσ_pm, hγs, hps⟩
  obtain ⟨s₂, σ₂, hs₂_lo, hs₂_hi, hσ₂_pm, hγs₂, hps₂⟩ := hshift_half θ₂
  obtain ⟨s₃, σ₃, hs₃_lo, hs₃_hi, hσ₃_pm, hγs₃, hps₃⟩ := hshift_half θ₃
  -- No two of `{p₁, p₂, p₃}` can be proportional (else the 3rd is also on the same line, impossible!)
  have hno_prop : ∀ a b : Perp w.1, a ∈ s' → b ∈ s' → a ≠ b →
      ∀ c : ℝ, a ≠ c • b := by
    intro a b ha hb hab c hcab
    have hga : gauge (piW w.1 '' K) a = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D a).mp (hs'_fr a ha)
    have hgb : gauge (piW w.1 '' K) b = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D b).mp (hs'_fr b hb)
    have habs_c : |c| = 1 := by
      rcases le_or_gt 0 c with hc | hc
      · rw [abs_of_nonneg hc]
        have h := hga; rw [hcab, gauge_smul_of_nonneg hc, hgb, smul_eq_mul, mul_one] at h; exact h
      · rw [abs_of_neg hc]
        have h := hga
        have h1 : c • b = (-c) • (-b) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hcab, h1, gauge_smul_of_nonneg (by linarith), gauge_neg_of_symm (piW_symm hsymm w.1),
          hgb, smul_eq_mul, mul_one] at h
        exact h
    rcases eq_or_eq_neg_of_abs_eq habs_c with rfl | rfl
    · rw [one_smul] at hcab; exact hab hcab
    · rw [neg_one_smul] at hcab
      obtain ⟨xa, hxaE, hpxa⟩ := hs'_lift a ha
      obtain ⟨xb, hxbE, hpxb⟩ := hs'_lift b hb
      have huniq := shadowBoundary_fiber_unique hK hw (hs'_fr a ha)
      have hxaK : xa ∈ K := (convexBody_frontier_eq hK ▸ hxaE.1.1).1
      have hxbK : xb ∈ K := (convexBody_frontier_eq hK ▸ hxbE.1.1).1
      have hnegx : xa = -xb := huniq.unique ⟨hxaK, hpxa⟩
        ⟨(hsymm xb).mp hxbK, by rw [map_neg, hpxb, ← hcab]⟩
      have h1 := hxaE.2; have h2 := hxbE.2
      rw [hnegx, inner_neg_right, h2] at h1; norm_num at h1
  -- Therefore `θ₁ < s₂`, `θ₁ < s₃`, and `s₂ ≠ s₃`!
  have hs₂_gt : θ₁ < s₂ := lt_of_le_of_ne hs₂_lo fun heq => by
    rw [← heq, hproj1, hproj2] at hps₂
    exact hno_prop p₁ p₂ hp₁ hp₂ h12ne σ₂ hps₂
  have hs₃_gt : θ₁ < s₃ := lt_of_le_of_ne hs₃_lo fun heq => by
    rw [← heq, hproj1, hproj3] at hps₃
    exact hno_prop p₁ p₃ hp₁ hp₃ h13ne σ₃ hps₃
  have hs₂₃_ne : s₂ ≠ s₃ := fun heq => by
    have h1 := hps₂
    rw [heq, hps₃, hproj2, hproj3] at h1
    have hσ₂_inv : σ₂ * σ₂ = 1 := by rcases hσ₂_pm with rfl | rfl <;> norm_num
    have h2 : p₂ = (σ₂ * σ₃) • p₃ := by
      have := congrArg (fun z : Perp w.1 => σ₂ • z) h1
      rw [smul_smul, smul_smul, hσ₂_inv, one_smul] at this
      exact this.symm
    exact hno_prop p₂ p₃ hp₂ hp₃ h23ne (σ₂ * σ₃) h2
  -- Rewrite `hcomb3` in terms of `q₁ = proj θ₁`, `q₂ = proj s₂`, `q₃ = proj s₃`
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂_pm with rfl | rfl <;> norm_num
  have hσ₃_sq : σ₃ * σ₃ = 1 := by rcases hσ₃_pm with rfl | rfl <;> norm_num
  have hp2_q2 : p₂ = σ₂ • radialShadowProj K w.1 e1 e2 s₂ := by
    rw [hps₂, hproj2, smul_smul, hσ₂_sq, one_smul]
  have hp3_q3 : p₃ = σ₃ • radialShadowProj K w.1 e1 e2 s₃ := by
    rw [hps₃, hproj3, smul_smul, hσ₃_sq, one_smul]
  -- Order `s₂, s₃` by `lt_or_gt_of_ne hs₂₃_ne` and read off `σ = -1, +1` from `det2`!
  have hfinish : ∀ (sa sb σa σb : ℝ) (αa αb : ℝ),
      θ₁ < sa → sa < sb → sb < θ₁ + Real.pi →
      (σa = 1 ∨ σa = -1) → (σb = 1 ∨ σb = -1) →
      0 < αa → 0 < αb →
      inner ℝ n₀ (γ sa) = σa → inner ℝ n₀ (γ sb) = σb →
      α p₁ • radialShadowProj K w.1 e1 e2 θ₁ +
        (αa * σa) • radialShadowProj K w.1 e1 e2 sa +
        (αb * σb) • radialShadowProj K w.1 e1 e2 sb = 0 →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + Real.pi ∧
        inner ℝ n₀ (γ t₁) = 1 ∧ inner ℝ n₀ (γ t₂) = -1 ∧ inner ℝ n₀ (γ t₃) = 1 := by
    intro sa sb σa σb αa αb h1a hab hb1 hσa hσb hαa hαb hna hnb hlin
    let q1 := radialShadowProj K w.1 e1 e2 θ₁
    let qa := radialShadowProj K w.1 e1 e2 sa
    let qb := radialShadowProj K w.1 e1 e2 sb
    have hd1a : 0 < det2 e1 e2 q1 qa := det2_proj_pos_of_lt hK h0 horth h1a (hab.trans hb1)
    have hd1b : 0 < det2 e1 e2 q1 qb := det2_proj_pos_of_lt hK h0 horth (h1a.trans hab) hb1
    have hdab : 0 < det2 e1 e2 qa qb := det2_proj_pos_of_lt hK h0 horth hab (by linarith)
    have hdet0 : ∀ q : Perp w.1, det2 e1 e2 q 0 = 0 := fun q => by simp [det2]
    -- Apply `det2 qa ·` to `hlin`:
    have heq_a : α p₁ * det2 e1 e2 qa q1 + (αb * σb) * det2 e1 e2 qa qb = 0 := by
      have h := congrArg (det2 e1 e2 qa) hlin
      rw [det2_add_right, det2_add_right, det2_smul_right, det2_smul_right, det2_smul_right,
        det2_self, mul_zero, add_zero, hdet0] at h
      exact h
    rw [det2_antisymm e1 e2 q1 qa] at heq_a
    have hσb_eq : σb = 1 := by
      rcases hσb with rfl | rfl
      · rfl
      · linarith [mul_pos hα1 hd1a, mul_pos hαb hdab]
    -- Apply `det2 q1 ·` to `hlin`:
    have heq_1 : (αa * σa) * det2 e1 e2 q1 qa + (αb * σb) * det2 e1 e2 q1 qb = 0 := by
      have h := congrArg (det2 e1 e2 q1) hlin
      rw [det2_add_right, det2_add_right, det2_smul_right, det2_smul_right, det2_smul_right,
        det2_self, mul_zero, zero_add, hdet0] at h
      exact h
    have hσa_eq : σa = -1 := by
      rcases hσa with rfl | rfl
      · rw [hσb_eq] at heq_1
        linarith [mul_pos hαa hd1a, mul_pos hαb hd1b]
      · rfl
    refine ⟨θ₁, sa, sb, h1a, hab, hb1, ?_, ?_, ?_⟩
    · rw [hθ₁]; exact hv₁E.2
    · rw [hna, hσa_eq]
    · rw [hnb, hσb_eq]
  refine ⟨n₀, hn₀_pol, hn₀_w_pos, ?_⟩
  have hn_s2 : inner ℝ n₀ (γ s₂) = σ₂ := by
    rw [hγs₂, real_inner_smul_right, hθ₂, hv₂E.2, mul_one]
  have hn_s3 : inner ℝ n₀ (γ s₃) = σ₃ := by
    rw [hγs₃, real_inner_smul_right, hθ₃, hv₃E.2, mul_one]
  rcases lt_or_gt_of_ne hs₂₃_ne with h23 | h32
  · apply hfinish s₂ s₃ σ₂ σ₃ (α p₂) (α p₃) hs₂_gt h23 hs₃_hi hσ₂_pm hσ₃_pm hα2 hα3 hn_s2 hn_s3
    rw [hproj1, ← smul_smul, ← hp2_q2, ← smul_smul, ← hp3_q3]; exact hcomb3
  · apply hfinish s₃ s₂ σ₃ σ₂ (α p₃) (α p₂) hs₃_gt h32 hs₂_hi hσ₃_pm hσ₂_pm hα3 hα2 hn_s3 hn_s2
    rw [hproj1, ← smul_smul, ← hp3_q3, ← smul_smul, ← hp2_q2]
    calc α p₁ • p₁ + α p₃ • p₃ + α p₂ • p₂ = α p₁ • p₁ + α p₂ • p₂ + α p₃ • p₃ := by abel
      _ = 0 := hcomb3

/-! ### Lemma 7: Horizontal Rigidity Lemma -/

/-- Lemma 7: If `n₀ ∈ polarBody (conv(Σ(K, w)))` satisfies `⟨n₀, w⟩ > 0`, `⟨n₀, γ s₁⟩ = 1`,
`⟨n₀, γ s₂⟩ = -1` with `s₁ < s₂ < s₁ + π`, and some compact subarc `[a, b] ⊂ (s₂, s₁ + π)` is
unilluminable in `K`, then `n₀ ∈ polarBody K`. -/
theorem horizontal_rigidity_lemma
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {n₀ : R3} (hn₀_pol : n₀ ∈ polarBody (convexHull ℝ (shadowBoundary K w.1)))
    (hn₀_w : 0 < inner ℝ n₀ w.1)
    {s₁ s₂ a b : ℝ} (hs12 : s₁ < s₂) (hs2a : s₂ < a) (hab : a ≤ b) (hb1 : b < s₁ + Real.pi)
    (hc1 : inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 s₁) = 1)
    (hc2 : inner ℝ n₀ (radialShadowCurve K w.1 e1 e2 s₂) = -1)
    (hunillum : ¬ ArcIllum K (radialShadowCurve K w.1 e1 e2) a b) :
    n₀ ∈ polarBody K := by
  let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
  let D : Set (Perp w.1) := piW w.1 '' K
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_K : ∀ θ, γ θ ∈ K := fun θ => (convexBody_frontier_eq hK ▸ hγ_fr θ).1
  have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
  have hD_comp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ D := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  let c₁ : R3 := γ s₁
  let c₂ : R3 := γ s₂
  let p₁ : Perp w.1 := radialShadowProj K w.1 e1 e2 s₁
  let p₂ : Perp w.1 := radialShadowProj K w.1 e1 e2 s₂
  have hpc₁ : piW w.1 c₁ = p₁ := (hspec.2.2.1 s₁).2
  have hpc₂ : piW w.1 c₂ = p₂ := (hspec.2.2.1 s₂).2
  have hΔ_pos : 0 < det2 e1 e2 p₁ p₂ :=
    det2_proj_pos_of_lt hK h0 horth hs12 (hs2a.trans (lt_of_le_of_lt hab hb1))
  -- Coordinates `(fx p, fy p)` in `Perp w` mapping `p₁ ↦ (-1, -1)` and `p₂ ↦ (+1, -1)`
  let αf : Perp w.1 → ℝ := fun p => det2 e1 e2 p p₂ / det2 e1 e2 p₁ p₂
  let βf : Perp w.1 → ℝ := fun p => det2 e1 e2 p₁ p / det2 e1 e2 p₁ p₂
  let fx : Perp w.1 → ℝ := fun p => βf p - αf p
  let fy : Perp w.1 → ℝ := fun p => -(αf p + βf p)
  -- Basis `(ex, ey, ez)` of `R3` dual to `(fx ∘ piW, fy ∘ piW, inner n₀)`
  let ez : R3 := (inner ℝ n₀ w.1)⁻¹ • w.1
  let ex : R3 := (1 / 2 : ℝ) • (c₂ - c₁) + ez
  let ey : R3 := (-(1 / 2 : ℝ)) • (c₁ + c₂)
  have hpiW_ez : piW w.1 ez = 0 := by dsimp only [ez]; rw [map_smul, SegmentFreeAux.piW_self, smul_zero]
  have hpiW_ex : piW w.1 ex = (1 / 2 : ℝ) • (p₂ - p₁) := by
    dsimp only [ex]; rw [map_add, map_smul, map_sub, hpc₁, hpc₂, hpiW_ez, add_zero]
  have hpiW_ey : piW w.1 ey = (-(1 / 2 : ℝ)) • (p₁ + p₂) := by
    dsimp only [ey]; rw [map_smul, map_add, hpc₁, hpc₂]
  have hn_ez : inner ℝ n₀ ez = 1 := by
    dsimp only [ez]; rw [real_inner_smul_right, inv_mul_cancel₀ hn₀_w.ne']
  have hn_ex : inner ℝ n₀ ex = 0 := by
    dsimp only [ex]; rw [inner_add_right, real_inner_smul_right, inner_sub_right, hc1, hc2, hn_ez]; ring
  have hn_ey : inner ℝ n₀ ey = 0 := by
    dsimp only [ey]; rw [real_inner_smul_right, inner_add_right, hc1, hc2]; ring
  -- Exact decomposition: EVERY `v ∈ R3` equals `fx(π v) • ex + fy(π v) • ey + ⟨n₀, v⟩ • ez`!
  have hdecomp_R3 : ∀ v : R3,
      v = fx (piW w.1 v) • ex + fy (piW w.1 v) • ey + inner ℝ n₀ v • ez := by
    intro v
    let rhs : R3 := fx (piW w.1 v) • ex + fy (piW w.1 v) • ey + inner ℝ n₀ v • ez
    have hsame_pi : piW w.1 v = piW w.1 rhs := by
      dsimp only [rhs]
      rw [map_add, map_add, map_smul, hpiW_ex, map_smul, hpiW_ey, map_smul, hpiW_ez, smul_zero, add_zero]
      have h1 : fx (piW w.1 v) • ((1 / 2 : ℝ) • (p₂ - p₁)) +
          fy (piW w.1 v) • ((-(1 / 2 : ℝ)) • (p₁ + p₂)) =
          αf (piW w.1 v) • p₁ + βf (piW w.1 v) • p₂ := by
        dsimp only [fx, fy]
        module
      rw [h1]
      exact perp_cramer_decomp horth hΔ_pos.ne' (piW w.1 v)
    obtain ⟨t, ht⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w v rhs).mp hsame_pi
    have hsame_n : inner ℝ n₀ (v - rhs) = 0 := by
      rw [inner_sub_right]
      dsimp only [rhs]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, hn_ex,
        real_inner_smul_right, hn_ey, real_inner_smul_right, hn_ez]
      ring
    rw [ht, real_inner_smul_right] at hsame_n
    have ht0 : t = 0 := (mul_eq_zero.mp hsame_n).resolve_right hn₀_w.ne'
    rw [ht0, zero_smul] at ht
    exact sub_eq_zero.mp ht
  -- Properties of `(αf, βf, fx, fy)` on `[a, b] ⊂ (s₂, s₁ + π)`
  have hα_neg : ∀ θ ∈ Set.Icc a b, αf (piW w.1 (γ θ)) < 0 := by
    intro θ hθ
    rw [(hspec.2.2.1 θ).2]
    dsimp only [αf]
    rw [det2_antisymm e1 e2 p₂]
    have hpos : 0 < det2 e1 e2 p₂ (radialShadowProj K w.1 e1 e2 θ) :=
      det2_proj_pos_of_lt hK h0 horth (hs2a.trans_le hθ.1) (by linarith [hθ.2, hb1, hs12])
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hΔ_pos
  have hβ_pos : ∀ θ ∈ Set.Icc a b, 0 < βf (piW w.1 (γ θ)) := by
    intro θ hθ
    rw [(hspec.2.2.1 θ).2]
    dsimp only [βf]
    have hpos : 0 < det2 e1 e2 p₁ (radialShadowProj K w.1 e1 e2 θ) :=
      det2_proj_pos_of_lt hK h0 horth (hs12.trans (hs2a.trans_le hθ.1)) (hθ.2.trans_lt hb1)
    exact div_pos hpos hΔ_pos
  have hfx_ge1 : ∀ θ ∈ Set.Icc a b, 1 ≤ fx (piW w.1 (γ θ)) := by
    intro θ hθ
    set p : Perp w.1 := piW w.1 (γ θ)
    have hαn : αf p < 0 := hα_neg θ hθ
    have hβp : 0 < βf p := hβ_pos θ hθ
    have hxpos : 0 < fx p := by dsimp only [fx]; linarith
    have hp_eq : p = (-αf p) • (-p₁) + βf p • p₂ := by
      have h := perp_cramer_decomp horth hΔ_pos.ne' p
      change p = αf p • p₁ + βf p • p₂ at h
      conv_lhs => rw [h]
      rw [smul_neg, neg_smul, neg_neg]
    have hscaled_mem : (fx p)⁻¹ • p ∈ D := by
      have hcombo : (fx p)⁻¹ • p = ((-αf p) / fx p) • (-p₁) + (βf p / fx p) • p₂ := by
        have h := congrArg (fun z : Perp w.1 => (fx p)⁻¹ • z) hp_eq
        rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul] at h
        exact h
      rw [hcombo]
      have hnp₁D : -p₁ ∈ D := (piW_symm hsymm w.1 p₁).mp ⟨c₁, hγ_K s₁, hpc₁⟩
      have hp₂D : p₂ ∈ D := ⟨c₂, hγ_K s₂, hpc₂⟩
      refine hD_conv hnp₁D hp₂D (div_nonneg (by linarith) hxpos.le) (div_nonneg hβp.le hxpos.le) ?_
      have hfx_ne : βf p - αf p ≠ 0 := hxpos.ne'
      dsimp only [fx]
      rw [← add_div, div_eq_one_iff_eq hfx_ne]; ring
    have hg_le1 : gauge D ((fx p)⁻¹ • p) ≤ 1 := gauge_le_one_of_mem hscaled_mem
    have hg_p : gauge D p = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p).mp (hspec.2.2.1 θ).1.2
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hxpos.le), hg_p, smul_eq_mul, mul_one] at hg_le1
    exact (inv_le_one₀ hxpos).mp hg_le1
  -- Step 1: Strictly `1 < fx (piW w (γ θ))` on `[a, b]`!
  have hfx_gt1 : ∀ θ ∈ Set.Icc a b, 1 < fx (piW w.1 (γ θ)) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨θ₀, hθ₀, hle1⟩ := hnot
    have heq1 : fx (piW w.1 (γ θ₀)) = 1 := le_antisymm hle1 (hfx_ge1 θ₀ hθ₀)
    -- Show `fx z ≤ 1` for ALL `z ∈ D`!
    have hfx_D_le1 : ∀ z ∈ D, fx z ≤ 1 := by
      -- Since `p₀ = (-α₀) • (-p₁) + β₀ • p₂ ∈ frontier D` with `-α₀, β₀ > 0, -α₀ + β₀ = 1`,
      -- any supporting functional `q` of `D` at `p₀` satisfies `q · (-p₁) = 1` and `q · p₂ = 1`,
      -- so `q · z = fx z` for all `z ∈ Perp w`!
      set p₀ : Perp w.1 := piW w.1 (γ θ₀)
      have hp₀_fr : p₀ ∈ frontier D := (hspec.2.2.1 θ₀).1.2
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hD_conv.interior isOpen_interior hp₀_fr.2
      have hf0_lt : f 0 < f p₀ := hf 0 h0D
      rw [map_zero] at hf0_lt
      have hf_le_D : ∀ z ∈ D, f z ≤ f p₀ := by
        intro z hz
        have hcl : closure (interior D) = D := by
          rw [hD_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0D⟩,
            hD_comp.isClosed.closure_eq]
        rw [← hcl] at hz
        exact le_on_closure (fun y hy => (hf y hy).le) f.continuous.continuousOn continuousOn_const hz
      have hα0 : αf p₀ < 0 := hα_neg θ₀ hθ₀
      have hβ0 : 0 < βf p₀ := hβ_pos θ₀ hθ₀
      have hp₀_eq : p₀ = (-αf p₀) • (-p₁) + βf p₀ • p₂ := by
        have h := perp_cramer_decomp horth hΔ_pos.ne' p₀
        change p₀ = αf p₀ • p₁ + βf p₀ • p₂ at h
        conv_lhs => rw [h]
        rw [smul_neg, neg_smul, neg_neg]
      have hnp₁D : -p₁ ∈ D := (piW_symm hsymm w.1 p₁).mp ⟨c₁, hγ_K s₁, hpc₁⟩
      have hp₂D : p₂ ∈ D := ⟨c₂, hγ_K s₂, hpc₂⟩
      have hsum_f : f p₀ = (-αf p₀) * f (-p₁) + βf p₀ * f p₂ := by
        have hsum := congrArg f hp₀_eq
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsum
        exact hsum
      have h1f : f (-p₁) ≤ f p₀ := hf_le_D (-p₁) hnp₁D
      have h2f : f p₂ ≤ f p₀ := hf_le_D p₂ hp₂D
      have hsum_coef : (-αf p₀) + βf p₀ = 1 := by dsimp only [fx] at heq1; linarith
      have hf_np₁ : f (-p₁) = f p₀ := by
        by_contra hne
        have hlt : f (-p₁) < f p₀ := lt_of_le_of_ne h1f hne
        have hm1 : (-αf p₀) * f (-p₁) < (-αf p₀) * f p₀ := mul_lt_mul_of_pos_left hlt (by linarith)
        have hm2 : βf p₀ * f p₂ ≤ βf p₀ * f p₀ := mul_le_mul_of_nonneg_left h2f hβ0.le
        have hsum_eq : (-αf p₀) * f p₀ + βf p₀ * f p₀ = f p₀ := by
          rw [← add_mul, hsum_coef, one_mul]
        linarith
      have hf_p₂ : f p₂ = f p₀ := by
        by_contra hne
        have hlt : f p₂ < f p₀ := lt_of_le_of_ne h2f hne
        have hm1 : (-αf p₀) * f (-p₁) ≤ (-αf p₀) * f p₀ := mul_le_mul_of_nonneg_left h1f (by linarith)
        have hm2 : βf p₀ * f p₂ < βf p₀ * f p₀ := mul_lt_mul_of_pos_left hlt hβ0
        have hsum_eq : (-αf p₀) * f p₀ + βf p₀ * f p₀ = f p₀ := by
          rw [← add_mul, hsum_coef, one_mul]
        linarith
      intro z hz
      have hz_dec := perp_cramer_decomp horth hΔ_pos.ne' z
      change z = αf z • p₁ + βf z • p₂ at hz_dec
      have hfz : f z = fx z * f p₀ := by
        conv_lhs => rw [hz_dec]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hf_p₁ : f p₁ = -f p₀ := by
          have := hf_np₁; rw [map_neg] at this; linarith
        rw [hf_p₁, hf_p₂]; dsimp only [fx]; ring
      have hle := hf_le_D z hz
      rw [hfz] at hle
      exact le_of_mul_le_mul_right (by linarith) hf0_lt
    -- Hence EVERY `θ ∈ [a, b]` has `fx (piW w (γ θ)) = 1`, so `γ θ` lies on the segment `[-c₁, c₂]`,
    -- illuminated by `u_flat = -(c₂ - c₁)`!
    apply hunillum
    have hu_ne : -(c₂ - c₁) ≠ 0 := by
      intro h0eq
      have h1 : c₁ = c₂ := (sub_eq_zero.mp (neg_eq_zero.mp h0eq)).symm
      have hc1' : inner ℝ n₀ c₁ = 1 := hc1
      have hc2' : inner ℝ n₀ c₂ = -1 := hc2
      rw [h1, hc2'] at hc1'; norm_num at hc1'
    refine ⟨-(c₂ - c₁), fun θ hθ => ?_⟩
    rw [illuminates_iff_activeFace hK h0 (hγ_fr θ) hu_ne]
    intro u hu
    have hfx1 : fx (piW w.1 (γ θ)) = 1 :=
      le_antisymm (hfx_D_le1 _ ⟨γ θ, hγ_K θ, rfl⟩) (hfx_ge1 θ hθ)
    have hαn : αf (piW w.1 (γ θ)) < 0 := hα_neg θ hθ
    have hβp : 0 < βf (piW w.1 (γ θ)) := hβ_pos θ hθ
    have hproj_seg : piW w.1 (γ θ) = (1 - βf (piW w.1 (γ θ))) • piW w.1 (-c₁) +
        βf (piW w.1 (γ θ)) • piW w.1 c₂ := by
      have h := perp_cramer_decomp horth hΔ_pos.ne' (piW w.1 (γ θ))
      change piW w.1 (γ θ) = αf (piW w.1 (γ θ)) • p₁ + βf (piW w.1 (γ θ)) • p₂ at h
      have h1 : 1 - βf (piW w.1 (γ θ)) = -αf (piW w.1 (γ θ)) := by dsimp only [fx] at hfx1; linarith
      rw [h1, map_neg, hpc₁, hpc₂, smul_neg, neg_smul, neg_neg]
      exact h
    have hγ_seg : γ θ = (1 - βf (piW w.1 (γ θ))) • (-c₁) + βf (piW w.1 (γ θ)) • c₂ :=
      flat_side_affine hK hw ((hsymm c₁).mp (hγ_K s₁)) (hγ_K s₂) (hγ_K θ)
        hβp.le (by dsimp only [fx] at hfx1; linarith) hproj_seg (hspec.2.2.1 θ).1.2
    have hact := hu.2
    rw [hγ_seg, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hact
    have hle1' : inner ℝ u (-c₁) ≤ 1 := hu.1 (-c₁) ((hsymm c₁).mp (hγ_K s₁))
    have hle2' : inner ℝ u c₂ ≤ 1 := hu.1 c₂ (hγ_K s₂)
    have h1mβ : 0 < 1 - βf (piW w.1 (γ θ)) := by dsimp only [fx] at hfx1; linarith
    have heq_nc1 : inner ℝ u (-c₁) = 1 := by
      by_contra hne
      have hlt : inner ℝ u (-c₁) < 1 := lt_of_le_of_ne hle1' hne
      have hm1 : (1 - βf (piW w.1 (γ θ))) * inner ℝ u (-c₁) < (1 - βf (piW w.1 (γ θ))) * 1 :=
        mul_lt_mul_of_pos_left hlt h1mβ
      have hm2 : βf (piW w.1 (γ θ)) * inner ℝ u c₂ ≤ βf (piW w.1 (γ θ)) * 1 :=
        mul_le_mul_of_nonneg_left hle2' hβp.le
      linarith
    have heq_c2 : inner ℝ u c₂ = 1 := by
      by_contra hne
      have hlt : inner ℝ u c₂ < 1 := lt_of_le_of_ne hle2' hne
      have hm1 : (1 - βf (piW w.1 (γ θ))) * inner ℝ u (-c₁) ≤ (1 - βf (piW w.1 (γ θ))) * 1 :=
        mul_le_mul_of_nonneg_left hle1' h1mβ.le
      have hm2 : βf (piW w.1 (γ θ)) * inner ℝ u c₂ < βf (piW w.1 (γ θ)) * 1 :=
        mul_lt_mul_of_pos_left hlt hβp
      linarith
    rw [inner_neg_right, inner_sub_right]
    rw [inner_neg_right] at heq_nc1
    linarith
  -- Step 2: Strictly `|fy (piW w (γ θ))| < 1` on `[a, b]`!
  have hfy_lt1 : ∀ θ ∈ Set.Icc a b, |fy (piW w.1 (γ θ))| < 1 := by
    intro θ hθ
    set p : Perp w.1 := piW w.1 (γ θ)
    have hαn : αf p < 0 := hα_neg θ hθ
    have hβp : 0 < βf p := hβ_pos θ hθ
    have hxgt : 1 < fx p := hfx_gt1 θ hθ
    have hp_dec : p = αf p • p₁ + βf p • p₂ := perp_cramer_decomp horth hΔ_pos.ne' p
    have hγ_n0_abs : |inner ℝ n₀ (γ θ)| ≤ 1 := by
      have h1 : inner ℝ n₀ (γ θ) ≤ 1 := hn₀_pol (γ θ) (subset_convexHull ℝ _ (hspec.2.2.1 θ).1)
      have h2 : inner ℝ n₀ (-γ θ) ≤ 1 := by
        rw [← hγ_pi θ]; exact hn₀_pol _ (subset_convexHull ℝ _ (hspec.2.2.1 (θ + Real.pi)).1)
      rw [inner_neg_right] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_lt]
    constructor
    · -- Show `-1 < fy p`, i.e., `αf p + βf p < 1`, i.e., `βf p < 1 + (-αf p)`
      by_contra hle
      push Not at hle
      have hge1 : 1 - αf p ≤ βf p := by dsimp only [fy] at hle; linarith
      have hp2_combo : p₂ = (1 / βf p) • p + ((-αf p) / βf p) • p₁ := by
        have h1 : βf p • p₂ = p + (-αf p) • p₁ := by
          rw [neg_smul, ← sub_eq_add_neg]
          exact eq_sub_of_add_eq' hp_dec.symm
        have h2 := congrArg (fun z : Perp w.1 => (βf p)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hβp.ne', one_smul, smul_add, smul_smul,
          ← div_eq_inv_mul, ← one_div] at h2
        exact h2
      rcases lt_or_eq_of_le hge1 with hgt | heq
      · -- Strict: `gauge D p₂ < 1`, contradicting `p₂ ∈ frontier D`!
        let s : ℝ := (1 + (-αf p)) / βf p
        have hs0 : 0 < s := div_pos (by linarith) hβp
        have hs1 : s < 1 := (div_lt_one hβp).mpr (by linarith)
        have hp2_in : p₂ ∈ interior D := by
          have hmid_D : (s⁻¹ • p₂) ∈ D := by
            have heq_m : s⁻¹ • p₂ = (1 / (1 + (-αf p))) • p + ((-αf p) / (1 + (-αf p))) • p₁ := by
              rw [hp2_combo, smul_add, smul_smul, smul_smul]
              dsimp only [s]
              have h1a : (0 : ℝ) < 1 + -αf p := by linarith
              congr 2 <;> field_simp [hβp.ne', h1a.ne']
            rw [heq_m]
            have h1a : (0 : ℝ) < 1 + -αf p := by linarith
            exact hD_conv ⟨γ θ, hγ_K θ, rfl⟩ ⟨c₁, hγ_K s₁, hpc₁⟩
              (div_nonneg zero_le_one h1a.le) (div_nonneg (by linarith) h1a.le)
              (by field_simp [h1a.ne'])
          have hseg : p₂ = (1 - (1 - s)) • (s⁻¹ • p₂) + (1 - s) • (0 : Perp w.1) := by
            rw [smul_zero, add_zero, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
          rw [hseg]
          exact hD_conv.combo_closure_interior_mem_interior (subset_closure hmid_D) h0D
            (by linarith) (sub_pos.mpr hs1) (by ring)
        exact (hspec.2.2.2.2 s₂).2 hp2_in
      · -- Equality: `βf p = 1 - αf p`, Lemma 2 gives `c₂ = (1/β) γ θ + (-α/β) c₁`!
        have h1m : 1 - (-αf p) / βf p = 1 / βf p := by field_simp [hβp.ne']; linarith
        have hc2_eq : c₂ = (1 - (-αf p) / βf p) • γ θ + ((-αf p) / βf p) • c₁ := by
          apply flat_side_affine hK hw (hγ_K θ) (hγ_K s₁) (hγ_K s₂)
            (div_nonneg (by linarith) hβp.le) ((div_le_one hβp).mpr (by linarith))
            (by rw [hpc₂, hpc₁, h1m]; exact hp2_combo)
            (by rw [hpc₂]; exact hspec.2.2.2.2 s₂)
        have hn := congrArg (inner ℝ n₀) hc2_eq
        rw [hc2, inner_add_right, real_inner_smul_right, real_inner_smul_right, hc1, h1m, mul_one] at hn
        have hnz : inner ℝ n₀ (γ θ) = -βf p + αf p := by
          have h2 := congrArg (fun z => βf p * z) hn
          field_simp [hβp.ne'] at h2
          linarith
        have hlb := (abs_le.mp hγ_n0_abs).1
        dsimp only [fx] at hxgt
        linarith
    · -- Show `fy p < 1`, i.e., `-αf p - βf p < 1`, i.e., `-αf p < 1 + βf p`
      by_contra hle
      push Not at hle
      have hge1 : 1 + βf p ≤ -αf p := by dsimp only [fy] at hle; linarith
      have hna : 0 < -αf p := by linarith
      have hnp1_combo : -p₁ = (1 / (-αf p)) • p + (βf p / (-αf p)) • (-p₂) := by
        have h1 : (-αf p) • (-p₁) = p + βf p • (-p₂) := by
          rw [smul_neg, neg_smul, neg_neg, smul_neg, ← sub_eq_add_neg]
          exact eq_sub_of_add_eq hp_dec.symm
        have h2 := congrArg (fun z : Perp w.1 => (-αf p)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hna.ne', one_smul, smul_add, smul_smul,
          ← div_eq_inv_mul, ← one_div] at h2
        exact h2
      have hnp1_fr : -p₁ ∈ frontier D := by
        have := hspec.2.2.2.2 (s₁ + Real.pi)
        rwa [radialShadowProj_add_pi hsymm] at this
      rcases lt_or_eq_of_le hge1 with hgt | heq
      · let s : ℝ := (1 + βf p) / (-αf p)
        have hs0 : 0 < s := div_pos (by linarith) hna
        have hs1 : s < 1 := (div_lt_one hna).mpr hgt
        have hnp1_in : -p₁ ∈ interior D := by
          have hmid_D : s⁻¹ • (-p₁) ∈ D := by
            have heq_m : s⁻¹ • (-p₁) = (1 / (1 + βf p)) • p + (βf p / (1 + βf p)) • (-p₂) := by
              rw [hnp1_combo, smul_add, smul_smul, smul_smul]
              dsimp only [s]
              have h1b : (0 : ℝ) < 1 + βf p := by linarith
              congr 2 <;> field_simp [hαn.ne, hna.ne', h1b.ne']
            rw [heq_m]
            have h1b : (0 : ℝ) < 1 + βf p := by linarith
            exact hD_conv ⟨γ θ, hγ_K θ, rfl⟩ ((piW_symm hsymm w.1 p₂).mp ⟨c₂, hγ_K s₂, hpc₂⟩)
              (div_nonneg zero_le_one h1b.le) (div_nonneg hβp.le h1b.le)
              (by field_simp [h1b.ne'])
          have hseg : -p₁ = (1 - (1 - s)) • (s⁻¹ • (-p₁)) + (1 - s) • (0 : Perp w.1) := by
            rw [smul_zero, add_zero, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
          rw [hseg]
          exact hD_conv.combo_closure_interior_mem_interior (subset_closure hmid_D) h0D
            (by linarith) (sub_pos.mpr hs1) (by ring)
        exact hnp1_fr.2 hnp1_in
      · have h1m : 1 - βf p / (-αf p) = 1 / (-αf p) := by field_simp [hαn.ne, hna.ne']; linarith
        have hnc1_eq : -c₁ = (1 - βf p / (-αf p)) • γ θ + (βf p / (-αf p)) • (-c₂) := by
          apply flat_side_affine hK hw (hγ_K θ) ((hsymm c₂).mp (hγ_K s₂)) ((hsymm c₁).mp (hγ_K s₁))
            (div_nonneg hβp.le hna.le) ((div_le_one hna).mpr (by linarith))
            (by rw [map_neg, map_neg, hpc₁, hpc₂, h1m]; exact hnp1_combo)
            (by rw [map_neg, hpc₁]; exact hnp1_fr)
        have hn := congrArg (inner ℝ n₀) hnc1_eq
        rw [inner_neg_right, hc1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_neg_right, hc2, neg_neg, h1m, mul_one] at hn
        have hnz : inner ℝ n₀ (γ θ) = αf p - βf p := by
          have h2 := congrArg (fun z => (-αf p) * z) hn
          field_simp [hαn.ne, hna.ne'] at h2
          linarith
        have hlb := (abs_le.mp hγ_n0_abs).1
        dsimp only [fx] at hxgt
        linarith
  -- Step 3: The 6-line core inequality: for EVERY `θ ∈ [a, b]` and `u ∈ activeFace K (γ θ)`,
  -- `inner u ex ≥ 0`, and `inner u ex = 0 → (u = n₀ ∨ u = -n₀)`!
  have hux_nonneg_and_eq : ∀ θ ∈ Set.Icc a b, ∀ u ∈ activeFace K (γ θ),
      0 ≤ inner ℝ u ex ∧ (inner ℝ u ex = 0 → u = n₀ ∨ u = -n₀) := by
    intro θ hθ u hu
    set x : ℝ := fx (piW w.1 (γ θ))
    set y : ℝ := fy (piW w.1 (γ θ))
    set z : ℝ := inner ℝ n₀ (γ θ)
    have hx_gt : 1 < x := hfx_gt1 θ hθ
    have hy_lt : |y| < 1 := hfy_lt1 θ hθ
    have hz_le : |z| ≤ 1 := by
      have h1 : inner ℝ n₀ (γ θ) ≤ 1 := hn₀_pol (γ θ) (subset_convexHull ℝ _ (hspec.2.2.1 θ).1)
      have h2 : inner ℝ n₀ (-γ θ) ≤ 1 := by
        rw [← hγ_pi θ]; exact hn₀_pol _ (subset_convexHull ℝ _ (hspec.2.2.1 (θ + Real.pi)).1)
      rw [inner_neg_right] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    set ux : ℝ := inner ℝ u ex
    set uy : ℝ := inner ℝ u ey
    set uz : ℝ := inner ℝ u ez
    set W : ℝ := ux - uz
    -- Bound `|uy| + |W| ≤ 1` from `|⟨u, c₁⟩| ≤ 1` and `|⟨u, c₂⟩| ≤ 1`!
    have huc1 : |inner ℝ u c₁| ≤ 1 := polarBody_abs_le hsymm hu.1 (hγ_K s₁)
    have huc2 : |inner ℝ u c₂| ≤ 1 := polarBody_abs_le hsymm hu.1 (hγ_K s₂)
    have hW_uy_1 : uy + W = -inner ℝ u c₁ := by
      simp only [uy, W, ux, uz, ex, ey, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have hW_uy_2 : W - uy = inner ℝ u c₂ := by
      simp only [uy, W, ux, uz, ex, ey, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have hL1 : |uy| + |W| ≤ 1 := by
      have h1 : |uy + W| ≤ 1 := by rw [hW_uy_1, abs_neg]; exact huc1
      have h2 : |W - uy| ≤ 1 := by rw [hW_uy_2]; exact huc2
      rw [abs_le] at h1 h2
      rcases le_or_gt 0 uy with huy | huy <;> rcases le_or_gt 0 W with hW | hW
      · rw [abs_of_nonneg huy, abs_of_nonneg hW]; linarith
      · rw [abs_of_nonneg huy, abs_of_neg hW]; linarith
      · rw [abs_of_neg huy, abs_of_nonneg hW]; linarith
      · rw [abs_of_neg huy, abs_of_neg hW]; linarith
    -- Fundamental active identity `1 = (x + z) * ux + y * uy - z * W`!
    have hact : (x + z) * ux + y * uy - z * W = 1 := by
      have h := hu.2
      conv_lhs at h => rw [hdecomp_R3 (γ θ)]
      rw [inner_add_right, inner_add_right] at h
      have h1 : inner ℝ u (x • ex) = x * ux := real_inner_smul_right _ _ _
      have h2 : inner ℝ u (y • ey) = y * uy := real_inner_smul_right _ _ _
      have h3 : inner ℝ u (z • ez) = z * uz := real_inner_smul_right _ _ _
      rw [h1, h2, h3] at h
      dsimp only [W]
      linarith
    have hxz_pos : 0 < x + z := by linarith [(abs_le.mp hz_le).1]
    have hyuy : y * uy ≤ |y| * |uy| := by
      calc y * uy ≤ |y * uy| := le_abs_self _
        _ = |y| * |uy| := abs_mul y uy
    have hnegzW : -z * W ≤ |z| * |W| := by
      calc -z * W ≤ |(-z) * W| := le_abs_self _
        _ = |z| * |W| := by rw [abs_mul, abs_neg]
    have hux_ge0 : 0 ≤ ux := by
      have h1 : 1 - (x + z) * ux ≤ |uy| + |W| := by
        have h2 : |y| * |uy| ≤ |uy| := mul_le_of_le_one_left (abs_nonneg _) hy_lt.le
        have h3 : |z| * |W| ≤ |W| := mul_le_of_le_one_left (abs_nonneg _) hz_le
        linarith
      by_contra hneg
      push Not at hneg
      have hmul : (x + z) * ux < 0 := mul_neg_of_pos_of_neg hxz_pos hneg
      linarith
    refine ⟨hux_ge0, fun hux0 => ?_⟩
    -- Equality case `ux = 0`: forces `uy = 0` and `uz = ±1`, hence `u = ±n₀`!
    have huy0 : uy = 0 := by
      by_contra hne
      have habs_pos : 0 < |uy| := abs_pos.mpr hne
      have hstrict : |y| * |uy| < |uy| := mul_lt_of_lt_one_left habs_pos hy_lt
      have h3 : |z| * |W| ≤ |W| := mul_le_of_le_one_left (abs_nonneg _) hz_le
      rw [hux0, mul_zero, zero_add] at hact
      linarith
    have huz_eq : uz = 1 ∨ uz = -1 := by
      rw [hux0, huy0] at hact
      rw [huy0] at hL1
      simp only [W, hux0, zero_sub, abs_neg, mul_zero, zero_add, abs_zero] at hact hL1
      -- Now `z * uz = 1`, `|z| ≤ 1`, `|uz| ≤ 1`!
      have habs1 : |uz| = 1 := by
        have h1 : (1 : ℝ) = |z * uz| := by rw [show z * uz = 1 by linarith, abs_one]
        rw [abs_mul] at h1
        have hle1 : |z| * |uz| ≤ |uz| := mul_le_of_le_one_left (abs_nonneg _) hz_le
        linarith
      exact eq_or_eq_neg_of_abs_eq habs1
    -- Reconstruct `u = uz • n₀` from `inner u ex = 0, inner u ey = 0, inner u ez = uz`!
    have hu_eq_smul : u = uz • n₀ := by
      apply ext_inner_right ℝ
      intro v
      conv_lhs => rw [hdecomp_R3 v]
      rw [inner_add_right, inner_add_right, real_inner_smul_left]
      have h1 : inner ℝ u (fx (piW w.1 v) • ex) = fx (piW w.1 v) * ux := real_inner_smul_right _ _ _
      have h2 : inner ℝ u (fy (piW w.1 v) • ey) = fy (piW w.1 v) * uy := real_inner_smul_right _ _ _
      have h3 : inner ℝ u (inner ℝ n₀ v • ez) = inner ℝ n₀ v * uz := real_inner_smul_right _ _ _
      rw [h1, h2, h3, hux0, huy0]; ring
    rcases huz_eq with h1 | hm1
    · left; rw [hu_eq_smul, h1, one_smul]
    · right; rw [hu_eq_smul, hm1, neg_one_smul]
  -- Step 4: Use unilluminability of `A = γ '' Icc a b` to get a finite positive combo `∑ wt u • u = 0`,
  -- force `inner u ex = 0` on EVERY element of the support, and conclude `n₀ ∈ polarBody K`!
  let A : Set R3 := γ '' Set.Icc a b
  have hA_comp : IsCompact A := isCompact_Icc.image hspec.1
  have hA_ne : A.Nonempty := ⟨γ a, mem_image_of_mem γ ⟨le_rfl, hab⟩⟩
  have hA_fr : A ⊆ frontier K := by rintro _ ⟨θ, _, rfl⟩; exact hγ_fr θ
  have hnot_A : ¬ ∃ u : R3, ∀ x ∈ A, Illuminates K u x := by
    rintro ⟨u, hu⟩
    exact hunillum ⟨u, fun θ hθ => hu (γ θ) (mem_image_of_mem γ hθ)⟩
  have h0_conv : (0 : R3) ∈ convexHull ℝ (activeFaceUnion K A) :=
    (not_exists_illuminates_iff_zero_mem_convexHull hK h0 hA_comp hA_ne hA_fr).mp hnot_A
  obtain ⟨t, wt, ht_ne, ht_mem, hwt_pos, _, hwt_sum0⟩ :=
    exists_finset_pos_combo_of_mem_convexHull h0_conv
  have ht_nonneg : ∀ u ∈ t, 0 ≤ inner ℝ u ex := fun u hu => by
    have hmem := ht_mem u hu
    dsimp only [activeFaceUnion] at hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hface⟩ := hmem
    exact (hux_nonneg_and_eq θ hθ u hface).1
  have hsum_x : ∑ u ∈ t, wt u * inner ℝ u ex = 0 := by
    have h1 := congrArg (fun z : R3 => inner ℝ z ex) hwt_sum0
    rw [sum_inner, inner_zero_left] at h1
    simp only [real_inner_smul_left] at h1
    exact h1
  obtain ⟨u₀, hu₀_t⟩ := ht_ne
  have hu₀_x0 : inner ℝ u₀ ex = 0 := by
    by_contra hne
    have hpos : 0 < inner ℝ u₀ ex := lt_of_le_of_ne (ht_nonneg u₀ hu₀_t) (Ne.symm hne)
    have hsum_pos : 0 < ∑ u ∈ t, wt u * inner ℝ u ex :=
      Finset.sum_pos' (fun u hu => mul_nonneg (hwt_pos u hu).le (ht_nonneg u hu))
        ⟨u₀, hu₀_t, mul_pos (hwt_pos u₀ hu₀_t) hpos⟩
    linarith
  have hmem0 := ht_mem u₀ hu₀_t
  dsimp only [activeFaceUnion] at hmem0
  rw [mem_iUnion₂] at hmem0
  obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hface0⟩ := hmem0
  rcases (hux_nonneg_and_eq θ₀ hθ₀ u₀ hface0).2 hu₀_x0 with rfl | rfl
  · exact hface0.1
  · exact (polarBody_symm hsymm n₀).mpr hface0.1

/-! ### Theorem 1: Sharp 12-Length 2-Cut Shadow Theorem -/

/-- **Theorem 1 (Sharp 12-Length 2-Cut Shadow Theorem)**:
Let `K = -K ⊂ ℝ³` (`0 ∈ interior K`) and `w ∈ S(K)` be any segment-free direction.
If `curveVar K γ 0 (2π) < 12`, then there exist two nonzero directions `u₁, u₂` such that
`{±u₁, ±u₂}` illuminates `Σ(K, w)` in `K`. -/
theorem sharp_12_two_cut_shadow
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hlen_lt12 : curveVar K (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12) :
    ∃ u₁ u₂ : R3, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ x ∈ shadowBoundary K w.1,
        Illuminates K u₁ x ∨ Illuminates K (-u₁) x ∨
        Illuminates K u₂ x ∨ Illuminates K (-u₂) x := by
  by_cases h0Kγ : (0 : R3) ∈ interior (convexHull ℝ (shadowBoundary K w.1))
  · let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
    have hspec := radialShadowCurve_spec hK h0 hw horth
    have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
    have hγ_pi : ∀ θ, γ (θ + Real.pi) = -γ θ := radialShadowCurve_add_pi hK h0 hsymm hw horth
    by_cases h2cut : ∃ t₀ : ℝ, t₀ + Real.pi < reach K γ (reach K γ t₀)
    · obtain ⟨t₀, ht₀⟩ := h2cut
      exact two_pair_illum_of_reach_two_gt hK h0 hsymm hw horth ht₀
    · exfalso
      push Not at h2cut
      -- Show `(H2): ∀ t, t + π < R(R(R(t)))` from `curveVar K γ 0 (2π) < 12`!
      obtain ⟨hbnd, hmono, _, hnot_reach, _, _⟩ :=
        reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi
      have hvar_ge2_of_unillum : ∀ a b : ℝ, a < b → ¬ ArcIllum K γ a b →
          (2 : ℝ≥0∞) ≤ curveVar K γ a b := by
        intro a b hab hunill
        by_contra hlt
        push Not at hlt
        have hhd : halvedDiff K = K := halvedDiff_eq_self_of_symm hK hsymm
        rw [← hhd] at hlt
        exact hunill (illuminate_short_curve hK h0 hab hspec.1.continuousOn (fun θ _ => hγ_fr θ) hlt)
      have hH2 : ∀ t : ℝ, t + Real.pi < reach K γ (reach K γ (reach K γ t)) := by
        intro t
        by_contra hle
        push Not at hle
        let s₁ := reach K γ t
        let s₂ := reach K γ s₁
        let s₃ := reach K γ s₂
        have ht1 : t < s₁ := (hbnd t).1
        have h12 : s₁ < s₂ := (hbnd s₁).1
        have h23 : s₂ < s₃ := (hbnd s₂).1
        have hv1 : (2 : ℝ≥0∞) ≤ curveVar K γ t s₁ := hvar_ge2_of_unillum t s₁ ht1 (hnot_reach t)
        have hv2 : (2 : ℝ≥0∞) ≤ curveVar K γ s₁ s₂ := hvar_ge2_of_unillum s₁ s₂ h12 (hnot_reach s₁)
        have hv3 : (2 : ℝ≥0∞) ≤ curveVar K γ s₂ s₃ := hvar_ge2_of_unillum s₂ s₃ h23 (hnot_reach s₂)
        have hhalf : (6 : ℝ≥0∞) ≤ curveVar K γ t (t + Real.pi) := by
          have hadd1 := curveVar_add hK h0 γ ht1.le h12.le
          have hadd2 := curveVar_add hK h0 γ (ht1.le.trans h12.le) h23.le
          have hsub : curveVar K γ t s₃ ≤ curveVar K γ t (t + Real.pi) :=
            curveVar_mono_subinterval K γ le_rfl hle
          calc (6 : ℝ≥0∞) = 2 + 2 + 2 := by norm_num
            _ ≤ curveVar K γ t s₁ + curveVar K γ s₁ s₂ + curveVar K γ s₂ s₃ :=
                add_le_add (add_le_add hv1 hv2) hv3
            _ = curveVar K γ t s₃ := by rw [← hadd1, ← hadd2]
            _ ≤ curveVar K γ t (t + Real.pi) := hsub
        have hfull : (12 : ℝ≥0∞) ≤ curveVar K γ 0 (2 * Real.pi) := by
          rw [← curveVar_period_eq hK h0 hsymm hγ_pi t]
          calc (12 : ℝ≥0∞) = 6 + 6 := by norm_num
            _ ≤ curveVar K γ t (t + Real.pi) + curveVar K γ t (t + Real.pi) := add_le_add hhalf hhalf
        exact (not_lt_of_ge hfull) hlen_lt12
      -- Apply Lemma 5 + Lemma 6 + Lemma 7 to force `n₀ ∈ polarBody K`!
      obtain ⟨n₀, hn₀_pol, hn₀_w, t₁, t₂, t₃, h12, h23, h31, hc1, hc2, hc3⟩ :=
        three_point_supporting_plane_Kgamma hK h0 hsymm hw horth h0Kγ
      have hn₀_K : n₀ ∈ polarBody K := by
        rcases circle_map_dichotomy hK h0 hsymm hspec.1 hγ_fr hγ_pi h2cut hH2 h12 h23 h31 with
          ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩ | ⟨a, b, ha, hab, hb, hun⟩
        · exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w h12 ha hab hb hc1 hc2 hun
        · -- Shift `[a, b] ⊂ (t₃, t₂ + π)` by `+π` so `⟨n₀, γ(t₂ + π)⟩ = +1, ⟨n₀, γ(t₃ + π)⟩ = -1`!
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            (by linarith : t₂ + Real.pi < t₃ + Real.pi)
            (by linarith : t₃ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < (t₂ + Real.pi) + Real.pi)
            (by change inner ℝ n₀ (γ (t₂ + Real.pi)) = 1; rw [hγ_pi, inner_neg_right, hc2]; norm_num)
            (by change inner ℝ n₀ (γ (t₃ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc3]) hun'
        · -- Shift `[a, b] ⊂ (t₁, t₃)` by `+π` into `(t₁ + π, t₃ + π)` with `t₃ < t₁ + π < t₃ + π`!
          have hun' : ¬ ArcIllum K γ (a + Real.pi) (b + Real.pi) :=
            fun h => hun ((arcIllum_shift_pi hK h0 hsymm hγ_fr hγ_pi a b).mp h)
          exact horizontal_rigidity_lemma hK h0 hsymm hw horth hn₀_pol hn₀_w
            h31
            (by linarith : t₁ + Real.pi < a + Real.pi)
            (by linarith : a + Real.pi ≤ b + Real.pi)
            (by linarith : b + Real.pi < t₃ + Real.pi)
            hc3
            (by change inner ℝ n₀ (γ (t₁ + Real.pi)) = -1; rw [hγ_pi, inner_neg_right, hc1]) hun'
      -- Now `±n₀ ∈ polarBody K` makes `[t₁, t₂], [t₂, t₃], [t₃, t₁ + π]` all unilluminable!
      have hunill_pair : ∀ u v : ℝ, u < v → inner ℝ n₀ (γ u) = 1 → inner ℝ n₀ (γ v) = -1 →
          reach K γ u ≤ v := by
        intro u v huv hu1 hv1
        by_contra hgt
        push Not at hgt
        have hill : ArcIllum K γ u v :=
          (reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi).2.2.2.2.1 u v huv.le hgt
        obtain ⟨d, hd⟩ := hill
        have hd_ne : d ≠ 0 := (hd u ⟨le_rfl, huv.le⟩).1
        have hlt1 := (illuminates_iff_activeFace hK h0 (hγ_fr u) hd_ne).mp
          (hd u ⟨le_rfl, huv.le⟩) n₀ ⟨hn₀_K, hu1⟩
        have hlt2 := (illuminates_iff_activeFace hK h0 (hγ_fr v) hd_ne).mp
          (hd v ⟨huv.le, le_rfl⟩) (-n₀) ⟨(polarBody_symm hsymm n₀).mp hn₀_K, by rw [inner_neg_left, hv1]; norm_num⟩
        rw [inner_neg_left] at hlt2
        linarith
      have hR1 : reach K γ t₁ ≤ t₂ := hunill_pair t₁ t₂ h12 hc1 hc2
      have hR2 : reach K γ t₂ ≤ t₃ := by
        have h' := hunill_pair (t₂ + Real.pi) (t₃ + Real.pi) (by linarith : t₂ + Real.pi < t₃ + Real.pi)
          (by rw [hγ_pi, inner_neg_right, hc2]; norm_num) (by rw [hγ_pi, inner_neg_right, hc3])
        rw [(reach_spec hK h0 hsymm hspec.1 hγ_fr hγ_pi).2.2.1 t₂] at h'
        linarith
      have hR3 : reach K γ t₃ ≤ t₁ + Real.pi :=
        hunill_pair t₃ (t₁ + Real.pi) h31 hc3 (by rw [hγ_pi, inner_neg_right, hc1])
      have hR123 : reach K γ (reach K γ (reach K γ t₁)) ≤ t₁ + Real.pi :=
        (hmono (hmono hR1)).trans ((hmono hR2).trans hR3)
      linarith [hH2 t₁]
  · exact planar_shadow_two_pair_illum hK h0 hsymm hw horth h0Kγ

/-! ### Theorem 2: Three Opposite Pairs for Centrally Symmetric Bodies -/

/-- Symmetric Boltyanski equivalence: if 3 opposite pairs `{±d₁, ±d₂, ±d₃}` illuminate `∂K` for a
centrally symmetric convex body `K = -K`, then `K` is covered by 3 symmetric pairs of smaller
positive homothetic copies `(r • K + v i) ∪ (r • K - v i)` with a single `r ∈ (0, 1)`. -/
theorem symmetric_covering_of_three_pairs {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) {d : Fin 3 → R3}
    (hill : ∀ x ∈ frontier K, ∃ i : Fin 3, Illuminates K (d i) x ∨ Illuminates K (-d i) x) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 3 → R3,
      K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) := by
  have h0 : (0 : R3) ∈ interior K := symm_zero_mem_interior hK hsymm
  let u6 : Fin 6 → R3 := fun j =>
    if h : j.val < 3 then d ⟨j.val, h⟩ else -d ⟨j.val - 3, by omega⟩
  have hill6 : IlluminatesBoundary K u6 := by
    intro x hx
    obtain ⟨i, hi | hi⟩ := hill x hx
    · refine ⟨⟨i.val, by omega⟩, ?_⟩; simpa [u6, i.isLt] using hi
    · refine ⟨⟨i.val + 3, by omega⟩, ?_⟩
      have hnot : ¬ (i.val + 3 < 3) := by omega
      simpa [u6, hnot] using hi
  -- Step 1: Compactness of `K` gives `N : ℕ` with `K ⊆ ⋃_{j:Fin 6} (int K - (1/(N+1)) u6 j)`
  let W : ℕ → Set R3 := fun n =>
    ⋃ j : Fin 6, (fun x : R3 => x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j) ⁻¹' interior K
  have hW_open : ∀ n, IsOpen (W n) := fun n =>
    isOpen_iUnion fun j => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → ∀ {x : R3}, x ∈ K → x ∈ W n → x ∈ W N := by
    intro n N hnN x hxK hxW
    simp only [W, mem_iUnion, Set.mem_preimage] at hxW ⊢
    obtain ⟨j, hj⟩ := hxW
    refine ⟨j, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((n : ℝ) + 1) / ((N : ℝ) + 1)
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u6 j := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hn_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hj hxK (div_pos hn_pos hN_pos)
      ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.add_le_add_right hnN 1))
  have hcoverW : K ⊆ ⋃ n : ℕ, W n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u6 0‖ / ρ)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, Set.mem_preimage]
      refine ⟨0, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 0) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u6 0‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u6 0‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨j, _, t, ht, hxt⟩ := hill6 x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, Set.mem_preimage]
      refine ⟨j, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_lt_t : (1 : ℝ) / ((n : ℝ) + 1) < t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        rw [div_lt_iff₀ hn_pos]; linarith
      let θ : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) / t
      have hcombo : (1 - θ) • x + θ • (x + t • u6 j) =
          x + ((1 : ℝ) / ((n : ℝ) + 1)) • u6 j := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2; dsimp only [θ]; field_simp [ht.ne', hn_pos.ne']
      rw [← hcombo]
      exact convex_interior_segment_of_mem hK.convex hxt hxK
        (div_pos (div_pos one_pos hn_pos) ht) ((div_le_one ht).mpr hs_lt_t.le)
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcoverW
  let N : ℕ := s.sup id
  let v : Fin 3 → R3 := fun i => ((1 : ℝ) / ((N : ℝ) + 1)) • d i
  let w6 : Fin 6 → R3 := fun j => -(((1 : ℝ) / ((N : ℝ) + 1)) • u6 j)
  have hcov_int : ∀ x ∈ K, ∃ j : Fin 6, x - w6 j ∈ interior K := by
    intro x hxK
    have hx_union := hs hxK
    simp only [mem_iUnion, exists_prop] at hx_union
    obtain ⟨n, hns, hxn⟩ := hx_union
    have hxN := hW_mono (Finset.le_sup (f := id) hns) hxK hxn
    simp only [W, mem_iUnion, Set.mem_preimage] at hxN
    obtain ⟨j, hj⟩ := hxN
    exact ⟨j, by simpa [w6, sub_neg_eq_add] using hj⟩
  -- Step 2: Uniform contraction factor `r ∈ (0, 1)` centered at `0`!
  have hne6 : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun x =>
    (Finset.univ : Finset (Fin 6)).inf' hne6 (fun j => gauge K (x - w6 j))
  have hf_cont : Continuous f := by
    have hfin_cont : ∀ (t : Finset (Fin 6)) (ht : t.Nonempty),
        Continuous (fun x : R3 => t.inf' ht (fun j => gauge K (x - w6 j))) := by
      intro t ht
      induction ht using Finset.Nonempty.cons_induction with
      | singleton a =>
        have h1 : Continuous (fun x : R3 => gauge K (x - w6 a)) :=
          (convexBody_gauge_continuous hK h0).comp (continuous_id.sub continuous_const)
        simpa using h1
      | cons a s ha hs ih =>
        have h1 : Continuous (fun x : R3 => gauge K (x - w6 a)) :=
          (convexBody_gauge_continuous hK h0).comp (continuous_id.sub continuous_const)
        have heq : (fun x : R3 => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun j => gauge K (x - w6 j))) =
            fun x => min (gauge K (x - w6 a)) (s.inf' hs (fun j => gauge K (x - w6 j))) := by
          ext x; rw [Finset.inf'_cons]
        rw [heq]; exact h1.min ih
    exact hfin_cont Finset.univ hne6
  have hf_lt1 : ∀ x ∈ K, f x < 1 := by
    intro x hxK
    obtain ⟨j, hj⟩ := hcov_int x hxK
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun k => gauge K (x - w6 k)) (Finset.mem_univ j))
      ((mem_interior_iff_gauge_lt_one hK h0 _).mp hj)
  obtain ⟨xmax, hxmax_K, hxmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f xmax)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt1 xmax hxmax_K)
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hfle : f x ≤ r := (hxmax hxK).trans (le_max_right _ _)
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_inf' hne6 (fun k => gauge K (x - w6 k))
  have hgj : gauge K (x - w6 j) ≤ r := by change f x = gauge K (x - w6 j) at hj_eq; linarith
  have hqK : r⁻¹ • (x - w6 j) ∈ K := by
    rw [mem_iff_gauge_le_one hK h0, convexBody_gauge_smul_of_nonneg K (inv_nonneg.mpr hr0.le)]
    calc r⁻¹ * gauge K (x - w6 j) ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hgj (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  rw [mem_iUnion]
  by_cases hj3 : j.val < 3
  · refine ⟨⟨j.val, hj3⟩, Or.inr ⟨r⁻¹ • (x - w6 j), hqK, ?_⟩⟩
    dsimp only [v, w6, u6]
    simp only [hj3, ↓reduceDIte]
    rw [smul_inv_smul₀ hr0.ne']; abel
  · refine ⟨⟨j.val - 3, by omega⟩, Or.inl ⟨r⁻¹ • (x - w6 j), hqK, ?_⟩⟩
    dsimp only [v, w6, u6]
    simp only [hj3, ↓reduceDIte, smul_neg, neg_neg]
    rw [smul_inv_smul₀ hr0.ne']; abel

/-- **Theorem 2 (Three Opposite Pairs — Illumination Form)**:
Every non-parallelepiped centrally symmetric convex body `K = -K ⊂ ℝ³` (`0 ∈ int K`) is
illuminated by 3 pairs of opposite directions `{±d₁, ±d₂, ±d₃}`. -/
theorem lassak_1984_three_opposite_pairs
    {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (hNotP : ¬ IsParallelepiped K) :
    ∃ d : Fin 3 → R3, (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3, Illuminates K (d i) x ∨ Illuminates K (-d i) x := by
  have h0 : (0 : R3) ∈ interior K := symm_zero_mem_interior hK hsymm
  have hhd : halvedDiff K = K := halvedDiff_eq_self_of_symm hK hsymm
  -- John's position for the centrally symmetric body `K` (directly centered at `0`, preserving symmetry!)
  obtain ⟨M, hB, hK', hK'_symm, h0', r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := john_decomposition_symm hK hsymm h0
  let K' : Set R3 := M.symm '' K
  change IsConvexBody K' at hK'
  change (0 : R3) ∈ interior K' at h0'
  change Metric.closedBall (0 : R3) 1 ⊆ K' at hB
  obtain ⟨_, hle, hrig⟩ := meanWidth_john_le_and_rigidity hK' hB hr (fun s => (hv_spec s).1)
    hv_noncol hc_pos hc_sum hdecomp hsupport (fun _ hw => integral_abs_inner_σSphere hw)
  have hmean_lt : ∫ u : S2, supportFn K' u.1 ∂σSphere < 3 / 2 := by
    apply lt_of_le_of_ne hle
    intro heq
    exact hNotP ((John.isParallelepiped_image_linearEquiv_iff K M.symm).mp (hrig heq))
  have hhd' : halvedDiff K' = K' := halvedDiff_eq_self_of_symm hK' hK'_symm
  -- Short shadow boundary on `K'` via Aiger–Har-Peled–Žužić Theorem 5
  obtain ⟨w, e1, e2, hw, horth, _, hlen_lt12⟩ :=
    exists_short_shadow_boundary hK' h0' (by rwa [hhd']) (by rwa [hhd'])
  rw [hhd'] at hlen_lt12
  -- Sharp 12-Length 2-Cut Shadow Theorem on `K'`!
  obtain ⟨u₁, u₂, hu₁, hu₂, h2pair⟩ :=
    sharp_12_two_cut_shadow hK' h0' hK'_symm hw horth hlen_lt12
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  -- Pull the 3 opposite pairs `{±w.1, ±u₁, ±u₂}` back from `K' = M.symm '' K` to `K` via `M`!
  let d : Fin 3 → R3 := ![M w.1, M u₁, M u₂]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := by
    intro i; fin_cases i
    · exact fun h => hw_ne (M.injective (by simpa [d] using h))
    · exact fun h => hu₁ (M.injective (by simpa [d] using h))
    · exact fun h => hu₂ (M.injective (by simpa [d] using h))
  have hpull_illum : ∀ (u x : R3), Illuminates K' u (M.symm x) → Illuminates K (M u) x := by
    rintro u x ⟨hu_ne, t, ht, hxt⟩
    refine ⟨fun h => hu_ne (M.injective (by simpa using h)), t, ht, ?_⟩
    have hint_eq : interior K' = M.symm.toHomeomorph '' interior K :=
      (M.symm.toHomeomorph.image_interior K).symm
    rw [hint_eq] at hxt
    obtain ⟨z, hz_int, hz_eq⟩ := hxt
    have hzx : z = x + t • M u := by
      apply M.symm.injective
      rw [map_add, map_smul, M.symm_apply_apply]
      exact hz_eq
    exact hzx ▸ hz_int
  refine ⟨d, hd_ne, ?_⟩
  intro x hx_fr
  have hx'_fr : M.symm x ∈ frontier K' := by
    have hfr_eq : frontier K' = M.symm.toHomeomorph '' frontier K :=
      (M.symm.toHomeomorph.image_frontier K).symm
    rw [hfr_eq]
    exact ⟨x, hx_fr, rfl⟩
  by_cases hxsb : M.symm x ∈ shadowBoundary K' w.1
  · rcases h2pair (M.symm x) hxsb with h1 | h2 | h3 | h4
    · exact ⟨1, Or.inl (hpull_illum u₁ x h1)⟩
    · exact ⟨1, Or.inr (by simpa [d, map_neg] using hpull_illum (-u₁) x h2)⟩
    · exact ⟨2, Or.inl (hpull_illum u₂ x h3)⟩
    · exact ⟨2, Or.inr (by simpa [d, map_neg] using hpull_illum (-u₂) x h4)⟩
  · rcases illuminate_outside_shadowBoundary hK' w ⟨hx'_fr, hxsb⟩ with hw1 | hw2
    · exact ⟨0, Or.inl (hpull_illum w.1 x hw1)⟩
    · exact ⟨0, Or.inr (by simpa [d, map_neg] using hpull_illum (-w.1) x hw2)⟩

/-- **Theorem 2 (Three Opposite Pairs — Symmetric Homothet Covering Form)**:
Every compact centrally symmetric convex body `K = -K ⊂ ℝ³` with nonempty interior that is not
a parallelepiped is covered by 3 symmetric pairs of smaller positive homothetic copies
`(r • K + v i) ∪ (r • K - v i)` with a single uniform ratio `r ∈ (0, 1)`. -/
theorem lassak_1984_centrally_symmetric_3d_main
    {K : Set R3} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (hNotP : ¬ IsParallelepiped K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 3 → R3,
      K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) := by
  obtain ⟨d, _, hill⟩ := lassak_1984_three_opposite_pairs hK hsymm hNotP
  exact symmetric_covering_of_three_pairs hK hsymm hill

/-- Lower bound `c_±(K) ≥ 6`: two pairs of opposite directions can never illuminate any 3D convex body. -/
theorem two_opposite_pairs_insufficient
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (u₁ u₂ : R3) :
    ∃ x ∈ frontier K,
      ¬ Illuminates K u₁ x ∧ ¬ Illuminates K (-u₁) x ∧
      ¬ Illuminates K u₂ x ∧ ¬ Illuminates K (-u₂) x := by
  -- `span {u₁, u₂}` has dimension ≤ 2 < 3, so its orthogonal complement contains a nonzero `n`
  let P : Submodule ℝ R3 := Submodule.span ℝ ({u₁, u₂} : Set R3)
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    have hfin3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hle2 : Module.finrank ℝ P ≤ 2 := by
      have hcard : ({u₁, u₂} : Finset R3).card ≤ 2 := Finset.card_le_two
      have h1 : P = Submodule.span ℝ (({u₁, u₂} : Finset R3) : Set R3) := by simp [P]
      rw [h1]
      exact (finrank_span_le_card _).trans (by simpa using hcard)
    rw [htop, finrank_top] at hle2
    omega
  have horth_ne : Pᗮ ≠ ⊥ := by
    intro hbot
    apply hP_ne_top
    have h := Submodule.orthogonal_orthogonal P
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h
    exact h.symm
  obtain ⟨n, hnP, hn_ne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hnu1 : inner ℝ n u₁ = 0 := by
    rw [real_inner_comm]; exact hnP u₁ (Submodule.subset_span (by simp))
  have hnu2 : inner ℝ n u₂ = 0 := by
    rw [real_inner_comm]; exact hnP u₂ (Submodule.subset_span (by simp))
  -- Maximize `inner n x` on the compact convex body `K`
  obtain ⟨x, hxK, hxmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  have hnx_pos : 0 < inner ℝ n x := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne'
    have hmem : (r / (2 * ‖n‖)) • n ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnn.ne']
      linarith
    have hle := hxmax hmem
    change inner ℝ n ((r / (2 * ‖n‖)) • n) ≤ inner ℝ n x at hle
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hx_fr : x ∈ frontier K := by
    rw [convexBody_frontier_eq hK]
    refine ⟨hxK, fun hxint => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne'
    have hmem : x + (r / (2 * ‖n‖)) • n ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnn.ne']
      linarith
    have hle := hxmax hmem
    change inner ℝ n (x + (r / (2 * ‖n‖)) • n) ≤ inner ℝ n x at hle
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have : 0 < r / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
    linarith
  let y₀ : R3 := (inner ℝ n x)⁻¹ • n
  have hy₀_face : y₀ ∈ activeFace K x := by
    refine ⟨fun z hz => ?_, ?_⟩
    · dsimp only [y₀]; rw [real_inner_smul_left]
      have hle : inner ℝ n z ≤ inner ℝ n x := hxmax hz
      calc (inner ℝ n x)⁻¹ * inner ℝ n z ≤ (inner ℝ n x)⁻¹ * inner ℝ n x :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnx_pos.le)
        _ = 1 := inv_mul_cancel₀ hnx_pos.ne'
    · dsimp only [y₀]; rw [real_inner_smul_left, inv_mul_cancel₀ hnx_pos.ne']
  have hnot_orth : ∀ u : R3, inner ℝ n u = 0 → ¬ Illuminates K u x := by
    intro u hnu hu
    have hlt := (illuminates_iff_activeFace hK h0 hx_fr hu.1).mp hu y₀ hy₀_face
    dsimp only [y₀] at hlt
    rw [real_inner_smul_left, hnu, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨x, hx_fr, hnot_orth u₁ hnu1, hnot_orth (-u₁) (by rw [inner_neg_right, hnu1, neg_zero]),
    hnot_orth u₂ hnu2, hnot_orth (-u₂) (by rw [inner_neg_right, hnu2, neg_zero])⟩

end

end Lassak
end Hadwiger3D
