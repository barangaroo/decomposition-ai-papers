import Solution.Lassak.RigidityAndMain

open Set Metric Filter Finset
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Asym7

open Lassak

noncomputable section

/-! ### Asymmetric 2π-periodicity of the radial shadow curve and `curveVar` -/

lemma uVec_add_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + 2 * Real.pi) = uVec e1 e2 θ := by
  unfold uVec
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma radialShadowProj_add_two_pi (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + 2 * Real.pi) = radialShadowProj K w e1 e2 θ := by
  unfold radialShadowProj
  rw [uVec_add_two_pi]

lemma radialShadowCurve_add_two_pi_asym (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    radialShadowCurve K w e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w e1 e2 θ := by
  unfold radialShadowCurve
  rw [radialShadowProj_add_two_pi]

lemma radialShadowCurve_add_int_two_pi (K : Set R3) (w : R3) (e1 e2 : Perp w)
    (k : ℤ) (θ : ℝ) :
    radialShadowCurve K w e1 e2 (θ + (k : ℝ) * (2 * Real.pi)) =
      radialShadowCurve K w e1 e2 θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
        (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, radialShadowCurve_add_two_pi_asym]; exact ih
  | pred n ih =>
    have h1 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [← radialShadowCurve_add_two_pi_asym, h1]; exact ih

lemma radialShadowProj_add_int_two_pi (K : Set R3) (w : R3) (e1 e2 : Perp w)
    (k : ℤ) (θ : ℝ) :
    radialShadowProj K w e1 e2 (θ + (k : ℝ) * (2 * Real.pi)) =
      radialShadowProj K w e1 e2 θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
        (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, radialShadowProj_add_two_pi]; exact ih
  | pred n ih =>
    have h1 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [← radialShadowProj_add_two_pi, h1]; exact ih

lemma curveVar_shift_two_pi (S : Set R3) {γ : ℝ → R3}
    (hγ : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) (a b : ℝ) :
    curveVar S γ (a + 2 * Real.pi) (b + 2 * Real.pi) = curveVar S γ a b := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i - 2 * Real.pi
    have ht'_mono : Monotone t' := fun i j hij => sub_le_sub_right (ht hij) _
    have ht'_mem : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by dsimp only [t']; linarith [(htab i).1], by dsimp only [t']; linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge S (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge S (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : t i.succ = t' i.succ + 2 * Real.pi := by simp [t']
      have h2 : t i.castSucc = t' i.castSucc + 2 * Real.pi := by simp [t']
      rw [h1, h2, hγ, hγ]
    rw [hsum]
    exact curveVar_sum_le S γ ht'_mono ht'_mem
  · rw [curveVar_le_iff]
    intro n t ht htab
    let t' : Fin (n + 1) → ℝ := fun i => t i + 2 * Real.pi
    have ht'_mono : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have ht'_mem : ∀ i, t' i ∈ Set.Icc (a + 2 * Real.pi) (b + 2 * Real.pi) := fun i =>
      ⟨by dsimp only [t']; linarith [(htab i).1], by dsimp only [t']; linarith [(htab i).2]⟩
    have hsum : ∑ i : Fin n, ENNReal.ofReal (gauge S (γ (t i.succ) - γ (t i.castSucc))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge S (γ (t' i.succ) - γ (t' i.castSucc))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t', hγ]
    rw [hsum]
    exact curveVar_sum_le S γ ht'_mono ht'_mem

lemma curveVar_period_two_pi_eq {S : Set R3} (hS : IsConvexBody S) (h0 : (0 : R3) ∈ interior S)
    {γ : ℝ → R3} (hγ : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) (t₀ : ℝ) :
    curveVar S γ t₀ (t₀ + 2 * Real.pi) = curveVar S γ 0 (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hshift_k : ∀ (k : ℤ) (a b : ℝ),
      curveVar S γ (a + (k : ℝ) * (2 * Real.pi)) (b + (k : ℝ) * (2 * Real.pi)) =
        curveVar S γ a b := by
    intro k a b
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (a + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      have h2 : b + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (b + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, h2, curveVar_shift_two_pi S hγ]; exact ih
    | pred n ih =>
      have h1 : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          a + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have h2 : b + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          b + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← curveVar_shift_two_pi S hγ, h1, h2]; exact ih
  let k : ℤ := ⌊t₀ / (2 * Real.pi)⌋
  let s : ℝ := t₀ - (k : ℝ) * (2 * Real.pi)
  have hs0 : 0 ≤ s := by
    dsimp only [s, k]
    have := Int.floor_le (t₀ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; linarith
  have hs1 : s < 2 * Real.pi := by
    dsimp only [s, k]
    have := Int.lt_floor_add_one (t₀ / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; linarith
  have hteq : curveVar S γ t₀ (t₀ + 2 * Real.pi) = curveVar S γ s (s + 2 * Real.pi) := by
    have h1 : t₀ = s + (k : ℝ) * (2 * Real.pi) := by dsimp only [s]; ring
    have h2 : s + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        (s + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [h1, h2, hshift_k k s (s + 2 * Real.pi)]
  rw [hteq]
  have h1 := curveVar_add hS h0 γ hs1.le (by linarith : 2 * Real.pi ≤ s + 2 * Real.pi)
  have h2 : curveVar S γ (2 * Real.pi) (s + 2 * Real.pi) = curveVar S γ 0 s := by
    have := curveVar_shift_two_pi S hγ 0 s
    simpa [add_comm] using this
  have h3 := curveVar_add hS h0 γ hs0 hs1.le
  rw [h1, h2, h3, add_comm]

/-! ### Asymmetric 2π-period Reach Function `reachAsym` -/

/-- No single direction can illuminate the entire shadow boundary `Σ(K, w)` of a 3D convex body. -/
lemma not_single_dir_illuminates_shadowBoundary {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {w : S2} (u : R3) :
    ∃ x ∈ shadowBoundary K w.1, ¬ Illuminates K u x := by
  have hfin2 : Module.finrank ℝ (Perp w.1) = 2 := SegmentFreeAux.finrank_perp_eq_two w
  let pu : Perp w.1 := piW w.1 u
  let S_sub : Submodule ℝ (Perp w.1) := Submodule.span ℝ ({pu} : Set (Perp w.1))
  have hS_ne_top : S_sub ≠ ⊤ := by
    intro htop
    have hle1 : Module.finrank ℝ S_sub ≤ 1 := by
      by_cases hpu : pu = 0
      · rw [show S_sub = ⊥ by simp [S_sub, hpu], finrank_bot]; norm_num
      · exact (finrank_span_singleton hpu).le
    rw [htop, finrank_top, hfin2] at hle1
    omega
  have horth_ne : S_subᗮ ≠ ⊥ := by
    intro hbot
    apply hS_ne_top
    have h := Submodule.orthogonal_orthogonal S_sub
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h
    exact h.symm
  obtain ⟨n, hn_orth, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hn_pu : inner ℝ n pu = 0 := by
    rw [real_inner_comm]
    exact hn_orth pu (Submodule.subset_span (mem_singleton pu))
  have hinner_n : ∀ z : R3, inner ℝ (n : R3) z = inner ℝ n (piW w.1 z) := by
    intro z
    have hsame : piW w.1 z = piW w.1 (piW w.1 z : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
    obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w z (piW w.1 z : R3)).mp hsame
    have hz : z = (piW w.1 z : R3) + s • w.1 := eq_add_of_sub_eq' hs
    conv_lhs => rw [hz]
    rw [inner_add_right, real_inner_smul_right]
    have hnw : inner ℝ (n : R3) w.1 = 0 := by
      rw [real_inner_comm]
      exact n.2 w.1 (Submodule.subset_span (mem_singleton w.1))
    rw [hnw, mul_zero, add_zero]; rfl
  have hnu : inner ℝ (n : R3) u = 0 := by
    rw [hinner_n u]; exact hn_pu
  let D : Set (Perp w.1) := piW w.1 '' K
  have hD_comp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have hD_ne : D.Nonempty := hK.nonempty.image _
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  obtain ⟨p₀, hp₀D, hp₀_max⟩ := hD_comp.exists_isMaxOn hD_ne
    (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  have hnp₀_pos : 0 < inner ℝ n p₀ := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0D)
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    have hmem : (r / (2 * ‖n‖)) • n ∈ D := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnn.ne']
      linarith
    have hle := hp₀_max hmem
    change inner ℝ n ((r / (2 * ‖n‖)) • n) ≤ inner ℝ n p₀ at hle
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hp₀_fr : p₀ ∈ frontier D := by
    rw [hD_comp.isClosed.frontier_eq]
    refine ⟨hp₀D, fun hp₀_int => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    have hmem : p₀ + (r / (2 * ‖n‖)) • n ∈ D := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnn.ne']
      linarith
    have hle := hp₀_max hmem
    change inner ℝ n (p₀ + (r / (2 * ‖n‖)) • n) ≤ inner ℝ n p₀ at hle
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have : 0 < r / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
    linarith
  obtain ⟨x₀, hx₀K, hx₀_proj⟩ := hp₀D
  have hx₀_sb : x₀ ∈ shadowBoundary K w.1 :=
    mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hx₀K (hx₀_proj.symm ▸ hp₀_fr)
  let y₀ : R3 := (inner ℝ n p₀)⁻¹ • (n : R3)
  have hy₀_face : y₀ ∈ activeFace K x₀ := by
    refine ⟨fun z hzK => ?_, ?_⟩
    · dsimp only [y₀]
      rw [real_inner_smul_left, hinner_n z]
      have hle : inner ℝ n (piW w.1 z) ≤ inner ℝ n p₀ := hp₀_max ⟨z, hzK, rfl⟩
      calc (inner ℝ n p₀)⁻¹ * inner ℝ n (piW w.1 z) ≤ (inner ℝ n p₀)⁻¹ * inner ℝ n p₀ :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnp₀_pos.le)
        _ = 1 := inv_mul_cancel₀ hnp₀_pos.ne'
    · dsimp only [y₀]
      rw [real_inner_smul_left, hinner_n x₀, hx₀_proj, inv_mul_cancel₀ hnp₀_pos.ne']
  refine ⟨x₀, hx₀_sb, fun hill => ?_⟩
  have hlt := (illuminates_iff_activeFace hK h0 hx₀_sb.1 hill.1).mp hill y₀ hy₀_face
  dsimp only [y₀] at hlt
  rw [real_inner_smul_left, hnu, mul_zero] at hlt
  exact lt_irrefl 0 hlt

/-- No full-period arc `[a, a + 2π]` of the radial shadow curve is illuminable by one direction. -/
lemma not_arcIllum_full_period {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (a : ℝ) : ¬ ArcIllum K (radialShadowCurve K w.1 e1 e2) a (a + 2 * Real.pi) := by
  let γ := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  rintro ⟨u, hu⟩
  obtain ⟨x, hx_sb, hx_not⟩ := not_single_dir_illuminates_shadowBoundary hK h0 (w := w) u
  rw [← hspec.2.1] at hx_sb
  obtain ⟨θ, _, rfl⟩ := hx_sb
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ - a) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_eq : γ θ' = γ θ := by
    have h1 : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [h1]; exact (radialShadowCurve_add_int_two_pi K w.1 e1 e2 k θ').symm
  have hθ'_lo : a ≤ θ' := by
    dsimp only [θ', k]; have := Int.floor_le ((θ - a) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; linarith
  have hθ'_hi : θ' ≤ a + 2 * Real.pi := by
    dsimp only [θ', k]; have := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; linarith
  apply hx_not
  change Illuminates K u (γ θ)
  rw [← hθ'_eq]
  exact hu θ' ⟨hθ'_lo, hθ'_hi⟩

/-- Asymmetric reach function `R(a) = sup {b ∈ [a, a + 2π] : ArcIllum K γ a b}`. -/
def reachAsym (K : Set R3) (γ : ℝ → R3) (a : ℝ) : ℝ :=
  sSup {b : ℝ | b ∈ Set.Icc a (a + 2 * Real.pi) ∧ ArcIllum K γ a b}

lemma arcIllum_shift_two_pi {K : Set R3} {γ : ℝ → R3}
    (hγ_2pi : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) (a b : ℝ) :
    ArcIllum K γ (a + 2 * Real.pi) (b + 2 * Real.pi) ↔ ArcIllum K γ a b := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun θ hθ => ?_⟩
    have h := hu (θ + 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rwa [hγ_2pi θ] at h
  · rintro ⟨u, hu⟩
    refine ⟨u, fun θ hθ => ?_⟩
    have h := hu (θ - 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have heq : θ = (θ - 2 * Real.pi) + 2 * Real.pi := by ring
    rwa [heq, hγ_2pi]

/-- Full specification of the asymmetric `2π`-periodic reach map `reachAsym`. -/
lemma reachAsym_spec {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_2pi : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hnot_full : ∀ a, ¬ ArcIllum K γ a (a + 2 * Real.pi)) :
    (∀ a, a < reachAsym K γ a ∧ reachAsym K γ a ≤ a + 2 * Real.pi) ∧
    (Monotone (reachAsym K γ)) ∧
    (∀ a, reachAsym K γ (a + 2 * Real.pi) = reachAsym K γ a + 2 * Real.pi) ∧
    (∀ a, ¬ ArcIllum K γ a (reachAsym K γ a)) ∧
    (∀ a b, a ≤ b → b < reachAsym K γ a → ArcIllum K γ a b) ∧
    (∀ a c, c < reachAsym K γ a → ∃ δ > 0, c < reachAsym K γ (a - δ)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let S : ℝ → Set ℝ := fun a => {b : ℝ | b ∈ Set.Icc a (a + 2 * Real.pi) ∧ ArcIllum K γ a b}
  have hSne : ∀ a, (S a).Nonempty := fun a =>
    ⟨a, ⟨le_rfl, by linarith⟩, arcIllum_self hK h0 hγ_fr a⟩
  have hSbdd : ∀ a, BddAbove (S a) := fun a => ⟨a + 2 * Real.pi, fun b hb => hb.1.2⟩
  have hlt_reach : ∀ a, a < reachAsym K γ a := fun a => by
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr le_rfl (arcIllum_self hK h0 hγ_fr a)
    let b : ℝ := a + min δ (2 * Real.pi)
    have hb_gt : a < b := by dsimp only [b]; linarith [lt_min hδ h2pi]
    have hb_mem : b ∈ S a := by
      refine ⟨⟨hb_gt.le, by dsimp only [b]; linarith [min_le_right δ (2 * Real.pi)]⟩, ?_⟩
      exact arcIllum_mono (by linarith) (by dsimp only [b]; linarith [min_le_left δ (2 * Real.pi)]) hδ_ill
    exact lt_of_lt_of_le hb_gt (le_csSup (hSbdd a) hb_mem)
  have hle_2pi : ∀ a, reachAsym K γ a ≤ a + 2 * Real.pi := fun a =>
    csSup_le (hSne a) fun b hb => hb.1.2
  have hill_of_lt : ∀ a b, a ≤ b → b < reachAsym K γ a → ArcIllum K γ a b := by
    intro a b hab hlt
    obtain ⟨b', hb'_mem, hb'_gt⟩ := exists_lt_of_lt_csSup (hSne a) hlt
    exact arcIllum_mono le_rfl hb'_gt.le hb'_mem.2
  have hmono : Monotone (reachAsym K γ) := by
    intro a₁ a₂ ha
    apply csSup_le (hSne a₁)
    intro b hb
    by_cases hba₂ : b ≤ a₂
    · exact hba₂.trans (hlt_reach a₂).le
    · push Not at hba₂
      apply le_csSup (hSbdd a₂)
      exact ⟨⟨hba₂.le, by linarith [hb.1.2, ha]⟩, arcIllum_mono ha le_rfl hb.2⟩
  have hadd_2pi : ∀ a, reachAsym K γ (a + 2 * Real.pi) = reachAsym K γ a + 2 * Real.pi := by
    intro a
    have heq : S (a + 2 * Real.pi) = (fun b => b + 2 * Real.pi) '' S a := by
      ext y; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hill⟩
        refine ⟨y - 2 * Real.pi, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
        have heq1 : y = (y - 2 * Real.pi) + 2 * Real.pi := by ring
        rw [heq1] at hill
        exact (arcIllum_shift_two_pi hγ_2pi a (y - 2 * Real.pi)).mp hill
      · rintro ⟨b, ⟨⟨h1, h2⟩, hill⟩, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, (arcIllum_shift_two_pi hγ_2pi a b).mpr hill⟩
    change sSup (S (a + 2 * Real.pi)) = sSup (S a) + 2 * Real.pi
    rw [heq]
    apply le_antisymm
    · apply csSup_le ((hSne a).image _)
      rintro _ ⟨b, hb, rfl⟩
      linarith [le_csSup (hSbdd a) hb]
    · rw [← le_sub_iff_add_le]
      apply csSup_le (hSne a)
      intro b hb
      rw [le_sub_iff_add_le]
      exact le_csSup (by rw [← heq]; exact hSbdd (a + 2 * Real.pi)) (mem_image_of_mem _ hb)
  have hnot_reach : ∀ a, ¬ ArcIllum K γ a (reachAsym K γ a) := by
    intro a hill
    have hlt_2pi : reachAsym K γ a < a + 2 * Real.pi := by
      apply lt_of_le_of_ne (hle_2pi a)
      intro heq
      rw [heq] at hill
      exact hnot_full a hill
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr (hlt_reach a).le hill
    let b : ℝ := min (reachAsym K γ a + δ) (a + 2 * Real.pi)
    have hb_gt : reachAsym K γ a < b := lt_min (by linarith) hlt_2pi
    have hb_mem : b ∈ S a :=
      ⟨⟨(hlt_reach a).le.trans hb_gt.le, min_le_right _ _⟩,
       arcIllum_mono (by linarith) (min_le_left _ _) hδ_ill⟩
    have hle : b ≤ reachAsym K γ a := le_csSup (hSbdd a) hb_mem
    linarith
  have hleft_cont : ∀ a c, c < reachAsym K γ a → ∃ δ > 0, c < reachAsym K γ (a - δ) := by
    intro a c hc
    let b : ℝ := max a ((c + reachAsym K γ a) / 2)
    have hba : a ≤ b := le_max_left _ _
    have hbc : c < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbr : b < reachAsym K γ a := max_lt (hlt_reach a) (by linarith)
    have hill : ArcIllum K γ a b := hill_of_lt a b hba hbr
    obtain ⟨δ, hδ, hδ_ill⟩ := arcIllum_open_extend hK h0 hγ_cont hγ_fr hba hill
    let δ' : ℝ := min δ ((a + 2 * Real.pi - b) / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith [hle_2pi a])
    refine ⟨δ', hδ', ?_⟩
    have hb_mem : b ∈ S (a - δ') := by
      refine ⟨⟨by linarith, by dsimp only [δ']; linarith [min_le_right δ ((a + 2 * Real.pi - b) / 2)]⟩, ?_⟩
      exact arcIllum_mono (by dsimp only [δ']; linarith [min_le_left δ ((a + 2 * Real.pi - b) / 2)])
        (by linarith) hδ_ill
    exact lt_of_lt_of_le hbc (le_csSup (hSbdd (a - δ')) hb_mem)
  exact ⟨fun a => ⟨hlt_reach a, hle_2pi a⟩, hmono, hadd_2pi, hnot_reach, hill_of_lt, hleft_cont⟩

/-- General stepping lemma: if `R` is strictly increasing above the diagonal, monotone, and
left-continuous, and `t₀ < target < R^[k + 1] t₀`, then there is a nondecreasing chain
`s 0 = t₀ ≤ s 1 ≤ ... ≤ s (k + 1) = target` with `s (i + 1) < R (s i)`. -/
lemma exists_chain_of_iter_gt {R : ℝ → ℝ}
    (hgt : ∀ a, a < R a) (hmono : Monotone R)
    (hleft : ∀ a c, c < R a → ∃ δ > 0, c < R (a - δ)) :
    ∀ (k : ℕ) (t₀ target : ℝ), t₀ < target → target < R^[k + 1] t₀ →
      ∃ s : Fin (k + 2) → ℝ, s 0 = t₀ ∧ s (Fin.last (k + 1)) = target ∧
        ∀ i : Fin (k + 1), s i.castSucc ≤ s i.succ ∧ s i.succ < R (s i.castSucc) := by
  intro k
  induction k with
  | zero =>
    intro t₀ target hlt hR
    refine ⟨![t₀, target], rfl, rfl, fun i => ?_⟩
    fin_cases i
    exact ⟨hlt.le, hR⟩
  | succ k ih =>
    intro t₀ target hlt hR
    have hR_eq : R^[k + 2] t₀ = R (R^[k + 1] t₀) := Function.iterate_succ_apply' R (k + 1) t₀
    rw [hR_eq] at hR
    have ht_lt_iter : t₀ < R^[k + 1] t₀ := by
      have hinc : ∀ m : ℕ, t₀ < R^[m + 1] t₀ := by
        intro m
        induction m with
        | zero => exact hgt t₀
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact ihm.trans (hgt _)
      exact hinc k
    by_cases hcase : target < R^[k + 1] t₀
    · obtain ⟨s, hs0, hslast, hsstep⟩ := ih t₀ target hlt hcase
      let s' : Fin (k + 3) → ℝ := fun i =>
        if h : i.val ≤ k + 1 then s ⟨i.val, Nat.lt_succ_of_le h⟩ else target
      refine ⟨s', by simp [s', hs0], by simp [s'], fun i => ?_⟩
      by_cases hi : i.val < k + 1
      · have h1 : i.castSucc.val ≤ k + 1 := hi.le
        have h2 : i.succ.val ≤ k + 1 := hi
        simp only [s', h1, h2, ↓reduceDIte]
        exact hsstep ⟨i.val, hi⟩
      · have hieq : i.val = k + 1 := by omega
        have h1 : i.castSucc.val ≤ k + 1 := by simp [hieq]
        have h2 : ¬ i.succ.val ≤ k + 1 := by simp [hieq]
        simp only [s', h1, h2, ↓reduceDIte]
        have heq_last : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
          ext; exact hieq
        rw [heq_last, hslast]
        exact ⟨le_rfl, hgt target⟩
    · push Not at hcase
      obtain ⟨δ, hδ, hδ_gt⟩ := hleft (R^[k + 1] t₀) target hR
      let mid : ℝ := max ((t₀ + R^[k + 1] t₀) / 2) (R^[k + 1] t₀ - δ)
      have hmid_gt : t₀ < mid := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hmid_lt : mid < R^[k + 1] t₀ := max_lt (by linarith) (by linarith)
      have hmid_le : mid ≤ target := hmid_lt.le.trans hcase
      have htarget_lt_Rmid : target < R mid := lt_of_lt_of_le hδ_gt (hmono (le_max_right _ _))
      obtain ⟨s, hs0, hslast, hsstep⟩ := ih t₀ mid hmid_gt hmid_lt
      let s' : Fin (k + 3) → ℝ := fun i =>
        if h : i.val ≤ k + 1 then s ⟨i.val, Nat.lt_succ_of_le h⟩ else target
      refine ⟨s', by simp [s', hs0], by simp [s'], fun i => ?_⟩
      by_cases hi : i.val < k + 1
      · have h1 : i.castSucc.val ≤ k + 1 := hi.le
        have h2 : i.succ.val ≤ k + 1 := hi
        simp only [s', h1, h2, ↓reduceDIte]
        exact hsstep ⟨i.val, hi⟩
      · have hieq : i.val = k + 1 := by omega
        have h1 : i.castSucc.val ≤ k + 1 := by simp [hieq]
        have h2 : ¬ i.succ.val ≤ k + 1 := by simp [hieq]
        simp only [s', h1, h2, ↓reduceDIte]
        have heq_last : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
          ext; exact hieq
        rw [heq_last, hslast]
        exact ⟨hmid_le, htarget_lt_Rmid⟩

/-- If `R^[5] t₀ > t₀ + 2π`, then `Σ(K, w)` is illuminated by 5 nonzero directions. -/
theorem five_cut_of_iter5_gt {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {t₀ : ℝ} (hgt : t₀ + 2 * Real.pi < (reachAsym K (radialShadowCurve K w.1 e1 e2))^[5] t₀) :
    ∃ u : Fin 5 → R3, ∀ x ∈ shadowBoundary K w.1, ∃ i : Fin 5, Illuminates K (u i) x := by
  let γ := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_2pi : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := radialShadowCurve_add_two_pi_asym K w.1 e1 e2
  obtain ⟨hbnd, hmono, _, _, hill_of_lt, hleft⟩ :=
    reachAsym_spec hK h0 hspec.1 hγ_fr hγ_2pi (not_arcIllum_full_period hK h0 hw horth)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨s, hs0, hslast, hsstep⟩ :=
    exists_chain_of_iter_gt (fun a => (hbnd a).1) hmono hleft 4 t₀ (t₀ + 2 * Real.pi)
      (by linarith) hgt
  have hill : ∀ i : Fin 5, ArcIllum K γ (s i.castSucc) (s i.succ) := fun i =>
    hill_of_lt (s i.castSucc) (s i.succ) (hsstep i).1 (hsstep i).2
  choose u hu using hill
  refine ⟨u, fun x hx => ?_⟩
  rw [← hspec.2.1] at hx
  obtain ⟨θ, _, rfl⟩ := hx
  let k : ℤ := ⌊(θ - t₀) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_eq : γ θ' = γ θ := by
    have h1 : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [h1]; exact (radialShadowCurve_add_int_two_pi K w.1 e1 e2 k θ').symm
  have hθ'_lo : t₀ ≤ θ' := by
    dsimp only [θ', k]; have := Int.floor_le ((θ - t₀) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; linarith
  have hθ'_hi : θ' ≤ t₀ + 2 * Real.pi := by
    dsimp only [θ', k]; have := Int.lt_floor_add_one ((θ - t₀) / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; linarith
  change ∃ i : Fin 5, Illuminates K (u i) (γ θ)
  rw [← hθ'_eq]
  by_cases h1 : θ' ≤ s 1
  · exact ⟨0, hu 0 θ' ⟨hs0.symm ▸ hθ'_lo, h1⟩⟩
  · by_cases h2 : θ' ≤ s 2
    · exact ⟨1, hu 1 θ' ⟨le_of_not_ge h1, h2⟩⟩
    · by_cases h3 : θ' ≤ s 3
      · exact ⟨2, hu 2 θ' ⟨le_of_not_ge h2, h3⟩⟩
      · by_cases h4 : θ' ≤ s 4
        · exact ⟨3, hu 3 θ' ⟨le_of_not_ge h3, h4⟩⟩
        · exact ⟨4, hu 4 θ' ⟨le_of_not_ge h4, hslast.symm ▸ hθ'_hi⟩⟩

/-- If `R^[6] t₀ ≤ t₀ + 2π`, then the halved-difference length of `γ` is at least `12`. -/
theorem curveVar_ge_twelve_of_iter6_le {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {t₀ : ℝ} (hle : (reachAsym K (radialShadowCurve K w.1 e1 e2))^[6] t₀ ≤ t₀ + 2 * Real.pi) :
    (12 : ℝ≥0∞) ≤ curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) := by
  let γ := radialShadowCurve K w.1 e1 e2
  let S := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hγ_fr : ∀ θ, γ θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_2pi : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := radialShadowCurve_add_two_pi_asym K w.1 e1 e2
  obtain ⟨hbnd, _, _, hnot_reach, _, _⟩ :=
    reachAsym_spec hK h0 hspec.1 hγ_fr hγ_2pi (not_arcIllum_full_period hK h0 hw horth)
  let R := reachAsym K γ
  have hstep_ge2 : ∀ a : ℝ, (2 : ℝ≥0∞) ≤ curveVar S γ a (R a) := by
    intro a
    by_contra hlt
    push Not at hlt
    exact hnot_reach a (illuminate_short_curve hK h0 (hbnd a).1 hspec.1.continuousOn
      (fun θ _ => hγ_fr θ) hlt)
  have hiter_ge : ∀ m : ℕ, (2 * (m : ℝ≥0∞)) ≤ curveVar S γ t₀ (R^[m] t₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmono_iter : t₀ ≤ R^[m] t₀ := by
        clear ih
        induction m with
        | zero => exact le_rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact ihk.trans (hbnd _).1.le
      rw [Function.iterate_succ_apply', curveVar_add hS hS0 γ hmono_iter (hbnd _).1.le]
      calc 2 * ((m + 1 : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) + 2 := by push_cast; ring
        _ ≤ curveVar S γ t₀ (R^[m] t₀) + curveVar S γ (R^[m] t₀) (R (R^[m] t₀)) :=
          add_le_add ih (hstep_ge2 _)
  have h12 : (12 : ℝ≥0∞) = 2 * ((6 : ℕ) : ℝ≥0∞) := by norm_num
  rw [h12, ← curveVar_period_two_pi_eq hS hS0 hγ_2pi t₀]
  exact (hiter_ge 6).trans (curveVar_mono_subinterval S γ le_rfl hle)

/-! ### Asymmetric 3-Point Circle-Map Theorem -/

/-- **Asymmetric 3-Point Circle-Map Theorem**: Under `(H1) ∀ t, R^[5] t ≤ t + 2π` and
`(H2) ∀ t, t + 2π < R^[6] t`, for any three angles `a < b < c < a + 2π`, at least one of the
three open arcs `(a, b)`, `(b, c)`, `(c, a + 2π)` contains a compact unilluminable subarc. -/
theorem asymmetric_three_point_circle_map {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K)
    {γ : ℝ → R3} (hγ_cont : Continuous γ) (hγ_fr : ∀ θ, γ θ ∈ frontier K)
    (hγ_2pi : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hnot_full : ∀ a, ¬ ArcIllum K γ a (a + 2 * Real.pi))
    (hH1 : ∀ t, (reachAsym K γ)^[5] t ≤ t + 2 * Real.pi)
    (hH2 : ∀ t, t + 2 * Real.pi < (reachAsym K γ)^[6] t)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c < a + 2 * Real.pi) :
    (∃ u v, a < u ∧ u ≤ v ∧ v < b ∧ ¬ ArcIllum K γ u v) ∨
    (∃ u v, b < u ∧ u ≤ v ∧ v < c ∧ ¬ ArcIllum K γ u v) ∨
    (∃ u v, c < u ∧ u ≤ v ∧ v < a + 2 * Real.pi ∧ ¬ ArcIllum K γ u v) := by
  let R := reachAsym K γ
  obtain ⟨hbnd, hmono, hadd_2pi, _, _, hleft⟩ :=
    reachAsym_spec hK h0 hγ_cont hγ_fr hγ_2pi hnot_full
  by_contra hnone
  push Not at hnone
  obtain ⟨hI1, hI2, hI3⟩ := hnone
  have hge_of_no_unillum : ∀ x y : ℝ, x < y → y ≤ x + 2 * Real.pi →
      (∀ u v, x < u → u ≤ v → v < y → ArcIllum K γ u v) →
      ∀ s, x < s → y ≤ R s := by
    intro x y hxy hy2pi hall s hs
    by_cases hsy : s < y
    · apply le_of_forall_pos_le_add
      intro ε hε
      let v : ℝ := max s (y - ε)
      have hvs : s ≤ v := le_max_left _ _
      have hvy : v < y := max_lt hsy (by linarith)
      have hvill : ArcIllum K γ s v := hall s v hs hvs hvy
      have hv_le_R : v ≤ R s :=
        le_csSup ⟨s + 2 * Real.pi, fun z hz => hz.1.2⟩
          ⟨⟨hvs, hvy.le.trans (hy2pi.trans (by linarith))⟩, hvill⟩
      linarith [le_max_right s (y - ε)]
    · linarith [(hbnd s).1]
  have hR_a : ∀ s, a < s → b ≤ R s := hge_of_no_unillum a b hab (by linarith) hI1
  have hR_b : ∀ s, b < s → c ≤ R s := hge_of_no_unillum b c hbc (by linarith) hI2
  have hR_c : ∀ s, c < s → a + 2 * Real.pi ≤ R s := hge_of_no_unillum c (a + 2 * Real.pi) hca (by linarith) hI3
  have hleft2 : ∀ x y, y < R (R x) → ∃ δ > 0, y < R (R (x - δ)) := by
    intro x y hy
    obtain ⟨δ₁, hδ₁, h1⟩ := hleft (R x) y hy
    obtain ⟨δ₂, hδ₂, h2⟩ := hleft x (R x - δ₁) (by linarith)
    exact ⟨δ₂, hδ₂, lt_of_lt_of_le h1 (hmono h2.le)⟩
  have hgt_one : b < R (R a) ∨ c < R (R b) ∨ a + 2 * Real.pi < R (R c) := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have hle6 : R^[6] a ≤ a + 2 * Real.pi := by
      change R (R (R (R (R (R a))))) ≤ a + 2 * Real.pi
      exact (hmono (hmono (hmono (hmono h1)))).trans ((hmono (hmono h2)).trans h3)
    linarith [hH2 a]
  rcases hgt_one with h1 | h2 | h3
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft2 a b h1
    have h3s : c ≤ R (R (R (a - δ))) := hR_b _ hδ_gt
    have h4s : c < R (R (R (R (a - δ)))) := lt_of_le_of_lt h3s (hbnd _).1
    have h5s : a + 2 * Real.pi ≤ R^[5] (a - δ) := hR_c _ h4s
    linarith [hH1 (a - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft2 b c h2
    have h3s : a + 2 * Real.pi ≤ R (R (R (b - δ))) := hR_c _ hδ_gt
    have h4s : a + 2 * Real.pi < R (R (R (R (b - δ)))) := lt_of_le_of_lt h3s (hbnd _).1
    have h5s : b + 2 * Real.pi ≤ R^[5] (b - δ) := by
      have hsh : a < R (R (R (R (b - δ)))) - 2 * Real.pi := by linarith
      have h := hR_a _ hsh
      have heq : R^[5] (b - δ) = R (R (R (R (R (b - δ)))) - 2 * Real.pi) + 2 * Real.pi := by
        change R (R (R (R (R (b - δ))))) = _
        have h' := hadd_2pi (R (R (R (R (b - δ)))) - 2 * Real.pi)
        simpa using h'
      linarith
    linarith [hH1 (b - δ)]
  · obtain ⟨δ, hδ, hδ_gt⟩ := hleft2 c (a + 2 * Real.pi) h3
    have h3s : b + 2 * Real.pi ≤ R (R (R (c - δ))) := by
      have hsh : a < R (R (c - δ)) - 2 * Real.pi := by linarith
      have h := hR_a _ hsh
      have heq : R (R (R (c - δ))) = R (R (R (c - δ)) - 2 * Real.pi) + 2 * Real.pi := by
        have h' := hadd_2pi (R (R (c - δ)) - 2 * Real.pi)
        simpa using h'
      linarith
    have h4s : b + 2 * Real.pi < R (R (R (R (c - δ)))) := lt_of_le_of_lt h3s (hbnd _).1
    have h5s : c + 2 * Real.pi ≤ R^[5] (c - δ) := by
      have hsh : b < R (R (R (R (c - δ)))) - 2 * Real.pi := by linarith
      have h := hR_b _ hsh
      have heq : R^[5] (c - δ) = R (R (R (R (R (c - δ)))) - 2 * Real.pi) + 2 * Real.pi := by
        change R (R (R (R (R (c - δ))))) = _
        have h' := hadd_2pi (R (R (R (R (c - δ)))) - 2 * Real.pi)
        simpa using h'
      linarith
    linarith [hH1 (c - δ)]

/-! ### Discrete Reach Dichotomy for `n ≤ 10` -/

/-- **Discrete Reach Dichotomy (`n ≤ 10`)**: For any monotone, strictly advancing, `n`-periodic
discrete map `R : ℤ → ℤ` with `1 ≤ n ≤ 10`, if `∀ i, R^[5] i ≤ i + n - 1`, then there exists
an orbit start `a₀ : ℤ` with `R^[6] a₀ ≤ a₀ + n`. -/
theorem discrete_reach_dichotomy_le_10 {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (R : ℤ → ℤ) (hgt : ∀ i, i < R i) (_hmono : Monotone R)
    (hper : ∀ i, R (i + (n : ℤ)) = R i + (n : ℤ))
    (h5 : ∀ i, R^[5] i ≤ i + (n : ℤ) - 1) :
    ∃ a₀ : ℤ, R^[6] a₀ ≤ a₀ + (n : ℤ) := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hper_mul : ∀ (m : ℕ) (c : ℤ) (x : ℤ), R^[m] (x + c * (n : ℤ)) = R^[m] x + c * (n : ℤ) := by
    have hper_c : ∀ (c : ℤ) (x : ℤ), R (x + c * (n : ℤ)) = R x + c * (n : ℤ) := by
      intro c
      induction c using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have h1 : x + ((k : ℤ) + 1) * (n : ℤ) = (x + (k : ℤ) * (n : ℤ)) + (n : ℤ) := by ring
        rw [h1, hper, ih]; ring
      | pred k ih =>
        intro x
        have h1 : x + (-(k : ℤ) - 1) * (n : ℤ) + (n : ℤ) = x + (-(k : ℤ)) * (n : ℤ) := by ring
        have h2 := hper (x + (-(k : ℤ) - 1) * (n : ℤ))
        rw [h1, ih] at h2
        linarith
    intro m c
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hper_c]
  have hle_iter : ∀ (a b : ℕ) (x : ℤ), a ≤ b → R^[a] x ≤ R^[b] x := by
    intro a b x hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (hgt _).le
  let f : Fin (n + 1) → Fin n := fun k =>
    ⟨((R^[k.val] 0) % (n : ℤ)).toNat, by
      have h1 : 0 ≤ (R^[k.val] 0) % (n : ℤ) := Int.emod_nonneg _ hn_pos.ne'
      have h2 : (R^[k.val] 0) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
      omega⟩
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hordered : ∃ a b : Fin (n + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with h | h
    · exact ⟨j₁, j₂, h, hfeq⟩
    · exact ⟨j₂, j₁, h, hfeq.symm⟩
  obtain ⟨ja, jb, hjlt, hfab⟩ := hordered
  let a₀ : ℤ := R^[ja.val] 0
  let q : ℕ := jb.val - ja.val
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  have hRq_eq : R^[q] a₀ = R^[jb.val] 0 := by
    dsimp only [a₀, q]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjlt.le]
  have hmod_eq : R^[q] a₀ % (n : ℤ) = a₀ % (n : ℤ) := by
    have hval := congrArg Fin.val hfab
    dsimp only [f] at hval
    have h1 : 0 ≤ (R^[ja.val] 0) % (n : ℤ) := Int.emod_nonneg _ hn_pos.ne'
    have h2 : 0 ≤ (R^[jb.val] 0) % (n : ℤ) := Int.emod_nonneg _ hn_pos.ne'
    rw [hRq_eq]; dsimp only [a₀]
    omega
  have hdvd : (n : ℤ) ∣ (R^[q] a₀ - a₀) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
  obtain ⟨p, hp⟩ := hdvd
  have hRq_shift : R^[q] a₀ = a₀ + p * (n : ℤ) := by linarith
  have hlt_Rq : a₀ < R^[q] a₀ := by
    have h1 : a₀ < R^[1] a₀ := hgt a₀
    exact lt_of_lt_of_le h1 (hle_iter 1 q a₀ hq1)
  have hp1 : 1 ≤ p := by nlinarith
  have hiter_q : ∀ m : ℕ, R^[m * q] a₀ = a₀ + (m : ℤ) * p * (n : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : (m + 1) * q = q + m * q := by ring
      rw [heq, Function.iterate_add_apply, ih, hper_mul, hRq_shift]
      push_cast; ring
  have h5q_eq : R^[5 * q] a₀ = a₀ + 5 * p * (n : ℤ) := by
    simpa using hiter_q 5
  have h5q_le : R^[5 * q] a₀ ≤ a₀ + (q : ℤ) * ((n : ℤ) - 1) := by
    have hgen : ∀ m : ℕ, R^[m * 5] a₀ ≤ a₀ + (m : ℤ) * ((n : ℤ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have heq : (m + 1) * 5 = 5 + m * 5 := by ring
        rw [heq, Function.iterate_add_apply]
        have hstep := h5 (R^[m * 5] a₀)
        push_cast; linarith
    have hcomm : 5 * q = q * 5 := Nat.mul_comm 5 q
    rw [hcomm]; exact hgen q
  have h5pn_le : 5 * p * (n : ℤ) ≤ (q : ℤ) * ((n : ℤ) - 1) := by linarith
  have h5p_lt_q : 5 * p < (q : ℤ) := by nlinarith
  have hp_eq1 : p = 1 := by omega
  have hq_ge6 : 6 ≤ q := by omega
  refine ⟨a₀, ?_⟩
  calc R^[6] a₀ ≤ R^[q] a₀ := hle_iter 6 q a₀ hq_ge6
    _ = a₀ + (n : ℤ) := by rw [hRq_shift, hp_eq1, one_mul]

/-! ### Polygonal 2D Shadow Projection & Vertex-Interval Reduction -/

/-- Orthonormal basis expansion in the 2D plane `Perp w.1`. -/
lemma perp_expand {w : S2} {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (z : Perp w.1) :
    z = inner ℝ e1 z • e1 + inner ℝ e2 z • e2 := by
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  have hdet : det2 e1 e2 e1 e2 = 1 := by
    unfold det2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2, horth21]
    ring
  have h := perp_cramer_decomp horth (by rw [hdet]; norm_num) z
  rw [hdet, div_one, div_one] at h
  have h1 : det2 e1 e2 z e2 = inner ℝ e1 z := by
    unfold det2
    rw [real_inner_self_eq_norm_sq, horth.2.1, horth.2.2]; ring
  have h2 : det2 e1 e2 e1 z = inner ℝ e2 z := by
    unfold det2
    rw [real_inner_self_eq_norm_sq, horth.1, horth21]; ring
  rwa [h1, h2] at h

/-- Every boundary point of a 2D polytope `D = conv(P)` (`0 ∈ int D`) lies on a boundary segment
between two points of `P ∩ ∂D`. -/
lemma frontier_convexHull_finset_subset_segments {w : S2}
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {P : Finset (Perp w.1)}
    (h0D : (0 : Perp w.1) ∈ interior (convexHull ℝ (P : Set (Perp w.1))))
    {z : Perp w.1} (hz : z ∈ frontier (convexHull ℝ (P : Set (Perp w.1)))) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ∈ frontier (convexHull ℝ (P : Set (Perp w.1))) ∧
      p₂ ∈ frontier (convexHull ℝ (P : Set (Perp w.1))) ∧
      segment ℝ p₁ p₂ ⊆ frontier (convexHull ℝ (P : Set (Perp w.1))) ∧
      z ∈ segment ℝ p₁ p₂ := by
  let D : Set (Perp w.1) := convexHull ℝ (P : Set (Perp w.1))
  have hD_comp : IsCompact D := P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hD_conv : Convex ℝ D := convex_convexHull ℝ _
  have hzD : z ∈ D := (hD_comp.isClosed.frontier_eq ▸ hz).1
  have hz_not_int : z ∉ interior D := (hD_comp.isClosed.frontier_eq ▸ hz).2
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hD_conv.interior isOpen_interior hz_not_int
  let q : Perp w.1 := (InnerProductSpace.toDual ℝ (Perp w.1)).symm f
  have hfq : ∀ x : Perp w.1, f x = inner ℝ q x := fun x => by
    simp [q, InnerProductSpace.toDual_symm_apply]
  have hq_le : ∀ x ∈ D, inner ℝ q x ≤ inner ℝ q z := by
    intro x hxD
    have hcl : x ∈ closure (interior D) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨(1 - t) • x + t • (0 : Perp w.1),
        SegmentFreeAux.convex_interior_segment_mem hD_conv h0D hxD ht0 ht1.le, ?_⟩
      rw [smul_zero, add_zero, dist_eq_norm, sub_smul, one_smul]
      have hsub : x - (x - t • x) = t • x := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_le : t ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
      have hden : 0 < 2 * (‖x‖ + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right ht_le (norm_nonneg x)
      have hlt : ε / (2 * (‖x‖ + 1)) * ‖x‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg x]
      exact hmul.trans_lt hlt
    have hclosed_le : IsClosed {y : Perp w.1 | inner ℝ q y ≤ inner ℝ q z} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hsub_int : interior D ⊆ {y : Perp w.1 | inner ℝ q y ≤ inner ℝ q z} :=
      fun y hy => le_of_lt (by simpa [hfq] using hsep y hy)
    exact hclosed_le.closure_subset_iff.mpr hsub_int hcl
  have hq_ne : q ≠ 0 := by
    intro h0q
    have hlt := hsep 0 h0D
    rw [hfq, hfq, h0q, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hface_fr : ∀ x ∈ D, inner ℝ q x = inner ℝ q z → x ∈ frontier D := by
    intro x hxD hxq
    rw [hD_comp.isClosed.frontier_eq]
    refine ⟨hxD, fun hxint => ?_⟩
    have hlt := hsep x hxint
    rw [hfq, hfq] at hlt; linarith
  obtain ⟨t, wt, ht_ne, ht_P, hwt_pos, hwt_sum, hwt_combo⟩ :=
    exists_finset_pos_combo_of_mem_convexHull hzD
  have ht_eq : ∀ p ∈ t, inner ℝ q p = inner ℝ q z := by
    intro p hp
    have hle_all : ∀ x ∈ t, inner ℝ q x ≤ inner ℝ q z := fun x hx =>
      hq_le x (subset_convexHull ℝ _ (ht_P x hx))
    by_contra hne
    have hlt : inner ℝ q p < inner ℝ q z := lt_of_le_of_ne (hle_all p hp) hne
    have hsum_lt : ∑ x ∈ t, wt x * inner ℝ q x < ∑ x ∈ t, wt x * inner ℝ q z := by
      apply Finset.sum_lt_sum
      · intro x hx; exact mul_le_mul_of_nonneg_left (hle_all x hx) (hwt_pos x hx).le
      · exact ⟨p, hp, mul_lt_mul_of_pos_left hlt (hwt_pos p hp)⟩
    have hsum_eq : ∑ x ∈ t, wt x * inner ℝ q x = inner ℝ q z := by
      have h1 := congrArg (inner ℝ q) hwt_combo
      rw [inner_sum] at h1; simp only [real_inner_smul_right] at h1; exact h1
    rw [← Finset.sum_mul, hwt_sum, one_mul] at hsum_lt; linarith
  let v : Perp w.1 := (-inner ℝ e2 q) • e1 + (inner ℝ e1 q) • e2
  have hv_e1 : inner ℝ e1 v = -inner ℝ e2 q := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.1, horth.2.2]; ring
  have hv_e2 : inner ℝ e2 v = inner ℝ e1 q := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.2.1, horth21]; ring
  have hqv : inner ℝ q v = 0 := by
    conv_lhs => rw [perp_expand horth q]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_e1, hv_e2]; ring
  have hqsq : ‖q‖ ^ 2 = (inner ℝ e1 q) ^ 2 + (inner ℝ e2 q) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [perp_expand horth q]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hdet_qv : det2 e1 e2 q v = ‖q‖ ^ 2 := by
    rw [hqsq]; unfold det2; rw [hv_e1, hv_e2]; ring
  have hv_norm : ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [perp_expand horth v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_e1, hv_e2, hqsq]; ring
  have hdet_ne : det2 e1 e2 q v ≠ 0 := by rw [hdet_qv]; positivity
  have heq_of_qv : ∀ x y : Perp w.1, inner ℝ q x = inner ℝ q y → inner ℝ v x = inner ℝ v y → x = y := by
    intro x y h1 h2
    apply sub_eq_zero.mp
    have hsub := perp_cramer_decomp horth hdet_ne (x - y)
    have hd1 : inner ℝ q (x - y) = 0 := by rw [inner_sub_right, h1, sub_self]
    have hd2 : inner ℝ v (x - y) = 0 := by rw [inner_sub_right, h2, sub_self]
    have hq_norm : ‖q‖ ^ 2 ≠ 0 := by positivity
    set a := det2 e1 e2 (x - y) v / det2 e1 e2 q v
    set b := det2 e1 e2 q (x - y) / det2 e1 e2 q v
    have ha : a = 0 := by
      have h := congrArg (inner ℝ q) hsub
      rw [hd1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hqv, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hq_norm
    have hb : b = 0 := by
      have h := congrArg (inner ℝ v) hsub
      rw [hd2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm, hqv, mul_zero, zero_add, hv_norm] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hq_norm
    rw [hsub, ha, hb, zero_smul, zero_smul, add_zero]
  obtain ⟨p₁, hp₁t, hp₁_min⟩ := Finset.exists_min_image t (fun p => inner ℝ v p) ht_ne
  obtain ⟨p₂, hp₂t, hp₂_max⟩ := Finset.exists_max_image t (fun p => inner ℝ v p) ht_ne
  have hv_lo : inner ℝ v p₁ ≤ inner ℝ v z := by
    have h1 := congrArg (inner ℝ v) hwt_combo
    rw [inner_sum] at h1; simp only [real_inner_smul_right] at h1; rw [← h1]
    calc inner ℝ v p₁ = (∑ x ∈ t, wt x) * inner ℝ v p₁ := by rw [hwt_sum, one_mul]
      _ = ∑ x ∈ t, wt x * inner ℝ v p₁ := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ t, wt x * inner ℝ v x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hp₁_min x hx) (hwt_pos x hx).le
  have hv_hi : inner ℝ v z ≤ inner ℝ v p₂ := by
    have h1 := congrArg (inner ℝ v) hwt_combo
    rw [inner_sum] at h1; simp only [real_inner_smul_right] at h1; rw [← h1]
    calc ∑ x ∈ t, wt x * inner ℝ v x ≤ ∑ x ∈ t, wt x * inner ℝ v p₂ :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hp₂_max x hx) (hwt_pos x hx).le
      _ = (∑ x ∈ t, wt x) * inner ℝ v p₂ := (Finset.sum_mul _ _ _).symm
      _ = inner ℝ v p₂ := by rw [hwt_sum, one_mul]
  have hp₁P : p₁ ∈ P := ht_P p₁ hp₁t
  have hp₂P : p₂ ∈ P := ht_P p₂ hp₂t
  have hp₁D : p₁ ∈ D := subset_convexHull ℝ _ hp₁P
  have hp₂D : p₂ ∈ D := subset_convexHull ℝ _ hp₂P
  have hp₁_fr : p₁ ∈ frontier D := hface_fr p₁ hp₁D (ht_eq p₁ hp₁t)
  have hp₂_fr : p₂ ∈ frontier D := hface_fr p₂ hp₂D (ht_eq p₂ hp₂t)
  have hseg_fr : segment ℝ p₁ p₂ ⊆ frontier D := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    apply hface_fr _ (hD_conv hp₁D hp₂D ha hb hab)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ht_eq p₁ hp₁t, ht_eq p₂ hp₂t, ← add_mul, hab, one_mul]
  refine ⟨p₁, hp₁P, p₂, hp₂P, hp₁_fr, hp₂_fr, hseg_fr, ?_⟩
  by_cases hveq : inner ℝ v p₁ = inner ℝ v p₂
  · have hzp₁ : z = p₁ := heq_of_qv z p₁ (ht_eq p₁ hp₁t).symm (le_antisymm (hv_hi.trans hveq.symm.le) hv_lo)
    rw [hzp₁]; exact left_mem_segment ℝ p₁ p₂
  · have hvlt : inner ℝ v p₁ < inner ℝ v p₂ := lt_of_le_of_ne (hv_lo.trans hv_hi) hveq
    let s : ℝ := (inner ℝ v z - inner ℝ v p₁) / (inner ℝ v p₂ - inner ℝ v p₁)
    have hden : 0 < inner ℝ v p₂ - inner ℝ v p₁ := sub_pos.mpr hvlt
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hv_lo) hden.le
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, ?_⟩
    apply heq_of_qv
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ht_eq p₁ hp₁t, ht_eq p₂ hp₂t]; ring
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      dsimp only [s]; field_simp [hden.ne']; ring

/-- Helper: `Real.sin x ≤ 0` on `[π, 2π]`. -/
lemma sin_nonpos_of_pi_le_le_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h; linarith

/-- Helper: `cos t = cos a` and `sin t = sin a` imply `∃ k : ℤ, t - a = k * (2 * π)`. -/
lemma exists_int_two_pi_of_cos_sin_eq {t a : ℝ}
    (hc : Real.cos t = Real.cos a) (hs : Real.sin t = Real.sin a) :
    ∃ k : ℤ, t - a = (k : ℝ) * (2 * Real.pi) := by
  have hexp : Complex.exp (((t - a : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, Complex.one_re]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      rw [Real.cos_sub, hc, hs]
      nlinarith [Real.cos_sq_add_sin_sq a]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, Complex.one_im]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      rw [Real.sin_sub, hc, hs]; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcancel : ((t - a : ℝ) : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
    apply mul_right_cancel₀ hI
    simpa [mul_assoc] using hk
  exact ⟨k, Complex.ofReal_injective hcancel⟩

/-- Helper: if `segment ℝ q₁ q₂ ⊆ ∂D` with `det2 q₁ q₂ > 0`, `proj t₁ = q₁`, `proj t₂ = q₂`,
and `t₁ ≤ u ≤ t₂ < t₁ + π`, then `proj u ∈ segment ℝ q₁ q₂`. -/
lemma radialShadowProj_mem_segment_of_interval
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {q₁ q₂ : Perp w.1} {t₁ t₂ : ℝ}
    (hqseg_fr : segment ℝ q₁ q₂ ⊆ frontier (piW w.1 '' K))
    (hdet_q : 0 < det2 e1 e2 q₁ q₂)
    (ht₁_proj : radialShadowProj K w.1 e1 e2 t₁ = q₁)
    (ht₂_proj : radialShadowProj K w.1 e1 e2 t₂ = q₂)
    (ht₂_lt_t₁pi : t₂ < t₁ + Real.pi)
    {u : ℝ} (hu1 : t₁ ≤ u) (hu2 : u ≤ t₂) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, radialShadowProj K w.1 e1 e2 u = (1 - c) • q₁ + c • q₂ := by
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hdecomp := perp_cramer_decomp horth hdet_q.ne' (radialShadowProj K w.1 e1 e2 u)
  let α := det2 e1 e2 (radialShadowProj K w.1 e1 e2 u) q₂ / det2 e1 e2 q₁ q₂
  let β := det2 e1 e2 q₁ (radialShadowProj K w.1 e1 e2 u) / det2 e1 e2 q₁ q₂
  have hα_nn : 0 ≤ α := by
    apply div_nonneg _ hdet_q.le
    rcases eq_or_lt_of_le hu2 with rfl | hlt
    · rw [ht₂_proj, det2_self]
    · rw [← ht₂_proj]; exact (det2_proj_pos_of_lt hK h0 horth hlt (by linarith)).le
  have hβ_nn : 0 ≤ β := by
    apply div_nonneg _ hdet_q.le
    rcases eq_or_lt_of_le hu1 with rfl | hlt
    · rw [ht₁_proj, det2_self]
    · rw [← ht₁_proj]; exact (det2_proj_pos_of_lt hK h0 horth hlt (by linarith)).le
  have hsum_pos : 0 < α + β := by
    by_contra hle; push Not at hle
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hp0 : radialShadowProj K w.1 e1 e2 u = 0 := by
      rw [hdecomp]; change α • q₁ + β • q₂ = 0; simp [hα0, hβ0]
    exact (hspec.2.2.2.2 u).2 (hp0.symm ▸ h0D)
  let r : ℝ := α + β
  have hscaled_seg : r⁻¹ • radialShadowProj K w.1 e1 e2 u ∈ segment ℝ q₁ q₂ := by
    refine ⟨α / r, β / r, div_nonneg hα_nn hsum_pos.le, div_nonneg hβ_nn hsum_pos.le, ?_, ?_⟩
    · dsimp only [r]; field_simp [hsum_pos.ne']
    · conv_rhs => rw [hdecomp]
      change (α / r) • q₁ + (β / r) • q₂ = r⁻¹ • (α • q₁ + β • q₂)
      rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hg_scaled : gauge (piW w.1 '' K) (r⁻¹ • radialShadowProj K w.1 e1 e2 u) = 1 :=
    (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D _).mp
      (hqseg_fr hscaled_seg)
  have hg_pu : gauge (piW w.1 '' K) (radialShadowProj K w.1 e1 e2 u) = 1 :=
    (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D _).mp
      (hspec.2.2.2.2 u)
  have hr1 : r = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hsum_pos.le), hg_pu, smul_eq_mul, mul_one] at hg_scaled
    exact inv_eq_one.mp hg_scaled
  refine ⟨β, ⟨hβ_nn, by linarith⟩, ?_⟩
  have hα_eq : α = 1 - β := by linarith
  rw [hdecomp]; change α • q₁ + β • q₂ = (1 - β) • q₁ + β • q₂; rw [hα_eq]

/-- Standalone flat-edge lemma for polygonal shadow projections: between consecutive vertex angles
`θ i < t < θ (i + 1)`, `γ t` is a strict convex combination of `γ (θ i)` and `γ (θ (i + 1))`. -/
lemma polygonal_shadow_open_seg
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {P P_fr : Finset (Perp w.1)}
    (hM_eq : piW w.1 '' K = convexHull ℝ (P : Set (Perp w.1)))
    (hPfr_mem : ∀ p, p ∈ P_fr ↔ p ∈ P ∧ p ∈ frontier (piW w.1 '' K))
    {angleOf : Perp w.1 → ℝ}
    (hangleOf_spec : ∀ p ∈ P_fr,
      angleOf p ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ radialShadowProj K w.1 e1 e2 (angleOf p) = p)
    {θ : ℤ → ℝ} (hθ_strict : StrictMono θ)
    (hex_idx : ∀ t : ℝ, radialShadowProj K w.1 e1 e2 t ∈ P_fr → ∃ m : ℤ, θ m = t)
    {i : ℤ} {t : ℝ} (hti : θ i < t) (hti1 : t < θ (i + 1)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      radialShadowCurve K w.1 e1 e2 t =
        (1 - lam) • radialShadowCurve K w.1 e1 e2 (θ i) +
        lam • radialShadowCurve K w.1 e1 e2 (θ (i + 1)) := by
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hγ_K : ∀ s, radialShadowCurve K w.1 e1 e2 s ∈ K := fun s =>
    (convexBody_frontier_eq hK ▸ (hspec.2.2.1 s).1.1).1
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht_not_Pfr : radialShadowProj K w.1 e1 e2 t ∉ P_fr := fun hmem => by
    obtain ⟨m, hm⟩ := hex_idx t hmem
    have h1 : i < m := hθ_strict.lt_iff_lt.mp (hm.symm ▸ hti)
    have h2 : m < i + 1 := hθ_strict.lt_iff_lt.mp (hm.symm ▸ hti1)
    omega
  have hz : radialShadowProj K w.1 e1 e2 t ∈ frontier (convexHull ℝ (P : Set (Perp w.1))) :=
    hM_eq ▸ hspec.2.2.2.2 t
  obtain ⟨p₁, hp₁P, p₂, hp₂P, hp₁_fr', hp₂_fr', hseg_fr', hz_seg⟩ :=
    frontier_convexHull_finset_subset_segments horth (hM_eq ▸ h0D) hz
  have hp₁_fr : p₁ ∈ frontier (piW w.1 '' K) := by rwa [hM_eq]
  have hp₂_fr : p₂ ∈ frontier (piW w.1 '' K) := by rwa [hM_eq]
  have hseg_fr : segment ℝ p₁ p₂ ⊆ frontier (piW w.1 '' K) := by rwa [hM_eq]
  have hp₁_Pfr : p₁ ∈ P_fr := (hPfr_mem p₁).mpr ⟨hp₁P, hp₁_fr⟩
  have hp₂_Pfr : p₂ ∈ P_fr := (hPfr_mem p₂).mpr ⟨hp₂P, hp₂_fr⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz_seg
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0a => by
    rw [← h0a, zero_add] at hab; rw [← h0a, zero_smul, zero_add, hab, one_smul] at hcomb
    exact ht_not_Pfr (hcomb ▸ hp₂_Pfr)
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0b => by
    rw [← h0b, add_zero] at hab; rw [← h0b, zero_smul, add_zero, hab, one_smul] at hcomb
    exact ht_not_Pfr (hcomb ▸ hp₁_Pfr)
  have hdet_ne : det2 e1 e2 p₁ p₂ ≠ 0 := by
    intro hdet0
    have hp₁_ne : p₁ ≠ 0 := fun h => hp₁_fr.2 (h ▸ h0D)
    have hp₂_ne : p₂ ≠ 0 := fun h => hp₂_fr.2 (h ▸ h0D)
    have hcol : ∃ c : ℝ, p₂ = c • p₁ := by
      unfold det2 at hdet0
      have hp₁e := perp_expand horth p₁
      have hp₂e := perp_expand horth p₂
      by_cases h1 : inner ℝ e1 p₁ ≠ 0
      · refine ⟨inner ℝ e1 p₂ / inner ℝ e1 p₁, ?_⟩
        calc p₂ = inner ℝ e1 p₂ • e1 + inner ℝ e2 p₂ • e2 := hp₂e
          _ = (inner ℝ e1 p₂ / inner ℝ e1 p₁ * inner ℝ e1 p₁) • e1 +
              (inner ℝ e1 p₂ / inner ℝ e1 p₁ * inner ℝ e2 p₁) • e2 := by
                congr 1
                · congr 1; field_simp [h1]
                · congr 1; field_simp [h1]; linarith
          _ = (inner ℝ e1 p₂ / inner ℝ e1 p₁) • (inner ℝ e1 p₁ • e1 + inner ℝ e2 p₁ • e2) := by
                rw [smul_add, smul_smul, smul_smul]
          _ = (inner ℝ e1 p₂ / inner ℝ e1 p₁) • p₁ := by rw [← hp₁e]
      · push Not at h1
        have h2 : inner ℝ e2 p₁ ≠ 0 := fun h2 => hp₁_ne (by rw [hp₁e, h1, h2]; simp)
        have h2_0 : inner ℝ e1 p₂ = 0 := by
          rw [h1, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left h2
        refine ⟨inner ℝ e2 p₂ / inner ℝ e2 p₁, ?_⟩
        calc p₂ = inner ℝ e1 p₂ • e1 + inner ℝ e2 p₂ • e2 := hp₂e
          _ = (inner ℝ e2 p₂ / inner ℝ e2 p₁ * inner ℝ e1 p₁) • e1 +
              (inner ℝ e2 p₂ / inner ℝ e2 p₁ * inner ℝ e2 p₁) • e2 := by
                congr 1
                · rw [h1, h2_0, mul_zero]
                · congr 1; field_simp [h2]
          _ = (inner ℝ e2 p₂ / inner ℝ e2 p₁) • (inner ℝ e1 p₁ • e1 + inner ℝ e2 p₁ • e2) := by
                rw [smul_add, smul_smul, smul_smul]
          _ = (inner ℝ e2 p₂ / inner ℝ e2 p₁) • p₁ := by rw [← hp₁e]
    obtain ⟨c, hc⟩ := hcol
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have h1mc : 0 < 1 - c := by linarith
      have hnc : 0 < -c := by linarith
      have h0_seg : (0 : Perp w.1) ∈ segment ℝ p₁ p₂ := by
        refine ⟨-c / (1 - c), 1 / (1 - c), by positivity, by positivity, ?_, ?_⟩
        · field_simp [h1mc.ne']; ring
        · rw [hc, smul_smul, ← add_smul]
          have : -c / (1 - c) + 1 / (1 - c) * c = 0 := by field_simp [h1mc.ne']; ring
          rw [this, zero_smul]
      exact (hseg_fr h0_seg).2 h0D
    · rw [zero_smul] at hc; exact hp₂_ne hc
    · have hg1 : gauge (piW w.1 '' K) p₁ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₁).mp hp₁_fr
      have hg2 : gauge (piW w.1 '' K) p₂ = 1 :=
        (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p₂).mp hp₂_fr
      rw [hc, gauge_smul_of_nonneg hc_pos.le, hg1, smul_eq_mul, mul_one] at hg2
      rw [hg2, one_smul] at hc; rw [hc, ← add_smul, hab, one_smul] at hcomb
      exact ht_not_Pfr (hcomb ▸ hp₁_Pfr)
  have horient : ∃ (q₁ q₂ : Perp w.1) (a' b' : ℝ),
      q₁ ∈ P_fr ∧ q₂ ∈ P_fr ∧ segment ℝ q₁ q₂ ⊆ frontier (piW w.1 '' K) ∧
      0 < det2 e1 e2 q₁ q₂ ∧ 0 < a' ∧ 0 < b' ∧ a' + b' = 1 ∧
      a' • q₁ + b' • q₂ = radialShadowProj K w.1 e1 e2 t := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · exact ⟨p₂, p₁, b, a, hp₂_Pfr, hp₁_Pfr, by rwa [segment_symm],
        by rw [det2_antisymm]; linarith, hb_pos, ha_pos, by linarith, by rw [add_comm]; exact hcomb⟩
    · exact ⟨p₁, p₂, a, b, hp₁_Pfr, hp₂_Pfr, hseg_fr, hpos, ha_pos, hb_pos, hab, hcomb⟩
  obtain ⟨q₁, q₂, a', b', hq₁_Pfr, hq₂_Pfr, hqseg_fr, hdet_q, ha'_pos, hb'_pos, hab', hqcomb⟩ := horient
  have hshift_to : ∀ (q : Perp w.1), q ∈ P_fr → ∀ (lo : ℝ),
      ∃ u : ℝ, lo ≤ u ∧ u < lo + 2 * Real.pi ∧ radialShadowProj K w.1 e1 e2 u = q := by
    intro q hq lo
    have hsp := hangleOf_spec q hq
    let k : ℤ := ⌊(lo - angleOf q) / (2 * Real.pi)⌋
    let u' : ℝ := angleOf q + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
    have hu'_eq : radialShadowProj K w.1 e1 e2 u' = q := by
      dsimp only [u']; rw [radialShadowProj_add_int_two_pi]; exact hsp.2
    have hlo_le : lo < u' := by
      dsimp only [u', k]
      have := Int.lt_floor_add_one ((lo - angleOf q) / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi] at this; push_cast; linarith
    by_cases hlt : u' - 2 * Real.pi ≥ lo
    · refine ⟨u' - 2 * Real.pi, hlt, by
        dsimp only [u', k]; have := Int.floor_le ((lo - angleOf q) / (2 * Real.pi))
        rw [le_div_iff₀ h2pi] at this; push_cast; linarith, ?_⟩
      have h1 : u' - 2 * Real.pi + 2 * Real.pi = u' := by ring
      rw [← radialShadowProj_add_two_pi, h1]; exact hu'_eq
    · push Not at hlt; exact ⟨u', hlo_le.le, by linarith, hu'_eq⟩
  obtain ⟨t₁, ht₁_lo, ht₁_hi, ht₁_proj⟩ := hshift_to q₁ hq₁_Pfr (t - 2 * Real.pi)
  obtain ⟨t₂, ht₂_lo, ht₂_hi, ht₂_proj⟩ := hshift_to q₂ hq₂_Pfr t
  have hd_q1t : 0 < det2 e1 e2 q₁ (radialShadowProj K w.1 e1 e2 t) := by
    rw [← hqcomb, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
    positivity
  have hd_tq2 : 0 < det2 e1 e2 (radialShadowProj K w.1 e1 e2 t) q₂ := by
    rw [← hqcomb, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
    positivity
  have ht₁_lt_t : t₁ < t := by linarith
  have ht₁_gt_tpi : t - Real.pi < t₁ := by
    rw [← ht₁_proj, det2_radialShadowProj hK h0 horth] at hd_q1t
    have hg1 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t₁)
    have hg2 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t)
    have hsin : 0 < Real.sin (t - t₁) := by nlinarith [mul_pos hg1 hg2]
    by_contra hle; push Not at hle
    linarith [sin_nonpos_of_pi_le_le_two_pi (by linarith : Real.pi ≤ t - t₁) (by linarith : t - t₁ ≤ 2 * Real.pi)]
  have ht_lt_t₂ : t < t₂ := lt_of_le_of_ne ht₂_lo fun heq => ht_not_Pfr (heq ▸ ht₂_proj ▸ hq₂_Pfr)
  have ht₂_lt_tpi : t₂ < t + Real.pi := by
    rw [← ht₂_proj, det2_radialShadowProj hK h0 horth] at hd_tq2
    have hg1 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t)
    have hg2 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t₂)
    have hsin : 0 < Real.sin (t₂ - t) := by nlinarith [mul_pos hg1 hg2]
    by_contra hle; push Not at hle
    linarith [sin_nonpos_of_pi_le_le_two_pi (by linarith : Real.pi ≤ t₂ - t) (by linarith : t₂ - t ≤ 2 * Real.pi)]
  have ht₂_lt_t₁pi : t₂ < t₁ + Real.pi := by
    have h1 := hdet_q
    rw [← ht₁_proj, ← ht₂_proj, det2_radialShadowProj hK h0 horth] at h1
    have hg1 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t₁)
    have hg2 := inv_pos.mpr (gauge_piW_uVec_pos hK h0 horth t₂)
    have hsin : 0 < Real.sin (t₂ - t₁) := by nlinarith [mul_pos hg1 hg2]
    by_contra hle; push Not at hle
    linarith [sin_nonpos_of_pi_le_le_two_pi (by linarith : Real.pi ≤ t₂ - t₁) (by linarith : t₂ - t₁ ≤ 2 * Real.pi)]
  obtain ⟨m₁, hm₁⟩ := hex_idx t₁ (ht₁_proj.symm ▸ hq₁_Pfr)
  obtain ⟨m₂, hm₂⟩ := hex_idx t₂ (ht₂_proj.symm ▸ hq₂_Pfr)
  have hm₁_le : m₁ ≤ i := by
    have : m₁ < i + 1 := hθ_strict.lt_iff_lt.mp (by linarith [hm₁]); omega
  have hm₂_ge : i + 1 ≤ m₂ := by
    have : i < m₂ := hθ_strict.lt_iff_lt.mp (by linarith [hm₂]); omega
  have hθi_ge : t₁ ≤ θ i := by rw [← hm₁]; exact hθ_strict.monotone hm₁_le
  have hθi1_le : θ (i + 1) ≤ t₂ := by rw [← hm₂]; exact hθ_strict.monotone hm₂_ge
  obtain ⟨ci, _, hpi_eq⟩ := radialShadowProj_mem_segment_of_interval hK h0 hw horth hqseg_fr hdet_q
    ht₁_proj ht₂_proj ht₂_lt_t₁pi hθi_ge (hti.le.trans (hti1.le.trans hθi1_le))
  obtain ⟨ct, _, hpt_eq⟩ := radialShadowProj_mem_segment_of_interval hK h0 hw horth hqseg_fr hdet_q
    ht₁_proj ht₂_proj ht₂_lt_t₁pi (hθi_ge.trans hti.le) (hti1.le.trans hθi1_le)
  obtain ⟨ci1, _, hpi1_eq⟩ := radialShadowProj_mem_segment_of_interval hK h0 hw horth hqseg_fr hdet_q
    ht₁_proj ht₂_proj ht₂_lt_t₁pi (hθi_ge.trans (hti.le.trans hti1.le)) hθi1_le
  have hdet_c : ∀ x y : ℝ,
      det2 e1 e2 ((1 - x) • q₁ + x • q₂) ((1 - y) • q₁ + y • q₂) = (y - x) * det2 e1 e2 q₁ q₂ := by
    intro x y
    rw [det2_add_left, det2_add_right, det2_add_right,
      det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
      det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
      det2_self, det2_self, det2_antisymm e1 e2 q₁ q₂]
    ring
  have hci_lt_ct : ci < ct := by
    have hpos := det2_proj_pos_of_lt hK h0 horth hti (by linarith)
    rw [hpi_eq, hpt_eq, hdet_c] at hpos
    have : 0 < ct - ci := pos_of_mul_pos_left hpos hdet_q.le
    linarith
  have hct_lt_ci1 : ct < ci1 := by
    have hpos := det2_proj_pos_of_lt hK h0 horth hti1 (by linarith)
    rw [hpt_eq, hpi1_eq, hdet_c] at hpos
    have : 0 < ci1 - ct := pos_of_mul_pos_left hpos hdet_q.le
    linarith
  let lam : ℝ := (ct - ci) / (ci1 - ci)
  have hden : 0 < ci1 - ci := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  have hproj_combo : piW w.1 (radialShadowCurve K w.1 e1 e2 t) =
      (1 - lam) • piW w.1 (radialShadowCurve K w.1 e1 e2 (θ i)) +
      lam • piW w.1 (radialShadowCurve K w.1 e1 e2 (θ (i + 1))) := by
    rw [(hspec.2.2.1 t).2, (hspec.2.2.1 (θ i)).2, (hspec.2.2.1 (θ (i + 1))).2]
    rw [hpt_eq, hpi_eq, hpi1_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (1 - lam) * (1 - ci) + lam * (1 - ci1) = 1 - ct := by
      dsimp only [lam]; field_simp [hden.ne']; ring
    have h2 : (1 - lam) * ci + lam * ci1 = ct := by
      dsimp only [lam]; field_simp [hden.ne']; ring
    calc (1 - ct) • q₁ + ct • q₂
        = ((1 - lam) * (1 - ci) + lam * (1 - ci1)) • q₁ +
          ((1 - lam) * ci + lam * ci1) • q₂ := by rw [h1, h2]
      _ = ((1 - lam) * (1 - ci)) • q₁ + ((1 - lam) * ci) • q₂ +
          ((lam * (1 - ci1)) • q₁ + (lam * ci1) • q₂) := by rw [add_smul, add_smul]; abel
  exact ⟨lam, hlam0, hlam1, flat_side_affine hK hw (hγ_K (θ i)) (hγ_K (θ (i + 1))) (hγ_K t)
    hlam0.le hlam1.le hproj_combo (hspec.2.2.1 t).1.2⟩

/-- **Theorem 1 (Polygonal Shadow Sharp 5-Cut)**: If `K ⊂ ℝ³` is a convex body with `0 ∈ int(K)`,
`w ∈ S(K)` is segment-free, the 2D projection `π_w(K)` is the convex hull of at most 10 points,
and `L_S(Σ(K, w)) < 12`, then `Σ(K, w)` is illuminated by 5 directions. -/
theorem ten_shadow_vertex_sharp_5cut
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K) {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    {P : Finset (Perp w.1)} (hP_card : P.card ≤ 10)
    (hM_eq : piW w.1 '' K = convexHull ℝ (P : Set (Perp w.1)))
    (hlen : curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12) :
    ∃ u : Fin 5 → R3, ∀ x ∈ shadowBoundary K w.1, ∃ i : Fin 5, Illuminates K (u i) x := by
  classical
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hD_comp : IsCompact (piW w.1 '' K) := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ (piW w.1 '' K) := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior (piW w.1 '' K) := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hγ_fr : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ frontier K := fun θ => (hspec.2.2.1 θ).1.1
  have hγ_K : ∀ θ, radialShadowCurve K w.1 e1 e2 θ ∈ K := fun θ => (convexBody_frontier_eq hK ▸ hγ_fr θ).1
  have hγ_2pi : ∀ θ, radialShadowCurve K w.1 e1 e2 (θ + 2 * Real.pi) = radialShadowCurve K w.1 e1 e2 θ :=
    radialShadowCurve_add_two_pi_asym K w.1 e1 e2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  let P_fr : Finset (Perp w.1) := P.filter (fun p => p ∈ frontier (piW w.1 '' K))
  have hangle_ex : ∀ p : Perp w.1, p ∈ P_fr →
      ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), radialShadowProj K w.1 e1 e2 θ = p := by
    intro p hp
    have hp_fr : p ∈ frontier (piW w.1 '' K) := (Finset.mem_filter.mp hp).2
    have hp_ne : p ≠ 0 := fun h0p => hp_fr.2 (h0p ▸ h0D)
    have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpn.le), inv_mul_cancel₀ hpn.ne']
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := SegmentFreeAux.exists_angle_uVec horth hunit
    let θ' : ℝ := if θ = 2 * Real.pi then 0 else θ
    have hθ'_Ico : θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp only [θ']; split_ifs with h
      · exact ⟨le_rfl, h2pi⟩
      · exact ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 h⟩
    have hu_eq : uVec e1 e2 θ' = ‖p‖⁻¹ • p := by
      dsimp only [θ']; split_ifs with h
      · rw [← hθ_eq, h]; simpa [zero_add] using (uVec_add_two_pi e1 e2 0).symm
      · exact hθ_eq
    have hgp : gauge (piW w.1 '' K) p = 1 :=
      (SegmentFreeAux.mem_frontier_iff_gauge_eq_one hD_comp.isClosed hD_conv h0D p).mp hp_fr
    have hgu : gauge (piW w.1 '' K) (uVec e1 e2 θ') = ‖p‖⁻¹ := by
      rw [hu_eq, gauge_smul_of_nonneg (inv_nonneg.mpr hpn.le), hgp, smul_eq_mul, mul_one]
    refine ⟨θ', hθ'_Ico, ?_⟩
    unfold radialShadowProj
    rw [hgu, inv_inv, hu_eq, smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
  let angleOf : Perp w.1 → ℝ := fun p =>
    if h : p ∈ P_fr then Classical.choose (hangle_ex p h) else 0
  have hangleOf_spec : ∀ p ∈ P_fr,
      angleOf p ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ radialShadowProj K w.1 e1 e2 (angleOf p) = p :=
    fun p hp => by simp only [angleOf, hp, ↓reduceDIte]; exact Classical.choose_spec (hangle_ex p hp)
  have hPfr_ne : P_fr.Nonempty := by
    have hz : radialShadowProj K w.1 e1 e2 0 ∈ frontier (convexHull ℝ (P : Set (Perp w.1))) :=
      hM_eq ▸ hspec.2.2.2.2 0
    obtain ⟨p₁, hp₁P, _, hp₁_fr, _, _, _⟩ :=
      frontier_convexHull_finset_subset_segments horth (hM_eq ▸ h0D) hz
    have hp₁_fr' : p₁ ∈ frontier (piW w.1 '' K) := by rwa [hM_eq]
    exact ⟨p₁, Finset.mem_filter.mpr ⟨hp₁P, hp₁_fr'⟩⟩
  let Θ : Finset ℝ := P_fr.image angleOf
  let n : ℕ := Θ.card
  have hn1 : 1 ≤ n := Finset.Nonempty.card_pos (hPfr_ne.image angleOf)
  have hn10 : n ≤ 10 := (Finset.card_image_le.trans (Finset.card_filter_le P _)).trans hP_card
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  let emb : Fin n ↪o ℝ := Θ.orderEmbOfFin rfl
  have hemb_Ico : ∀ j : Fin n, emb j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun j => by
    have hmem : emb j ∈ Θ := Finset.orderEmbOfFin_mem Θ rfl j
    obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
    rw [← hp_eq]; exact (hangleOf_spec p hp).1
  let θ : ℤ → ℝ := fun i =>
    emb ⟨(i % (n : ℤ)).toNat, by
      have h1 : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i hn_pos.ne'
      have h2 : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hn_pos; omega⟩ +
    ((i / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  have hθ_per : ∀ i : ℤ, θ (i + (n : ℤ)) = θ i + 2 * Real.pi := by
    intro i; dsimp only [θ]
    have hmod : (i + (n : ℤ)) % (n : ℤ) = i % (n : ℤ) := Int.add_emod_right i (n : ℤ)
    have hdiv : (i + (n : ℤ)) / (n : ℤ) = i / (n : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn_pos.ne']
    simp only [hmod, hdiv, Int.cast_add, Int.cast_one]; ring
  have hθ_per_mul : ∀ (k : ℤ) (i : ℤ), θ (i + k * (n : ℤ)) = θ i + (k : ℝ) * (2 * Real.pi) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      have h1 : i + ((m : ℤ) + 1) * (n : ℤ) = (i + (m : ℤ) * (n : ℤ)) + (n : ℤ) := by ring
      rw [h1, hθ_per, ih]; push_cast; ring
    | pred m ih =>
      intro i
      have h1 : i + (-(m : ℤ) - 1) * (n : ℤ) + (n : ℤ) = i + (-(m : ℤ)) * (n : ℤ) := by ring
      have h2 := hθ_per (i + (-(m : ℤ) - 1) * (n : ℤ))
      rw [h1, ih] at h2; push_cast at h2 ⊢; linarith
  have hθ_strict : StrictMono θ := by
    intro i j hij
    have hdiv_le : i / (n : ℤ) ≤ j / (n : ℤ) := Int.ediv_le_ediv hn_pos hij.le
    rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · have hdiv_int : i / (n : ℤ) + 1 ≤ j / (n : ℤ) := by omega
      have hdiv_step : ((i / (n : ℤ) : ℤ) : ℝ) + 1 ≤ ((j / (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiv_int
      have hi_lt := (hemb_Ico ⟨(i % (n : ℤ)).toNat, by
        have := Int.emod_nonneg i hn_pos.ne'; have := Int.emod_lt_of_pos i hn_pos; omega⟩).2
      have hj_lo := (hemb_Ico ⟨(j % (n : ℤ)).toNat, by
        have := Int.emod_nonneg j hn_pos.ne'; have := Int.emod_lt_of_pos j hn_pos; omega⟩).1
      dsimp only [θ]; nlinarith
    · have hmod_lt : i % (n : ℤ) < j % (n : ℤ) := by
        have hi := Int.emod_add_mul_ediv i (n : ℤ)
        have hj := Int.emod_add_mul_ediv j (n : ℤ)
        rw [hdiv_eq] at hi; linarith
      have hidx_lt : (⟨(i % (n : ℤ)).toNat, by
          have := Int.emod_nonneg i hn_pos.ne'; have := Int.emod_lt_of_pos i hn_pos; omega⟩ : Fin n) <
        ⟨(j % (n : ℤ)).toNat, by
          have := Int.emod_nonneg j hn_pos.ne'; have := Int.emod_lt_of_pos j hn_pos; omega⟩ := by
        have h1 : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i hn_pos.ne'
        have h2 : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j hn_pos.ne'
        simp only [Fin.mk_lt_mk]; omega
      dsimp only [θ]; rw [hdiv_eq]
      linarith [emb.strictMono hidx_lt]
  have hex_idx_of_mem_Pfr : ∀ t : ℝ, radialShadowProj K w.1 e1 e2 t ∈ P_fr → ∃ m : ℤ, θ m = t := by
    intro t ht
    let p := radialShadowProj K w.1 e1 e2 t
    have hsp := hangleOf_spec p ht
    have hu_eq : uVec e1 e2 t = uVec e1 e2 (angleOf p) := by
      have h1 : radialShadowProj K w.1 e1 e2 t = (gauge (piW w.1 '' K) (uVec e1 e2 t))⁻¹ • uVec e1 e2 t := rfl
      have h2 : radialShadowProj K w.1 e1 e2 (angleOf p) =
          (gauge (piW w.1 '' K) (uVec e1 e2 (angleOf p)))⁻¹ • uVec e1 e2 (angleOf p) := rfl
      have hpeq : radialShadowProj K w.1 e1 e2 t = radialShadowProj K w.1 e1 e2 (angleOf p) := hsp.2.symm
      have hg1 : 0 < gauge (piW w.1 '' K) (uVec e1 e2 t) := gauge_piW_uVec_pos hK h0 horth t
      have hg2 : 0 < gauge (piW w.1 '' K) (uVec e1 e2 (angleOf p)) := gauge_piW_uVec_pos hK h0 horth (angleOf p)
      have hnorm : (gauge (piW w.1 '' K) (uVec e1 e2 t))⁻¹ =
          (gauge (piW w.1 '' K) (uVec e1 e2 (angleOf p)))⁻¹ := by
        have := congrArg norm hpeq
        rw [h1, h2, norm_smul, norm_smul, SegmentFreeAux.norm_uVec horth t,
          SegmentFreeAux.norm_uVec horth (angleOf p), mul_one, mul_one,
          Real.norm_of_nonneg (inv_nonneg.mpr hg1.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hg2.le)] at this
        exact this
      rw [h1, h2, hnorm] at hpeq
      exact smul_right_injective (Perp w.1) (inv_ne_zero hg2.ne') hpeq
    have hcos : Real.cos t = Real.cos (angleOf p) := by
      have h := congrArg (inner ℝ e1) hu_eq
      simp only [uVec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.1, horth.2.2] at h; linarith
    have hsin : Real.sin t = Real.sin (angleOf p) := by
      have h := congrArg (inner ℝ e2) hu_eq
      simp only [uVec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.2.1, horth21] at h; linarith
    obtain ⟨k, hk⟩ := exists_int_two_pi_of_cos_sin_eq hcos hsin
    have hmemΘ : angleOf p ∈ Θ := Finset.mem_image_of_mem angleOf ht
    have hrange : Set.range emb = (Θ : Set ℝ) := Finset.range_orderEmbOfFin Θ rfl
    obtain ⟨j, hj⟩ := (hrange.symm ▸ hmemΘ : angleOf p ∈ Set.range emb)
    refine ⟨(j.val : ℤ) + k * (n : ℤ), ?_⟩
    rw [hθ_per_mul k (j.val : ℤ)]
    have hbase : θ (j.val : ℤ) = emb j := by
      dsimp only [θ]
      have hdiv0 : (j.val : ℤ) / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.isLt)
      have hmod0 : (j.val : ℤ) % (n : ℤ) = (j.val : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)
      simp only [hdiv0, hmod0, Int.cast_zero, zero_mul, add_zero, Int.toNat_natCast, Fin.eta]
    rw [hbase, hj]; linarith
  have hillum_open_of_left : ∀ (u : R3) (i : ℤ) (t : ℝ),
      θ i < t → t < θ (i + 1) →
      Illuminates K u (radialShadowCurve K w.1 e1 e2 (θ i)) →
      Illuminates K u (radialShadowCurve K w.1 e1 e2 t) := by
    intro u i t h1 h2 hu
    obtain ⟨lam, hlam0, hlam1, hγ_eq⟩ :=
      polygonal_shadow_open_seg hK h0 hw horth hM_eq (fun p => Finset.mem_filter) hangleOf_spec hθ_strict hex_idx_of_mem_Pfr h1 h2
    rw [illuminates_iff_activeFace hK h0 (hγ_fr t) hu.1]
    intro y hy
    have hyi : y ∈ activeFace K (radialShadowCurve K w.1 e1 e2 (θ i)) := by
      refine ⟨hy.1, ?_⟩
      have hle1 : inner ℝ y (radialShadowCurve K w.1 e1 e2 (θ i)) ≤ 1 := hy.1 _ (hγ_K (θ i))
      have hle2 : inner ℝ y (radialShadowCurve K w.1 e1 e2 (θ (i + 1))) ≤ 1 := hy.1 _ (hγ_K (θ (i + 1)))
      have heq := hy.2
      rw [hγ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at heq
      nlinarith
    exact (illuminates_iff_activeFace hK h0 (hγ_fr (θ i)) hu.1).mp hu y hyi
  have hillum_open_of_right : ∀ (u : R3) (i : ℤ) (t : ℝ),
      θ i < t → t < θ (i + 1) →
      Illuminates K u (radialShadowCurve K w.1 e1 e2 (θ (i + 1))) →
      Illuminates K u (radialShadowCurve K w.1 e1 e2 t) := by
    intro u i t h1 h2 hu
    obtain ⟨lam, hlam0, hlam1, hγ_eq⟩ :=
      polygonal_shadow_open_seg hK h0 hw horth hM_eq (fun p => Finset.mem_filter) hangleOf_spec hθ_strict hex_idx_of_mem_Pfr h1 h2
    rw [illuminates_iff_activeFace hK h0 (hγ_fr t) hu.1]
    intro y hy
    have hyi1 : y ∈ activeFace K (radialShadowCurve K w.1 e1 e2 (θ (i + 1))) := by
      refine ⟨hy.1, ?_⟩
      have hle1 : inner ℝ y (radialShadowCurve K w.1 e1 e2 (θ i)) ≤ 1 := hy.1 _ (hγ_K (θ i))
      have hle2 : inner ℝ y (radialShadowCurve K w.1 e1 e2 (θ (i + 1))) ≤ 1 := hy.1 _ (hγ_K (θ (i + 1)))
      have heq := hy.2
      rw [hγ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at heq
      nlinarith
    exact (illuminates_iff_activeFace hK h0 (hγ_fr (θ (i + 1))) hu.1).mp hu y hyi1
  let VertIllum : ℤ → ℤ → Prop := fun i j =>
    ∃ u : R3, ∀ k : ℤ, i ≤ k → k ≤ j → Illuminates K u (radialShadowCurve K w.1 e1 e2 (θ k))
  have hVert_self : ∀ i : ℤ, VertIllum i i := fun i => by
    obtain ⟨u, hu⟩ := arcIllum_self hK h0 hγ_fr (θ i)
    exact ⟨u, fun k h1 h2 => by
      have : k = i := le_antisymm h2 h1; subst this; exact hu (θ k) ⟨le_rfl, le_rfl⟩⟩
  have harc_of_Vert : ∀ (i j : ℤ), i ≤ j → VertIllum i j →
      ∀ a b : ℝ, θ (i - 1) < a → b < θ (j + 1) →
        ArcIllum K (radialShadowCurve K w.1 e1 e2) a b := by
    intro i j hij ⟨u, hu⟩ a b ha hb
    refine ⟨u, fun t ht => ?_⟩
    have ht_lo : θ (i - 1) < t := ha.trans_le ht.1
    have ht_hi : t < θ (j + 1) := ht.2.trans_lt hb
    have hcase : (∃ k : ℤ, i ≤ k ∧ k ≤ j ∧ t = θ k) ∨
        (∃ k : ℤ, i - 1 ≤ k ∧ k ≤ j ∧ θ k < t ∧ t < θ (k + 1)) := by
      let S_idx : Finset ℤ := (Finset.Icc (i - 1) j).filter (fun k => θ k ≤ t)
      have hSne : S_idx.Nonempty := ⟨i - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ht_lo.le⟩⟩
      set k : ℤ := S_idx.max' hSne
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S_idx hSne)
      have hk_Icc := Finset.mem_Icc.mp hk_mem.1
      have hk_le : θ k ≤ t := hk_mem.2
      rcases eq_or_lt_of_le hk_le with heq | hlt
      · left
        have hk_ge : i ≤ k := by
          by_contra hlt_i; have hkeq : k = i - 1 := by omega
          rw [hkeq] at heq; linarith
        exact ⟨k, hk_ge, hk_Icc.2, heq.symm⟩
      · right
        refine ⟨k, hk_Icc.1, hk_Icc.2, hlt, ?_⟩
        by_cases hkj : k = j
        · rw [hkj]; exact ht_hi
        · by_contra hge; push Not at hge
          have hk1_mem : k + 1 ∈ S_idx := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
          have := Finset.le_max' S_idx (k + 1) hk1_mem; omega
    rcases hcase with ⟨k, hki, hkj, rfl⟩ | ⟨k, hki, hkj, h1, h2⟩
    · exact hu k hki hkj
    · by_cases hkm : k = i - 1
      · subst hkm
        have heq : i - 1 + 1 = i := by ring
        exact hillum_open_of_right u (i - 1) t h1 h2 (by rw [heq]; exact hu i le_rfl hij)
      · exact hillum_open_of_left u k t h1 h2 (hu k (by omega) hkj)
  have hnot_Vert_all : ∀ i : ℤ, ¬ VertIllum i (i + (n : ℤ) - 1) := by
    intro i ⟨u, hu⟩
    have hall : ∀ k : ℤ, Illuminates K u (radialShadowCurve K w.1 e1 e2 (θ k)) := fun k => by
      let m : ℤ := (k - i) / (n : ℤ)
      let r : ℤ := i + (k - i) % (n : ℤ)
      have hr1 : i ≤ r := by have := Int.emod_nonneg (k - i) hn_pos.ne'; dsimp only [r]; omega
      have hr2 : r ≤ i + (n : ℤ) - 1 := by have := Int.emod_lt_of_pos (k - i) hn_pos; dsimp only [r]; omega
      have hk_eq : k = r + m * (n : ℤ) := by
        dsimp only [r, m]; have := Int.emod_add_mul_ediv (k - i) (n : ℤ); linarith
      have hγ_eq : radialShadowCurve K w.1 e1 e2 (θ k) = radialShadowCurve K w.1 e1 e2 (θ r) := by
        rw [hk_eq, hθ_per_mul m r]; exact radialShadowCurve_add_int_two_pi K w.1 e1 e2 m (θ r)
      rw [hγ_eq]; exact hu r hr1 hr2
    have hfull : ArcIllum K (radialShadowCurve K w.1 e1 e2) (θ i) (θ i + 2 * Real.pi) := by
      have h1 : VertIllum i (i + (n : ℤ)) := ⟨u, fun k _ _ => hall k⟩
      have h2 := harc_of_Vert i (i + (n : ℤ)) (by omega) h1 (θ i) (θ (i + (n : ℤ)))
        (hθ_strict (by omega)) (hθ_strict (by omega))
      rwa [hθ_per i] at h2
    exact not_arcIllum_full_period hK h0 hw horth (θ i) hfull
  have hex_unillum : ∀ i : ℤ, ∃ d : ℕ, 0 < d ∧ ¬ VertIllum i (i + (d : ℤ)) := fun i => by
    have hne0 : 0 < n - 1 := by
      by_contra hle; push Not at hle
      have h := hnot_Vert_all i
      have heq : i + (n : ℤ) - 1 = i := by omega
      rw [heq] at h; exact h (hVert_self i)
    exact ⟨n - 1, hne0, by convert hnot_Vert_all i using 2; omega⟩
  let R_idx : ℤ → ℤ := fun i => i + (Nat.find (hex_unillum i) : ℤ)
  have hR_spec : ∀ i : ℤ, i < R_idx i ∧ R_idx i ≤ i + (n : ℤ) - 1 ∧
      ¬ VertIllum i (R_idx i) ∧ VertIllum i (R_idx i - 1) := by
    intro i
    have hd_spec := Nat.find_spec (hex_unillum i)
    have hd_pos : 0 < Nat.find (hex_unillum i) := hd_spec.1
    have hne0 : 0 < n - 1 := by
      by_contra hle; push Not at hle
      have h := hnot_Vert_all i; have heq : i + (n : ℤ) - 1 = i := by omega
      rw [heq] at h; exact h (hVert_self i)
    have hd_le : Nat.find (hex_unillum i) ≤ n - 1 :=
      Nat.find_min' (hex_unillum i) ⟨hne0, by convert hnot_Vert_all i using 2; omega⟩
    have hprev : VertIllum i (R_idx i - 1) := by
      by_cases hd1 : Nat.find (hex_unillum i) = 1
      · have heq : R_idx i - 1 = i := by dsimp only [R_idx]; omega
        rw [heq]; exact hVert_self i
      · have hmin := Nat.find_min (hex_unillum i) (m := Nat.find (hex_unillum i) - 1) (by omega)
        push Not at hmin
        have hok := hmin (by omega)
        convert hok using 2; dsimp only [R_idx]; omega
    exact ⟨by dsimp only [R_idx]; omega, by dsimp only [R_idx]; omega, hd_spec.2, hprev⟩
  have hR_mono : Monotone R_idx := by
    intro i₁ i₂ hi
    by_contra hlt; push Not at hlt
    have hle : R_idx i₂ ≤ R_idx i₁ - 1 := by omega
    obtain ⟨u, hu⟩ := (hR_spec i₁).2.2.2
    exact (hR_spec i₂).2.2.1 ⟨u, fun k h1 h2 => hu k (hi.trans h1) (h2.trans hle)⟩
  have hVert_shift : ∀ (i j : ℤ), VertIllum (i + (n : ℤ)) (j + (n : ℤ)) ↔ VertIllum i j := by
    intro i j
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, fun k h1 h2 => ?_⟩
      have h := hu (k + (n : ℤ)) (by omega) (by omega)
      rwa [hθ_per k, hγ_2pi] at h
    · rintro ⟨u, hu⟩
      refine ⟨u, fun k h1 h2 => ?_⟩
      have h := hu (k - (n : ℤ)) (by omega) (by omega)
      have heq : k = (k - (n : ℤ)) + (n : ℤ) := by ring
      rwa [heq, hθ_per, hγ_2pi]
  have hR_per : ∀ i : ℤ, R_idx (i + (n : ℤ)) = R_idx i + (n : ℤ) := by
    intro i
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hle : R_idx i + (n : ℤ) ≤ R_idx (i + (n : ℤ)) - 1 := by omega
      obtain ⟨u, hu⟩ := (hR_spec (i + (n : ℤ))).2.2.2
      exact (hR_spec i).2.2.1 ((hVert_shift i (R_idx i)).mp ⟨u, fun k h1 h2 => hu k h1 (h2.trans hle)⟩)
    · by_contra hlt; push Not at hlt
      have hle : R_idx (i + (n : ℤ)) - (n : ℤ) ≤ R_idx i - 1 := by omega
      obtain ⟨u, hu⟩ := (hR_spec i).2.2.2
      have hsh := (hVert_shift i (R_idx (i + (n : ℤ)) - (n : ℤ))).mpr
        ⟨u, fun k h1 h2 => hu k h1 (h2.trans hle)⟩
      have heq : R_idx (i + (n : ℤ)) - (n : ℤ) + (n : ℤ) = R_idx (i + (n : ℤ)) := by ring
      rw [heq] at hsh; exact (hR_spec (i + (n : ℤ))).2.2.1 hsh
  have hreach_eq : ∀ (i : ℤ) (t : ℝ), θ (i - 1) < t → t ≤ θ i →
      reachAsym K (radialShadowCurve K w.1 e1 e2) t = θ (R_idx i) := by
    intro i t hlo hhi
    have hRi_gt : i < R_idx i := (hR_spec i).1
    have hRi_le : R_idx i ≤ i + (n : ℤ) - 1 := (hR_spec i).2.1
    have hθR_lt : θ (R_idx i) < t + 2 * Real.pi := by
      have h1 : θ (R_idx i) ≤ θ (i - 1 + (n : ℤ)) := hθ_strict.monotone (by omega)
      rw [hθ_per (i - 1)] at h1; linarith
    have ht_lt_θR : t < θ (R_idx i) := hhi.trans_lt (hθ_strict hRi_gt)
    apply le_antisymm
    · apply csSup_le
      · exact ⟨t, ⟨le_rfl, by linarith⟩, arcIllum_self hK h0 hγ_fr t⟩
      · rintro b ⟨_, hbill⟩
        by_contra hgt; push Not at hgt
        apply (hR_spec i).2.2.1
        obtain ⟨u, hu⟩ := hbill
        exact ⟨u, fun k hk1 hk2 => hu (θ k) ⟨hhi.trans (hθ_strict.monotone hk1),
          (hθ_strict.monotone hk2).trans hgt.le⟩⟩
    · apply le_of_forall_pos_le_add
      intro ε hε
      let b : ℝ := max t (θ (R_idx i) - ε)
      have hbt : t ≤ b := le_max_left _ _
      have hb_lt : b < θ (R_idx i) := max_lt ht_lt_θR (by linarith)
      have hb_ill : ArcIllum K (radialShadowCurve K w.1 e1 e2) t b := by
        have h1 : R_idx i - 1 + 1 = R_idx i := by ring
        exact harc_of_Vert i (R_idx i - 1) (by omega) (hR_spec i).2.2.2 t b hlo (by rwa [h1])
      have hb_le : b ≤ reachAsym K (radialShadowCurve K w.1 e1 e2) t :=
        le_csSup ⟨t + 2 * Real.pi, fun x hx => hx.1.2⟩ ⟨⟨hbt, hb_lt.le.trans hθR_lt.le⟩, hb_ill⟩
      linarith [le_max_right t (θ (R_idx i) - ε)]
  have hreach_iter_vert : ∀ (m : ℕ) (i : ℤ),
      (reachAsym K (radialShadowCurve K w.1 e1 e2))^[m] (θ i) = θ (R_idx^[m] i) := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hreach_eq (R_idx^[m] i) (θ (R_idx^[m] i)) (hθ_strict (by omega)) le_rfl
  by_cases h5 : ∀ i : ℤ, R_idx^[5] i ≤ i + (n : ℤ) - 1
  · obtain ⟨a₀, ha₀⟩ := discrete_reach_dichotomy_le_10 hn1 hn10 R_idx
      (fun i => (hR_spec i).1) hR_mono hR_per h5
    have h6_le : (reachAsym K (radialShadowCurve K w.1 e1 e2))^[6] (θ a₀) ≤ θ a₀ + 2 * Real.pi := by
      rw [hreach_iter_vert 6 a₀, ← hθ_per a₀]
      exact hθ_strict.monotone ha₀
    exact (not_lt_of_ge (curveVar_ge_twelve_of_iter6_le hK h0 hw horth h6_le) hlen).elim
  · push Not at h5
    obtain ⟨i₀, hi₀⟩ := h5
    have hi₀_ge : i₀ + (n : ℤ) ≤ R_idx^[5] i₀ := by omega
    let t₀ : ℝ := (θ (i₀ - 1) + θ i₀) / 2
    have ht₀_lo : θ (i₀ - 1) < t₀ := by dsimp only [t₀]; linarith [hθ_strict (show i₀ - 1 < i₀ by omega)]
    have ht₀_lt : t₀ < θ i₀ := by dsimp only [t₀]; linarith [hθ_strict (show i₀ - 1 < i₀ by omega)]
    have hiter5_t₀ : (reachAsym K (radialShadowCurve K w.1 e1 e2))^[5] t₀ = θ (R_idx^[5] i₀) := by
      have h1 : (reachAsym K (radialShadowCurve K w.1 e1 e2))^[5] t₀ =
          (reachAsym K (radialShadowCurve K w.1 e1 e2))^[4]
            (reachAsym K (radialShadowCurve K w.1 e1 e2) t₀) :=
        Function.iterate_succ_apply (reachAsym K (radialShadowCurve K w.1 e1 e2)) 4 t₀
      have h2 : R_idx^[5] i₀ = R_idx^[4] (R_idx i₀) := Function.iterate_succ_apply R_idx 4 i₀
      rw [h1, hreach_eq i₀ t₀ ht₀_lo ht₀_lt.le, hreach_iter_vert 4 (R_idx i₀), ← h2]
    have hgt5 : t₀ + 2 * Real.pi < (reachAsym K (radialShadowCurve K w.1 e1 e2))^[5] t₀ := by
      rw [hiter5_t₀]
      have hge : θ i₀ + 2 * Real.pi ≤ θ (R_idx^[5] i₀) := by
        rw [← hθ_per i₀]; exact hθ_strict.monotone hi₀_ge
      linarith
    exact five_cut_of_iter5_gt hK h0 hw horth hgt5

/-! ### Main Corollary: Asymmetric Hadwiger `c(K) ≤ 7` for All 3-Polytopes with `|V| ≤ 10` -/

/-- Image of `convexHull ℝ S` under an affine map `x ↦ L x + b`. -/
lemma image_convexHull_affine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (b : F) (S : Set E) :
    (fun x => L x + b) '' convexHull ℝ S = convexHull ℝ ((fun x => L x + b) '' S) := by
  let f : E →ᵃ[ℝ] F := L.toAffineMap + AffineMap.const ℝ E b
  have hf : (f : E → F) = fun x => L x + b := rfl
  rw [← hf, AffineMap.image_convexHull]

/-- **Theorem 1 (Illumination Form)**: Every non-parallelepiped convex 3-polytope `K = conv(V)`
with nonempty interior and `V.card ≤ 10` is illuminated by 7 nonzero directions. -/
theorem polytope_le_10_vertices_illumination
    (V : Finset R3) (hV_card : V.card ≤ 10)
    (hK_int : (interior (convexHull ℝ (V : Set R3))).Nonempty)
    (hK_notP : ¬ IsParallelepiped (convexHull ℝ (V : Set R3))) :
    ∃ d : Fin 7 → R3, (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier (convexHull ℝ (V : Set R3)),
        ∃ i : Fin 7, Illuminates (convexHull ℝ (V : Set R3)) (d i) x := by
  classical
  let K : Set R3 := convexHull ℝ (V : Set R3)
  have hK : IsConvexBody K :=
    ⟨V.finite_toSet.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, hK_int⟩
  obtain ⟨M, p₀, hK', h0', hhd, hB', _, hmean'⟩ := meanWidth_john_strict_lt hK hK_notP
  let K' : Set R3 := M.symm '' ((fun x => x - p₀) '' K)
  change IsConvexBody K' at hK'
  change (0 : R3) ∈ interior K' at h0'
  rw [← hhd] at hB' hmean'
  obtain ⟨w, e1, e2, hw, horth, _, hlen_lt12⟩ :=
    exists_short_shadow_boundary hK' h0' hB' hmean'
  let f : R3 → Perp w.1 := fun x => piW w.1 (M.symm x) + piW w.1 (-M.symm p₀)
  let P : Finset (Perp w.1) := V.image f
  have hP_card : P.card ≤ 10 := Finset.card_image_le.trans hV_card
  have hK'_aff : K' = (fun x => M.symm x + (-M.symm p₀)) '' K := john_normalize_eq_affine K M p₀
  have hM_eq : piW w.1 '' K' = convexHull ℝ (P : Set (Perp w.1)) := by
    have hcomp : piW w.1 '' K' = f '' K := by
      rw [hK'_aff, ← Set.image_comp]
      congr 1; funext x; dsimp only [Function.comp, f]; rw [map_add]
    rw [hcomp]
    let L : R3 →ₗ[ℝ] Perp w.1 := (piW w.1).toLinearMap.comp M.symm.toLinearEquiv.toLinearMap
    have hf_eq : f = fun x => L x + piW w.1 (-M.symm p₀) := rfl
    rw [hf_eq, image_convexHull_affine L _ (V : Set R3)]
    simp [P, f, hf_eq]
  obtain ⟨u5, hu5⟩ := ten_shadow_vertex_sharp_5cut hK' h0' hw horth hP_card hM_eq hlen_lt12
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  let u7' : Fin 7 → R3 := fun i =>
    if h : i.val < 5 then u5 ⟨i.val, h⟩
    else if i.val = 5 then w.1
    else -w.1
  have hu7'_illum : IlluminatesBoundary K' u7' := by
    intro x hx_fr
    by_cases hxsb : x ∈ shadowBoundary K' w.1
    · obtain ⟨i, hi⟩ := hu5 x hxsb
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      simpa [u7', i.isLt] using hi
    · rcases illuminate_outside_shadowBoundary hK' w ⟨hx_fr, hxsb⟩ with hw1 | hw2
      · exact ⟨⟨5, by decide⟩, by simpa [u7'] using hw1⟩
      · exact ⟨⟨6, by decide⟩, by simpa [u7'] using hw2⟩
  let φ : R3 ≃ₜ R3 := M.symm.toHomeomorph.trans (Homeomorph.addRight (-M.symm p₀))
  have hK'_φ : K' = φ '' K := hK'_aff
  have hpull : ∀ (u x : R3), Illuminates K' u (φ x) → Illuminates K (M u) x := by
    rintro u x ⟨hu_ne, t, ht, hxt⟩
    refine ⟨fun h => hu_ne (M.injective (by simpa using h)), t, ht, ?_⟩
    have hint_eq : interior K' = φ '' interior K := by rw [hK'_φ]; exact (φ.image_interior K).symm
    rw [hint_eq] at hxt
    obtain ⟨z, hz_int, hz_eq⟩ := hxt
    have hzx : z = x + t • M u := by
      apply φ.injective
      rw [hz_eq]
      change M.symm x + (-M.symm p₀) + t • u = M.symm (x + t • M u) + (-M.symm p₀)
      rw [map_add, map_smul, M.symm_apply_apply]; abel
    exact hzx ▸ hz_int
  let u7_safe : Fin 7 → R3 := fun i => if u7' i = 0 then w.1 else u7' i
  have hu7_safe_ne : ∀ i : Fin 7, u7_safe i ≠ 0 := fun i => by
    dsimp only [u7_safe]; split_ifs with h
    · exact hw_ne
    · exact h
  have hu7_safe_illum : IlluminatesBoundary K' u7_safe := fun x hx => by
    obtain ⟨i, hi⟩ := hu7'_illum x hx
    refine ⟨i, ?_⟩
    dsimp only [u7_safe]; rw [if_neg hi.1]; exact hi
  refine ⟨fun i => M (u7_safe i), fun i h => hu7_safe_ne i (M.injective (by simpa using h)), ?_⟩
  intro x hx_fr
  have hx'_fr : φ x ∈ frontier K' := by
    rw [hK'_φ, ← φ.image_frontier K]; exact ⟨x, hx_fr, rfl⟩
  obtain ⟨i, hi⟩ := hu7_safe_illum (φ x) hx'_fr
  exact ⟨i, hpull (u7_safe i) x hi⟩

/-- **Theorem 1 (Covering Form)**: Every non-parallelepiped convex 3-polytope `K = conv(V)`
with nonempty interior and `V.card ≤ 10` is covered by 7 uniform smaller positive homothets. -/
theorem polytope_le_10_vertices_c7
    (V : Finset R3) (hV_card : V.card ≤ 10)
    (hK_int : (interior (convexHull ℝ (V : Set R3))).Nonempty)
    (hK_notP : ¬ IsParallelepiped (convexHull ℝ (V : Set R3))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 7 → R3,
      convexHull ℝ (V : Set R3) ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' convexHull ℝ (V : Set R3) := by
  let K : Set R3 := convexHull ℝ (V : Set R3)
  have hK : IsConvexBody K :=
    ⟨V.finite_toSet.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, hK_int⟩
  obtain ⟨d, _, hill⟩ := polytope_le_10_vertices_illumination V hV_card hK_int hK_notP
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 7) hill

end

end Asym7
end Hadwiger3D
