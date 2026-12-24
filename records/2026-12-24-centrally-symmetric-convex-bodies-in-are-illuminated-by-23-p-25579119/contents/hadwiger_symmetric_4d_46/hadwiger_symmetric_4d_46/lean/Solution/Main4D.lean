import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Basic
import Solution.JohnNd
import Solution.JohnCone
import Solution.Spindle
import Solution.Icosahedral
import Solution.BoxCert
import Solution.CertData

open Set Metric
open Hadwiger4D.JohnNd Hadwiger4D.JohnCone Hadwiger4D.Spindle Hadwiger4D.Icosahedral
open Hadwiger4D.BoxCert

namespace Hadwiger4D
namespace Main4D

noncomputable section

/-- In John-aligned position (`B_2^4 ⊆ K' ⊆ R B_2^4`, `±R e₀ ∈ K'`, contact decomposition `(v, c)`),
every point `x ∈ K'` with `‖x‖ ≥ 1` and `x 0 ≥ 0` satisfies `x - τ • (±U23 i) ∈ interior (S_R)`. -/
private lemma exists_u23_sub_mem_int_spindle {K' : Set R4} {R : ℝ}
    (hR_ge1 : 1 ≤ R) (hR_le2 : R ≤ 2)
    (hR_bound : ∀ y ∈ K', ‖y‖ ≤ R)
    {r_cnt : ℕ} {v : Fin r_cnt → R4} {c : Fin r_cnt → ℝ}
    (hv_norm : ∀ s : Fin r_cnt, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r_cnt, 0 < c s)
    (hc_sum : ∑ s : Fin r_cnt, c s = (4 : ℝ))
    (hdecomp : ∀ x y : R4, inner ℝ x y = ∑ s : Fin r_cnt, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r_cnt, ∀ y ∈ K', |inner ℝ (v s) y| ≤ 1)
    (he₀_mem : R • (mkR4 1 0) ∈ K')
    {x : R4} (hxK : x ∈ K') (hx_ge1 : 1 ≤ ‖x‖) (hx0_nn : 0 ≤ x 0) :
    ∃ i : Fin 23, ∃ τ : ℝ, 0 < τ ∧
      (x - τ • U23 i ∈ interior (spindle R (mkR4 1 0)) ∨
       x - τ • (-U23 i) ∈ interior (spindle R (mkR4 1 0))) := by
  let e₀ : R4 := mkR4 1 0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_mkR4, norm_zero]; norm_num
    nlinarith [norm_nonneg e₀]
  let t0 : ℝ := x 0
  let xp : R3 := tailR3 x
  let r0 : ℝ := ‖xp‖
  have hx_eq : x = mkR4 t0 xp := (mkR4_tailR3 x).symm
  have hx_norm_sq : ‖x‖ ^ 2 = t0 ^ 2 + r0 ^ 2 := by
    conv_lhs => rw [hx_eq]; exact norm_sq_mkR4 t0 xp
  have hx_leR : ‖x‖ ≤ R := hR_bound x hxK
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx_ge1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  by_cases hr_lt1 : r0 < 1
  · -- Case 1: Polar cap (`r0 < 1`), illuminated by `±e₀ = ±U23 0`.
    have ht0_pos : 0 < t0 := by
      have ht0_sq : 0 < t0 ^ 2 := by nlinarith [hx_ge1, hx_norm_sq, norm_nonneg xp]
      nlinarith [hx0_nn]
    refine ⟨0, t0, ht0_pos, Or.inl ?_⟩
    have hU0 : U23 0 = e₀ := by simp [U23, e₀]
    rw [hU0]
    have hsub : x - t0 • e₀ = mkR4 0 xp := by
      conv_lhs => rw [hx_eq]
      rw [mkR4_smul, mkR4_sub, mul_one, sub_self, smul_zero, sub_zero]
    rw [hsub]
    apply ball_subset_interior_spindle R e₀
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖mkR4 0 xp‖ ^ 2 = r0 ^ 2 := by rw [norm_sq_mkR4]; ring
    nlinarith [norm_nonneg (mkR4 0 xp), norm_nonneg xp]
  · -- Case 2: Outer region (`1 ≤ r0`).
    push Not at hr_lt1
    have hr0_pos : 0 < r0 := lt_of_lt_of_le zero_lt_one hr_lt1
    let u : R3 := r0⁻¹ • xp
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0_pos), inv_mul_cancel₀ hr0_pos.ne']
    have hxp_eq : xp = r0 • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
    obtain ⟨g, hg_ih, p, q, hp0, hp1, hq0, hq1, hgu, _, _⟩ := exists_ih_fold u hu_norm
    have hgu_wRay : g u = ‖wRay p q‖⁻¹ • wRay p q := by
      rw [hgu, norm_wRay_eq]; rfl
    -- Helper: pull back any certified witness `(q_dir, τ')` for `λ • x` (`1 ≤ λ`) to `x`.
    have hpullback : ∀ (lam : ℝ), 1 ≤ lam →
        ∀ (q_dir : R4), (q_dir = mkR4 0 v3Hat ∨ q_dir = mkR4 c0 (s0 • v5Hat)) →
        ∀ (τ' : ℝ), 0 < τ' →
        mkR4 (lam * t0) ((lam * r0) • (‖wRay p q‖⁻¹ • wRay p q)) - τ' • q_dir ∈
          interior (spindle R e₀) →
        ∃ i : Fin 23, ∃ τ : ℝ, 0 < τ ∧
          (x - τ • U23 i ∈ interior (spindle R e₀) ∨
           x - τ • (-U23 i) ∈ interior (spindle R e₀)) := by
      intro lam hlam q_dir hq_dir τ' hτ' hmem_int
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
      let Ginv : R4 ≃ₗᵢ[ℝ] R4 := liftR3 g.symm
      have hGinv_e0 : Ginv e₀ = e₀ := by
        dsimp only [Ginv, e₀]; rw [liftR3_mkR4, map_zero]
      have hmem1 : Ginv (mkR4 (lam * t0) ((lam * r0) • (‖wRay p q‖⁻¹ • wRay p q)) - τ' • q_dir) ∈
          interior (spindle R e₀) :=
        isometry_mem_interior_spindle Ginv hGinv_e0 hmem_int
      have hGinv_x' : Ginv (mkR4 (lam * t0) ((lam * r0) • (‖wRay p q‖⁻¹ • wRay p q))) = lam • x := by
        rw [← hgu_wRay]
        dsimp only [Ginv]
        rw [liftR3_mkR4, map_smul, g.symm_apply_apply, hx_eq, hxp_eq, mkR4_smul, mul_smul]
      rw [map_sub, map_smul, hGinv_x'] at hmem1
      have hmem2 : lam⁻¹ • (lam • x - τ' • Ginv q_dir) ∈ interior (spindle R e₀) :=
        smul_mem_interior_spindle_of_le_one (inv_pos.mpr hlam_pos)
          ((inv_le_one₀ hlam_pos).mpr hlam) hmem1
      have hvec2 : lam⁻¹ • (lam • x - τ' • Ginv q_dir) = x - (lam⁻¹ * τ') • Ginv q_dir := by
        rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      rw [hvec2] at hmem2
      have hgsymm_ih : IsIh g.symm := isIh_symm hg_ih
      rcases hq_dir with rfl | rfl
      · -- `q_dir = (0, v3Hat)`
        obtain ⟨j, hj⟩ := hgsymm_ih.2 0
        have hGq : Ginv (mkR4 0 v3Hat) = mkR4 0 ((1 / Real.sqrt 3) • vDodecRaw j) := by
          dsimp only [Ginv, v3Hat]; rw [liftR3_mkR4, map_smul, hj]
        obtain ⟨i, hi | hi⟩ := mem_U23_dodec j
        · refine ⟨i, lam⁻¹ * τ', mul_pos (inv_pos.mpr hlam_pos) hτ', Or.inl ?_⟩
          rwa [hGq, hi] at hmem2
        · refine ⟨i, lam⁻¹ * τ', mul_pos (inv_pos.mpr hlam_pos) hτ', Or.inr ?_⟩
          rwa [hGq, hi] at hmem2
      · -- `q_dir = (c0, s0 • v5Hat)`
        obtain ⟨j, hj⟩ := hgsymm_ih.1 0
        have hGq : Ginv (mkR4 c0 (s0 • v5Hat)) =
            mkR4 c0 ((s0 / Real.sqrt (phi + 2)) • vIcoRaw j) := by
          dsimp only [Ginv, v5Hat]
          rw [liftR3_mkR4, map_smul, map_smul, hj, smul_smul]
          congr 2; ring
        obtain ⟨i, hi⟩ := mem_U23_ico j
        refine ⟨i, lam⁻¹ * τ', mul_pos (inv_pos.mpr hlam_pos) hτ', Or.inl ?_⟩
        rwa [hGq, ← hi] at hmem2
    -- Split on `R ≤ 37/20 = 18500/10000` (lower tree, ball bound) vs `37/20 < R` (upper tree, ball + cone).
    by_cases hRsplit : R ≤ (18500 : ℝ) / DR
    · -- Lower regime `R ∈ [1, 37/20]`
      let lam : ℝ := R / ‖x‖
      have hlam_ge1 : 1 ≤ lam := (one_le_div hx_pos).mpr hx_leR
      let r' : ℝ := lam * r0
      let t' : ℝ := lam * t0
      have hr'_ge1 : 1 ≤ r' := by
        dsimp only [r']; nlinarith only [hr_lt1, hlam_ge1]
      have htr_sq : t' ^ 2 + r' ^ 2 = R ^ 2 := by
        dsimp only [t', r', lam]
        calc (R / ‖x‖ * t0) ^ 2 + (R / ‖x‖ * r0) ^ 2
            = (R / ‖x‖) ^ 2 * (t0 ^ 2 + r0 ^ 2) := by ring
          _ = (R / ‖x‖) ^ 2 * ‖x‖ ^ 2 := by rw [← hx_norm_sq]
          _ = R ^ 2 := by field_simp [hx_pos.ne']
      have hr'_leR : r' ≤ R := by nlinarith only [htr_sq, sq_nonneg t', hr'_ge1, hR_pos]
      have ht'_eq : t' = Real.sqrt (R ^ 2 - r' ^ 2) := by
        have h1 : R ^ 2 - r' ^ 2 = t' ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (mul_nonneg (by positivity) hx0_nn)]
      let η : ℝ := if R = 1 then 0 else (r' - 1) / (R - 1)
      have hη0 : 0 ≤ η := by
        dsimp only [η]; split_ifs with h1
        · exact le_refl 0
        · exact div_nonneg (sub_nonneg.mpr hr'_ge1) (sub_pos.mpr (lt_of_le_of_ne hR_ge1 (Ne.symm h1))).le
      have hη1 : η ≤ 1 := by
        dsimp only [η]; split_ifs with h1
        · exact zero_le_one
        · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hR_ge1 (Ne.symm h1)))]; linarith
      have hr'_param : r' = 1 + η * (R - 1) := by
        dsimp only [η]; split_ifs with h1
        · subst h1; linarith
        · have hne : R - 1 ≠ 0 := sub_ne_zero.mpr h1
          field_simp [hne]; ring
      have hcert := checkTree_sound treeLo
        (R0 := 10000) (R1 := 18500) (e0 := 0) (e1 := 10000)
        (p0 := 0) (p1 := 10000) (q0 := 0) (q1 := 10000) (useCone := false)
        (R := R) (η := η) (p := p) (q := q)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [DR_eq]; norm_num; exact hR_ge1) hRsplit
        (by rw [DR_eq]; norm_num; exact hη0) (by rw [DR_eq]; norm_num; exact hη1)
        (by rw [DR_eq]; norm_num; exact hp0) (by rw [DR_eq]; norm_num; exact hp1)
        (by rw [DR_eq]; norm_num; exact hq0) (by rw [DR_eq]; norm_num; exact hq1)
        cert_lo_valid
      simp only [Bool.false_eq_true, ↓reduceIte] at hcert
      rw [← hr'_param, ← ht'_eq] at hcert
      obtain ⟨q_dir, hq_dir, τ', hτ', hmem_int⟩ := hcert
      exact hpullback lam hlam_ge1 q_dir hq_dir τ' hτ' hmem_int
    · -- Upper regime `R ∈ (37/20, 2]`: apply Quadratic John-Cone Outer Bound (`n = 4`)!
      push Not at hRsplit
      have hR_gt_sqrt3 : Real.sqrt ((4 : ℕ) - 1 : ℝ) < R := by
        have h1 : (18500 : ℝ) / DR = 37 / 20 := by rw [DR_eq]; norm_num
        have hsq : Real.sqrt ((4 : ℕ) - 1 : ℝ) ^ 2 < (37 / 20 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hlt : Real.sqrt ((4 : ℕ) - 1 : ℝ) < 37 / 20 := by
          nlinarith only [hsq, Real.sqrt_nonneg ((4 : ℕ) - 1 : ℝ)]
        exact hlt.trans (h1 ▸ hRsplit)
      have hinner_e0x : inner ℝ e₀ x = t0 := by
        conv_lhs => rw [hx_eq]
        dsimp only [e₀]; rw [inner_mkR4, inner_zero_left]; ring
      have hperp_eq : ‖x - (inner ℝ e₀ x) • e₀‖ = r0 := by
        rw [hinner_e0x]
        have hsub : x - t0 • e₀ = mkR4 0 xp := by
          conv_lhs => rw [hx_eq]
          dsimp only [e₀]; rw [mkR4_smul, mkR4_sub, mul_one, sub_self, smul_zero, sub_zero]
        rw [hsub]
        have hsq : ‖mkR4 0 xp‖ ^ 2 = r0 ^ 2 := by rw [norm_sq_mkR4]; ring
        nlinarith only [hsq, norm_nonneg (mkR4 0 xp), norm_nonneg xp]
      have hcone := quadratic_john_cone_bound_nd 4 (by omega) r_cnt v c hv_norm hc_pos hc_sum
        hdecomp R hR_gt_sqrt3 e₀ he₀_norm (fun s ↦ hsupport s (R • e₀) he₀_mem)
        x (fun s ↦ hsupport s x hxK) (by rw [hperp_eq]; exact hr_lt1)
      rw [hperp_eq, hinner_e0x, abs_of_nonneg hx0_nn] at hcone
      -- `hcone : t0 + johnConeSlope 4 R * r0 ≤ R`
      have hk_pos : 0 < johnConeSlope 4 R := by
        dsimp only [johnConeSlope]
        have hR2_gt3 : (3 : ℝ) < R ^ 2 := by
          have h1 : Real.sqrt ((4 : ℕ) - 1 : ℝ) ^ 2 < R ^ 2 :=
            pow_lt_pow_left₀ hR_gt_sqrt3 (Real.sqrt_nonneg _) (by norm_num)
          rw [Real.sq_sqrt (by norm_num)] at h1; norm_num at h1; exact h1
        exact div_pos (by norm_num; linarith) (Real.sqrt_pos.mpr (by linarith))
      have hden_cone_pos : 0 < t0 + johnConeSlope 4 R * r0 := by
        have : 0 < johnConeSlope 4 R * r0 := mul_pos hk_pos hr0_pos
        linarith [hx0_nn]
      let lam : ℝ := min (R / ‖x‖) (R / (t0 + johnConeSlope 4 R * r0))
      have hlam_ge1 : 1 ≤ lam :=
        le_min ((one_le_div hx_pos).mpr hx_leR) ((one_le_div hden_cone_pos).mpr hcone)
      let r' : ℝ := lam * r0
      let t' : ℝ := lam * t0
      have hr'_ge1 : 1 ≤ r' := by dsimp only [r']; nlinarith only [hr_lt1, hlam_ge1]
      have hball_le : t' ^ 2 + r' ^ 2 ≤ R ^ 2 := by
        have hle : lam ≤ R / ‖x‖ := min_le_left _ _
        have hsq : lam ^ 2 * ‖x‖ ^ 2 ≤ R ^ 2 := by
          have h1 : lam * ‖x‖ ≤ R := (le_div_iff₀ hx_pos).mp hle
          have h2 : 0 ≤ lam * ‖x‖ := mul_nonneg (by linarith) hx_pos.le
          nlinarith only [h1, h2]
        have hcalc : t' ^ 2 + r' ^ 2 = lam ^ 2 * ‖x‖ ^ 2 := by
          dsimp only [t', r']; rw [hx_norm_sq]; ring
        linarith
      have hr'_leR : r' ≤ R := by nlinarith only [hball_le, sq_nonneg t', hr'_ge1, hR_pos]
      have hcone_le : t' + johnConeSlope 4 R * r' ≤ R := by
        have hle : lam ≤ R / (t0 + johnConeSlope 4 R * r0) := min_le_right _ _
        have h1 : lam * (t0 + johnConeSlope 4 R * r0) ≤ R := (le_div_iff₀ hden_cone_pos).mp hle
        dsimp only [t', r']; linarith
      have ht'_eq : t' = min (Real.sqrt (R ^ 2 - r' ^ 2)) (R - johnConeSlope 4 R * r') := by
        have hle_ball : t' ≤ Real.sqrt (R ^ 2 - r' ^ 2) := by
          have hsq : t' ^ 2 ≤ Real.sqrt (R ^ 2 - r' ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by linarith [sq_nonneg t'])]; linarith
          have ht'_nn : 0 ≤ t' := mul_nonneg (by linarith : 0 ≤ lam) hx0_nn
          nlinarith only [hsq, ht'_nn, Real.sqrt_nonneg (R ^ 2 - r' ^ 2)]
        have hle_cone : t' ≤ R - johnConeSlope 4 R * r' := by linarith
        apply le_antisymm (le_min hle_ball hle_cone)
        rcases min_cases (R / ‖x‖) (R / (t0 + johnConeSlope 4 R * r0)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · refine (min_le_left _ _).trans ?_
          have hlam_eq : lam = R / ‖x‖ := hmin
          have htr_eq : t' ^ 2 + r' ^ 2 = R ^ 2 := by
            dsimp only [t', r']; rw [hlam_eq]
            calc (R / ‖x‖ * t0) ^ 2 + (R / ‖x‖ * r0) ^ 2
                = (R / ‖x‖) ^ 2 * ‖x‖ ^ 2 := by rw [hx_norm_sq]; ring
              _ = R ^ 2 := by field_simp [hx_pos.ne']
          have h1 : R ^ 2 - r' ^ 2 = t' ^ 2 := by linarith
          rw [h1, Real.sqrt_sq (mul_nonneg (by linarith : 0 ≤ lam) hx0_nn)]
        · refine (min_le_right _ _).trans ?_
          have hlam_eq : lam = R / (t0 + johnConeSlope 4 R * r0) := hmin
          have heq : t' + johnConeSlope 4 R * r' = R := by
            dsimp only [t', r']; rw [hlam_eq]
            have h1 : R / (t0 + johnConeSlope 4 R * r0) * t0 +
                johnConeSlope 4 R * (R / (t0 + johnConeSlope 4 R * r0) * r0) =
                R / (t0 + johnConeSlope 4 R * r0) * (t0 + johnConeSlope 4 R * r0) := by ring
            rw [h1, div_mul_cancel₀ _ hden_cone_pos.ne']
          linarith
      have hR_gt1 : 1 < R := by
        have h1 : (1 : ℝ) < (18500 : ℝ) / DR := by rw [DR_eq]; norm_num
        linarith
      let η : ℝ := (r' - 1) / (R - 1)
      have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hr'_ge1) (sub_pos.mpr hR_gt1).le
      have hη1 : η ≤ 1 := by rw [div_le_one (sub_pos.mpr hR_gt1)]; linarith
      have hr'_param : r' = 1 + η * (R - 1) := by
        dsimp only [η]; have hne : R - 1 ≠ 0 := (sub_pos.mpr hR_gt1).ne'
        field_simp [hne]; ring
      have hcert := checkTree_sound treeHi
        (R0 := 18500) (R1 := 20000) (e0 := 0) (e1 := 10000)
        (p0 := 0) (p1 := 10000) (q0 := 0) (q1 := 10000) (useCone := true)
        (R := R) (η := η) (p := p) (q := q)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hRsplit.le (by rw [DR_eq]; norm_num; exact hR_le2)
        (by rw [DR_eq]; norm_num; exact hη0) (by rw [DR_eq]; norm_num; exact hη1)
        (by rw [DR_eq]; norm_num; exact hp0) (by rw [DR_eq]; norm_num; exact hp1)
        (by rw [DR_eq]; norm_num; exact hq0) (by rw [DR_eq]; norm_num; exact hq1)
        cert_hi_valid
      simp only [↓reduceIte] at hcert
      rw [← hr'_param, ← ht'_eq] at hcert
      obtain ⟨q_dir, hq_dir, τ', hτ', hmem_int⟩ := hcert
      exact hpullback lam hlam_ge1 q_dir hq_dir τ' hτ' hmem_int

/-- **Origin-Symmetric 4D Opposite-Pair Illumination (`c_±(K) ≤ 46`)**. -/
theorem origin_symmetric_4d_illumination {K : Set R4}
    (hK : IsConvexBody K) (hK_symm : ∀ x : R4, x ∈ K ↔ -x ∈ K) :
    ∃ (d : Fin 23 → R4), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 23,
        (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
        (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K) := by
  obtain ⟨T, R, hR_ge1, hR_le_sqrt4, hB, hK', hK'_symm, hpos_pole, hneg_pole, hR_bound,
    r_cnt, v, c, hv_norm, hc_pos, hc_sum, hdecomp, hsupport⟩ :=
    exists_john_aligned_max (n := 4) (by omega) hK hK_symm
  let K' : Set R4 := T '' K
  let e₀ : R4 := mkR4 1 0
  have he₀_eq : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : R4) = e₀ := by
    ext i; fin_cases i <;> simp [e₀, mkR4]
  rw [he₀_eq] at hpos_pole hneg_pole
  have hR_le2 : R ≤ 2 := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [h4] using hR_le_sqrt4
  have hsp_sub : spindle R e₀ ⊆ K' := spindle_subset_of_convex hK'.convex hB hpos_pole hneg_pole
  have hsp_int : interior (spindle R e₀) ⊆ interior K' := interior_mono hsp_sub
  -- Prove illumination of `frontier K'` by `±U23`.
  have hillum_K' : ∀ y ∈ frontier K', ∃ i : Fin 23,
      (∃ t : ℝ, 0 < t ∧ y + t • U23 i ∈ interior K') ∨
      (∃ t : ℝ, 0 < t ∧ y + t • (-U23 i) ∈ interior K') := by
    intro y hy_fr
    rw [convexBody_frontier_eq hK'] at hy_fr
    rcases hy_fr with ⟨hyK', hy_nint⟩
    have hy_ge1 : 1 ≤ ‖y‖ := by
      by_contra hlt; push Not at hlt
      have : y ∈ interior K' :=
        interior_maximal (Metric.ball_subset_closedBall.trans hB) isOpen_ball
          (by rw [Metric.mem_ball, dist_zero_right]; exact hlt)
      exact hy_nint this
    by_cases hy0 : 0 ≤ y 0
    · obtain ⟨i, τ, hτ, hpos | hneg⟩ := exists_u23_sub_mem_int_spindle hR_ge1 hR_le2 hR_bound
        hv_norm hc_pos (by norm_num at hc_sum; exact hc_sum) hdecomp hsupport hpos_pole
        hyK' hy_ge1 hy0
      · refine ⟨i, Or.inr ⟨τ, hτ, hsp_int ?_⟩⟩
        simpa [sub_eq_add_neg, smul_neg] using hpos
      · refine ⟨i, Or.inl ⟨τ, hτ, hsp_int ?_⟩⟩
        simpa [sub_eq_add_neg, smul_neg] using hneg
    · push Not at hy0
      have hnyK' : -y ∈ K' := (hK'_symm y).mp hyK'
      have hny_ge1 : 1 ≤ ‖-y‖ := by rwa [norm_neg]
      have hny0 : 0 ≤ (-y) 0 := by change 0 ≤ -(y 0); linarith
      obtain ⟨i, τ, hτ, hpos | hneg⟩ := exists_u23_sub_mem_int_spindle hR_ge1 hR_le2 hR_bound
        hv_norm hc_pos (by norm_num at hc_sum; exact hc_sum) hdecomp hsupport hpos_pole
        hnyK' hny_ge1 hny0
      · have hint_neg : ∀ z ∈ interior K', -z ∈ interior K' := by
          intro z hz
          let e : R4 ≃ₜ R4 := Homeomorph.neg R4
          have heq : e '' K' = K' := by
            ext w; simp only [e, mem_image]; constructor
            · rintro ⟨a, ha, rfl⟩; exact (hK'_symm a).mp ha
            · intro hw; exact ⟨-w, (hK'_symm w).mp hw, neg_neg w⟩
          have : e z ∈ e '' interior K' := ⟨z, hz, rfl⟩
          rwa [e.image_interior, heq] at this
        refine ⟨i, Or.inl ⟨τ, hτ, ?_⟩⟩
        have h1 := hint_neg _ (hsp_int hpos)
        have h2 : -(-y - τ • U23 i) = y + τ • U23 i := by abel
        rwa [h2] at h1
      · have hint_neg : ∀ z ∈ interior K', -z ∈ interior K' := by
          intro z hz
          let e : R4 ≃ₜ R4 := Homeomorph.neg R4
          have heq : e '' K' = K' := by
            ext w; simp only [e, mem_image]; constructor
            · rintro ⟨a, ha, rfl⟩; exact (hK'_symm a).mp ha
            · intro hw; exact ⟨-w, (hK'_symm w).mp hw, neg_neg w⟩
          have : e z ∈ e '' interior K' := ⟨z, hz, rfl⟩
          rwa [e.image_interior, heq] at this
        refine ⟨i, Or.inr ⟨τ, hτ, ?_⟩⟩
        have h1 := hint_neg _ (hsp_int hneg)
        have h2 : -(-y - τ • (-U23 i)) = y + τ • (-U23 i) := by abel
        rwa [h2] at h1
  -- Pull back directions `d i := T.symm (U23 i)` to `K`.
  let d : Fin 23 → R4 := fun i ↦ T.symm (U23 i)
  refine ⟨d, fun i h0 ↦ U23_ne_zero i (T.symm.injective (by rwa [map_zero])), ?_⟩
  intro x hx_fr
  have hTx_fr : T x ∈ frontier K' := by
    have heq : K' = (fun z ↦ T z + 0) '' K := by simp [K']
    rw [heq, frontier_image_affine]
    exact ⟨x, hx_fr, by simp⟩
  have hpull_int : ∀ z : R4, T z ∈ interior K' → z ∈ interior K := by
    intro z hz
    have heq : K' = (fun w ↦ T w + 0) '' K := by simp [K']
    rw [heq, interior_image_affine] at hz
    rcases hz with ⟨w, hw, hweq⟩
    have : w = z := T.injective (by simpa using hweq)
    rwa [← this]
  obtain ⟨i, ⟨t, ht, hmem⟩ | ⟨t, ht, hmem⟩⟩ := hillum_K' (T x) hTx_fr
  · refine ⟨i, Or.inl ⟨t, ht, hpull_int _ ?_⟩⟩
    rwa [map_add, map_smul, T.apply_symm_apply]
  · refine ⟨i, Or.inr ⟨t, ht, hpull_int _ ?_⟩⟩
    rwa [map_add, map_smul, map_neg, T.apply_symm_apply]

/-- **Origin-Symmetric 4D Homothet-Pair Covering (`H_4^s ≤ 46`, 23 symmetric pairs)**. -/
theorem origin_symmetric_4d_covering {K : Set R4}
    (hK : IsConvexBody K) (hK_symm : ∀ x : R4, x ∈ K ↔ -x ∈ K) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 23 → R4),
        K ⊆ ⋃ i : Fin 23, ((fun x ↦ r • x + v i) '' K ∪ (fun x ↦ r • x - v i) '' K) := by
  obtain ⟨d, _, hillum⟩ := origin_symmetric_4d_illumination hK hK_symm
  exact covering_of_opposite_pairs_illumination (by omega) hK hK_symm hillum

/-- **Arbitrary-Center 4D Opposite-Pair Illumination (`c_±(K) ≤ 46`)**. -/
theorem centrally_symmetric_4d_illumination {K : Set R4}
    (hK : IsConvexBody K) (c : R4) (hK_symm : ∀ x : R4, c + x ∈ K ↔ c - x ∈ K) :
    ∃ (d : Fin 23 → R4), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 23,
        (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
        (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K) := by
  let K₀ : Set R4 := (fun x ↦ x - c) '' K
  obtain ⟨hK₀_body, hK₀_symm⟩ := translate_origin_symm hK c hK_symm
  obtain ⟨d, hd_ne, hill⟩ := origin_symmetric_4d_illumination hK₀_body hK₀_symm
  let e : R4 ≃ₜ R4 := Homeomorph.addRight (-c)
  have hK₀_e : K₀ = e '' K := by ext y; simp [K₀, e, sub_eq_add_neg]
  have hpull_int : ∀ z, z - c ∈ interior K₀ → z ∈ interior K := by
    intro z hz
    rw [hK₀_e, ← e.image_interior] at hz
    obtain ⟨w, hw_int, hweq⟩ := hz
    have hzw : w = z := by
      have : w + (-c) = z - c := hweq
      rw [← sub_eq_add_neg] at this
      exact sub_left_inj.mp this
    exact hzw ▸ hw_int
  refine ⟨d, hd_ne, ?_⟩
  intro x hx_fr
  have hx₀_fr : x - c ∈ frontier K₀ := by
    rw [hK₀_e, ← e.image_frontier]
    exact ⟨x, hx_fr, by simp [e, sub_eq_add_neg]⟩
  obtain ⟨i, ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩⟩ := hill (x - c) hx₀_fr
  · refine ⟨i, Or.inl ⟨t, ht, hpull_int (x + t • d i) ?_⟩⟩
    have heq : x + t • d i - c = x - c + t • d i := by abel
    rwa [heq]
  · refine ⟨i, Or.inr ⟨t, ht, hpull_int (x + t • (-d i)) ?_⟩⟩
    have heq : x + t • (-d i) - c = x - c + t • (-d i) := by abel
    rwa [heq]

/-- **Arbitrary-Center 4D Homothet Covering (`H_4^s ≤ 46`)**. -/
theorem centrally_symmetric_4d_covering {K : Set R4}
    (hK : IsConvexBody K) (c : R4) (hK_symm : ∀ x : R4, c + x ∈ K ↔ c - x ∈ K) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 46 → R4),
        K ⊆ ⋃ i : Fin 46, (fun x ↦ r • x + v i) '' K := by
  let K₀ : Set R4 := (fun x ↦ x - c) '' K
  obtain ⟨hK₀_body, hK₀_symm⟩ := translate_origin_symm hK c hK_symm
  obtain ⟨r, hr0, hr1, w, hcov⟩ := origin_symmetric_4d_covering hK₀_body hK₀_symm
  let v : Fin 46 → R4 := fun j ↦
    if h : j.val < 23 then (1 - r) • c + w ⟨j.val, h⟩
    else (1 - r) • c - w ⟨j.val - 23, by omega⟩
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hx₀ : x - c ∈ K₀ := ⟨x, hxK, rfl⟩
  have hmem := hcov hx₀
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, hi | hi⟩ := hmem
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val, by omega⟩, y, hyK, ?_⟩
    have hlt : i.val < 23 := i.isLt
    simp only [v, hlt, ↓reduceDIte]
    have hsub : x = r • (y - c) + w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val + 23, by omega⟩, y, hyK, ?_⟩
    have hnot : ¬ (i.val + 23 < 23) := by omega
    simp only [v, hnot, ↓reduceDIte]
    have hidx : (⟨i.val + 23 - 23, by omega⟩ : Fin 23) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hsub : x = r • (y - c) - w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel

end

end Main4D
end Hadwiger4D
