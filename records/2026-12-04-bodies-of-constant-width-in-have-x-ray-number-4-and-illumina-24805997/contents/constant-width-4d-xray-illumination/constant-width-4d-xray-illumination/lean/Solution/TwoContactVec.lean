import Solution.Analytic

open Set Metric Filter Topology
open scoped Pointwise Matrix

namespace ConstantWidth4D

noncomputable section

/-! ### General contact predicate for any convex combination of contact directions -/

private lemma two_contact_lagrange_vec
    (c w q u : E4)
    (hc : ‖c‖ = 1) (hcw : inner ℝ c w = 0) (cw : ℝ) (hw_sq : ‖w‖ ^ 2 = 1 - cw)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • w) u) :
    let α := inner ℝ q c
    let g := inner ℝ q w
    (α ^ 2 ≤ s) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      ((Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g) ^ 2 ≤
        s * (Real.sqrt (1 - s) + μ) ^ 2 -
        2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
        s * (1 - cw) - (s - 1 / 2) ^ 2) := by
  dsimp only
  set α := inner ℝ q c
  set g := inner ℝ q w
  set w_vec : E4 := w
  set v_lam : E4 := Real.sqrt (1 - s) • c + Real.sqrt s • w_vec
  have hs_pos : 0 < s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hsq_1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1ms_pos.le
  have hqw : inner ℝ q w_vec = g := rfl
  have huv_lam : (1 / 2 : ℝ) ≤ inner ℝ v_lam u := huv
  have hα2_le_s : α ^ 2 ≤ s := by
    set y := inner ℝ c u
    have hy2 : 1 - s ≤ y ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) huc
      rwa [Real.mul_self_sqrt h1ms_pos.le, ← sq] at hsq
    have hcq : inner ℝ c q = α := real_inner_comm q c
    have huc_eq : inner ℝ u c = y := real_inner_comm c u
    let q' := q - α • c
    let u' := u - y • c
    have hq'_sq : ‖q'‖ ^ 2 = 1 - α ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [q', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, hc, hcq]
      have h1 : inner ℝ q c = α := rfl
      rw [h1]; ring
    have hu'_sq : ‖u'‖ ^ 2 = 1 - y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hc, huc_eq]
      have h1 : inner ℝ c u = y := rfl
      rw [h1]; ring
    have hqu' : inner ℝ q' u' = -(α * y) := by
      simp only [q', u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hc, hqu]
      have h1 : inner ℝ q c = α := rfl
      have h2 : inner ℝ c u = y := rfl
      rw [h1, h2]; ring
    have hcs : (inner ℝ q' u') ^ 2 ≤ ‖q'‖ ^ 2 * ‖u'‖ ^ 2 := by
      have h3 := abs_real_inner_le_norm q' u'
      have h4 : |inner ℝ q' u'| ^ 2 ≤ (‖q'‖ * ‖u'‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
      rw [sq_abs, mul_pow] at h4; exact h4
    rw [hqu', hq'_sq, hu'_sq] at hcs
    have hle1 : y ^ 2 ≤ 1 - α ^ 2 := by
      have hid : y ^ 2 - (1 - α ^ 2) = (-(α * y)) ^ 2 - (1 - α ^ 2) * (1 - y ^ 2) := by ring
      linarith
    linarith
  refine ⟨hα2_le_s, fun μ hμ ↦ ?_⟩
  let z : E4 := v_lam + μ • c
  let qz : ℝ := inner ℝ q z
  have hqz : qz = (Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g := by
    simp only [qz, z, v_lam, inner_add_right, real_inner_smul_right, hqw]
    dsimp only [α]; ring
  have hwc : inner ℝ w_vec c = 0 := by rw [real_inner_comm]; exact hcw
  have hz_sq : ‖z‖ ^ 2 = (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - cw) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, v_lam, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hc, hcw, hwc, hw_sq, hsq_s]
    ring
  have hzu : 1 / 2 + μ * Real.sqrt (1 - s) ≤ inner ℝ z u := by
    simp only [z, inner_add_left, real_inner_smul_left]
    nlinarith
  have hzq : inner ℝ z q = qz := real_inner_comm q z
  let z' : E4 := z - qz • q
  have hz'_sq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 - qz ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, hzq]
    have h1 : inner ℝ q z = qz := rfl
    rw [h1]; ring
  have hzu' : inner ℝ z' u = inner ℝ z u := by
    simp only [z', inner_sub_left, real_inner_smul_left, hqu, mul_zero, sub_zero]
  have hcs : (inner ℝ z' u) ^ 2 ≤ ‖z'‖ ^ 2 * ‖u‖ ^ 2 := by
    have h3 := abs_real_inner_le_norm z' u
    have h4 : |inner ℝ z' u| ^ 2 ≤ (‖z'‖ * ‖u‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
    rw [sq_abs, mul_pow] at h4; exact h4
  rw [hu, one_pow, mul_one, hz'_sq, hz_sq, hzu'] at hcs
  have hpos_l : 0 ≤ 1 / 2 + μ * Real.sqrt (1 - s) := by positivity
  have hsq_l : (1 / 2 + μ * Real.sqrt (1 - s)) ^ 2 ≤ (inner ℝ z u) ^ 2 := by
    have h := mul_self_le_mul_self hpos_l hzu
    rwa [← sq, ← sq] at h
  have hqz2 : qz ^ 2 ≤ (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - cw) - (1 / 2 + μ * Real.sqrt (1 - s)) ^ 2 := by
    linarith
  rw [hqz] at hqz2
  have hid : (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - cw) - (1 / 2 + μ * Real.sqrt (1 - s)) ^ 2 =
      s * (Real.sqrt (1 - s) + μ) ^ 2 -
      2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
      s * (1 - cw) - (s - 1 / 2) ^ 2 := by
    linear_combination (s - μ ^ 2) * hsq_1ms
  linarith

/-- **General convex-combination contact predicate.** Same bounds as `two_contact_predicate`,
for an arbitrary vector `w ⊥ c` with `‖w‖² = 1 - cw` such that
`⟨√(1-s) c + √s w, u⟩ ≥ 1/2`. This covers every `w` in the convex hull of contact directions
`t₁, …, t₄` (see `contact_conv_huv`). -/
theorem two_contact_predicate_vec
    (c w q u : E4)
    (hc : ‖c‖ = 1) (hcw : inner ℝ c w = 0) (cw : ℝ) (hw_sq : ‖w‖ ^ 2 = 1 - cw)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • w) u) :
    let α := inner ℝ q c
    let g := inner ℝ q w
    g ≤ (Real.sqrt (3 / 4 - s * cw) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * cw) →
      g ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s))) := by
  dsimp only
  obtain ⟨hα2_le_s, hlagrange⟩ :=
    two_contact_lagrange_vec c w q u hc hcw cw hw_sq hq hu hqu s hs0 hs1 huc huv
  set α := inner ℝ q c
  set g := inner ℝ q w
  have hs_pos : 0 < s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hsq_1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1ms_pos.le
  constructor
  · -- Part 1: μ = 0 gives (α √(1-s) + √s g)² ≤ 3/4 - s cw!
    have h0 := hlagrange 0 le_rfl
    have hrad : (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2 ≤ 3 / 4 - s * cw := by
      have hl : ((Real.sqrt (1 - s) + 0) * α + Real.sqrt s * g) ^ 2 =
          (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2 := by ring
      have hr : s * (Real.sqrt (1 - s) + 0) ^ 2 -
          2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + 0) +
          s * (1 - cw) - (s - 1 / 2) ^ 2 = 3 / 4 - s * cw := by
        linear_combination (1 - s) * hsq_1ms
      linarith
    have hrad_nn : 0 ≤ 3 / 4 - s * cw := le_trans (sq_nonneg _) hrad
    have hle : Real.sqrt (1 - s) * α + Real.sqrt s * g ≤ Real.sqrt (3 / 4 - s * cw) := by
      have hsq' : (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2 ≤
          Real.sqrt (3 / 4 - s * cw) ^ 2 := by
        rw [Real.sq_sqrt hrad_nn]; exact hrad
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq' (Real.sqrt_nonneg _))
    rw [le_div_iff₀ hsqrts_pos]; linarith
  · -- Part 2: 1 - s ≤ α² (3 - 4 s cw)
    intro hcrit
    have hfac1_nn : 0 ≤ (s - 1 / 4) / s ^ 2 - cw := by
      have hmul : 1 - s ≤ s * (3 - 4 * s * cw) := by
        have h3pos : 0 ≤ 3 - 4 * s * cw := by
          by_contra hneg; push Not at hneg
          have : α ^ 2 * (3 - 4 * s * cw) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
          linarith
        exact hcrit.trans (mul_le_mul_of_nonneg_right hα2_le_s h3pos)
      rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hs_pos)]
      linarith
    have hfac2_nn : 0 ≤ 1 - α ^ 2 / s := by
      rw [sub_nonneg, div_le_one hs_pos]; exact hα2_le_s
    -- Handle boundary α² = s separately (limit μ → +∞ gives g ≤ ((1/2-s)α√(1-s))/(s√s))!
    by_cases hαs : α ^ 2 = s
    · have hrem0 : ((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s) = 0 := by
        rw [hαs, div_self hs_pos.ne', sub_self, mul_zero]
      rw [hrem0, Real.sqrt_zero, add_zero]
      have hlin : ∀ μ : ℝ, 0 ≤ μ →
          2 * μ * (Real.sqrt s * α * g - (1 / 2 - s) * Real.sqrt (1 - s)) ≤
          3 / 4 - s * cw - (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2 := by
        intro μ hμ
        have h := hlagrange μ hμ
        have hid : ((Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g) ^ 2 -
            (s * (Real.sqrt (1 - s) + μ) ^ 2 -
             2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
             s * (1 - cw) - (s - 1 / 2) ^ 2) =
            2 * μ * (Real.sqrt s * α * g - (1 / 2 - s) * Real.sqrt (1 - s)) -
            (3 / 4 - s * cw - (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2) := by
          linear_combination (μ ^ 2 + 2 * μ * Real.sqrt (1 - s)) * hαs + (s - 1) * hsq_1ms
        linarith
      have hcoeff : Real.sqrt s * α * g ≤ (1 / 2 - s) * Real.sqrt (1 - s) := by
        by_contra hgt; push Not at hgt
        set δ := Real.sqrt s * α * g - (1 / 2 - s) * Real.sqrt (1 - s)
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        set B := |3 / 4 - s * cw - (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2| + 1
        have hμ0 : 0 ≤ B / δ := by positivity
        have h1 := hlin (B / δ) hμ0
        have h2 : 2 * (B / δ) * δ = 2 * B := by field_simp [hδ.ne']
        have h3 : 3 / 4 - s * cw - (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2 < B := by
          linarith [le_abs_self (3 / 4 - s * cw - (Real.sqrt (1 - s) * α + Real.sqrt s * g) ^ 2)]
        have hBpos : 0 < B := by positivity
        linarith
      have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hαs; linarith
      rw [le_div_iff₀ (mul_pos hs_pos hsqrts_pos)]
      have hstep : g * (s * Real.sqrt s) = (Real.sqrt s * α * g) * α := by
        calc g * (s * Real.sqrt s) = Real.sqrt s * (α ^ 2) * g := by rw [hαs]; ring
          _ = (Real.sqrt s * α * g) * α := by ring
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hα_pos.le
      linarith
    · -- Main case α² < s: plug explicit optimal μ = A - √(1-s) ≥ 0 into hlagrange!
      have hs_m_α2 : 0 < s - α ^ 2 := lt_of_le_of_ne (sub_nonneg.mpr hα2_le_s) (fun h ↦ hαs (by linarith))
      set P : ℝ := s - 1 / 4 - s ^ 2 * cw
      have hP_nn : 0 ≤ P := by
        have := mul_nonneg hfac1_nn (sq_nonneg s)
        have heq : ((s - 1 / 4) / s ^ 2 - cw) * s ^ 2 = P := by
          dsimp only [P]; field_simp [hs_pos.ne']
        linarith
      set K : ℝ := Real.sqrt (P / (s - α ^ 2))
      have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
      have hK_sq : K ^ 2 = P / (s - α ^ 2) := Real.sq_sqrt (div_nonneg hP_nn hs_m_α2.le)
      set A : ℝ := ((s - 1 / 2) * Real.sqrt (1 - s) + α * K) / s
      have hμ_nn : 0 ≤ A - Real.sqrt (1 - s) := by
        have hneed : Real.sqrt (1 - s) / 2 ≤ α * K := by
          have hsq : (Real.sqrt (1 - s) / 2) ^ 2 ≤ (α * K) ^ 2 := by
            rw [div_pow, hsq_1ms, mul_pow, hK_sq, ← mul_div_assoc, le_div_iff₀ hs_m_α2]
            have hstep : α ^ 2 * (3 * s - 4 * s ^ 2 * cw) ≥ s * (1 - s) := by
              have := mul_le_mul_of_nonneg_left hcrit hs_pos.le
              linarith
            dsimp only [P]; linarith
          have hr : 0 ≤ α * K := mul_nonneg hα hK_nn
          exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hr)
        dsimp only [A]
        rw [sub_nonneg, le_div_iff₀ hs_pos]
        linarith
      have hlag := hlagrange (A - Real.sqrt (1 - s)) hμ_nn
      have hAeq : Real.sqrt (1 - s) + (A - Real.sqrt (1 - s)) = A := by ring
      rw [hAeq] at hlag
      -- The RHS of hlag simplifies IDENTICALLY to K²!
      have hrhs_eq : s * A ^ 2 - 2 * (s - 1 / 2) * Real.sqrt (1 - s) * A +
          s * (1 - cw) - (s - 1 / 2) ^ 2 = K ^ 2 := by
        have hKP : K ^ 2 * (s - α ^ 2) = P := by rw [hK_sq, div_mul_cancel₀ _ hs_m_α2.ne']
        have h1 : s * A = (s - 1 / 2) * Real.sqrt (1 - s) + α * K := by
          dsimp only [A]; field_simp [hs_pos.ne']
        have h2 : s * (s * A ^ 2 - 2 * (s - 1 / 2) * Real.sqrt (1 - s) * A +
            s * (1 - cw) - (s - 1 / 2) ^ 2) = s * K ^ 2 := by
          calc s * (s * A ^ 2 - 2 * (s - 1 / 2) * Real.sqrt (1 - s) * A +
                s * (1 - cw) - (s - 1 / 2) ^ 2)
              = (s * A - (s - 1 / 2) * Real.sqrt (1 - s)) ^ 2 -
                (s - 1 / 2) ^ 2 * (Real.sqrt (1 - s) ^ 2) +
                s ^ 2 * (1 - cw) - s * (s - 1 / 2) ^ 2 := by ring
            _ = (α * K) ^ 2 - (s - 1 / 2) ^ 2 * (1 - s) + s ^ 2 * (1 - cw) - s * (s - 1 / 2) ^ 2 := by
                  rw [h1, hsq_1ms]; ring
            _ = α ^ 2 * K ^ 2 + P := by dsimp only [P]; ring
            _ = α ^ 2 * K ^ 2 + K ^ 2 * (s - α ^ 2) := by rw [hKP]
            _ = s * K ^ 2 := by ring
        exact mul_left_cancel₀ hs_pos.ne' h2
      rw [hrhs_eq] at hlag
      have hlin_K : A * α + Real.sqrt s * g ≤ K :=
        (le_abs_self _).trans (abs_le_of_sq_le_sq hlag hK_nn)
      have hrad_eq : Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s)) =
          (s - α ^ 2) * K / (s * Real.sqrt s) := by
        have hl_nn : 0 ≤ Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s)) :=
          Real.sqrt_nonneg _
        have hr_nn : 0 ≤ (s - α ^ 2) * K / (s * Real.sqrt s) := by positivity
        have hsq : Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s)) ^ 2 =
            ((s - α ^ 2) * K / (s * Real.sqrt s)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hfac1_nn hfac2_nn), div_pow, mul_pow, mul_pow, hsq_s]
          have hKP : K ^ 2 * (s - α ^ 2) = P := by rw [hK_sq, div_mul_cancel₀ _ hs_m_α2.ne']
          have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs_pos.ne'
          apply mul_right_cancel₀ hs3
          have hL1 : ((s - 1 / 4) / s ^ 2 - cw) * s ^ 2 = P := by
            rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')]; dsimp only [P]; ring
          have hL2 : (1 - α ^ 2 / s) * s = s - α ^ 2 := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
          have hR : ((s - α ^ 2) ^ 2 * K ^ 2) / (s ^ 2 * s) * s ^ 3 = (s - α ^ 2) ^ 2 * K ^ 2 := by
            rw [show s ^ 2 * s = s ^ 3 by ring, div_mul_cancel₀ _ hs3]
          rw [hR]
          calc ((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s) * s ^ 3
              = (((s - 1 / 4) / s ^ 2 - cw) * s ^ 2) * ((1 - α ^ 2 / s) * s) := by ring
            _ = P * (s - α ^ 2) := by rw [hL1, hL2]
            _ = (K ^ 2 * (s - α ^ 2)) * (s - α ^ 2) := by rw [← hKP]
            _ = (s - α ^ 2) ^ 2 * K ^ 2 := by ring
        rw [← Real.sqrt_sq hl_nn, ← Real.sqrt_sq hr_nn, hsq]
      rw [hrad_eq, ← add_div, le_div_iff₀ (mul_pos hs_pos hsqrts_pos)]
      have h1 : s * A = (s - 1 / 2) * Real.sqrt (1 - s) + α * K := by
        dsimp only [A]; field_simp [hs_pos.ne']
      have hmul : s * (A * α + Real.sqrt s * g) ≤ s * K :=
        mul_le_mul_of_nonneg_left hlin_K hs_pos.le
      have hid2 : g * (s * Real.sqrt s) =
          s * (A * α + Real.sqrt s * g) - (s * A) * α := by ring
      rw [hid2, h1]
      linarith


/-- Convex combinations of contact points keep the contact inequality:
if `⟨√(1-s) c + √s tᵢ, u⟩ ≥ 1/2` for each `i` and `λ` is a probability vector, then
`⟨√(1-s) c + √s (∑ λᵢ tᵢ), u⟩ ≥ 1/2`. -/
theorem contact_conv_huv
    (c u : E4) (t : Fin 4 → E4) (lam : Fin 4 → ℝ) (s : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (huv : ∀ i, (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t i) u) :
    (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • ∑ i, lam i • t i) u := by
  have heq : Real.sqrt (1 - s) • c + Real.sqrt s • ∑ i, lam i • t i =
      ∑ i, lam i • (Real.sqrt (1 - s) • c + Real.sqrt s • t i) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum, smul_smul,
      mul_comm]
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [heq, sum_inner]
  calc (1 / 2 : ℝ) = ∑ i, lam i * (1 / 2) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, inner ℝ (lam i • (Real.sqrt (1 - s) • c + Real.sqrt s • t i)) u := by
        apply Finset.sum_le_sum
        intro i _
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (huv i) (hlam i)

end

end ConstantWidth4D
