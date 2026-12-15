import Solution.SegmentFree.SliceProfile

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

/-- Extract an interior basepoint `oq` and slice properties when `sliceDirSet K m q` is nonempty. -/
private lemma slice_setup {K : Set R3} (hK : IsConvexBody K) {m : ℕ} {q : ℝ}
    (hne : (sliceDirSet K m q).Nonempty) :
    let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
    ∃ oq : R2,
      IsCompact Q ∧ Convex ℝ Q ∧ oq ∈ interior Q ∧
      (∀ x' : R2, embed3 q x' ∈ frontier K → x' ∈ frontier Q) := by
  dsimp only
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  obtain ⟨u₀, c₀', v₀, _, _, hp_plus, hp_minus, _⟩ := hne
  let p_plus := embed3 q c₀' + step • embed3 1 v₀
  let p_minus := embed3 q c₀' - step • embed3 1 v₀
  have hp_plus_2 : q < p_plus 2 := by
    have : p_plus 2 = q + step := by simp [p_plus, embed3]
    linarith
  have hp_minus_2 : p_minus 2 < q := by
    have : p_minus 2 = q - step := by simp [p_minus, embed3]
    linarith
  have hcl : closure (interior K) = K := closure_interior_eq_of_convex hK.1.isClosed hK.2.1 hK.2.2
  have exists_int_lt : ∃ y_lo ∈ interior K, y_lo 2 < q := by
    have hmem : p_minus ∈ closure (interior K) := hcl.symm ▸ hp_minus
    rcases Metric.mem_closure_iff.mp hmem (q - p_minus 2) (sub_pos.mpr hp_minus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_minus 2 - y 2| ≤ dist p_minus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_minus - y)
      have hle : (p_minus 2 - y 2) ^ 2 ≤ ‖p_minus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_minus 0 - y 0), sq_nonneg (p_minus 1 - y 1)]
      nlinarith [abs_nonneg (p_minus 2 - y 2), sq_abs (p_minus 2 - y 2), norm_nonneg (p_minus - y)]
    rw [abs_le] at hcoord
    linarith
  have exists_int_gt : ∃ y_hi ∈ interior K, q < y_hi 2 := by
    have hmem : p_plus ∈ closure (interior K) := hcl.symm ▸ hp_plus
    rcases Metric.mem_closure_iff.mp hmem (p_plus 2 - q) (sub_pos.mpr hp_plus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_plus 2 - y 2| ≤ dist p_plus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_plus - y)
      have hle : (p_plus 2 - y 2) ^ 2 ≤ ‖p_plus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_plus 0 - y 0), sq_nonneg (p_plus 1 - y 1)]
      nlinarith [abs_nonneg (p_plus 2 - y 2), sq_abs (p_plus 2 - y 2), norm_nonneg (p_plus - y)]
    rw [abs_le] at hcoord
    linarith
  rcases exists_int_lt with ⟨y_lo, hy_lo_int, hy_lo_2⟩
  rcases exists_int_gt with ⟨y_hi, hy_hi_int, hy_hi_2⟩
  let lam : ℝ := (q - y_lo 2) / (y_hi 2 - y_lo 2)
  have hden : 0 < y_hi 2 - y_lo 2 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  let p_q : R3 := (1 - lam) • y_lo + lam • y_hi
  have hpq_int : p_q ∈ interior K :=
    hK.2.1.interior hy_lo_int hy_hi_int (sub_nonneg.mpr hlam1.le) hlam0.le (by ring)
  have hpq_2 : p_q 2 = q := by
    simp only [p_q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
    field_simp
    ring
  let oq : R2 := proj2 p_q
  have hoq_embed : embed3 q oq = p_q := by
    rw [← hpq_2]; exact embed3_proj2 p_q
  have hQ_closed : IsClosed Q := hK.1.isClosed.preimage (continuous_embed3 q)
  have hQ_conv : Convex ℝ Q := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change embed3 q (a • x₁ + b • x₂) ∈ K
    rw [embed3_affine_comb q hab x₁ x₂]
    exact hK.2.1 hx₁ hx₂ ha hb hab
  have hQ_bdd : Bornology.IsBounded Q := by
    rcases hK.1.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
    rw [Metric.isBounded_iff_subset_closedBall oq]
    refine ⟨R + ‖oq‖, fun x' hx' => ?_⟩
    have hnorm3 : ‖embed3 q x'‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx'
    have hnorm2 : ‖x'‖ ≤ ‖embed3 q x'‖ := by
      have hsq3 := norm_sq_R3 (embed3 q x')
      have hsq2 := norm_sq_R2 x'
      simp only [embed3_zero, embed3_one, embed3_two] at hsq3
      nlinarith [sq_nonneg q, norm_nonneg x', norm_nonneg (embed3 q x')]
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖x' - oq‖ ≤ ‖x'‖ + ‖oq‖ := norm_sub_le x' oq
      _ ≤ R + ‖oq‖ := by linarith
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded hQ_closed hQ_bdd
  have hoq_int : oq ∈ interior Q := by
    have hopen : IsOpen (embed3 q ⁻¹' interior K) := isOpen_interior.preimage (continuous_embed3 q)
    have hsub : embed3 q ⁻¹' interior K ⊆ Q := fun x hx => interior_subset (s := K) hx
    have hmem : oq ∈ embed3 q ⁻¹' interior K := by
      show embed3 q oq ∈ interior K
      rwa [hoq_embed]
    exact interior_maximal hsub hopen hmem
  refine ⟨oq, hQ_comp, hQ_conv, hoq_int, ?_⟩
  intro x' hx'
  have hx'Q : x' ∈ Q := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hx'
    exact hx'.1
  rw [frontier_eq_diff_interior_of_isClosed hQ_closed]
  refine ⟨hx'Q, fun hx'int => ?_⟩
  have hx'notint : embed3 q x' ∉ interior K := hx'.2
  by_cases heq : x' = oq
  · subst heq
    exact hx'notint (hoq_embed.symm ▸ hpq_int)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx'int
    rcases hx'int with ⟨r, hr, hball⟩
    have hpos : 0 < ‖x' - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let η : ℝ := r / (2 * ‖x' - oq‖)
    have hη : 0 < η := div_pos hr (by positivity)
    let z' : R2 := x' + η • (x' - oq)
    have hz'Q : z' ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - x' = η • (x' - oq) := by simp [z']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      dsimp only [η]
      have : ‖x' - oq‖ ≠ 0 := hpos.ne'
      field_simp
      linarith
    have hden1 : (0 : ℝ) < 1 + η := by positivity
    have hx'_comb : x' = (1 - η / (1 + η)) • z' + (η / (1 + η)) • oq := by
      have h1 : 1 - η / (1 + η) = 1 / (1 + η) := by field_simp; ring
      rw [h1]
      dsimp only [z']
      rw [smul_add, smul_smul, smul_sub]
      have hc1 : 1 / (1 + η) + 1 / (1 + η) * η = 1 := by field_simp
      have hc2 : 1 / (1 + η) * η = η / (1 + η) := by ring
      rw [hc2]
      calc
        x' = (1 : ℝ) • x' := (one_smul ℝ x').symm
        _ = (1 / (1 + η) + η / (1 + η)) • x' := by rw [← hc2, hc1]
        _ = (1 / (1 + η)) • x' + ((η / (1 + η)) • x' - (η / (1 + η)) • oq) +
            (η / (1 + η)) • oq := by rw [add_smul]; abel
    have hcomb : embed3 q x' =
        (1 - η / (1 + η)) • embed3 q z' + (η / (1 + η)) • embed3 q oq := by
      conv_lhs => rw [hx'_comb]
      exact embed3_affine_comb q (by ring) z' oq
    have hint : embed3 q x' ∈ interior K := by
      rw [hcomb]
      exact convex_interior_segment_mem hK.2.1 (hoq_embed.symm ▸ hpq_int) hz'Q
        (div_pos hη hden1) (by rw [div_le_one hden1]; linarith)
    exact hx'notint hint

private lemma convex_comb_symm_left {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 - u) +
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 + u) = t₁ := by
  field_simp
  ring

private lemma convex_comb_symm_right {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 - u) +
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 + u) = t₂ := by
  field_simp
  ring

private lemma h_upper_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 + h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    h ≤ M * (t₂ - t₁) / 2 := by
  linarith

private lemma h_lower_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 - h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    -(M * (t₂ - t₁) / 2) ≤ h := by
  linarith

private lemma norm_sq_bound_of_sh {s h M m1 d L : ℝ}
    (hs2 : s ^ 2 ≤ (d / 2) ^ 2) (hh2 : h ^ 2 ≤ (M * d / 2) ^ 2)
    (hLsq : L ^ 2 = m1 ^ 2 * (1 + M ^ 2)) :
    (2 * m1 * s) ^ 2 + (2 * m1 * h) ^ 2 ≤ (L * d) ^ 2 := by
  nlinarith [sq_nonneg m1]

private lemma slice_slope_s_le {K : Set R3}
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ s : ℝ} (hlt : t₁ < t₂)
    (hts_plus_abs : |(t₁ + t₂) / 2 + s| < r₀)
    (hts_minus_abs : |(t₁ + t₂) / 2 - s| < r₀)
    (hsum_le : sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ ≤
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 + s) +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 - s))
    {v₁ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K) :
    |s| ≤ (t₂ - t₁) / 2 := by
  by_contra hs_gt
  push Not at hs_gt
  have hs_pos : 0 < |s| := lt_trans (by linarith) hs_gt
  set Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  set ψ : ℝ → ℝ := sliceProfile Q oq e
  set step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  set tbar : ℝ := (t₁ + t₂) / 2
  set a_lo : ℝ := tbar - |s|
  set a_hi : ℝ := tbar + |s|
  have ha_lo_abs : |a_lo| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_lo = tbar - s := by simp only [a_lo, abs_of_nonneg hs0]
      rw [this]; linarith [hts_minus_abs]
    · have : a_lo = tbar + s := by simp only [a_lo, abs_of_neg hs0, sub_neg_eq_add]
      rw [this]; linarith [hts_plus_abs]
  have ha_hi_abs : |a_hi| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_hi = tbar + s := by simp only [a_hi, abs_of_nonneg hs0]
      rw [this]; linarith [hts_plus_abs]
    · have : a_hi = tbar - s := by simp only [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]
      rw [this]; linarith [hts_minus_abs]
  have hsum_eq : ψ a_lo + ψ a_hi = ψ (tbar + s) + ψ (tbar - s) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have h1 : a_lo = tbar - s := by simp only [a_lo, abs_of_nonneg hs0]
      have h2 : a_hi = tbar + s := by simp only [a_hi, abs_of_nonneg hs0]
      rw [h1, h2, add_comm]
    · have h1 : a_lo = tbar + s := by simp only [a_lo, abs_of_neg hs0, sub_neg_eq_add]
      have h2 : a_hi = tbar - s := by simp only [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]
      rw [h1, h2]
  set μ : ℝ := 1 / 2 + (t₂ - t₁) / (4 * |s|) with hμ_def
  have hμ_gt : 1 / 2 < μ := by
    have : 0 < (t₂ - t₁) / (4 * |s|) := div_pos (by linarith) (by positivity)
    linarith
  have hμ_lt : μ < 1 := by
    have : (t₂ - t₁) / (4 * |s|) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have ht1_comb : μ * a_lo + (1 - μ) * a_hi = t₁ :=
    convex_comb_symm_left hs_pos.ne'
  have ht2_comb : (1 - μ) * a_lo + μ * a_hi = t₂ :=
    convex_comb_symm_right hs_pos.ne'
  have hconc1 : μ * ψ a_lo + (1 - μ) * ψ a_hi ≤ ψ t₁ := by
    rw [← ht1_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      (t₁ := a_lo) (t₂ := a_hi) (α := μ) (β := 1 - μ) ha_lo_abs ha_hi_abs
      (by linarith) (by linarith) (by ring)
  have hconc2 : (1 - μ) * ψ a_lo + μ * ψ a_hi ≤ ψ t₂ := by
    rw [← ht2_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      (t₁ := a_lo) (t₂ := a_hi) (α := 1 - μ) (β := μ) ha_lo_abs ha_hi_abs
      (by linarith) (by linarith) (by ring)
  have hψ1_eq : ψ t₁ = μ * ψ a_lo + (1 - μ) * ψ a_hi := by linarith
  let c₁ : R2 := oq + t₁ • rot90 e + ψ t₁ • e
  let p_lo : R2 := oq + a_lo • rot90 e + ψ a_lo • e
  let p_hi : R2 := oq + a_hi • rot90 e + ψ a_hi • e
  have hp_lo_Q : p_lo ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_lo_abs
  have hp_hi_Q : p_hi ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_hi_abs
  have hc1_eq : c₁ = μ • p_lo + (1 - μ) • p_hi := by
    dsimp only [c₁, p_lo, p_hi]
    rw [hψ1_eq, ← ht1_comb]
    have h1 : μ • oq + (1 - μ) • oq = oq := by rw [← add_smul]; simp
    calc
      oq + (μ * a_lo + (1 - μ) * a_hi) • rot90 e + (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e
          = (μ • oq + (1 - μ) • oq) + (μ * a_lo + (1 - μ) * a_hi) • rot90 e +
            (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e := by rw [h1]
      _ = μ • (oq + a_lo • rot90 e + ψ a_lo • e) +
          (1 - μ) • (oq + a_hi • rot90 e + ψ a_hi • e) := by module
  let d : R2 := (1 - μ) • (p_hi - p_lo)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hinner := congrArg (fun x : R2 => inner ℝ x (rot90 e)) hd0
    have hcalc : inner ℝ (p_hi - p_lo) (rot90 e) = 2 * |s| := by
      have hsub : p_hi - p_lo = (a_hi - a_lo) • rot90 e + (ψ a_hi - ψ a_lo) • e := by
        dsimp only [p_hi, p_lo]; module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_rot90 e, he, inner_rot90 e]
      have ha_diff : a_hi - a_lo = 2 * |s| := by
        simp only [a_hi, a_lo]; ring
      rw [ha_diff]
      ring
    simp only [d, real_inner_smul_left, hcalc, inner_zero_left] at hinner
    have h1mμ : 0 < 1 - μ := by linarith
    nlinarith
  have hc1_plus_Q : c₁ + d ∈ Q := by
    have hrew : c₁ + d = (2 * μ - 1) • p_lo + (2 - 2 * μ) • p_hi := by
      rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]
    exact hQ_conv hp_lo_Q hp_hi_Q (by linarith) (by linarith) (by ring)
  have hc1_minus_Q : c₁ - d ∈ Q := by
    have hrew : c₁ - d = p_lo := by
      rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]
    exact hp_lo_Q
  have hc1_plus_K : embed3 q c₁ + embed3 0 d ∈ K := by
    rw [← embed3_add, add_zero]; exact hc1_plus_Q
  have hc1_minus_K : embed3 q c₁ - embed3 0 d ∈ K := by
    rw [← embed3_sub, sub_zero]; exact hc1_minus_Q
  exact hno2 (embed3 0 d) (step • embed3 1 v₁)
    (linIndep_horiz_sloped hd_ne hstep_pos.ne' v₁)
    hc1_plus_K hc1_minus_K hv₁p hv₁m

private lemma slice_midpoint_mem {K : Set R3} (hK_conv : Convex ℝ K)
    {q step t₁ t₂ y₁ y₂ s h : ℝ} {oq e v₁ v₂ : R2} (he : ‖e‖ = 1)
    (h1 : embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁ ∈ K)
    (h2 : embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂ ∈ K)
    (hs : s = (1 / 2 * step) * inner ℝ (v₁ - v₂) (rot90 e))
    (hh : h = (1 / 2 * step) * inner ℝ (v₁ - v₂) e) :
    embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) ∈ K := by
  have hmidK : (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) ∈ K :=
    hK_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hdv_eq : (1 / 2 : ℝ) • (step • (v₁ - v₂)) = s • rot90 e + h • e := by
    rw [smul_smul, hs, hh]
    conv_lhs => rw [decomp_R2 he (v₁ - v₂)]
    rw [smul_add, smul_smul, smul_smul]
  have hpt2 : oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e =
      (1 / 2 : ℝ) • (oq + t₁ • rot90 e + y₁ • e) +
      (1 / 2 : ℝ) • (oq + t₂ • rot90 e + y₂ • e) + (1 / 2 : ℝ) • (step • (v₁ - v₂)) := by
    rw [hdv_eq]
    module
  have heq : embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) =
      (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) := by
    rw [hpt2]
    ext i
    fin_cases i
    · simp [embed3]; ring
    · simp [embed3]; ring
    · simp [embed3]; ring
  rwa [heq]

/-- Lipschitz bound on slopes for two points `t₁ < t₂` on the same strip `W_e` and slope ball. -/
private lemma slice_slope_lip_lt {K : Set R3} (hK : IsConvexBody K)
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀) (hR₀ : 0 < R₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (ht₁ : t₁ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2)) (ht₂ : t₂ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2))
    {v₁ v₂ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₂p : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hv₂m : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hdv_norm : ‖v₁ - v₂‖ < ((m : ℝ) + 1) * r₀) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤
      (((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)) * (t₂ - t₁) := by
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let ψ : ℝ → ℝ := sliceProfile Q oq e
  let M : ℝ := 2 * R₀ / r₀
  let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + M ^ 2)
  let tbar : ℝ := (t₁ + t₂) / 2
  have ht₁_abs : |t₁| < r₀ / 2 := abs_lt.mpr ht₁
  have ht₂_abs : |t₂| < r₀ / 2 := abs_lt.mpr ht₂
  have htbar_abs : |tbar| < r₀ / 2 := by
    dsimp only [tbar]
    rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  let s : ℝ := inner ℝ (v₁ - v₂) (rot90 e) / (2 * ((m : ℝ) + 1))
  let h : ℝ := inner ℝ (v₁ - v₂) e / (2 * ((m : ℝ) + 1))
  have hs_abs : |s| < r₀ / 2 := by
    have hcs := abs_real_inner_le_norm (v₁ - v₂) (rot90 e)
    rw [norm_rot90 e, he, mul_one] at hcs
    dsimp only [s]
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    linarith
  have hts_plus_abs : |tbar + s| < r₀ := by
    calc
      |tbar + s| ≤ |tbar| + |s| := abs_add_le _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hts_minus_abs : |tbar - s| < r₀ := by
    calc
      |tbar - s| ≤ |tbar| + |s| := abs_sub _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hz_plus_Q : oq + (tbar + s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 + h) • e ∈ Q := by
    apply slice_midpoint_mem hK.2.1 he hv₁p hv₂m
    · dsimp only [s]; simp only [div_eq_mul_inv, mul_inv]; ring
    · dsimp only [h]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hz_minus_Q : oq + (tbar - s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 - h) • e ∈ Q := by
    have hmem := slice_midpoint_mem hK.2.1 he hv₂p hv₁m
      (s := -s) (h := -h)
      (by dsimp only [s]; rw [← neg_sub v₁ v₂, inner_neg_left]; simp only [div_eq_mul_inv, mul_inv]; ring)
      (by dsimp only [h]; rw [← neg_sub v₁ v₂, inner_neg_left]; simp only [div_eq_mul_inv, mul_inv]; ring)
    have ht_eq : (t₂ + t₁) / 2 + -s = tbar - s := by dsimp only [tbar]; ring
    have hy_eq : (ψ t₂ + ψ t₁) / 2 + -h = (ψ t₁ + ψ t₂) / 2 - h := by ring
    change embed3 q _ ∈ K
    rwa [← ht_eq, ← hy_eq]
  have hle_plus : (ψ t₁ + ψ t₂) / 2 + h ≤ ψ (tbar + s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar + s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_plus_Q
  have hle_minus : (ψ t₁ + ψ t₂) / 2 - h ≤ ψ (tbar - s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar - s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_minus_Q
  have hs_le : |s| ≤ (t₂ - t₁) / 2 :=
    slice_slope_s_le hQ_closed hQ_conv hr₀ hball hQ_sub he hlt hts_plus_abs hts_minus_abs
      (by linarith only [hle_plus, hle_minus] : ψ t₁ + ψ t₂ ≤ ψ (tbar + s) + ψ (tbar - s))
      hno2 hv₁p hv₁m
  have htbar_p_lo : t₁ ≤ tbar + s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have htbar_p_hi : tbar + s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_lo : t₁ ≤ tbar - s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_hi : tbar - s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have hlip_p1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_p2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_m1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar - s) (by linarith) (by linarith)
  have hlip_m2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar - s) (by linarith) (by linarith)
  have hh_upper : h ≤ M * (t₂ - t₁) / 2 := by
    have hp1 : ψ (tbar + s) - ψ t₁ ≤ M * ((tbar + s) - t₁) := by
      have := (abs_le.mp hlip_p1).2
      rw [abs_of_nonneg (sub_nonneg.mpr htbar_p_lo)] at this
      exact this
    have hp2 : ψ (tbar + s) - ψ t₂ ≤ M * (t₂ - (tbar + s)) := by
      have := (abs_le.mp hlip_p2).2
      rw [abs_of_nonpos (sub_nonpos.mpr htbar_p_hi), neg_sub] at this
      exact this
    exact h_upper_of_bounds hle_plus hp1 hp2
  have hh_lower : -(M * (t₂ - t₁) / 2) ≤ h := by
    have hm1 : ψ (tbar - s) - ψ t₁ ≤ M * ((tbar - s) - t₁) := by
      have := (abs_le.mp hlip_m1).2
      rw [abs_of_nonneg (sub_nonneg.mpr htbar_m_lo)] at this
      exact this
    have hm2 : ψ (tbar - s) - ψ t₂ ≤ M * (t₂ - (tbar - s)) := by
      have := (abs_le.mp hlip_m2).2
      rw [abs_of_nonpos (sub_nonpos.mpr htbar_m_hi), neg_sub] at this
      exact this
    exact h_lower_of_bounds hle_minus hm1 hm2
  have hh_abs : |h| ≤ M * (t₂ - t₁) / 2 := abs_le.mpr ⟨hh_lower, hh_upper⟩
  have hdv_sq : ‖v₁ - v₂‖ ^ 2 ≤ (L * (t₂ - t₁)) ^ 2 := by
    rw [norm_sq_decomp_R2 he (v₁ - v₂)]
    have h1 : inner ℝ (v₁ - v₂) (rot90 e) = 2 * ((m : ℝ) + 1) * s := by
      dsimp only [s]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    have h2 : inner ℝ (v₁ - v₂) e = 2 * ((m : ℝ) + 1) * h := by
      dsimp only [h]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    rw [h1, h2]
    have hs2 : s ^ 2 ≤ ((t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) hs_le 2
    have hh2 : h ^ 2 ≤ (M * (t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) hh_abs 2
    have hLsq : L ^ 2 = ((m : ℝ) + 1) ^ 2 * (1 + M ^ 2) := by
      dsimp only [L]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact norm_sq_bound_of_sh hs2 hh2 hLsq
  have hL_nonneg : 0 ≤ L := by positivity
  have hdv_le : ‖v₁ - v₂‖ ≤ L * (t₂ - t₁) := by
    have hnn : 0 ≤ L * (t₂ - t₁) := mul_nonneg hL_nonneg (sub_nonneg.mpr hlt.le)
    exact le_of_sq_le_sq hdv_sq hnn
  calc
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := slopeMap_lipschitz v₁ v₂
    _ = ‖v₁ - v₂‖ := dist_eq_norm v₁ v₂
    _ ≤ L * (t₂ - t₁) := hdv_le

/-- Main slice lemma (Step 4 of Theorem 4.4): `sliceDirSet K m q` has `σSphere`-measure `0`. -/
theorem sliceDirSet_measure_zero
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {K : Set R3} (hK : IsConvexBody K) (m : ℕ) (q : ℝ) :
    σSphere (sliceDirSet K m q) = 0 := by
  by_cases hempty : (sliceDirSet K m q).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  obtain ⟨oq, hQ_comp, hQ_conv, hoq_int, hfr_of_embed_fr⟩ := slice_setup hK hempty
  have hQ_closed : IsClosed Q := hQ_comp.isClosed
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.ball oq (2 * r₀) ⊆ interior Q := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hoq_int
    rcases hoq_int with ⟨r, hr, hball⟩
    refine ⟨r / 4, by positivity, ?_⟩
    have hsub1 : Metric.ball oq (2 * (r / 4)) ⊆ Metric.ball oq r :=
      Metric.ball_subset_ball (by linarith)
    exact interior_maximal (hsub1.trans hball) isOpen_ball
  rcases hr₀_ex with ⟨r₀, hr₀, hball_int⟩
  rcases hQ_comp.isBounded.subset_closedBall oq with ⟨R₁, hQ_sub1⟩
  let R₀ : ℝ := max R₁ (2 * r₀)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hQ_sub : Q ⊆ Metric.closedBall oq R₀ :=
    hQ_sub1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨E_fin, hE_fin, hE_sub, hE_cover⟩ := sliceStrip_finite_cover hQ_comp hoq_int hr₀
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  let GoodPt : R2 → Prop := fun c' =>
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    ∃ v : R2,
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K
  let vFn : R2 → R2 := fun c' =>
    Classical.epsilon (fun v : R2 =>
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K)
  have hvFn_spec : ∀ {c' : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 (vFn c') ∈ K ∧
      embed3 q c' - step • embed3 1 (vFn c') ∈ K := fun hc =>
    Classical.epsilon_spec hc.2.2
  have hvFn_uniq : ∀ {c' v : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 v ∈ K →
      embed3 q c' - step • embed3 1 v ∈ K →
      v = vFn c' := by
    intro c' v hc hp hm
    by_contra hne
    have hsp := hvFn_spec hc
    exact hc.2.1 (step • embed3 1 v) (step • embed3 1 (vFn c'))
      (linIndep_embed3_one hstep_pos.ne' hne) hp hm hsp.1 hsp.2
  let rad : ℝ := ((m : ℝ) + 1) * r₀ / 2
  have hrad_pos : 0 < rad := by positivity
  let ratPt : ℚ × ℚ → R2 := fun p => WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have hrat_cover : ∀ v : R2, ∃ p : ℚ × ℚ, v ∈ Metric.ball (ratPt p) rad := by
    intro v
    have hε : 0 < rad / 2 := half_pos hrad_pos
    obtain ⟨q₀, hq₀l, hq₀r⟩ := exists_rat_btwn (sub_lt_self (v 0) hε)
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self (v 1) hε)
    refine ⟨(q₀, q₁), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖v - ratPt (q₀, q₁)‖ ^ 2 < rad ^ 2 := by
      rw [norm_sq_R2]
      change (v 0 - (q₀ : ℝ)) ^ 2 + (v 1 - (q₁ : ℝ)) ^ 2 < rad ^ 2
      have h0 : (v 0 - (q₀ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      have h1 : (v 1 - (q₁ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (v - ratPt (q₀, q₁))]
  let cCurve : R2 → ℝ → R2 := fun e t => oq + t • rot90 e + sliceProfile Q oq e t • e
  let Tset : R2 → ℚ × ℚ → Set ℝ := fun e p =>
    {t : ℝ | t ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2) ∧ GoodPt (cCurve e t) ∧
      vFn (cCurve e t) ∈ Metric.ball (ratPt p) rad}
  let Fmap : R2 → ℝ → S2 := fun e t => slopeMap (vFn (cCurve e t))
  have hpiece_zero : ∀ e ∈ E_fin, ∀ p : ℚ × ℚ,
      σSphere {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} = 0 := by
    intro e he_mem p
    have he : ‖e‖ = 1 := hE_sub e he_mem
    let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)
    have hL : 0 ≤ L := by positivity
    have hT_sub : Tset e p ⊆ Set.Icc (-(r₀ / 2)) (r₀ / 2) := fun t ht =>
      ⟨ht.1.1.le, ht.1.2.le⟩
    have hLip : ∀ t₁ ∈ Tset e p, ∀ t₂ ∈ Tset e p,
        dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * |t₁ - t₂| := by
      have hLip_lt : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Tset e p → t₂ ∈ Tset e p → t₁ < t₂ →
          dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * (t₂ - t₁) := by
        intro t₁ t₂ ht₁ ht₂ hlt
        have hdv_norm : ‖vFn (cCurve e t₁) - vFn (cCurve e t₂)‖ < ((m : ℝ) + 1) * r₀ := by
          have h1 : dist (vFn (cCurve e t₁)) (ratPt p) < rad := ht₁.2.2
          have h2 : dist (vFn (cCurve e t₂)) (ratPt p) < rad := ht₂.2.2
          have htri := dist_triangle (vFn (cCurve e t₁)) (ratPt p) (vFn (cCurve e t₂))
          rw [dist_comm (ratPt p), dist_eq_norm] at htri
          dsimp only [rad] at h1 h2
          linarith
        have hsp₁ := hvFn_spec ht₁.2.1
        have hsp₂ := hvFn_spec ht₂.2.1
        exact slice_slope_lip_lt hK hQ_closed hQ_conv hr₀ hR₀_pos hball_int hQ_sub he hlt
          ht₁.1 ht₂.1 ht₁.2.1.2.1 hsp₁.1 hsp₁.2 hsp₂.1 hsp₂.2 hdv_norm
      intro t₁ ht₁ t₂ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have := hLip_lt ht₁ ht₂ hlt
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      · simp
      · have := hLip_lt ht₂ ht₁ hgt
        rw [dist_comm, abs_of_pos (sub_pos.mpr hgt)]
        exact this
    exact lipschitz_sphere_outer_measure_zero_of_cap hcap (by linarith : -(r₀ / 2) < r₀ / 2)
      hL hT_sub hLip
  have hsub_union : sliceDirSet K m q ⊆
      ⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ, {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} := by
    rintro u ⟨c', v, hc'_fr, hc'_no2, hp, hm, hu⟩
    have hc'_good : GoodPt c' := ⟨hc'_fr, hc'_no2, v, hp, hm⟩
    have hv_eq : v = vFn c' := hvFn_uniq hc'_good hp hm
    have hc'_frQ : c' ∈ frontier Q := hfr_of_embed_fr c' hc'_fr
    have hmem_cover := hE_cover hc'_frQ
    rw [mem_iUnion₂] at hmem_cover
    rcases hmem_cover with ⟨e, he_mem, hc'_W⟩
    have he : ‖e‖ = 1 := hE_sub e he_mem
    obtain ⟨ht_abs, hc'_eq⟩ := sliceProfile_graph hQ_closed hQ_conv hr₀ hball_int hQ_sub he
      hc'_frQ hc'_W
    let t := inner ℝ (c' - oq) (rot90 e)
    obtain ⟨p, hp_ball⟩ := hrat_cover (vFn c')
    rw [mem_iUnion₂]
    refine ⟨e, he_mem, ?_⟩
    rw [mem_iUnion]
    refine ⟨p, t, ?_, ?_⟩
    · refine ⟨abs_lt.mp ht_abs, ?_, ?_⟩
      · simpa [cCurve, t, ← hc'_eq] using hc'_good
      · simpa [cCurve, t, ← hc'_eq] using hp_ball
    · simpa [Fmap, cCurve, t, ← hc'_eq, ← hv_eq] using hu
  have hnull_union : σSphere (⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ,
      {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1}) = 0 := by
    refine (measure_biUnion_null_iff hE_fin.countable).mpr (fun e he => ?_)
    exact measure_iUnion_null (fun p => hpiece_zero e he p)
  exact measure_mono_null hsub_union hnull_union

end
end Hadwiger3D.SegmentFreeAux
