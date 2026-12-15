import Solution.Stage1

open Set Metric Filter Topology
open scoped Pointwise Matrix

namespace ConstantWidth4D

noncomputable section

/-! ### 1. Exact Trace Bound for 3D-Subspace Normal Cones -/

/-- If `q ∈ S³` is orthogonal to some `u ∈ S³ ∩ n^⊥` with `⟨c, u⟩ ≥ √(1 - s)`
(where `c, n ∈ S³`, `⟨n, c⟩ = 0`, `s ∈ (0, 1]`), then `⟨q, c⟩² ≤ s (1 - ⟨q, n⟩²)`. -/
lemma inner_cap_plane_sq_le
    {n c q u : E4} (hn : ‖n‖ = 1) (hc : ‖c‖ = 1) (hnc : inner ℝ n c = 0)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0) (hqu : inner ℝ q u = 0)
    {s : ℝ} (hs1 : s ≤ 1) (huc : Real.sqrt (1 - s) ≤ inner ℝ c u) :
    (inner ℝ q c) ^ 2 ≤ s * (1 - (inner ℝ q n) ^ 2) := by
  set α : ℝ := inner ℝ q c
  set β : ℝ := inner ℝ q n
  set y : ℝ := inner ℝ c u
  have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg _) huc
  have hy2 : 1 - s ≤ y ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) huc
    rwa [Real.mul_self_sqrt (sub_nonneg.mpr hs1), ← sq] at hsq
  have hcn : inner ℝ c n = 0 := by rw [real_inner_comm]; exact hnc
  have hnq : inner ℝ n q = β := real_inner_comm q n
  have hcq : inner ℝ c q = α := real_inner_comm q c
  have huc_eq : inner ℝ u c = y := real_inner_comm c u
  let q' : E4 := q - β • n - α • c
  let u' : E4 := u - y • c
  have hq'_sq : ‖q'‖ ^ 2 = 1 - β ^ 2 - α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hq, hn, hc, hnc, hcn, hnq, hcq]
    have h1 : inner ℝ q c = α := rfl
    have h2 : inner ℝ q n = β := rfl
    rw [h1, h2]; ring
  have hu'_sq : ‖u'‖ ^ 2 = 1 - y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hc, huc_eq]
    have h1 : inner ℝ c u = y := rfl
    rw [h1]; ring
  have hqu' : inner ℝ q' u' = -(α * y) := by
    simp only [q', u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hc, hqu, hnu, hnc]
    have h1 : inner ℝ q c = α := rfl
    have h2 : inner ℝ c u = y := rfl
    rw [h1, h2]; ring
  have hcs : (inner ℝ q' u') ^ 2 ≤ ‖q'‖ ^ 2 * ‖u'‖ ^ 2 := by
    have h1 := real_inner_le_norm q' u'
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm q' u')
    have h3 := abs_real_inner_le_norm q' u'
    have h4 : |inner ℝ q' u'| ^ 2 ≤ (‖q'‖ * ‖u'‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
    rw [sq_abs, mul_pow] at h4; exact h4
  rw [hqu', hq'_sq, hu'_sq] at hcs
  have h1mβ : 0 ≤ 1 - β ^ 2 := by nlinarith [sq_nonneg ‖q'‖, hq'_sq]
  nlinarith

/-- **Exact Trace Bound for Zero-Volume Subspace Normal Cones**:
If `C ⊆ S³ ∩ n^⊥ ∩ Cap(c, √s)` and `Q(P₈)` fails to X-ray `C`, then `1 / 3 ≤ s`. -/
theorem zero_volume_trace_bound
    (n c : E4) (hn : ‖n‖ = 1) (hc : ‖c‖ = 1) (hnc : inner ℝ n c = 0)
    (s : ℝ) (_hs0 : 0 < s) (hs1 : s ≤ 1)
    (C : Set E4) (hC_sub : C ⊆ Metric.sphere (0 : E4) 1)
    (hC_plane : ∀ u ∈ C, inner ℝ n u = 0)
    (hC_cap : ∀ u ∈ C, Real.sqrt (1 - s) ≤ inner ℝ c u)
    (Q : SO4)
    (hfail : ∀ j : Fin 4, ∃ u ∈ C, inner ℝ (actSO4 Q (basis4 j)) u = 0) :
    (1 / 3 : ℝ) ≤ s := by
  have hterm : ∀ j : Fin 4,
      (inner ℝ (actSO4 Q (basis4 j)) c) ^ 2 ≤ s * (1 - (inner ℝ (actSO4 Q (basis4 j)) n) ^ 2) := by
    intro j
    obtain ⟨u, huC, hqu⟩ := hfail j
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC_sub huC
    have hq1 : ‖actSO4 Q (basis4 j)‖ = 1 := by rw [actSO4_norm, basis4_norm]
    exact inner_cap_plane_sq_le hn hc hnc hq1 hu1 (hC_plane u huC) hqu hs1 (hC_cap u huC)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
  rw [sum_inner_actSO4_basis_sq, hc, one_pow, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sum_inner_actSO4_basis_sq, hn, one_pow] at hsum
  norm_num at hsum
  linarith

/-! ### 2. Purely Analytic Spectral Theorem for Jung Contact Simplices -/

/-- **Analytic Spectral Theorem for Jung Contact Simplices on `S² ⊂ c^⊥`**. -/
theorem jung_spectral_theorem
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (t : Fin 4 → E4) (w : Fin 4 → ℝ)
    (ht_norm : ∀ i, ‖t i‖ = 1)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 4, w i = 1)
    (h_bary : ∑ i : Fin 4, w i • t i = 0)
    (h_sep : ∀ i j : Fin 4, i ≠ j → 0 < w i → 0 < w j → -(1 / (2 * s) - 1) ≤ inner ℝ (t i) (t j)) :
    (∀ i : Fin 4, w i ≤ 1 - 2 * s) ∧
    (∀ x : E4, ∑ i : Fin 4, w i * (inner ℝ (t i) x) ^ 2 ≤ (1 / (2 * s) - 1) * ‖x‖ ^ 2) ∧
    (∃ i j : Fin 4, i ≠ j ∧ 0 < w i ∧ 0 < w j ∧ inner ℝ (t i) (t j) ≤ -1 / 3) ∧
    ((∀ i : Fin 4, 0 < w i) → ‖∑ i : Fin 4, t i‖ ≤ (3 - 8 * s) / (1 - 2 * s)) := by
  set α : ℝ := 1 / (2 * s) - 1
  have hs_pos : 0 < s := by linarith
  have h1m2s_pos : 0 < 1 - 2 * s := by linarith
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  have h1pα : 1 + α = 1 / (2 * s) := by dsimp only [α]; ring
  -- Part 1: w i ≤ 1 - 2s
  have hpart1 : ∀ i : Fin 4, w i ≤ 1 - 2 * s := by
    intro i
    by_cases hwi : w i = 0
    · linarith
    · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
      have h0 : inner ℝ (t i) (∑ j : Fin 4, w j • t j) = 0 := by rw [h_bary, inner_zero_right]
      rw [inner_sum] at h0
      have hterm : ∀ j : Fin 4, j ≠ i → -α * w j ≤ inner ℝ (t i) (w j • t j) := by
        intro j hji
        rw [real_inner_smul_right]
        by_cases hwj : w j = 0
        · simp [hwj]
        · have hwj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj)
          have hsep := h_sep i j hji.symm hwi_pos hwj_pos
          nlinarith
      have hsplit : ∑ j : Fin 4, inner ℝ (t i) (w j • t j) =
          w i + ∑ j ∈ Finset.univ.erase i, inner ℝ (t i) (w j • t j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ht_norm i, one_pow, mul_one]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, (-α * w j) ≤
          ∑ j ∈ Finset.univ.erase i, inner ℝ (t i) (w j • t j) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (Finset.ne_of_mem_erase hj)
      have hsum_w_er : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        linarith
      rw [← Finset.mul_sum, hsum_w_er] at hsum_er
      have hineq : (1 + α) * w i ≤ α := by linarith
      rw [h1pα] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (by linarith : 0 ≤ 2 * s)
      have hlhs : 2 * s * (1 / (2 * s) * w i) = w i := by field_simp [hs_pos.ne']
      have hrhs : 2 * s * α = 1 - 2 * s := by dsimp only [α]; field_simp [hs_pos.ne']
      linarith
  -- Part 2: Spectral bound ∑ w i ⟨t i, x⟩² ≤ α ‖x‖² (6-line AM-GM + Cauchy-Schwarz!)
  have hpart2 : ∀ x : E4, ∑ i : Fin 4, w i * (inner ℝ (t i) x) ^ 2 ≤ α * ‖x‖ ^ 2 := by
    intro x
    let y : Fin 4 → ℝ := fun i ↦ inner ℝ (t i) x
    let u : E4 := ∑ i : Fin 4, (w i * y i) • t i
    have hq_val : inner ℝ u x = ∑ i : Fin 4, w i * (y i) ^ 2 := by
      simp only [u, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [y]; ring
    have hq_nn : 0 ≤ inner ℝ u x := by
      rw [hq_val]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
    by_cases hq0 : inner ℝ u x = 0
    · rw [← hq_val, hq0]; positivity
    · have hq_pos : 0 < inner ℝ u x := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hwy_sum : ∑ i : Fin 4, w i * y i = 0 := by
        have : inner ℝ (∑ i : Fin 4, w i • t i) x = 0 := by rw [h_bary, inner_zero_left]
        simpa [sum_inner, real_inner_smul_left, y] using this
      let M : Fin 4 → Fin 4 → ℝ := fun i j ↦ w i * w j * (inner ℝ (t i) (t j) + α)
      have hM_nn : ∀ i j : Fin 4, 0 ≤ M i j := by
        intro i j
        dsimp only [M]
        by_cases hwi : w i = 0
        · simp [hwi]
        · by_cases hwj : w j = 0
          · simp [hwj]
          · have hwi_p : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
            have hwj_p : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hwj)
            by_cases hij : i = j
            · subst hij
              rw [real_inner_self_eq_norm_sq, ht_norm i, one_pow]
              exact mul_nonneg (mul_nonneg hwi_p.le hwj_p.le) (by linarith)
            · exact mul_nonneg (mul_nonneg hwi_p.le hwj_p.le)
                (by linarith [h_sep i j hij hwi_p hwj_p])
      have hM_sym : ∀ i j : Fin 4, M i j = M j i := fun i j ↦ by
        dsimp only [M]; rw [real_inner_comm]; ring
      have hM_row : ∀ i : Fin 4, ∑ j : Fin 4, M i j = α * w i := by
        intro i
        have hb : ∑ j : Fin 4, w j * inner ℝ (t i) (t j) = 0 := by
          have : inner ℝ (t i) (∑ j : Fin 4, w j • t j) = 0 := by rw [h_bary, inner_zero_right]
          simpa [inner_sum, real_inner_smul_right] using this
        calc ∑ j : Fin 4, M i j
            = w i * (∑ j : Fin 4, w j * inner ℝ (t i) (t j) + α * ∑ j : Fin 4, w j) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [M]; ring
          _ = α * w i := by rw [hb, hw_sum]; ring
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, M i j * (y i * y j) := by
        have h1 : ‖u‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, (w i * w j * inner ℝ (t i) (t j)) * (y i * y j) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [u, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm (t j) (t i)]; ring
        have h2 : ∑ i : Fin 4, ∑ j : Fin 4, (w i * w j * α) * (y i * y j) = 0 := by
          calc ∑ i : Fin 4, ∑ j : Fin 4, (w i * w j * α) * (y i * y j)
              = ∑ i : Fin 4, (α * (w i * y i)) * (∑ j : Fin 4, w j * y j) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by simp [hwy_sum]
        have hadd : ∑ i : Fin 4, ∑ j : Fin 4, M i j * (y i * y j) =
            (∑ i : Fin 4, ∑ j : Fin 4, (w i * w j * inner ℝ (t i) (t j)) * (y i * y j)) +
            (∑ i : Fin 4, ∑ j : Fin 4, (w i * w j * α) * (y i * y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [M]; ring
        linarith
      have hu_le : ‖u‖ ^ 2 ≤ α * inner ℝ u x := by
        calc ‖u‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, M i j * (y i * y j) := hu_sq
          _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, M i j * (((y i) ^ 2 + (y j) ^ 2) / 2) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                have h2 : y i * y j ≤ ((y i) ^ 2 + (y j) ^ 2) / 2 := by nlinarith [sq_nonneg (y i - y j)]
                exact mul_le_mul_of_nonneg_left h2 (hM_nn i j)
          _ = (1 / 2 : ℝ) * (∑ i : Fin 4, (y i) ^ 2 * ∑ j : Fin 4, M i j) +
              (1 / 2 : ℝ) * (∑ j : Fin 4, (y j) ^ 2 * ∑ i : Fin 4, M i j) := by
                have hsplit : ∀ i : Fin 4,
                    ∑ j : Fin 4, M i j * (((y i) ^ 2 + (y j) ^ 2) / 2) =
                    (1 / 2 : ℝ) * ((y i) ^ 2 * ∑ j : Fin 4, M i j) +
                    (1 / 2 : ℝ) * ∑ j : Fin 4, M i j * (y j) ^ 2 := fun i ↦ by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
                simp_rw [hsplit]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
                congr 2
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = α * inner ℝ u x := by
                have hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = α * w j := fun j ↦ by
                  simpa only [hM_sym] using hM_row j
                simp_rw [hM_row, hcol]
                rw [hq_val, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcs : (inner ℝ u x) ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have h3 := abs_real_inner_le_norm u x
        have h4 : |inner ℝ u x| ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
        rw [sq_abs, mul_pow] at h4; exact h4
      have hmul : (inner ℝ u x) ^ 2 ≤ (α * inner ℝ u x) * ‖x‖ ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hu_le (sq_nonneg _))
      have hfinal : inner ℝ u x ≤ α * ‖x‖ ^ 2 := by nlinarith
      rwa [hq_val] at hfinal
  -- Part 3: ∃ i ≠ j with w i > 0, w j > 0, ⟨t i, t j⟩ ≤ -1/3
  have hpart3 : ∃ i j : Fin 4, i ≠ j ∧ 0 < w i ∧ 0 < w j ∧ inner ℝ (t i) (t j) ≤ -1 / 3 := by
    by_contra hall
    push Not at hall
    -- At least two distinct weights are positive (since every w i ≤ 1 - 2s < 1/2 < 1).
    have hex_pair : ∃ i j : Fin 4, i ≠ j ∧ 0 < w i ∧ 0 < w j := by
      have hex1 : ∃ i : Fin 4, 0 < w i := by
        by_contra hnone; push Not at hnone
        have : ∑ i : Fin 4, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
        linarith
      obtain ⟨i, hwi⟩ := hex1
      have hex2 : ∃ j : Fin 4, j ≠ i ∧ 0 < w j := by
        by_contra hnone; push Not at hnone
        have hsum_er : ∑ j ∈ Finset.univ.erase i, w j ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ hnone j (Finset.ne_of_mem_erase hj)
        have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        have hi_le := hpart1 i
        linarith
      obtain ⟨j, hji, hwj⟩ := hex2
      exact ⟨i, j, hji.symm, hwi, hwj⟩
    obtain ⟨i₀, j₀, hij₀, hwi₀, hwj₀⟩ := hex_pair
    have h0 : ‖∑ i : Fin 4, w i • t i‖ ^ 2 = 0 := by rw [h_bary, norm_zero, zero_pow two_ne_zero]
    have hexp : ‖∑ i : Fin 4, w i • t i‖ ^ 2 =
        ∑ i : Fin 4, (w i) ^ 2 +
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, w i * w j * inner ℝ (t i) (t j) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      have hrow : ∀ i : Fin 4, ∑ j : Fin 4, w i * (w j * inner ℝ (t i) (t j)) =
          (w i) ^ 2 + ∑ j ∈ Finset.univ.erase i, w i * w j * inner ℝ (t i) (t j) := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [real_inner_self_eq_norm_sq, ht_norm i, one_pow]; ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hrow]; rw [Finset.sum_add_distrib]
    have hge : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
        (-1 / 3 : ℝ) * (w i * w j) ≤ w i * w j * inner ℝ (t i) (t j) := by
      intro i j hj
      by_cases hwi : w i = 0
      · simp [hwi]
      · by_cases hwj : w j = 0
        · simp [hwj]
        · have hlt := hall i j (Finset.ne_of_mem_erase hj).symm
            (lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)) (lt_of_le_of_ne (hw_nn j) (Ne.symm hwj))
          nlinarith [mul_nonneg (hw_nn i) (hw_nn j)]
    have hgt₀ : (-1 / 3 : ℝ) * (w i₀ * w j₀) < w i₀ * w j₀ * inner ℝ (t i₀) (t j₀) := by
      have hlt := hall i₀ j₀ hij₀ hwi₀ hwj₀
      nlinarith [mul_pos hwi₀ hwj₀]
    have hstrict_row : ∑ j ∈ Finset.univ.erase i₀, (-1 / 3 : ℝ) * (w i₀ * w j) <
        ∑ j ∈ Finset.univ.erase i₀, w i₀ * w j * inner ℝ (t i₀) (t j) :=
      Finset.sum_lt_sum (fun j hj ↦ hge i₀ j hj) ⟨j₀, Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ _⟩, hgt₀⟩
    have hstrict : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (-1 / 3 : ℝ) * (w i * w j) <
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, w i * w j * inner ℝ (t i) (t j) :=
      Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hge i j hj)
        ⟨i₀, Finset.mem_univ _, hstrict_row⟩
    have hident : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (-1 / 3 : ℝ) * (w i * w j) =
        (-1 / 3 : ℝ) * ((∑ i : Fin 4, w i) ^ 2 - ∑ i : Fin 4, (w i) ^ 2) := by
      have hrow : ∀ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (-1 / 3 : ℝ) * (w i * w j) =
          (-1 / 3 : ℝ) * (w i * (∑ j : Fin 4, w j) - (w i) ^ 2) := fun i ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        have hsub : ∑ j ∈ Finset.univ.erase i, w j = (∑ j : Fin 4, w j) - w i := by linarith
        rw [hsub]; ring
      simp_rw [hrow]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    have hcs4 : (1 : ℝ) ≤ 4 * ∑ i : Fin 4, (w i) ^ 2 := by
      rw [Fin.sum_univ_four] at hw_sum ⊢
      nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 - w 2), sq_nonneg (w 0 - w 3),
        sq_nonneg (w 1 - w 2), sq_nonneg (w 1 - w 3), sq_nonneg (w 2 - w 3)]
    rw [hw_sum, one_pow] at hident
    linarith
  -- Part 4: Centroid bound when all w i > 0
  have hpart4 : (∀ i : Fin 4, 0 < w i) → ‖∑ i : Fin 4, t i‖ ≤ (3 - 8 * s) / (1 - 2 * s) := by
    intro hw_pos
    have hne : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let M : ℝ := Finset.univ.sup' hne w
    have hM_le_i : ∀ i : Fin 4, w i ≤ M := fun i ↦ Finset.le_sup' w (Finset.mem_univ i)
    obtain ⟨i_max, _, hM_eq⟩ := Finset.exists_mem_eq_sup' hne w
    have hM_eq' : M = w i_max := hM_eq
    have hM_pos : 0 < M := hM_eq' ▸ hw_pos i_max
    have hM_ub : M ≤ 1 - 2 * s := hM_eq' ▸ hpart1 i_max
    have hvec : M • (∑ i : Fin 4, t i) = ∑ i : Fin 4, (M - w i) • t i := by
      rw [Finset.smul_sum]
      have hsub : ∀ i : Fin 4, (M - w i) • t i = M • t i - w i • t i := fun i ↦ sub_smul M (w i) (t i)
      simp_rw [hsub, Finset.sum_sub_distrib, h_bary, sub_zero]
    have hnorm_le : M * ‖∑ i : Fin 4, t i‖ ≤ 4 * M - 1 := by
      have h1 : ‖M • (∑ i : Fin 4, t i)‖ = M * ‖∑ i : Fin 4, t i‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos]
      rw [← h1, hvec]
      calc ‖∑ i : Fin 4, (M - w i) • t i‖
          ≤ ∑ i : Fin 4, ‖(M - w i) • t i‖ := norm_sum_le _ _
        _ = ∑ i : Fin 4, (M - w i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hM_le_i i)),
                ht_norm i, mul_one]
        _ = 4 * M - 1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, hw_sum]
              norm_num
    have hinv : 1 / (1 - 2 * s) ≤ 1 / M := one_div_le_one_div_of_le hM_pos hM_ub
    have hdiv : ‖∑ i : Fin 4, t i‖ ≤ 4 - 1 / M := by
      have h1 : ‖∑ i : Fin 4, t i‖ ≤ (4 * M - 1) / M :=
        (le_div_iff₀ hM_pos).mpr (by linarith)
      have heq : (4 * M - 1) / M = 4 - 1 / M := by field_simp [hM_pos.ne']
      linarith
    have htarget : 4 - 1 / (1 - 2 * s) = (3 - 8 * s) / (1 - 2 * s) := by
      field_simp [h1m2s_pos.ne']; ring
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### 3. Analytic Kills: Small-Cap (`s < 1/4`) and Conic-Slab (`h < (1 - 3s)/(2(1 - s))`) -/

/-- **Analytic Small-Cap Kill (`s < 1/4`)**. -/
theorem small_cap_kill
    (c : E4) (hc : ‖c‖ = 1) (s : ℝ) (_hs0 : 0 ≤ s) (hs1 : s < 1 / 4) (Q : SO4) :
    ∃ j : Fin 4, ∀ u : E4, ‖u‖ = 1 → Real.sqrt (1 - s) ≤ inner ℝ c u →
      inner ℝ (actSO4 Q (basis4 j)) u ≠ 0 := by
  have hex : ∃ j : Fin 4, s < (inner ℝ (actSO4 Q (basis4 j)) c) ^ 2 := by
    by_contra hall; push Not at hall
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hall j
    rw [sum_inner_actSO4_basis_sq, hc, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun u hu huc hqu ↦ ?_⟩
  set q := actSO4 Q (basis4 j)
  have hq1 : ‖q‖ = 1 := by rw [actSO4_norm, basis4_norm]
  set α := inner ℝ q c
  set y := inner ℝ c u
  have hy2 : 1 - s ≤ y ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) huc
    rwa [Real.mul_self_sqrt (by linarith), ← sq] at hsq
  have hcq : inner ℝ c q = α := real_inner_comm q c
  have huc_eq : inner ℝ u c = y := real_inner_comm c u
  let q' := q - α • c
  let u' := u - y • c
  have hq'_sq : ‖q'‖ ^ 2 = 1 - α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq1, hc, hcq]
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
  nlinarith

/-- **Analytic Conic-Slab Zero-Fail Kill (`s ∈ (1/4, 1/3)`, `h < (1 - 3s)/(2(1 - s))`)**. -/
theorem conic_slab_kill
    (c n : E4) (hc : ‖c‖ = 1) (hn : ‖n‖ = 1) (hcn : inner ℝ c n = 0)
    (s h : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s < 1 / 3)
    (hh0 : 0 ≤ h) (hh1 : h < (1 - 3 * s) / (2 * (1 - s))) (Q : SO4) :
    ∃ j : Fin 4, ∀ u : E4, ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u → |inner ℝ n u| ≤ h * inner ℝ c u →
      inner ℝ (actSO4 Q (basis4 j)) u ≠ 0 := by
  by_contra hall
  push Not at hall
  have hterm : ∀ j : Fin 4,
      (inner ℝ (actSO4 Q (basis4 j)) c) ^ 2 ≤
        s * (1 - (inner ℝ (actSO4 Q (basis4 j)) n) ^ 2) +
        (1 - s) * h * ((inner ℝ (actSO4 Q (basis4 j)) c) ^ 2 +
                       (inner ℝ (actSO4 Q (basis4 j)) n) ^ 2) := by
    intro j
    obtain ⟨u, hu1, huc, hun, hqu⟩ := hall j
    set q := actSO4 Q (basis4 j)
    have hq1 : ‖q‖ = 1 := by rw [actSO4_norm, basis4_norm]
    set α := inner ℝ q c
    set β := inner ℝ q n
    set y := inner ℝ c u
    set z := inner ℝ n u
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) huc
    have hy2 : 1 - s ≤ y ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) huc
      rwa [Real.mul_self_sqrt (by linarith), ← sq] at hsq
    set t : ℝ := z / y
    have hz_eq : z = t * y := (div_mul_cancel₀ z hy_pos.ne').symm
    have ht_le : |t| ≤ h := by
      dsimp only [t]; rw [abs_div, abs_of_pos hy_pos, div_le_iff₀ hy_pos]; exact hun
    have hnc : inner ℝ n c = 0 := by rw [real_inner_comm]; exact hcn
    have hcq : inner ℝ c q = α := real_inner_comm q c
    have hnq : inner ℝ n q = β := real_inner_comm q n
    have huc_eq : inner ℝ u c = y := real_inner_comm c u
    have hun_eq : inner ℝ u n = z := real_inner_comm n u
    let q' := q - α • c - β • n
    let u' := u - y • c - z • n
    have hq'_sq : ‖q'‖ ^ 2 = 1 - α ^ 2 - β ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [q', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hq1, hc, hn, hcn, hnc, hcq, hnq]
      have h1 : inner ℝ q c = α := rfl
      have h2 : inner ℝ q n = β := rfl
      rw [h1, h2]; ring
    have hu'_sq : ‖u'‖ ^ 2 = 1 - (1 + t ^ 2) * y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hu1, hc, hn, hcn, hnc, huc_eq, hun_eq]
      have h1 : inner ℝ c u = y := rfl
      have h2 : inner ℝ n u = z := rfl
      rw [h1, h2, hz_eq]; ring
    have hqu' : inner ℝ q' u' = -(α + t * β) * y := by
      simp only [q', u', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hc, hn, hcn, hnc, hqu]
      have h1 : inner ℝ q c = α := rfl
      have h2 : inner ℝ q n = β := rfl
      have h3 : inner ℝ c u = y := rfl
      have h4 : inner ℝ n u = z := rfl
      rw [h1, h2, h3, h4, hz_eq]; ring
    have hcs : (inner ℝ q' u') ^ 2 ≤ ‖q'‖ ^ 2 * ‖u'‖ ^ 2 := by
      have h3 := abs_real_inner_le_norm q' u'
      have h4 : |inner ℝ q' u'| ^ 2 ≤ (‖q'‖ * ‖u'‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h3)
      rw [sq_abs, mul_pow] at h4; exact h4
    rw [hqu', hq'_sq, hu'_sq] at hcs
    have hq'_nn : 0 ≤ 1 - α ^ 2 - β ^ 2 := by rw [← hq'_sq]; exact sq_nonneg _
    have hbrack_nn : 0 ≤ 1 - β ^ 2 + 2 * t * α * β + t ^ 2 * (1 - α ^ 2) := by
      nlinarith [sq_nonneg (α + t * β), sq_nonneg t, hq'_nn]
    have hstep1 : y ^ 2 * (1 - β ^ 2 + 2 * t * α * β + t ^ 2 * (1 - α ^ 2)) ≤ 1 - α ^ 2 - β ^ 2 := by
      have hid : y ^ 2 * (1 - β ^ 2 + 2 * t * α * β + t ^ 2 * (1 - α ^ 2)) - (1 - α ^ 2 - β ^ 2) =
          (-(α + t * β) * y) ^ 2 - (1 - α ^ 2 - β ^ 2) * (1 - (1 + t ^ 2) * y ^ 2) := by ring
      linarith
    have hstep2 : (1 - s) * (1 - β ^ 2 + 2 * t * α * β + t ^ 2 * (1 - α ^ 2)) ≤ 1 - α ^ 2 - β ^ 2 :=
      (mul_le_mul_of_nonneg_right hy2 hbrack_nn).trans hstep1
    have h1mα2 : 0 ≤ 1 - α ^ 2 := by nlinarith [hq'_nn, sq_nonneg β]
    have htab : -2 * t * α * β ≤ h * (α ^ 2 + β ^ 2) := by
      have h1 : |t * (α * β)| ≤ h * |α * β| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
      have h2 : 2 * |α * β| ≤ α ^ 2 + β ^ 2 := by
        have hsq : 0 ≤ (|α| - |β|) ^ 2 := sq_nonneg _
        have hexp : (|α| - |β|) ^ 2 = |α| ^ 2 - 2 * (|α| * |β|) + |β| ^ 2 := by ring
        rw [hexp, sq_abs, sq_abs, ← abs_mul] at hsq
        linarith
      have h3 : -(t * (α * β)) ≤ |t * (α * β)| := neg_le_abs _
      have h4 : h * (2 * |α * β|) ≤ h * (α ^ 2 + β ^ 2) := mul_le_mul_of_nonneg_left h2 hh0
      linarith
    have hterm_t2 : 0 ≤ (1 - s) * (t ^ 2 * (1 - α ^ 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg t) h1mα2)
    have hterm_ab : (1 - s) * (-2 * t * α * β) ≤ (1 - s) * (h * (α ^ 2 + β ^ 2)) :=
      mul_le_mul_of_nonneg_left htab (by linarith)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
  rw [sum_inner_actSO4_basis_sq, hc, one_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_add_distrib, sum_inner_actSO4_basis_sq,
    sum_inner_actSO4_basis_sq, hc, hn, one_pow] at hsum
  norm_num at hsum
  have hlt : 2 * (1 - s) * h < 1 - 3 * s := by
    have hpos : 0 < 2 * (1 - s) := by linarith
    have := (lt_div_iff₀ hpos).mp hh1
    linarith
  linarith

/-! ### 4. Exact 2-Contact Convex-Combination Predicate -/

private lemma two_contact_lagrange
    (c t₁ t₂ q u : E4)
    (hc : ‖c‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hct₁ : inner ℝ c t₁ = 0) (hct₂ : inner ℝ c t₂ = 0)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s τ lam : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hτ : inner ℝ t₁ t₂ = τ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv₁ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₁) u)
    (huv₂ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₂) u) :
    let α := inner ℝ q c
    let c_lt := 2 * lam * (1 - lam) * (1 - τ)
    let g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
    (α ^ 2 ≤ s) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      ((Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g_comb) ^ 2 ≤
        s * (Real.sqrt (1 - s) + μ) ^ 2 -
        2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
        s * (1 - c_lt) - (s - 1 / 2) ^ 2) := by
  dsimp only
  set α := inner ℝ q c
  set c_lt := 2 * lam * (1 - lam) * (1 - τ)
  set g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
  set w_vec : E4 := lam • t₁ + (1 - lam) • t₂
  set v_lam : E4 := Real.sqrt (1 - s) • c + Real.sqrt s • w_vec
  have hs_pos : 0 < s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hsq_1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1ms_pos.le
  have hcw : inner ℝ c w_vec = 0 := by
    simp only [w_vec, inner_add_right, real_inner_smul_right, hct₁, hct₂, mul_zero, add_zero]
  have hqw : inner ℝ q w_vec = g_comb := by
    simp only [w_vec, inner_add_right, real_inner_smul_right]; rfl
  have ht21 : inner ℝ t₂ t₁ = τ := by rw [real_inner_comm]; exact hτ
  have hw_sq : ‖w_vec‖ ^ 2 = 1 - c_lt := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w_vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ht₁, ht₂, hτ, ht21]
    dsimp only [c_lt]; ring
  have huv_lam : (1 / 2 : ℝ) ≤ inner ℝ v_lam u := by
    have heq : v_lam = lam • (Real.sqrt (1 - s) • c + Real.sqrt s • t₁) +
        (1 - lam) • (Real.sqrt (1 - s) • c + Real.sqrt s • t₂) := by
      simp only [v_lam, w_vec, smul_add, smul_smul]
      have h1 : lam * Real.sqrt (1 - s) + (1 - lam) * Real.sqrt (1 - s) = Real.sqrt (1 - s) := by ring
      calc Real.sqrt (1 - s) • c + ((Real.sqrt s * lam) • t₁ + (Real.sqrt s * (1 - lam)) • t₂)
          = (lam * Real.sqrt (1 - s) + (1 - lam) * Real.sqrt (1 - s)) • c +
            ((lam * Real.sqrt s) • t₁ + ((1 - lam) * Real.sqrt s) • t₂) := by
              rw [h1, mul_comm (Real.sqrt s) lam, mul_comm (Real.sqrt s) (1 - lam)]
        _ = (lam * Real.sqrt (1 - s)) • c + (lam * Real.sqrt s) • t₁ +
            ((1 - lam) * Real.sqrt (1 - s)) • c + ((1 - lam) * Real.sqrt s) • t₂ := by
              rw [add_smul]; abel
        _ = _ := by abel
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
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
  have hqz : qz = (Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g_comb := by
    simp only [qz, z, v_lam, inner_add_right, real_inner_smul_right, hqw]
    dsimp only [α]; ring
  have hwc : inner ℝ w_vec c = 0 := by rw [real_inner_comm]; exact hcw
  have hz_sq : ‖z‖ ^ 2 = (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - c_lt) := by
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
  have hqz2 : qz ^ 2 ≤ (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - c_lt) - (1 / 2 + μ * Real.sqrt (1 - s)) ^ 2 := by
    linarith
  rw [hqz] at hqz2
  have hid : (Real.sqrt (1 - s) + μ) ^ 2 + s * (1 - c_lt) - (1 / 2 + μ * Real.sqrt (1 - s)) ^ 2 =
      s * (Real.sqrt (1 - s) + μ) ^ 2 -
      2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
      s * (1 - c_lt) - (s - 1 / 2) ^ 2 := by
    linear_combination (s - μ ^ 2) * hsq_1ms
  linarith

/-- **Exact 2-Contact Convex-Combination Predicate (`H_λ`)**:
Proves both the cap-free bound (`H_L`) and the active-cap-boundary bound (`H_R`, via explicit
Lagrange multiplier `μ = A - √(1 - s) ≥ 0`) with zero projection casework. -/
theorem two_contact_predicate
    (c t₁ t₂ q u : E4)
    (hc : ‖c‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hct₁ : inner ℝ c t₁ = 0) (hct₂ : inner ℝ c t₂ = 0)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s τ lam : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hτ : inner ℝ t₁ t₂ = τ) (_hτ_lo : 1 - 1 / (2 * s) ≤ τ) (_hτ_hi : τ ≤ -1 / 3)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv₁ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₁) u)
    (huv₂ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₂) u) :
    let α := inner ℝ q c
    let c_lt := 2 * lam * (1 - lam) * (1 - τ)
    let g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
    g_comb ≤ (Real.sqrt (3 / 4 - s * c_lt) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * c_lt) →
      g_comb ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s))) := by
  dsimp only
  obtain ⟨hα2_le_s, hlagrange⟩ :=
    two_contact_lagrange c t₁ t₂ q u hc ht₁ ht₂ hct₁ hct₂ hq hu hqu s τ lam hs0 hs1 hτ hlam0 hlam1
      huc huv₁ huv₂
  set α := inner ℝ q c
  set c_lt := 2 * lam * (1 - lam) * (1 - τ)
  set g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
  have hs_pos : 0 < s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hsq_1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1ms_pos.le
  constructor
  · -- Part 1: μ = 0 gives (α √(1-s) + √s g_comb)² ≤ 3/4 - s c_lt!
    have h0 := hlagrange 0 le_rfl
    have hrad : (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2 ≤ 3 / 4 - s * c_lt := by
      have hl : ((Real.sqrt (1 - s) + 0) * α + Real.sqrt s * g_comb) ^ 2 =
          (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2 := by ring
      have hr : s * (Real.sqrt (1 - s) + 0) ^ 2 -
          2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + 0) +
          s * (1 - c_lt) - (s - 1 / 2) ^ 2 = 3 / 4 - s * c_lt := by
        linear_combination (1 - s) * hsq_1ms
      linarith
    have hrad_nn : 0 ≤ 3 / 4 - s * c_lt := le_trans (sq_nonneg _) hrad
    have hle : Real.sqrt (1 - s) * α + Real.sqrt s * g_comb ≤ Real.sqrt (3 / 4 - s * c_lt) := by
      have hsq' : (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2 ≤
          Real.sqrt (3 / 4 - s * c_lt) ^ 2 := by
        rw [Real.sq_sqrt hrad_nn]; exact hrad
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq' (Real.sqrt_nonneg _))
    rw [le_div_iff₀ hsqrts_pos]; linarith
  · -- Part 2: 1 - s ≤ α² (3 - 4 s c_lt)
    intro hcrit
    have hfac1_nn : 0 ≤ (s - 1 / 4) / s ^ 2 - c_lt := by
      have hmul : 1 - s ≤ s * (3 - 4 * s * c_lt) := by
        have h3pos : 0 ≤ 3 - 4 * s * c_lt := by
          by_contra hneg; push Not at hneg
          have : α ^ 2 * (3 - 4 * s * c_lt) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
          linarith
        exact hcrit.trans (mul_le_mul_of_nonneg_right hα2_le_s h3pos)
      rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hs_pos)]
      linarith
    have hfac2_nn : 0 ≤ 1 - α ^ 2 / s := by
      rw [sub_nonneg, div_le_one hs_pos]; exact hα2_le_s
    -- Handle boundary α² = s separately (limit μ → +∞ gives g_comb ≤ ((1/2-s)α√(1-s))/(s√s))!
    by_cases hαs : α ^ 2 = s
    · have hrem0 : ((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s) = 0 := by
        rw [hαs, div_self hs_pos.ne', sub_self, mul_zero]
      rw [hrem0, Real.sqrt_zero, add_zero]
      have hlin : ∀ μ : ℝ, 0 ≤ μ →
          2 * μ * (Real.sqrt s * α * g_comb - (1 / 2 - s) * Real.sqrt (1 - s)) ≤
          3 / 4 - s * c_lt - (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2 := by
        intro μ hμ
        have h := hlagrange μ hμ
        have hid : ((Real.sqrt (1 - s) + μ) * α + Real.sqrt s * g_comb) ^ 2 -
            (s * (Real.sqrt (1 - s) + μ) ^ 2 -
             2 * (s - 1 / 2) * Real.sqrt (1 - s) * (Real.sqrt (1 - s) + μ) +
             s * (1 - c_lt) - (s - 1 / 2) ^ 2) =
            2 * μ * (Real.sqrt s * α * g_comb - (1 / 2 - s) * Real.sqrt (1 - s)) -
            (3 / 4 - s * c_lt - (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2) := by
          linear_combination (μ ^ 2 + 2 * μ * Real.sqrt (1 - s)) * hαs + (s - 1) * hsq_1ms
        linarith
      have hcoeff : Real.sqrt s * α * g_comb ≤ (1 / 2 - s) * Real.sqrt (1 - s) := by
        by_contra hgt; push Not at hgt
        set δ := Real.sqrt s * α * g_comb - (1 / 2 - s) * Real.sqrt (1 - s)
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        set B := |3 / 4 - s * c_lt - (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2| + 1
        have hμ0 : 0 ≤ B / δ := by positivity
        have h1 := hlin (B / δ) hμ0
        have h2 : 2 * (B / δ) * δ = 2 * B := by field_simp [hδ.ne']
        have h3 : 3 / 4 - s * c_lt - (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2 < B := by
          linarith [le_abs_self (3 / 4 - s * c_lt - (Real.sqrt (1 - s) * α + Real.sqrt s * g_comb) ^ 2)]
        have hBpos : 0 < B := by positivity
        linarith
      have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hαs; linarith
      rw [le_div_iff₀ (mul_pos hs_pos hsqrts_pos)]
      have hstep : g_comb * (s * Real.sqrt s) = (Real.sqrt s * α * g_comb) * α := by
        calc g_comb * (s * Real.sqrt s) = Real.sqrt s * (α ^ 2) * g_comb := by rw [hαs]; ring
          _ = (Real.sqrt s * α * g_comb) * α := by ring
      rw [hstep]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hα_pos.le
      linarith
    · -- Main case α² < s: plug explicit optimal μ = A - √(1-s) ≥ 0 into hlagrange!
      have hs_m_α2 : 0 < s - α ^ 2 := lt_of_le_of_ne (sub_nonneg.mpr hα2_le_s) (fun h ↦ hαs (by linarith))
      set P : ℝ := s - 1 / 4 - s ^ 2 * c_lt
      have hP_nn : 0 ≤ P := by
        have := mul_nonneg hfac1_nn (sq_nonneg s)
        have heq : ((s - 1 / 4) / s ^ 2 - c_lt) * s ^ 2 = P := by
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
            have hstep : α ^ 2 * (3 * s - 4 * s ^ 2 * c_lt) ≥ s * (1 - s) := by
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
          s * (1 - c_lt) - (s - 1 / 2) ^ 2 = K ^ 2 := by
        have hKP : K ^ 2 * (s - α ^ 2) = P := by rw [hK_sq, div_mul_cancel₀ _ hs_m_α2.ne']
        have h1 : s * A = (s - 1 / 2) * Real.sqrt (1 - s) + α * K := by
          dsimp only [A]; field_simp [hs_pos.ne']
        have h2 : s * (s * A ^ 2 - 2 * (s - 1 / 2) * Real.sqrt (1 - s) * A +
            s * (1 - c_lt) - (s - 1 / 2) ^ 2) = s * K ^ 2 := by
          calc s * (s * A ^ 2 - 2 * (s - 1 / 2) * Real.sqrt (1 - s) * A +
                s * (1 - c_lt) - (s - 1 / 2) ^ 2)
              = (s * A - (s - 1 / 2) * Real.sqrt (1 - s)) ^ 2 -
                (s - 1 / 2) ^ 2 * (Real.sqrt (1 - s) ^ 2) +
                s ^ 2 * (1 - c_lt) - s * (s - 1 / 2) ^ 2 := by ring
            _ = (α * K) ^ 2 - (s - 1 / 2) ^ 2 * (1 - s) + s ^ 2 * (1 - c_lt) - s * (s - 1 / 2) ^ 2 := by
                  rw [h1, hsq_1ms]; ring
            _ = α ^ 2 * K ^ 2 + P := by dsimp only [P]; ring
            _ = α ^ 2 * K ^ 2 + K ^ 2 * (s - α ^ 2) := by rw [hKP]
            _ = s * K ^ 2 := by ring
        exact mul_left_cancel₀ hs_pos.ne' h2
      rw [hrhs_eq] at hlag
      have hlin_K : A * α + Real.sqrt s * g_comb ≤ K :=
        (le_abs_self _).trans (abs_le_of_sq_le_sq hlag hK_nn)
      have hrad_eq : Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s)) =
          (s - α ^ 2) * K / (s * Real.sqrt s) := by
        have hl_nn : 0 ≤ Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s)) :=
          Real.sqrt_nonneg _
        have hr_nn : 0 ≤ (s - α ^ 2) * K / (s * Real.sqrt s) := by positivity
        have hsq : Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s)) ^ 2 =
            ((s - α ^ 2) * K / (s * Real.sqrt s)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hfac1_nn hfac2_nn), div_pow, mul_pow, mul_pow, hsq_s]
          have hKP : K ^ 2 * (s - α ^ 2) = P := by rw [hK_sq, div_mul_cancel₀ _ hs_m_α2.ne']
          have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs_pos.ne'
          apply mul_right_cancel₀ hs3
          have hL1 : ((s - 1 / 4) / s ^ 2 - c_lt) * s ^ 2 = P := by
            rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')]; dsimp only [P]; ring
          have hL2 : (1 - α ^ 2 / s) * s = s - α ^ 2 := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
          have hR : ((s - α ^ 2) ^ 2 * K ^ 2) / (s ^ 2 * s) * s ^ 3 = (s - α ^ 2) ^ 2 * K ^ 2 := by
            rw [show s ^ 2 * s = s ^ 3 by ring, div_mul_cancel₀ _ hs3]
          rw [hR]
          calc ((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s) * s ^ 3
              = (((s - 1 / 4) / s ^ 2 - c_lt) * s ^ 2) * ((1 - α ^ 2 / s) * s) := by ring
            _ = P * (s - α ^ 2) := by rw [hL1, hL2]
            _ = (K ^ 2 * (s - α ^ 2)) * (s - α ^ 2) := by rw [← hKP]
            _ = (s - α ^ 2) ^ 2 * K ^ 2 := by ring
        rw [← Real.sqrt_sq hl_nn, ← Real.sqrt_sq hr_nn, hsq]
      rw [hrad_eq, ← add_div, le_div_iff₀ (mul_pos hs_pos hsqrts_pos)]
      have h1 : s * A = (s - 1 / 2) * Real.sqrt (1 - s) + α * K := by
        dsimp only [A]; field_simp [hs_pos.ne']
      have hmul : s * (A * α + Real.sqrt s * g_comb) ≤ s * K :=
        mul_le_mul_of_nonneg_left hlin_K hs_pos.le
      have hid2 : g_comb * (s * Real.sqrt s) =
          s * (A * α + Real.sqrt s * g_comb) - (s * A) * α := by ring
      rw [hid2, h1]
      linarith

end

end ConstantWidth4D
