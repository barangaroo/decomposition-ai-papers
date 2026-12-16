import Solution.Defs

/-!
# Elementary Analytic, Bernoulli, Hypergeometric, and Binomial Preliminaries

Reusable helper lemmas for the superconstant amortized cell-probe membership lower bound,
built purely from finite `Finset` sums (no `MeasureTheory`).
-/

namespace CellProbeMembership.Internal

/-! ## 1. Elementary `exp` / `log` constants -/

lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  linarith [Real.log_two_lt_d9]

lemma four_thirds_lt_two_mul_log_two : 4 / 3 < 2 * Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma hundred_lt_exp_five : (100 : ℝ) < Real.exp 5 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp : (Real.exp 1) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith [show (100 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]

lemma two_mul_exp_neg_three_lt_one : 2 * Real.exp (-3) < 1 := by
  rw [Real.exp_neg]
  have h3 : (2 : ℝ) < Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hpos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  rw [mul_inv_lt_iff₀ hpos]
  linarith

lemma two_mul_exp_neg_four_lt_one : 2 * Real.exp (-4) < 1 := by
  rw [Real.exp_neg]
  have h4 : (2 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  rw [mul_inv_lt_iff₀ hpos]
  linarith

/-! ## 2. Lemma 1.1 (Admissibility Scaling) -/

private lemma mul_logb_two_le_self_of_large (M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → M * Real.logb 2 t ≤ t := by
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 2 * M' / Real.log 2
  have hc : 0 < c := by positivity
  refine ⟨max 1 (c ^ 2), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htc : c ^ 2 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hlog_le : Real.log t ≤ 2 * Real.sqrt t := by
    have hsq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt htpos.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hlogb_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht1
  have hlogb_le : Real.logb 2 t ≤ 2 * Real.sqrt t / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog_le hlog2.le
  have hc_le_sqrt : c ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq hc.le]
    exact Real.sqrt_le_sqrt htc
  calc
    M * Real.logb 2 t ≤ M' * Real.logb 2 t :=
      mul_le_mul_of_nonneg_right (le_max_left M 1) hlogb_nonneg
    _ ≤ M' * (2 * Real.sqrt t / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogb_le (by linarith)
    _ = c * Real.sqrt t := by
      dsimp [c]
      ring
    _ ≤ Real.sqrt t * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hc_le_sqrt hsqrt_pos.le
    _ = t := Real.mul_self_sqrt htpos.le

lemma admissible_tendsto_atTop (w : ℕ → ℕ) (hw : IsAdmissible w) :
    Filter.Tendsto (fun N => (w N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN
  have h1 : (Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℝ) ≤ (w N : ℝ) := by
    exact_mod_cast hw.1 N hN
  have h2 : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
  linarith

private lemma logb_two_ge_four_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) :
    (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
  have h16 : ((16 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h4 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  calc
    (4 : ℝ) = Real.logb 2 (16 : ℝ) := by norm_num at h4 ⊢; exact h4.symm
    _ ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by simpa using h16)

private lemma logb_logb_ge_two_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) :
    (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
  have h4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := logb_two_ge_four_of_ge_sixteen hN
  have h2 : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  calc
    (2 : ℝ) = Real.logb 2 (4 : ℝ) := by norm_num at h2 ⊢; exact h2.symm
    _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4

private lemma admissible_eventually_mul_logb_le_sub (w : ℕ → ℕ) (hw : IsAdmissible w) (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      M * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) := by
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  obtain ⟨T, _, hT⟩ := mul_logb_two_le_self_of_large (2 * M')
  have hwT : ∀ᶠ N : ℕ in Filter.atTop, T ≤ (w N : ℝ) :=
    (admissible_tendsto_atTop w hw).eventually_ge_atTop T
  have hratio : ∀ᶠ N : ℕ in Filter.atTop,
      2 * M' ≤ ((w N : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (Real.logb 2 (N : ℝ)) :=
    hw.2.1.eventually_ge_atTop (2 * M')
  filter_upwards [Filter.eventually_ge_atTop 16, hwT, hratio] with N hN hNT hrat
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := logb_two_ge_four_of_ge_sixteen hN
  have hllN2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
    logb_logb_ge_two_of_ge_sixteen hN
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by
    have h1 : (Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℝ) ≤ (w N : ℝ) := by
      exact_mod_cast hw.1 N hN
    linarith [Nat.zero_le (Nat.ceil (Real.logb 2 (N : ℝ)))]
  have hlogw_nonneg : 0 ≤ Real.logb 2 (w N : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hstep : M * Real.logb 2 (w N : ℝ) ≤ M' * Real.logb 2 (w N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left M 0) hlogw_nonneg
  refine le_trans hstep ?_
  by_cases hcase : (w N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ)
  · have h2log : 2 * Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ 2 := by nlinarith
    have hlogw_le : Real.logb 2 (w N : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      calc
        Real.logb 2 (w N : ℝ) ≤ Real.logb 2 ((Real.logb 2 (N : ℝ)) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (le_trans hcase h2log)
        _ = 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
          rw [Real.logb_pow]
          norm_num
    have hsub : 2 * M' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) :=
      (le_div_iff₀ (by linarith)).mp hrat
    calc
      M' * Real.logb 2 (w N : ℝ) ≤ M' * (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogw_le hM'
      _ = 2 * M' * Real.logb 2 (Real.logb 2 (N : ℝ)) := by ring
      _ ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) := hsub
  · push Not at hcase
    have hbig : 2 * M' * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) := hT (w N : ℝ) hNT
    linarith

lemma admissible_phi_tendsto (w : ℕ → ℕ) (hw : IsAdmissible w) :
    Filter.Tendsto
      (fun N : ℕ =>
        min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w N : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  have hM'pos : 0 < M' := by linarith
  have hinv_pos : 0 < (1 : ℝ) / M' := by positivity
  have hsmall : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / M' := by
    have hmem : Set.Iic ((1 : ℝ) / M') ∈ nhds (0 : ℝ) := Iic_mem_nhds hinv_pos
    exact hw.2.2.eventually hmem
  have hsub : ∀ᶠ N : ℕ in Filter.atTop,
      M' * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) :=
    admissible_eventually_mul_logb_le_sub w hw M'
  filter_upwards [Filter.eventually_ge_atTop 16, hsmall, hsub] with N hN hsm hsb
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := logb_two_ge_four_of_ge_sixteen hN
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by
    have h1 : (Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℝ) ≤ (w N : ℝ) := by
      exact_mod_cast hw.1 N hN
    linarith [Nat.zero_le (Nat.ceil (Real.logb 2 (N : ℝ)))]
  have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) := by
    calc
      (0 : ℝ) < 1 := by norm_num
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw_ge2
  have hleft : M' * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have h1 : Real.logb 2 (w N : ℝ) ≤ (1 / M') * Real.logb 2 (N : ℝ) :=
      (div_le_iff₀ (by linarith)).mp hsm
    have h2 : M' * Real.logb 2 (w N : ℝ) ≤ M' * ((1 / M') * Real.logb 2 (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hM'pos.le
    calc
      M' * Real.logb 2 (w N : ℝ) ≤ M' * ((1 / M') * Real.logb 2 (N : ℝ)) := h2
      _ = Real.logb 2 (N : ℝ) := by field_simp
  refine le_trans (le_max_left M 1) ?_
  rw [le_div_iff₀ hlogw_pos]
  exact le_min hleft hsb

lemma admissible_scaling (w : ℕ → ℕ) (hw : IsAdmissible w) (E : ℕ) :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      max 1000000 E ≤ w N ∧ (w N) ^ E ≤ N ∧ N * (w N) ^ E ≤ 2 ^ (w N) := by
  have hw_big : ∀ᶠ N : ℕ in Filter.atTop, ((max 1000000 E : ℕ) : ℝ) ≤ (w N : ℝ) :=
    (admissible_tendsto_atTop w hw).eventually_ge_atTop _
  have hinv_pos : 0 < (1 : ℝ) / ((E + 1 : ℕ) : ℝ) := by positivity
  have hsmall : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / ((E + 1 : ℕ) : ℝ) :=
    hw.2.2.eventually (Iic_mem_nhds hinv_pos)
  have hsub : ∀ᶠ N : ℕ in Filter.atTop,
      (E : ℝ) * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) :=
    admissible_eventually_mul_logb_le_sub w hw (E : ℝ)
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
        max 1000000 E ≤ w N ∧
        (w N) ^ E ≤ N ∧
        N * (w N) ^ E ≤ 2 ^ (w N) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_big, hsmall, hsub] with N hN hwb hsm hsb
    have hw_nat : max 1000000 E ≤ w N := by exact_mod_cast hwb
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by
      have : 1 ≤ w N := le_trans (by omega) hw_nat
      positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by
      linarith [logb_two_ge_four_of_ge_sixteen hN]
    have hlogw_nonneg : 0 ≤ Real.logb 2 (w N : ℝ) := by
      have : (1 : ℝ) ≤ (w N : ℝ) := by
        have : 1 ≤ w N := le_trans (by omega) hw_nat
        exact_mod_cast this
      exact Real.logb_nonneg (by norm_num) this
    have hpow_le_N : (w N) ^ E ≤ N := by
      have h1 : Real.logb 2 (w N : ℝ) ≤ (1 / ((E + 1 : ℕ) : ℝ)) * Real.logb 2 (N : ℝ) :=
        (div_le_iff₀ hlogN_pos).mp hsm
      have h2 : (E : ℝ) * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        calc
          (E : ℝ) * Real.logb 2 (w N : ℝ) ≤ ((E + 1 : ℕ) : ℝ) * Real.logb 2 (w N : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hlogw_nonneg
            push_cast
            linarith
          _ ≤ ((E + 1 : ℕ) : ℝ) * ((1 / ((E + 1 : ℕ) : ℝ)) * Real.logb 2 (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.logb 2 (N : ℝ) := by field_simp
      have hrpow : (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (w N : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have hlhs : (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (w N : ℝ)) = ((w N) ^ E : ℝ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hN_pos
      rw [hlhs, hrhs] at hrpow
      exact_mod_cast hrpow
    have hmul_le_two_pow : N * (w N) ^ E ≤ 2 ^ (w N) := by
      have hexp : Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) := by
        linarith
      have hrpow :
          (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (w N : ℝ)) ≤
            (2 : ℝ) ^ (w N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hlhs :
          (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (w N : ℝ)) =
            (N : ℝ) * ((w N) ^ E : ℝ) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_logb (by norm_num) (by norm_num) hN_pos,
          mul_comm (E : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      have hrhs : (2 : ℝ) ^ (w N : ℝ) = ((2 ^ (w N) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast
      rw [hlhs, hrhs] at hrpow
      exact_mod_cast hrpow
    exact ⟨hN, hw_nat, hpow_le_N, hmul_le_two_pow⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨max 16 N₀, le_max_left _ _, fun N hN => ?_⟩
  exact (hN₀ N (le_trans (le_max_right _ _) hN)).2

/-! ## 3. Finite Independent Bernoulli Product Weights on `Finset.powerset A` -/

noncomputable def bernWeight {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → ℝ) (S : Finset α) : ℝ :=
  (∏ a ∈ S, p a) * (∏ a ∈ A \ S, (1 - p a))

lemma bernWeight_nonneg {α : Type*} [DecidableEq α] {A S : Finset α} {p : α → ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1) (hSA : S ⊆ A) :
    0 ≤ bernWeight A p S := by
  unfold bernWeight
  refine mul_nonneg (Finset.prod_nonneg ?_) (Finset.prod_nonneg ?_)
  · intro a ha
    exact (hp a (hSA ha)).1
  · intro a ha
    linarith [(hp a (Finset.sdiff_subset ha)).2]

lemma sum_bernWeight_mul_prod {α : Type*} [DecidableEq α]
    (A : Finset α) (p f g : α → ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S * ((∏ a ∈ S, f a) * (∏ a ∈ A \ S, g a)) =
      ∏ a ∈ A, (p a * f a + (1 - p a) * g a) := by
  have hrew :
      ∀ S ∈ A.powerset,
        bernWeight A p S * ((∏ a ∈ S, f a) * (∏ a ∈ A \ S, g a)) =
          (∏ a ∈ S, p a * f a) * (∏ a ∈ A \ S, (1 - p a) * g a) := by
    intro S _
    unfold bernWeight
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hrew]
  symm
  rw [Finset.prod_add]

lemma sum_bernWeight_eq_one {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S = 1 := by
  have h := sum_bernWeight_mul_prod A p (fun _ => 1) (fun _ => 1)
  simpa using h

lemma sum_bernWeight_mul_sum {α : Type*} [DecidableEq α]
    (A : Finset α) (p wt : α → ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S * (∑ a ∈ S, wt a) = ∑ a ∈ A, p a * wt a := by
  have h1 :
      ∑ S ∈ A.powerset, bernWeight A p S * (∑ a ∈ S, wt a) =
        ∑ S ∈ A.powerset, ∑ a ∈ A, if a ∈ S then bernWeight A p S * wt a else 0 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : A.filter (fun a => a ∈ S) = S := by
      ext a
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro ha
      exact Finset.mem_powerset.mp hS ha
    rw [hfilt]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hind :
      ∀ S ∈ A.powerset,
        (if a ∈ S then bernWeight A p S * wt a else 0) =
          wt a * (bernWeight A p S *
            ((∏ _b ∈ S, (1 : ℝ)) * (∏ b ∈ A \ S, if b = a then (0 : ℝ) else 1))) := by
    intro S _
    by_cases haS : a ∈ S
    · have ha_not : a ∉ A \ S := by simp [haS]
      have hprod : (∏ b ∈ A \ S, if b = a then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun b hb => ?_
        have hba : b ≠ a := fun h => ha_not (h ▸ hb)
        simp [hba]
      simp [haS, hprod, mul_comm]
    · have ha_in : a ∈ A \ S := Finset.mem_sdiff.mpr ⟨ha, haS⟩
      have hprod : (∏ b ∈ A \ S, if b = a then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero ha_in (by simp)
      simp [haS, hprod]
  rw [Finset.sum_congr rfl hind, ← Finset.mul_sum,
    sum_bernWeight_mul_prod A p (fun _ => 1) (fun b => if b = a then 0 else 1)]
  have hprodA : (∏ b ∈ A, (p b * 1 + (1 - p b) * if b = a then 0 else 1)) = p a := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro hna
      exact (hna ha).elim
  rw [hprodA, mul_comm]

lemma sum_bernWeight_card {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → ℝ) :
    ∑ S ∈ A.powerset, bernWeight A p S * (S.card : ℝ) = ∑ a ∈ A, p a := by
  have h := sum_bernWeight_mul_sum A p (fun _ => 1)
  simpa using h

lemma sum_bernWeight_disjoint_prod {α : Type*} [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) (p : α → ℝ) :
    ∑ S ∈ A.powerset with Disjoint B S, bernWeight A p S = ∏ b ∈ B, (1 - p b) := by
  rw [Finset.sum_filter]
  have hind :
      ∀ S ∈ A.powerset,
        (if Disjoint B S then bernWeight A p S else 0) =
          bernWeight A p S *
            ((∏ b ∈ S, if b ∈ B then (0 : ℝ) else 1) * (∏ _b ∈ A \ S, (1 : ℝ))) := by
    intro S _
    by_cases hdisj : Disjoint B S
    · have hprod : (∏ b ∈ S, if b ∈ B then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun b hb => ?_
        have hbB : b ∉ B := Finset.disjoint_right.mp hdisj hb
        simp [hbB]
      simp [hdisj, hprod]
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨b, hbB, hbS⟩ := hdisj
      have hprod : (∏ x ∈ S, if x ∈ B then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero hbS (by simp [hbB])
      simp [Finset.not_disjoint_iff.mpr ⟨b, hbB, hbS⟩, hprod]
  rw [Finset.sum_congr rfl hind,
    sum_bernWeight_mul_prod A p (fun b => if b ∈ B then 0 else 1) (fun _ => 1)]
  have hterm :
      ∀ b ∈ A,
        (p b * (if b ∈ B then (0 : ℝ) else 1) + (1 - p b) * 1) =
          if b ∈ B then 1 - p b else 1 := by
    intro b _
    by_cases hbB : b ∈ B <;> simp [hbB]
  rw [Finset.prod_congr rfl hterm, ← Finset.prod_filter]
  have hfilt : A.filter (fun b => b ∈ B) = B := by
    ext b
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hb => hBA hb
  rw [hfilt]

lemma sum_bernWeight_disjoint {α : Type*} [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) (p₀ : ℝ) :
    ∑ S ∈ A.powerset with Disjoint B S, bernWeight A (fun _ => p₀) S =
      (1 - p₀) ^ B.card := by
  rw [sum_bernWeight_disjoint_prod hBA (fun _ => p₀), Finset.prod_const]

lemma sum_bernWeight_disjoint_le_exp {α : Type*} [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) {p₀ : ℝ} (hp₀ : p₀ ≤ 1) :
    ∑ S ∈ A.powerset with Disjoint B S, bernWeight A (fun _ => p₀) S ≤
      Real.exp (-p₀ * (B.card : ℝ)) := by
  rw [sum_bernWeight_disjoint hBA p₀]
  have h1 : 0 ≤ 1 - p₀ := by linarith
  have h2 : 1 - p₀ ≤ Real.exp (-p₀) := by linarith [Real.add_one_le_exp (-p₀)]
  calc
    (1 - p₀) ^ B.card ≤ (Real.exp (-p₀)) ^ B.card := pow_le_pow_left₀ h1 h2 B.card
    _ = Real.exp (-p₀ * (B.card : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]

lemma bern_markov {α : Type*} [DecidableEq α] {A : Finset α} {p : α → ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    {f : Finset α → ℝ} (hf : ∀ S ∈ A.powerset, 0 ≤ f S)
    {t : ℝ} (ht : 0 < t) :
    ∑ S ∈ A.powerset with t ≤ f S, bernWeight A p S ≤
      (∑ S ∈ A.powerset, bernWeight A p S * f S) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc
    ∑ S ∈ A.powerset with t ≤ f S, bernWeight A p S * t
        ≤ ∑ S ∈ A.powerset with t ≤ f S, bernWeight A p S * f S := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_filter] at hS
          exact mul_le_mul_of_nonneg_left hS.2
            (bernWeight_nonneg hp (Finset.mem_powerset.mp hS.1))
    _ ≤ ∑ S ∈ A.powerset, bernWeight A p S * f S := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro S hS _
          exact mul_nonneg (bernWeight_nonneg hp (Finset.mem_powerset.mp hS)) (hf S hS)

lemma bern_markov_lt {α : Type*} [DecidableEq α] {A : Finset α} {p : α → ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    {f : Finset α → ℝ} (hf : ∀ S ∈ A.powerset, 0 ≤ f S)
    {t : ℝ} (ht : 0 < t) :
    ∑ S ∈ A.powerset with t < f S, bernWeight A p S ≤
      (∑ S ∈ A.powerset, bernWeight A p S * f S) / t := by
  refine le_trans ?_ (bern_markov hp hf ht)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.le⟩
  · intro S hS _
    rw [Finset.mem_filter] at hS
    exact bernWeight_nonneg hp (Finset.mem_powerset.mp hS.1)

private lemma exp_mul_le_linear_on_unit (c u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (c * u) ≤ 1 + u * (Real.exp c - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ c)
    (show 0 ≤ 1 - u by linarith) hu0 (by ring : (1 - u) + u = 1)
  have harg : (1 - u) • (0 : ℝ) + u • c = c * u := by
    simp [smul_eq_mul, mul_comm]
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
  linarith

lemma bern_chernoff_lower {α : Type*} [DecidableEq α] {A : Finset α} {p wt : α → ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (hwt : ∀ a ∈ A, 0 ≤ wt a ∧ wt a ≤ 1) :
    ∑ S ∈ A.powerset with ∑ a ∈ S, wt a ≤ (∑ a ∈ A, p a * wt a) / 2, bernWeight A p S ≤
      Real.exp (-(∑ a ∈ A, p a * wt a) / 8) := by
  set μ : ℝ := ∑ a ∈ A, p a * wt a
  have hμ_nonneg : 0 ≤ μ :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hp a ha).1 (hwt a ha).1
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  let f : Finset α → ℝ := fun S => Real.exp (-t * ∑ a ∈ S, wt a)
  have hf_nonneg : ∀ S ∈ A.powerset, 0 ≤ f S := fun _ _ => (Real.exp_pos _).le
  have hsub :
      A.powerset.filter (fun S => ∑ a ∈ S, wt a ≤ μ / 2) ⊆
        A.powerset.filter (fun S => Real.exp (-t * (μ / 2)) ≤ f S) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, Real.exp_le_exp.mpr ?_⟩
    nlinarith [hS.2]
  have hmarkov :
      ∑ S ∈ A.powerset with ∑ a ∈ S, wt a ≤ μ / 2, bernWeight A p S ≤
        (∑ S ∈ A.powerset, bernWeight A p S * f S) / Real.exp (-t * (μ / 2)) := by
    refine le_trans ?_ (bern_markov hp hf_nonneg (Real.exp_pos (-t * (μ / 2))))
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro S hS _
    rw [Finset.mem_filter] at hS
    exact bernWeight_nonneg hp (Finset.mem_powerset.mp hS.1)
  have hmgf_eq :
      ∑ S ∈ A.powerset, bernWeight A p S * f S =
        ∏ a ∈ A, (p a * Real.exp (-t * wt a) + (1 - p a)) := by
    have hrew :
        ∀ S ∈ A.powerset,
          bernWeight A p S * f S =
            bernWeight A p S * ((∏ a ∈ S, Real.exp (-t * wt a)) * (∏ _a ∈ A \ S, (1 : ℝ))) := by
      intro S _
      dsimp [f]
      rw [Finset.mul_sum, Real.exp_sum]
      simp
    rw [Finset.sum_congr rfl hrew, sum_bernWeight_mul_prod]
    simp
  have hmgf_le :
      ∏ a ∈ A, (p a * Real.exp (-t * wt a) + (1 - p a)) ≤ Real.exp (μ * (Real.exp (-t) - 1)) := by
    calc
      ∏ a ∈ A, (p a * Real.exp (-t * wt a) + (1 - p a))
          ≤ ∏ a ∈ A, Real.exp (p a * wt a * (Real.exp (-t) - 1)) := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro a ha
              have h1 : 0 ≤ p a * Real.exp (-t * wt a) :=
                mul_nonneg (hp a ha).1 (Real.exp_pos _).le
              have h2 : 0 ≤ 1 - p a := by linarith [(hp a ha).2]
              linarith
            · intro a ha
              have hlin := exp_mul_le_linear_on_unit (-t) (wt a) (hwt a ha).1 (hwt a ha).2
              have hstep :
                  p a * Real.exp (-t * wt a) + (1 - p a) ≤
                    1 + p a * wt a * (Real.exp (-t) - 1) := by
                have hm := mul_le_mul_of_nonneg_left hlin (hp a ha).1
                linarith
              exact le_trans hstep (by linarith [Real.add_one_le_exp (p a * wt a * (Real.exp (-t) - 1))])
      _ = Real.exp (∑ a ∈ A, p a * wt a * (Real.exp (-t) - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (μ * (Real.exp (-t) - 1)) := by
            rw [← Finset.sum_mul]
  have hconst : Real.exp (-t) = 1 / 2 := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hexp_le : μ * (Real.exp (-t) - 1) - (-t * (μ / 2)) ≤ -μ / 8 := by
    rw [hconst]
    have hlog := log_two_lt_three_fourths
    dsimp [t]
    nlinarith
  calc
    ∑ S ∈ A.powerset with ∑ a ∈ S, wt a ≤ μ / 2, bernWeight A p S
        ≤ (∑ S ∈ A.powerset, bernWeight A p S * f S) / Real.exp (-t * (μ / 2)) := hmarkov
    _ ≤ Real.exp (μ * (Real.exp (-t) - 1)) / Real.exp (-t * (μ / 2)) := by
          rw [hmgf_eq]
          exact div_le_div_of_nonneg_right hmgf_le (Real.exp_pos _).le
    _ = Real.exp (μ * (Real.exp (-t) - 1) - (-t * (μ / 2))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-μ / 8) := Real.exp_le_exp.mpr hexp_le

lemma bern_chernoff_upper {α : Type*} [DecidableEq α] {A : Finset α} {p wt : α → ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (hwt : ∀ a ∈ A, 0 ≤ wt a ∧ wt a ≤ 1) :
    ∑ S ∈ A.powerset with 2 * (∑ a ∈ A, p a * wt a) ≤ ∑ a ∈ S, wt a, bernWeight A p S ≤
      Real.exp (-(∑ a ∈ A, p a * wt a) / 3) := by
  set μ : ℝ := ∑ a ∈ A, p a * wt a
  have hμ_nonneg : 0 ≤ μ :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hp a ha).1 (hwt a ha).1
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  let f : Finset α → ℝ := fun S => Real.exp (t * ∑ a ∈ S, wt a)
  have hf_nonneg : ∀ S ∈ A.powerset, 0 ≤ f S := fun _ _ => (Real.exp_pos _).le
  have hsub :
      A.powerset.filter (fun S => 2 * μ ≤ ∑ a ∈ S, wt a) ⊆
        A.powerset.filter (fun S => Real.exp (t * (2 * μ)) ≤ f S) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, Real.exp_le_exp.mpr ?_⟩
    exact mul_le_mul_of_nonneg_left hS.2 ht_pos.le
  have hmarkov :
      ∑ S ∈ A.powerset with 2 * μ ≤ ∑ a ∈ S, wt a, bernWeight A p S ≤
        (∑ S ∈ A.powerset, bernWeight A p S * f S) / Real.exp (t * (2 * μ)) := by
    refine le_trans ?_ (bern_markov hp hf_nonneg (Real.exp_pos (t * (2 * μ))))
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro S hS _
    rw [Finset.mem_filter] at hS
    exact bernWeight_nonneg hp (Finset.mem_powerset.mp hS.1)
  have hmgf_eq :
      ∑ S ∈ A.powerset, bernWeight A p S * f S =
        ∏ a ∈ A, (p a * Real.exp (t * wt a) + (1 - p a)) := by
    have hrew :
        ∀ S ∈ A.powerset,
          bernWeight A p S * f S =
            bernWeight A p S * ((∏ a ∈ S, Real.exp (t * wt a)) * (∏ _a ∈ A \ S, (1 : ℝ))) := by
      intro S _
      dsimp [f]
      rw [Finset.mul_sum, Real.exp_sum]
      simp
    rw [Finset.sum_congr rfl hrew, sum_bernWeight_mul_prod]
    simp
  have hmgf_le :
      ∏ a ∈ A, (p a * Real.exp (t * wt a) + (1 - p a)) ≤ Real.exp (μ * (Real.exp t - 1)) := by
    calc
      ∏ a ∈ A, (p a * Real.exp (t * wt a) + (1 - p a))
          ≤ ∏ a ∈ A, Real.exp (p a * wt a * (Real.exp t - 1)) := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro a ha
              have h1 : 0 ≤ p a * Real.exp (t * wt a) :=
                mul_nonneg (hp a ha).1 (Real.exp_pos _).le
              have h2 : 0 ≤ 1 - p a := by linarith [(hp a ha).2]
              linarith
            · intro a ha
              have hlin := exp_mul_le_linear_on_unit t (wt a) (hwt a ha).1 (hwt a ha).2
              have hstep :
                  p a * Real.exp (t * wt a) + (1 - p a) ≤
                    1 + p a * wt a * (Real.exp t - 1) := by
                have hm := mul_le_mul_of_nonneg_left hlin (hp a ha).1
                linarith
              exact le_trans hstep (by linarith [Real.add_one_le_exp (p a * wt a * (Real.exp t - 1))])
      _ = Real.exp (∑ a ∈ A, p a * wt a * (Real.exp t - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (μ * (Real.exp t - 1)) := by
            rw [← Finset.sum_mul]
  have hconst : Real.exp t = 2 := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  have hexp_le : μ * (Real.exp t - 1) - t * (2 * μ) ≤ -μ / 3 := by
    rw [hconst]
    have hlog := four_thirds_lt_two_mul_log_two
    dsimp [t]
    nlinarith
  calc
    ∑ S ∈ A.powerset with 2 * μ ≤ ∑ a ∈ S, wt a, bernWeight A p S
        ≤ (∑ S ∈ A.powerset, bernWeight A p S * f S) / Real.exp (t * (2 * μ)) := hmarkov
    _ ≤ Real.exp (μ * (Real.exp t - 1)) / Real.exp (t * (2 * μ)) := by
          rw [hmgf_eq]
          exact div_le_div_of_nonneg_right hmgf_le (Real.exp_pos _).le
    _ = Real.exp (μ * (Real.exp t - 1) - t * (2 * μ)) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-μ / 3) := Real.exp_le_exp.mpr hexp_le

lemma exists_of_sum_bernWeight_lt_one {α : Type*} [DecidableEq α]
    {A : Finset α} {p : α → ℝ} {P : Finset α → Prop} [DecidablePred P]
    (h : ∑ S ∈ A.powerset with ¬ P S, bernWeight A p S < 1) :
    ∃ S ∈ A.powerset, P S := by
  by_contra hall
  push Not at hall
  have hfilt : A.powerset.filter (fun S => ¬ P S) = A.powerset := by
    ext S
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hall S
  rw [hfilt, sum_bernWeight_eq_one] at h
  exact lt_irrefl 1 h

/-! ## 4. Hypergeometric & Binomial Bounds -/

lemma card_powersetCard_disjoint_le {α : Type*} [DecidableEq α]
    {U₀ Z₀ : Finset α} {N' : ℕ}
    (hZU : Z₀ ⊆ U₀) (hNU : N' ≤ U₀.card) (hUpos : 0 < U₀.card) :
    (((U₀.powersetCard N').filter (fun Y => Disjoint Y Z₀)).card : ℝ) ≤
      Real.exp (-(N' : ℝ) * (Z₀.card : ℝ) / (U₀.card : ℝ)) *
        ((U₀.powersetCard N').card : ℝ) := by
  have heq :
      (U₀.powersetCard N').filter (fun Y => Disjoint Y Z₀) = (U₀ \ Z₀).powersetCard N' := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    tauto
  rw [heq, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hZU]
  set u : ℕ := U₀.card
  set z : ℕ := Z₀.card
  have _ : 0 < u := hUpos
  have _ : z ≤ u := Finset.card_le_card hZU
  have hfact_pos : (0 : ℝ) < (N'.factorial : ℝ) := by positivity
  rw [← mul_le_mul_iff_left₀ hfact_pos]
  have hdesc_eq : ∀ n : ℕ, (Nat.choose n N' : ℝ) * (N'.factorial : ℝ) = (Nat.descFactorial n N' : ℝ) := by
    intro n
    have hnat : Nat.choose n N' * N'.factorial = Nat.descFactorial n N' := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  rw [hdesc_eq (u - z), mul_assoc, hdesc_eq u]
  by_cases hlt : u - z < N'
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp only [Nat.cast_zero]
    positivity
  · push Not at hlt
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    have hprod :
        ∏ i ∈ Finset.range N', ((u - z - i : ℕ) : ℝ) ≤
          ∏ i ∈ Finset.range N', (Real.exp (-(z : ℝ) / (u : ℝ)) * ((u - i : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
      have hiN : i < N' := Finset.mem_range.mp hi
      have hi_uz : i ≤ u - z := le_trans hiN.le hlt
      have hi_u : i < u := lt_of_lt_of_le hiN hNU
      have hui_pos : (0 : ℝ) < ((u - i : ℕ) : ℝ) := by
        have : 0 < u - i := by omega
        positivity
      have hcast1 : ((u - z - i : ℕ) : ℝ) = ((u - i : ℕ) : ℝ) - (z : ℝ) := by
        have h1 : u - z - i + z = u - i := by omega
        have h2 : ((u - z - i : ℕ) : ℝ) + (z : ℝ) = ((u - i : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hdiv : (z : ℝ) / (u : ℝ) ≤ (z : ℝ) / ((u - i : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hui_pos ?_
        exact_mod_cast Nat.sub_le u i
      have hexp1 : 1 - (z : ℝ) / ((u - i : ℕ) : ℝ) ≤ Real.exp (-(z : ℝ) / (u : ℝ)) := by
        have h1 : 1 - (z : ℝ) / ((u - i : ℕ) : ℝ) ≤ 1 - (z : ℝ) / (u : ℝ) := by linarith
        have h2 : 1 - (z : ℝ) / (u : ℝ) ≤ Real.exp (-(z : ℝ) / (u : ℝ)) := by
          have hexp := Real.add_one_le_exp (-(z : ℝ) / (u : ℝ))
          rw [neg_div] at hexp ⊢
          linarith
        exact le_trans h1 h2
      calc
        ((u - z - i : ℕ) : ℝ) = (1 - (z : ℝ) / ((u - i : ℕ) : ℝ)) * ((u - i : ℕ) : ℝ) := by
          rw [hcast1]
          field_simp
        _ ≤ Real.exp (-(z : ℝ) / (u : ℝ)) * ((u - i : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hexp1 hui_pos.le
    calc
      ∏ i ∈ Finset.range N', ((u - z - i : ℕ) : ℝ)
          ≤ ∏ i ∈ Finset.range N', (Real.exp (-(z : ℝ) / (u : ℝ)) * ((u - i : ℕ) : ℝ)) := hprod
      _ = (Real.exp (-(z : ℝ) / (u : ℝ))) ^ N' * ∏ i ∈ Finset.range N', ((u - i : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = Real.exp (-(N' : ℝ) * (z : ℝ) / (u : ℝ)) * ∏ i ∈ Finset.range N', ((u - i : ℕ) : ℝ) := by
          rw [← Real.exp_nat_mul]
          congr 2
          ring

lemma choose_le_exp_mul_div_pow (S k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose S k : ℝ) ≤ (Real.exp 1 * (S : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hdesc_le : (Nat.choose S k : ℝ) * (k.factorial : ℝ) ≤ (S : ℝ) ^ k := by
    have hnat : Nat.choose S k * k.factorial ≤ S ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow S k
    exact_mod_cast hnat
  have hpow_le_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      _ = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul]
        simp
  have hkpow_le : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp hpow_le_exp
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h1 : (Nat.choose S k : ℝ) ≤ (S : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hdesc_le
  calc
    (Nat.choose S k : ℝ) * (k : ℝ) ^ k
        ≤ ((S : ℝ) ^ k / (k.factorial : ℝ)) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul h1 hkpow_le (by positivity) (by positivity)
    _ = (Real.exp 1) ^ k * (S : ℝ) ^ k := by field_simp

private lemma choose_mono_of_two_mul_le {S k M₁ : ℕ} (hk : k ≤ M₁) (hhalf : 2 * M₁ ≤ S) :
    Nat.choose S k ≤ Nat.choose S M₁ := by
  induction hk with
  | refl => exact le_rfl
  | @step m hkm ih =>
    have hstep : Nat.choose S m ≤ Nat.choose S (m + 1) := by
      have hid : Nat.choose S (m + 1) * (m + 1) = Nat.choose S m * (S - m) := by
        have h := Nat.choose_succ_right_eq S m
        linarith
      have hle : m + 1 ≤ S - m := by omega
      have hmul : Nat.choose S m * (m + 1) ≤ Nat.choose S (m + 1) * (m + 1) := by
        rw [hid]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)
    exact le_trans (ih (by omega)) hstep

lemma sum_choose_mul_pow_le (S M₁ w : ℕ) (hM1 : 1 ≤ M₁) (hhalf : 2 * M₁ ≤ S) :
    ∑ k ∈ Finset.range (M₁ + 1), (Nat.choose S k : ℝ) * (2 : ℝ) ^ (k * w) ≤
      ((M₁ + 1 : ℕ) : ℝ) * (Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ * (2 : ℝ) ^ (M₁ * w) := by
  have hbound :
      ∀ k ∈ Finset.range (M₁ + 1),
        (Nat.choose S k : ℝ) * (2 : ℝ) ^ (k * w) ≤
          (Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ * (2 : ℝ) ^ (M₁ * w) := by
    intro k hk
    have hkM : k ≤ M₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (Nat.choose S k : ℝ) ≤ (Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ := by
      calc
        (Nat.choose S k : ℝ) ≤ (Nat.choose S M₁ : ℝ) := by
          exact_mod_cast choose_mono_of_two_mul_le hkM hhalf
        _ ≤ (Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ := choose_le_exp_mul_div_pow S M₁ hM1
    have hpow : (2 : ℝ) ^ (k * w) ≤ (2 : ℝ) ^ (M₁ * w) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right w hkM)
    exact mul_le_mul hch hpow (by positivity) (by positivity)
  calc
    ∑ k ∈ Finset.range (M₁ + 1), (Nat.choose S k : ℝ) * (2 : ℝ) ^ (k * w)
        ≤ (Finset.range (M₁ + 1)).card •
            ((Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ * (2 : ℝ) ^ (M₁ * w)) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
    _ = ((M₁ + 1 : ℕ) : ℝ) * (Real.exp 1 * (S : ℝ) / (M₁ : ℝ)) ^ M₁ * (2 : ℝ) ^ (M₁ * w) := by
          rw [Finset.card_range, nsmul_eq_mul, mul_assoc]

lemma sum_choose_le_mul_pow (M D : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range (D + 1), Nat.choose M k ≤ (D + 1) * M ^ D := by
  have hbound : ∀ k ∈ Finset.range (D + 1), Nat.choose M k ≤ M ^ D := by
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      Nat.choose M k ≤ Nat.choose M k * k.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
      _ = Nat.descFactorial M k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ M ^ k := Nat.descFactorial_le_pow M k
      _ ≤ M ^ D := Nat.pow_le_pow_right hM hkD
  calc
    ∑ k ∈ Finset.range (D + 1), Nat.choose M k
        ≤ (Finset.range (D + 1)).card • (M ^ D) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
    _ = (D + 1) * M ^ D := by
          rw [Finset.card_range, smul_eq_mul]

end CellProbeMembership.Internal
