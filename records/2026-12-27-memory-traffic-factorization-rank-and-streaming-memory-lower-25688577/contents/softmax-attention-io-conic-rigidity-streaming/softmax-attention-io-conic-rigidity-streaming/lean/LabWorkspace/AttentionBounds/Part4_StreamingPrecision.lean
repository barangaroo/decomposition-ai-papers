import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Part IV: Cumulant Covariance Recovery, Streaming Attention Separation, and Exponent Ratios

Self-contained Mathlib v4.37 formalization of the core mathematical theorems from Part IV of
*Memory-Traffic, Factorization-Rank and Streaming-Memory Lower Bounds for Softmax Attention*
(`paper/manuscript.tex`).

All proofs are 100% self-contained in Mathlib (zero `sorry`, zero `admit`, zero custom axioms,
zero paper-claim hypothesis structures).

## Main results

1. **Theorem IV.1 Core (Second-Order Cumulant / Covariance Recovery & Def. 2.2 Dummy-Step Identity):**
   - `theorem4_1_partitionFn_zero`, `theorem4_1_partitionFn_first_deriv`,
     `theorem4_1_partitionFn_second_deriv`: `Z(0) = 1`, `∂_i Z(0) = k̄_i`, `∂_j ∂_i Z(0) = M̂_{ij}`.
   - `theorem4_1_logPartitionFn_first_deriv`, `theorem4_1_logPartitionFn_hessian`,
     `theorem4_1_logPartitionFn_hessian_eq_cov`:
     `∂_j ∂_i log Z(0) = M̂_{ij} - k̄_i k̄_j = Cov(k_i, k_j)`.
   - `theorem4_1_logPartitionFn_hessian_centered_scaled` &
     `theorem4_1_logPartitionFn_hessian_symmetrized`:
     `∂_j ∂_i log Z(0) = α² M̂_{ij}` for centered/symmetrized pairs `± α k_t`.
   - `theorem4_1_softmaxAttn_deriv_zero`, `theorem4_1_dummy_step_cov_scaling`,
     `theorem4_1_dummy_step_loewner_ge`, and `theorem4_1_dummy_step_slack_64`:
     exact Def. 2.2 simultaneous-arrival dummy step `(0, 0)` covariance scaling
     `D_q A_new(0) = (T / (T + 1)) (Cov_T + (T + 1)⁻¹ k̄ v̄)`, Loewner dominance
     `Σ̂'_T ⪰ Σ̂_T`, and the `32 √2 · (T + 1)/T < 46` slack bound for `T ≥ 64`.
2. **Theorem IV.2 Core (`n = 1` Attention Triviality & Regime B Separation Inequality):**
   - `theorem4_2_n1_attention_trivial` & `theorem4_2_n1_attention_vec_trivial`:
     for a 1-token stream, `Attn(k_1, q, v_1) = v_1` identically.
   - `theorem4_2_regimeB_two_token_gap`:
     exact 2-token gap `|y⁻ - y⁺| = tanh(u / 2)` for `u ≥ 0`, `X_ℓ ∈ {-1, +1}`.
   - `theorem4_2_tanh_half_lower_0462` & `theorem4_2_regimeB_separation`:
     for all `0 < ε ≤ 1/10` and `u ∈ [min(1, 20 ε), 1]`, `tanh(u / 2) ≥ 0.462 u > 2 ε`.
3. **Theorem IV.3 Core (Exact Rational & Exponential Spherical-Cap Inequality):**
   - `theorem4_3_spherical_cap_rational_ineq`:
     for `0 < ε ≤ 1/4`, `(1 + ε) / (1 - ε) < 1 + 4 ε + 8 ε²`.
   - `theorem4_3_spherical_cap_exp_ineq` & `theorem4_3_spherical_cap_intervals_disjoint`:
     `(1 + ε) / (1 - ε) < exp(4 ε)` and disjointness of multiplicative-error intervals.
4. **Theorem IV.4 Core (Deterministic vs. Agrawal Exponent Ratio):**
   - `theorem4_4_exponent_ratio_gt_one`, `theorem4_4_deterministic_gt_agrawal`,
     and `theorem4_4_exponent_ratio_eq`:
     for `a > 1`, `0 ≤ b < 1`, `τ > 0`, `(a - b) / (1 - b) > 1` and
     `τ (a - 1) / (1 - b) > τ (a - 1) / (a - b)`.
-/

namespace AttentionBounds.Part4

open Finset BigOperators

/-! ## Section 1: Theorem IV.1 Core — Log-Partition Hessian & Def. 2.2 Dummy-Step Identity -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dotVec {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, x r * y r

/-- Coordinate partial derivative `∂_i f(q) = d/ds|_{s=0} f(q + s e_i)`. -/
noncomputable def partialDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (q : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (q + s • Pi.single i (1 : ℝ))) 0

/-- Empirical average partition function `Z(q) = (1/T) ∑_t exp(⟨k_t, q⟩)`. -/
noncomputable def partitionFn {T d : ℕ} (k : Fin T → Fin d → ℝ) (q : Fin d → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, Real.exp (dotVec (k t) q)

/-- Empirical log-partition function `log Z(q)`. -/
noncomputable def logPartitionFn {T d : ℕ} (k : Fin T → Fin d → ℝ) (q : Fin d → ℝ) : ℝ :=
  Real.log (partitionFn k q)

/-- Sample mean `k̄_i = (1/T) ∑_t k_{t, i}`. -/
noncomputable def sampleMean {T d : ℕ} (k : Fin T → Fin d → ℝ) (i : Fin d) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, k t i

/-- Sample second moment `M̂_{ij} = (1/T) ∑_t k_{t, i} k_{t, j}`. -/
noncomputable def sampleSecondMoment {T d : ℕ} (k : Fin T → Fin d → ℝ) (i j : Fin d) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, k t i * k t j

/-- Sample covariance `Σ̂_{ij} = (1/T) ∑_t (k_{t, i} - k̄_i)(k_{t, j} - k̄_j)`. -/
noncomputable def sampleCov {T d : ℕ} (k : Fin T → Fin d → ℝ) (i j : Fin d) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (k t i - sampleMean k i) * (k t j - sampleMean k j)

lemma dotVec_add_smul_single {d : ℕ} (x q : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    dotVec x (q + s • Pi.single i (1 : ℝ)) = dotVec x q + s * x i := by
  unfold dotVec
  have hterm : ∀ r : Fin d,
      x r * (q + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) r =
        x r * q r + (if r = i then s * x i else 0) := fun r ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = i
    · subst hr
      simp [Pi.single_eq_same]
      ring
    · simp [hr]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

lemma dotVec_zero_right {d : ℕ} (x : Fin d → ℝ) : dotVec x 0 = 0 := by
  simp [dotVec]

lemma dotVec_zero_left {d : ℕ} (q : Fin d → ℝ) : dotVec 0 q = 0 := by
  simp [dotVec]

lemma partitionFn_pos {T d : ℕ} (hT : 0 < T) (k : Fin T → Fin d → ℝ) (q : Fin d → ℝ) :
    0 < partitionFn k q := by
  unfold partitionFn
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_pos : 0 < ∑ t : Fin T, Real.exp (dotVec (k t) q) :=
    Finset.sum_pos (fun t _ ↦ Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
  exact mul_pos (inv_pos.mpr hT_pos) hsum_pos

/-- Exact algebraic identity `Cov(k_i, k_j) = M̂_{ij} - k̄_i k̄_j`. -/
theorem sampleCov_eq_secondMoment_sub_mean_mul {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (i j : Fin d) :
    sampleCov k i j = sampleSecondMoment k i j - sampleMean k i * sampleMean k j := by
  unfold sampleCov sampleSecondMoment sampleMean
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set μi : ℝ := (T : ℝ)⁻¹ * ∑ t : Fin T, k t i
  set μj : ℝ := (T : ℝ)⁻¹ * ∑ t : Fin T, k t j
  have hsum_i : ∑ t : Fin T, k t i = (T : ℝ) * μi := by
    simp only [μi]; field_simp [hT_ne]
  have hsum_j : ∑ t : Fin T, k t j = (T : ℝ) * μj := by
    simp only [μj]; field_simp [hT_ne]
  have hexp : ∑ t : Fin T, (k t i - μi) * (k t j - μj) =
      (∑ t : Fin T, k t i * k t j) - (∑ t : Fin T, k t i) * μj -
        μi * (∑ t : Fin T, k t j) + (T : ℝ) * (μi * μj) := by
    have h1 : ∀ t : Fin T, (k t i - μi) * (k t j - μj) =
        k t i * k t j - k t i * μj - μi * k t j + μi * μj := fun t ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp, hsum_i, hsum_j]
  field_simp [hT_ne]
  ring

/-- `Z(0) = 1` for every nonempty finite key stream. -/
theorem theorem4_1_partitionFn_zero {T d : ℕ} (hT : 0 < T) (k : Fin T → Fin d → ℝ) :
    partitionFn k 0 = 1 := by
  unfold partitionFn
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp [dotVec_zero_right, inv_mul_cancel₀ hT_ne]

/-- Exact derivative of a weighted exponential sum `s ↦ ∑ t, w t * exp(a t + s * b t)` at `0`. -/
private lemma hasDerivAt_weighted_exp_sum {T : ℕ} (w a b : Fin T → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ t : Fin T, w t * Real.exp (a t + s * b t))
      (∑ t : Fin T, w t * b t * Real.exp (a t)) 0 := by
  have hterm : ∀ t : Fin T,
      HasDerivAt (fun s : ℝ ↦ w t * Real.exp (a t + s * b t))
        (w t * b t * Real.exp (a t)) 0 := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a t + s * b t) (b t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b t)).const_add (a t)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a t + s * b t))
        (Real.exp (a t + 0 * b t) * b t) 0 := hlin.exp
    simpa [mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul (w t)
  simpa using HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦ hterm t

/-- Exact first partial derivative of `partitionFn k` at any query `q`. -/
lemma partialDeriv_partitionFn {T d : ℕ} (k : Fin T → Fin d → ℝ) (i : Fin d) (q : Fin d → ℝ) :
    partialDeriv (partitionFn k) i q =
      (T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (dotVec (k t) q) := by
  unfold partialDeriv partitionFn
  have hfun : (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, Real.exp (dotVec (k t)
        (q + s • Pi.single i (1 : ℝ)))) =
      (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (dotVec (k t) q + s * k t i)) := by
    funext s
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_mul, dotVec_add_smul_single]
  rw [hfun]
  have hd := (hasDerivAt_weighted_exp_sum (fun _ ↦ (1 : ℝ)) (fun t ↦ dotVec (k t) q)
    (fun t ↦ k t i)).const_mul (T : ℝ)⁻¹
  simpa using hd.deriv

/-- **Theorem IV.1 Core (`Z'(0) = k̄`).** -/
theorem theorem4_1_partitionFn_first_deriv {T d : ℕ} (k : Fin T → Fin d → ℝ) (i : Fin d) :
    partialDeriv (partitionFn k) i 0 = sampleMean k i := by
  rw [partialDeriv_partitionFn]
  simp [sampleMean, dotVec_zero_right]

private lemma partialDeriv_eq {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (q : Fin d → ℝ) :
    partialDeriv f i q = deriv (fun s : ℝ ↦ f (q + s • Pi.single i (1 : ℝ))) 0 := rfl

/-- **Theorem IV.1 Core (`Z''(0) = M̂`).** -/
theorem theorem4_1_partitionFn_second_deriv {T d : ℕ} (k : Fin T → Fin d → ℝ) (i j : Fin d) :
    partialDeriv (partialDeriv (partitionFn k) i) j 0 = sampleSecondMoment k i j := by
  rw [partialDeriv_eq]
  have hfun : (fun s : ℝ ↦ partialDeriv (partitionFn k) i (0 + s • Pi.single j (1 : ℝ))) =
      (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + s * k t j)) := by
    funext s
    rw [partialDeriv_partitionFn]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dotVec_add_smul_single, dotVec_zero_right]
  rw [hfun]
  have hd := (hasDerivAt_weighted_exp_sum (fun t ↦ k t i) (fun _ ↦ (0 : ℝ))
    (fun t ↦ k t j)).const_mul (T : ℝ)⁻¹
  simpa [sampleSecondMoment] using hd.deriv

/-- Exact first partial derivative of `logPartitionFn k` at any query `q`. -/
lemma partialDeriv_logPartitionFn {T d : ℕ} (hT : 0 < T) (k : Fin T → Fin d → ℝ)
    (i : Fin d) (q : Fin d → ℝ) :
    partialDeriv (logPartitionFn k) i q =
      ((T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (dotVec (k t) q)) / partitionFn k q := by
  unfold partialDeriv logPartitionFn
  have hZ : HasDerivAt (fun s : ℝ ↦ partitionFn k (q + s • Pi.single i (1 : ℝ)))
      ((T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (dotVec (k t) q)) 0 := by
    have hfun : (fun s : ℝ ↦ partitionFn k (q + s • Pi.single i (1 : ℝ))) =
        (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T,
          (1 : ℝ) * Real.exp (dotVec (k t) q + s * k t i)) := by
      funext s
      unfold partitionFn
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_mul, dotVec_add_smul_single]
    rw [hfun]
    simpa using (hasDerivAt_weighted_exp_sum (fun _ ↦ (1 : ℝ)) (fun t ↦ dotVec (k t) q)
      (fun t ↦ k t i)).const_mul (T : ℝ)⁻¹
  have hZ0 : partitionFn k (q + (0 : ℝ) • Pi.single i (1 : ℝ)) ≠ 0 := by
    simpa using (partitionFn_pos hT k q).ne'
  have hlog := hZ.log hZ0
  simpa using hlog.deriv

/-- **Theorem IV.1 Core (`∇ log Z(0) = k̄`).** -/
theorem theorem4_1_logPartitionFn_first_deriv {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (i : Fin d) :
    partialDeriv (logPartitionFn k) i 0 = sampleMean k i := by
  rw [partialDeriv_logPartitionFn hT, theorem4_1_partitionFn_zero hT]
  simp [sampleMean, dotVec_zero_right]

/-- **Theorem IV.1 Core (Exact Second-Order Cumulant / Covariance Hessian Identity).**
For any `T > 0` and any keys `k : Fin T → Fin d → ℝ`,
`∂_j ∂_i log Z(q)|_{q=0} = M̂_{ij} - k̄_i k̄_j`. -/
theorem theorem4_1_logPartitionFn_hessian {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (i j : Fin d) :
    partialDeriv (partialDeriv (logPartitionFn k) i) j 0 =
      sampleSecondMoment k i j - sampleMean k i * sampleMean k j := by
  rw [partialDeriv_eq]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hfun : (fun s : ℝ ↦ partialDeriv (logPartitionFn k) i (0 + s • Pi.single j (1 : ℝ))) =
      (fun s : ℝ ↦
        ((T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + s * k t j)) /
        ((T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (0 + s * k t j))) := by
    funext s
    rw [partialDeriv_logPartitionFn hT]
    unfold partitionFn
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [dotVec_add_smul_single, dotVec_zero_right]
    · congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_mul, dotVec_add_smul_single, dotVec_zero_right]
  rw [hfun]
  have hN : HasDerivAt (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + s * k t j))
      (sampleSecondMoment k i j) 0 := by
    simpa [sampleSecondMoment] using
      (hasDerivAt_weighted_exp_sum (fun t ↦ k t i) (fun _ ↦ (0 : ℝ))
        (fun t ↦ k t j)).const_mul (T : ℝ)⁻¹
  have hD : HasDerivAt (fun s : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (0 + s * k t j))
      (sampleMean k j) 0 := by
    simpa [sampleMean] using
      (hasDerivAt_weighted_exp_sum (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
        (fun t ↦ k t j)).const_mul (T : ℝ)⁻¹
  have hD0 : (T : ℝ)⁻¹ * ∑ _t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k _t j) = 1 := by
    simp [inv_mul_cancel₀ hT_ne]
  have hN0 : (T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + (0 : ℝ) * k t j) = sampleMean k i := by
    simp [sampleMean]
  have hdiv := hN.div hD (by rw [hD0]; norm_num)
  have hdiv_deriv : deriv (fun s : ℝ ↦
        ((T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + s * k t j)) /
        ((T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (0 + s * k t j))) 0 =
      (sampleSecondMoment k i j *
          ((T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k t j)) -
        ((T : ℝ)⁻¹ * ∑ t : Fin T, k t i * Real.exp (0 + (0 : ℝ) * k t j)) *
          sampleMean k j) /
      ((T : ℝ)⁻¹ * ∑ t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k t j)) ^ 2 := hdiv.deriv
  rw [hdiv_deriv, hD0, hN0]
  ring

/-- Equivalent covariance form `∂_j ∂_i log Z(0) = sampleCov k i j`. -/
theorem theorem4_1_logPartitionFn_hessian_eq_cov {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (i j : Fin d) :
    partialDeriv (partialDeriv (logPartitionFn k) i) j 0 = sampleCov k i j := by
  rw [theorem4_1_logPartitionFn_hessian hT, sampleCov_eq_secondMoment_sub_mean_mul hT]

/-- For centered keys scaled by `α`, `∂_j ∂_i log Z(0) = α² M̂_{ij}`. -/
theorem theorem4_1_logPartitionFn_hessian_centered_scaled {T d : ℕ} (hT : 0 < T)
    (α : ℝ) (k : Fin T → Fin d → ℝ) (hcent : ∀ r : Fin d, sampleMean k r = 0) (i j : Fin d) :
    partialDeriv (partialDeriv (logPartitionFn (fun t ↦ α • k t)) i) j 0 =
      α ^ 2 * sampleSecondMoment k i j := by
  rw [theorem4_1_logPartitionFn_hessian hT]
  have hmean : ∀ r : Fin d, sampleMean (fun t ↦ α • k t) r = 0 := fun r ↦ by
    unfold sampleMean
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hr := hcent r
    unfold sampleMean at hr
    calc
      (T : ℝ)⁻¹ * (α * ∑ t : Fin T, k t r) = α * ((T : ℝ)⁻¹ * ∑ t : Fin T, k t r) := by ring
      _ = α * 0 := by rw [hr]
      _ = 0 := mul_zero α
  rw [hmean i, hmean j, mul_zero, sub_zero]
  unfold sampleSecondMoment
  simp only [Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ t : Fin T, (α * k t i) * (α * k t j) = α ^ 2 * (k t i * k t j) := fun t ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Symmetrized key stream of length `2 T` consisting of `+α k_t` and `-α k_t`. -/
def symmetrizeKeys {T d : ℕ} (α : ℝ) (k : Fin T → Fin d → ℝ) : Fin (T + T) → Fin d → ℝ :=
  Fin.append (fun t ↦ α • k t) (fun t ↦ -(α • k t))

lemma symmetrizeKeys_mean_zero {T d : ℕ} (α : ℝ) (k : Fin T → Fin d → ℝ) (i : Fin d) :
    sampleMean (symmetrizeKeys α k) i = 0 := by
  unfold sampleMean symmetrizeKeys
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_neg_distrib, add_neg_cancel, mul_zero]

/-- **Theorem IV.1 Core (Symmetrized Pairs `±α k_t` Recover Exact `α² M̂_{ij}`).** -/
theorem theorem4_1_logPartitionFn_hessian_symmetrized {T d : ℕ} (hT : 0 < T)
    (α : ℝ) (k : Fin T → Fin d → ℝ) (i j : Fin d) :
    partialDeriv (partialDeriv (logPartitionFn (symmetrizeKeys α k)) i) j 0 =
      α ^ 2 * sampleSecondMoment k i j := by
  have h2T : 0 < T + T := by omega
  rw [theorem4_1_logPartitionFn_hessian h2T, symmetrizeKeys_mean_zero, symmetrizeKeys_mean_zero,
    mul_zero, sub_zero]
  unfold sampleSecondMoment symmetrizeKeys
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    neg_mul_neg]
  have hterm : ∀ t : Fin T, (α * k t i) * (α * k t j) = α ^ 2 * (k t i * k t j) := fun t ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  push_cast
  field_simp [hT_ne]

/-- Scalar-valued softmax attention `A(q) = (∑_t exp(⟨k_t, q⟩) v_t) / (∑_t exp(⟨k_t, q⟩))`. -/
noncomputable def softmaxAttn {T d : ℕ} (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  (∑ t : Fin T, Real.exp (dotVec (k t) q) * v t) / (∑ t : Fin T, Real.exp (dotVec (k t) q))

/-- Append the Def. 2.2 dummy zero key `k_{T+1} = 0` to a length-`T` key stream. -/
def appendZeroTokenKey {T d : ℕ} (k : Fin T → Fin d → ℝ) : Fin (T + 1) → Fin d → ℝ :=
  Fin.snoc k 0

/-- Append the Def. 2.2 dummy zero value `v_{T+1} = 0` to a length-`T` value stream. -/
def appendZeroTokenVal {T : ℕ} (v : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  Fin.snoc v 0

/-- **Theorem IV.1B Core (Exact First Derivative of Softmax Attention at `q = 0`).**
`∂_{q_j} A(0) = Cov_T(k_{·, j}, v)`. -/
theorem theorem4_1_softmaxAttn_deriv_zero {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ) (j : Fin d) :
    partialDeriv (softmaxAttn k v) j 0 =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        (k t j - sampleMean k j) * (v t - (T : ℝ)⁻¹ * ∑ s : Fin T, v s) := by
  unfold partialDeriv softmaxAttn
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hfun : (fun s : ℝ ↦
        (∑ t : Fin T, Real.exp (dotVec (k t) (0 + s • Pi.single j (1 : ℝ))) * v t) /
        (∑ t : Fin T, Real.exp (dotVec (k t) (0 + s • Pi.single j (1 : ℝ))))) =
      (fun s : ℝ ↦
        (∑ t : Fin T, v t * Real.exp (0 + s * k t j)) /
        (∑ t : Fin T, (1 : ℝ) * Real.exp (0 + s * k t j))) := by
    funext s
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [dotVec_add_smul_single, dotVec_zero_right, mul_comm]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [dotVec_add_smul_single, dotVec_zero_right, one_mul]
  rw [hfun]
  have hN := hasDerivAt_weighted_exp_sum v (fun _ ↦ (0 : ℝ)) (fun t ↦ k t j)
  have hD := hasDerivAt_weighted_exp_sum (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun t ↦ k t j)
  have hD0 : ∑ _t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k _t j) = (T : ℝ) := by simp
  have hN0 : ∑ t : Fin T, v t * Real.exp (0 + (0 : ℝ) * k t j) = ∑ t : Fin T, v t := by simp
  have hdiv := hN.div hD (by rw [hD0]; exact hT_ne)
  have hdiv_deriv : deriv (fun s : ℝ ↦
        (∑ t : Fin T, v t * Real.exp (0 + s * k t j)) /
        (∑ t : Fin T, (1 : ℝ) * Real.exp (0 + s * k t j))) 0 =
      ((∑ t : Fin T, v t * k t j * Real.exp 0) *
          (∑ t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k t j)) -
        (∑ t : Fin T, v t * Real.exp (0 + (0 : ℝ) * k t j)) *
          (∑ t : Fin T, (1 : ℝ) * k t j * Real.exp 0)) /
      (∑ t : Fin T, (1 : ℝ) * Real.exp (0 + (0 : ℝ) * k t j)) ^ 2 := hdiv.deriv
  rw [hdiv_deriv, hD0, hN0]
  simp only [Real.exp_zero, mul_one, one_mul]
  -- Reduce both sides to `(1/T) ∑ k_{t,j} v_t - k̄_j v̄`.
  set μk : ℝ := sampleMean k j
  set μv : ℝ := (T : ℝ)⁻¹ * ∑ s : Fin T, v s
  have hsum_k : ∑ t : Fin T, k t j = (T : ℝ) * μk := by
    simp only [μk, sampleMean]; field_simp [hT_ne]
  have hsum_v : ∑ t : Fin T, v t = (T : ℝ) * μv := by
    simp only [μv]; field_simp [hT_ne]
  have hcov : ∑ t : Fin T, (k t j - μk) * (v t - μv) =
      (∑ t : Fin T, v t * k t j) - (T : ℝ) * (μk * μv) := by
    have h1 : ∀ t : Fin T, (k t j - μk) * (v t - μv) =
        v t * k t j - k t j * μv - μk * v t + μk * μv := fun t ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_k, hsum_v]
    ring
  rw [hcov, hsum_k, hsum_v]
  field_simp [hT_ne]

/-- **Theorem IV.1B Core (Def. 2.2 Simultaneous-Arrival Dummy-Step `(0, 0)` Covariance Scaling).**
Appending the zero token `(k_{T+1}, v_{T+1}) = (0, 0)` scales the Jacobian at `q = 0` by
`T / (T + 1)` and adds the rank-1 positive outer-product term `(T + 1)⁻¹ k̄_j v̄`:
`∂_{q_j} A_new(0) = (T / (T + 1)) * (Cov_T(k_{·, j}, v) + (T + 1)⁻¹ k̄_j v̄)`. -/
theorem theorem4_1_dummy_step_cov_scaling {T d : ℕ} (hT : 0 < T)
    (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ) (j : Fin d) :
    let vbar : ℝ := (T : ℝ)⁻¹ * ∑ s : Fin T, v s
    let covT : ℝ := (T : ℝ)⁻¹ * ∑ t : Fin T, (k t j - sampleMean k j) * (v t - vbar)
    partialDeriv (softmaxAttn (appendZeroTokenKey k) (appendZeroTokenVal v)) j 0 =
      ((T : ℝ) / ((T : ℝ) + 1)) * (covT + ((T : ℝ) + 1)⁻¹ * (sampleMean k j * vbar)) := by
  intro vbar covT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hT1_ne : (T : ℝ) + 1 ≠ 0 := by positivity
  rw [theorem4_1_softmaxAttn_deriv_zero (Nat.succ_pos T)]
  have hsum_k_new : ∑ t : Fin (T + 1), appendZeroTokenKey k t j = ∑ t : Fin T, k t j := by
    rw [Fin.sum_univ_castSucc]
    simp [appendZeroTokenKey]
  have hsum_v_new : ∑ t : Fin (T + 1), appendZeroTokenVal v t = ∑ t : Fin T, v t := by
    rw [Fin.sum_univ_castSucc]
    simp [appendZeroTokenVal]
  have hsum_kv_new : ∑ t : Fin (T + 1), appendZeroTokenKey k t j * appendZeroTokenVal v t =
      ∑ t : Fin T, k t j * v t := by
    rw [Fin.sum_univ_castSucc]
    simp [appendZeroTokenKey, appendZeroTokenVal]
  -- Expand both covariance sums into `∑ k v` and means.
  set kbar : ℝ := sampleMean k j
  have hsk : ∑ t : Fin T, k t j = (T : ℝ) * kbar := by
    simp only [kbar, sampleMean]; field_simp [hT_ne]
  have hsv : ∑ t : Fin T, v t = (T : ℝ) * vbar := by
    simp only [vbar]; field_simp [hT_ne]
  have hcovT_exp : covT = (T : ℝ)⁻¹ * (∑ t : Fin T, k t j * v t) - kbar * vbar := by
    change (T : ℝ)⁻¹ * ∑ t : Fin T, (k t j - kbar) * (v t - vbar) = _
    have h1 : ∀ t : Fin T, (k t j - kbar) * (v t - vbar) =
        k t j * v t - k t j * vbar - kbar * v t + kbar * vbar := fun t ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsk, hsv]
    field_simp [hT_ne]
    ring
  have hmean_k_new : sampleMean (appendZeroTokenKey k) j = ((T : ℝ) / ((T : ℝ) + 1)) * kbar := by
    unfold sampleMean
    rw [hsum_k_new, hsk]
    push_cast
    field_simp [hT1_ne]
  have hmean_v_new : (((T + 1 : ℕ) : ℝ)⁻¹) * ∑ s : Fin (T + 1), appendZeroTokenVal v s =
      ((T : ℝ) / ((T : ℝ) + 1)) * vbar := by
    rw [hsum_v_new, hsv]
    push_cast
    field_simp [hT1_ne]
  set kbar' : ℝ := sampleMean (appendZeroTokenKey k) j
  set vbar' : ℝ := (((T + 1 : ℕ) : ℝ)⁻¹) * ∑ s : Fin (T + 1), appendZeroTokenVal v s
  have hcov_new_exp :
      (((T + 1 : ℕ) : ℝ)⁻¹) *
        ∑ t : Fin (T + 1), (appendZeroTokenKey k t j - kbar') * (appendZeroTokenVal v t - vbar') =
      (((T + 1 : ℕ) : ℝ)⁻¹) * (∑ t : Fin T, k t j * v t) - kbar' * vbar' := by
    have h1 : ∀ t : Fin (T + 1),
        (appendZeroTokenKey k t j - kbar') * (appendZeroTokenVal v t - vbar') =
          appendZeroTokenKey k t j * appendZeroTokenVal v t -
            appendZeroTokenKey k t j * vbar' - kbar' * appendZeroTokenVal v t +
            kbar' * vbar' := fun t ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_kv_new, hsum_k_new, hsum_v_new, hsk, hsv]
    have hk' : kbar' = ((T : ℝ) / ((T : ℝ) + 1)) * kbar := hmean_k_new
    have hv' : vbar' = ((T : ℝ) / ((T : ℝ) + 1)) * vbar := hmean_v_new
    rw [hk', hv']
    push_cast
    field_simp [hT1_ne]
    ring
  rw [hcov_new_exp, hmean_k_new, hmean_v_new, hcovT_exp]
  push_cast
  field_simp [hT_ne, hT1_ne]
  ring

/-- **Theorem IV.1B Core (Loewner Dominance `Σ̂'_T ⪰ Σ̂_T`).**
Adding `(T + 1)⁻¹ k̄ k̄ᵀ` never decreases any quadratic form `zᵀ Σ̂_T z`. -/
theorem theorem4_1_dummy_step_loewner_ge {T d : ℕ} (k : Fin T → Fin d → ℝ) (z : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, z i * sampleCov k i j * z j ≤
      ∑ i : Fin d, ∑ j : Fin d,
        z i * (sampleCov k i j + ((T : ℝ) + 1)⁻¹ * (sampleMean k i * sampleMean k j)) * z j := by
  have hsplit : ∀ i j : Fin d,
      z i * (sampleCov k i j + ((T : ℝ) + 1)⁻¹ * (sampleMean k i * sampleMean k j)) * z j =
        z i * sampleCov k i j * z j +
        ((T : ℝ) + 1)⁻¹ * ((z i * sampleMean k i) * (z j * sampleMean k j)) := fun i j ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hnonneg : 0 ≤ ((T : ℝ) + 1)⁻¹ *
      ((∑ i : Fin d, z i * sampleMean k i) * (∑ j : Fin d, z j * sampleMean k j)) :=
    mul_nonneg (by positivity) (mul_self_nonneg _)
  linarith

/-- **Theorem IV.1B Core (Dummy-Step Slack Bound for `T ≥ 64`).**
`32 √2 · (T + 1) / T < 46` for all `T ≥ 64`. -/
theorem theorem4_1_dummy_step_slack_64 {T : ℕ} (hT : 64 ≤ T) :
    32 * Real.sqrt 2 * (((T : ℝ) + 1) / (T : ℝ)) < 46 := by
  have hT_ge : (64 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hratio : ((T : ℝ) + 1) / (T : ℝ) ≤ 65 / 64 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsqrt_le : 32 * Real.sqrt 2 * (((T : ℝ) + 1) / (T : ℝ)) ≤ 32 * Real.sqrt 2 * (65 / 64) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  have hstrict : 32 * Real.sqrt 2 * (65 / 64) < 46 := by
    have hsq : (32 * Real.sqrt 2 * (65 / 64)) ^ 2 < (46 : ℝ) ^ 2 := by
      have h1 : (32 * Real.sqrt 2 * (65 / 64)) ^ 2 = (65 / 2 : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by
        ring
      rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact lt_of_le_of_lt hsqrt_le hstrict

/-! ## Section 2: Theorem IV.2 Core — `n = 1` Attention Triviality & Regime B Separation -/

/-- **Theorem IV.2 Core (`n = 1` Attention Triviality, Scalar Values).**
For any 1-token stream `(k_1, v_1)` and any query `q ∈ ℝ^d`,
`Attn(k_1, q, v_1) = (exp(⟨k_1, q⟩) v_1) / exp(⟨k_1, q⟩) = v_1` identically. -/
theorem theorem4_2_n1_attention_trivial {d : ℕ}
    (k : Fin 1 → Fin d → ℝ) (v : Fin 1 → ℝ) (q : Fin d → ℝ) :
    softmaxAttn k v q = v 0 := by
  unfold softmaxAttn
  simp [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- **Theorem IV.2 Core (`n = 1` Attention Triviality, Vector Values).** -/
theorem theorem4_2_n1_attention_vec_trivial {d dv : ℕ}
    (k : Fin 1 → Fin d → ℝ) (v : Fin 1 → Fin dv → ℝ) (q : Fin d → ℝ) :
    (fun r : Fin dv ↦ softmaxAttn k (fun t ↦ v t r) q) = v 0 := by
  funext r
  exact theorem4_2_n1_attention_trivial k (fun t ↦ v t r) q

/-- Exact hyperbolic tangent formula `tanh(u / 2) = (exp u - 1) / (exp u + 1)`. -/
lemma tanh_half_eq_exp (u : ℝ) :
    Real.tanh (u / 2) = (Real.exp u - 1) / (Real.exp u + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp (u / 2) := Real.exp_pos _
  have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden1 : Real.exp (u / 2) + Real.exp (-(u / 2)) ≠ 0 := by positivity
  have hden2 : Real.exp u + 1 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  calc
    (Real.exp (u / 2) - Real.exp (-(u / 2))) * (Real.exp u + 1)
        = (Real.exp (u / 2) - Real.exp (-(u / 2))) *
            (Real.exp (u / 2) * Real.exp (u / 2) + Real.exp (-(u / 2)) * Real.exp (u / 2)) := by
          rw [h1, h2]
    _ = (Real.exp (u / 2) + Real.exp (-(u / 2))) *
          (Real.exp (u / 2) * Real.exp (u / 2) - Real.exp (-(u / 2)) * Real.exp (u / 2)) := by ring
    _ = (Real.exp (u / 2) + Real.exp (-(u / 2))) * (Real.exp u - 1) := by rw [h1, h2]

/-- **Theorem IV.2 Core (Regime B Two-Token Attention Gap Identity).**
Appending dummy token `(0, 1)` to `(k_1, 0)` and querying `±q` with `⟨k_1, q⟩ = u · s`
(`s ∈ {-1, +1}`, `u ≥ 0`) yields `|y⁻ - y⁺| = tanh(u / 2)`. -/
theorem theorem4_2_regimeB_two_token_gap {d : ℕ} (k1 q : Fin d → ℝ) {u s : ℝ}
    (hu : 0 ≤ u) (hs : s = 1 ∨ s = -1) (hdot : dotVec k1 q = u * s) :
    let keys : Fin 2 → Fin d → ℝ := Fin.snoc (fun _ : Fin 1 ↦ k1) 0
    let vals : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 ↦ (0 : ℝ)) 1
    |softmaxAttn keys vals (-q) - softmaxAttn keys vals q| = Real.tanh (u / 2) := by
  intro keys vals
  have hdot_neg : dotVec k1 (-q) = -(u * s) := by
    unfold dotVec at hdot ⊢
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hdot]
  have hk0 : keys 0 = k1 := rfl
  have hk1 : keys 1 = 0 :=
    Fin.snoc_last (α := fun _ : Fin 2 ↦ Fin d → ℝ) (0 : Fin d → ℝ) (fun _ ↦ k1)
  have hv0 : vals 0 = 0 := rfl
  have hv1 : vals 1 = 1 :=
    Fin.snoc_last (α := fun _ : Fin 2 ↦ ℝ) (1 : ℝ) (fun _ ↦ 0)
  have heval_pos : softmaxAttn keys vals q = 1 / (Real.exp (u * s) + 1) := by
    unfold softmaxAttn
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hk0, hk1, hv0, hv1, dotVec_zero_left, hdot]
    simp
  have heval_neg : softmaxAttn keys vals (-q) = 1 / (Real.exp (-(u * s)) + 1) := by
    unfold softmaxAttn
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hk0, hk1, hv0, hv1, dotVec_zero_left, hdot_neg]
    simp
  rw [heval_neg, heval_pos, tanh_half_eq_exp]
  have hsimp : ∀ t : ℝ, 1 / (Real.exp (-t) + 1) - 1 / (Real.exp t + 1) =
      (Real.exp t - 1) / (Real.exp t + 1) := fun t ↦ by
    have h1 : Real.exp (-t) + 1 ≠ 0 := by positivity
    have h2 : Real.exp t + 1 ≠ 0 := by positivity
    have h3 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [h1, h2]
    linear_combination -h3
  have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hnonneg : 0 ≤ (Real.exp u - 1) / (Real.exp u + 1) :=
    div_nonneg (by linarith) (by positivity)
  rcases hs with rfl | rfl
  · rw [mul_one, hsimp u, abs_of_nonneg hnonneg]
  · rw [mul_neg_one, hsimp (-u)]
    have hodd : (Real.exp (-u) - 1) / (Real.exp (-u) + 1) =
        -((Real.exp u - 1) / (Real.exp u + 1)) := by
      have h1 : Real.exp (-u) + 1 ≠ 0 := by positivity
      have h2 : Real.exp u + 1 ≠ 0 := by positivity
      have h3 : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [h1, h2]
      linear_combination 2 * h3
    rw [hodd, abs_neg, abs_of_nonneg hnonneg]

/-- **Theorem IV.2 Core (Exact Concave Linear Lower Bound on `tanh(u / 2)` for `u ∈ [0, 1]`).**
For all `u ∈ [0, 1]`, `(462 / 1000) u ≤ tanh(u / 2)`. -/
theorem theorem4_2_tanh_half_lower_0462 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (462 / 1000 : ℝ) * u ≤ Real.tanh (u / 2) := by
  rw [tanh_half_eq_exp, le_div_iff₀ (by positivity : (0 : ℝ) < Real.exp u + 1)]
  -- Degree-6 Taylor lower bound `∑_{k=0}^6 u^k / k! ≤ exp(u)` for `u ≥ 0`.
  have hexp_lb : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 ≤
      Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu0 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have h1c : 0 ≤ 1 - (462 / 1000 : ℝ) * u := by linarith
  have hmul_exp : (1 - (462 / 1000 : ℝ) * u) *
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) ≤
      (1 - (462 / 1000 : ℝ) * u) * Real.exp u :=
    mul_le_mul_of_nonneg_left hexp_lb h1c
  -- Bound each higher power `u^k ≤ u^2` for `k ≥ 2` on `[0, 1]`.
  have hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3_le : u ^ 3 ≤ u ^ 2 := by nlinarith
  have hu4_le : u ^ 4 ≤ u ^ 2 := by nlinarith
  have hu5_le : u ^ 5 ≤ u ^ 2 := by nlinarith
  have hu6_le : u ^ 6 ≤ u ^ 2 := by nlinarith
  have hpoly : 0 ≤ (1 - (462 / 1000 : ℝ) * u) *
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) -
      (1 + (462 / 1000 : ℝ) * u) := by
    have hfactor :
        (1 - (462 / 1000 : ℝ) * u) *
          (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) -
          (1 + (462 / 1000 : ℝ) * u) =
        u * ((76 / 1000 : ℝ) + (38 / 1000 : ℝ) * u
          - (193 / 3000 : ℝ) * u ^ 2
          - (53 / 1500 : ℝ) * u ^ 3
          - (131 / 12000 : ℝ) * u ^ 4
          - (443 / 180000 : ℝ) * u ^ 5
          - (77 / 120000 : ℝ) * u ^ 6) := by ring
    rw [hfactor]
    refine mul_nonneg hu0 ?_
    have hquad : 0 ≤ (76 / 1000 : ℝ) + (38 / 1000 : ℝ) * u - (40927 / 360000 : ℝ) * u ^ 2 := by
      nlinarith
    linarith
  linarith

/-- **Theorem IV.2 Core (Regime B Separation Inequality, Theorem IV.2 of the paper).**
For all `0 < ε ≤ 1 / 10` and `u ∈ [min(1, 20 ε), 1]`, `tanh(u / 2) > 2 ε`. -/
theorem theorem4_2_regimeB_separation {ε u : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hu_lo : min 1 (20 * ε) ≤ u) (hu_hi : u ≤ 1) :
    2 * ε < Real.tanh (u / 2) := by
  have hmin_ge : 10 * ε ≤ min 1 (20 * ε) := by
    rw [le_min_iff]
    constructor <;> linarith
  have hu0 : 0 ≤ u := by linarith
  have htanh := theorem4_2_tanh_half_lower_0462 hu0 hu_hi
  linarith

/-! ## Section 3: Theorem IV.3 Core — Exact Rational Spherical-Cap Inequality -/

/-- **Theorem IV.3 Core (Exact Rational Spherical-Cap Inequality).**
For all `0 < ε ≤ 1 / 4`, `(1 + ε) / (1 - ε) < 1 + 4 ε + 8 ε²`. -/
theorem theorem4_3_spherical_cap_rational_ineq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (1 + ε) / (1 - ε) < 1 + 4 * ε + 8 * ε ^ 2 := by
  have hden : 0 < 1 - ε := by linarith
  rw [div_lt_iff₀ hden]
  have hfactor : (1 + 4 * ε + 8 * ε ^ 2) * (1 - ε) - (1 + ε) =
      2 * ε * (1 + 2 * ε - 4 * ε ^ 2) := by ring
  have hpos : 0 < 2 * ε * (1 + 2 * ε - 4 * ε ^ 2) := by nlinarith
  linarith

/-- **Theorem IV.3 Core (Exponential Separation Inequality).**
For all `0 < ε ≤ 1 / 4`, `(1 + ε) / (1 - ε) < exp(4 ε)`. -/
theorem theorem4_3_spherical_cap_exp_ineq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (1 + ε) / (1 - ε) < Real.exp (4 * ε) := by
  have hrat := theorem4_3_spherical_cap_rational_ineq hε0 hε1
  have hexp : 1 + 4 * ε + 8 * ε ^ 2 ≤ Real.exp (4 * ε) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 4 * ε) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  exact lt_of_lt_of_le hrat hexp

/-- **Theorem IV.3 Core (Multiplicative Interval Disjointness on a `4 ε`-Separated Packing).**
Whenever `0 < ε ≤ 1 / 4` and `b + 4 ε < a`, `(1 + ε) exp(b) < (1 - ε) exp(a)`. -/
theorem theorem4_3_spherical_cap_intervals_disjoint {ε a b : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hsep : b + 4 * ε < a) :
    (1 + ε) * Real.exp b < (1 - ε) * Real.exp a := by
  have h1m : 0 < 1 - ε := by linarith
  have hexp_sep : Real.exp (4 * ε) < Real.exp (a - b) := Real.exp_lt_exp.mpr (by linarith)
  have hratio : (1 + ε) / (1 - ε) < Real.exp (a - b) :=
    lt_trans (theorem4_3_spherical_cap_exp_ineq hε0 hε1) hexp_sep
  rw [div_lt_iff₀ h1m, Real.exp_sub] at hratio
  have hmul := mul_lt_mul_of_pos_right hratio (Real.exp_pos b)
  have hcancel : Real.exp a / Real.exp b * (1 - ε) * Real.exp b = (1 - ε) * Real.exp a := by
    field_simp [(Real.exp_pos b).ne']
  linarith

/-! ## Section 4: Theorem IV.4 Core — Deterministic vs. Agrawal Exponent Ratio -/

/-- **Theorem IV.4 Core (Strict Exponent-Ratio Separation `> 1`).**
For all `a > 1` and `0 ≤ b < 1`, `(a - b) / (1 - b) > 1`. -/
theorem theorem4_4_exponent_ratio_gt_one {a b : ℝ} (ha : 1 < a) (_hb0 : 0 ≤ b) (hb1 : b < 1) :
    1 < (a - b) / (1 - b) := by
  have hden : 0 < 1 - b := by linarith
  rw [one_lt_div hden]
  linarith

/-- **Theorem IV.4 Core (Deterministic Coreset Exponent Strictly Exceeds Agrawal's).**
For all `a > 1`, `0 ≤ b < 1`, and `τ > 0`, `τ (a - 1) / (1 - b) > τ (a - 1) / (a - b)`. -/
theorem theorem4_4_deterministic_gt_agrawal {a b τ : ℝ}
    (ha : 1 < a) (_hb0 : 0 ≤ b) (hb1 : b < 1) (hτ : 0 < τ) :
    τ * ((a - 1) / (a - b)) < τ * ((a - 1) / (1 - b)) := by
  have h1b : 0 < 1 - b := by linarith
  have hab : 0 < a - b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  apply mul_lt_mul_of_pos_left _ hτ
  exact div_lt_div_of_pos_left ha1 h1b (by linarith)

/-- **Theorem IV.4 Core (Exact Ratio Equality).**
For all `a > 1`, `0 ≤ b < 1`, and `τ > 0`,
`(τ (a - 1) / (1 - b)) / (τ (a - 1) / (a - b)) = (a - b) / (1 - b)`. -/
theorem theorem4_4_exponent_ratio_eq {a b τ : ℝ}
    (ha : 1 < a) (_hb0 : 0 ≤ b) (hb1 : b < 1) (hτ : 0 < τ) :
    (τ * ((a - 1) / (1 - b))) / (τ * ((a - 1) / (a - b))) = (a - b) / (1 - b) := by
  have h1b : 1 - b ≠ 0 := by linarith
  have hab : a - b ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  field_simp [hτ.ne', h1b, hab, ha1]

end AttentionBounds.Part4
